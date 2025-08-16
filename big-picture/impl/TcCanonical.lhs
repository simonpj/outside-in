\begin{code}
{-# OPTIONS_GHC -fglasgow-exts #-} 

module TcCanonical(
    ConstraintCan(..), emptyCCan, unionCCan, singleCCan, 
    QConstraintCan, Xi, 
    AtomicConstraintCan(..), atomicToGiven, 
    canGivens,   -- :: Constraint G -> TcSolve ConstraintCan 
    canWanteds,   -- :: Constraint W -> TcSolve ConstraintCan
    orientGiven, canEqGiven, canEqWanted, 
    orientWanted, 
    toSourceGiven  -- for debugging
 ) where

import BasicTypes 
import BasicTypesUtils


import TcSolve 
import Text.PrettyPrint.HughesPJ 

\end{code}

Note [Canonicalisation]
~~~~~~~~~~~~~~~~~~~~~~~
* Converts (Constraint f) _which_does_not_contain_proper_implications_ to ConstraintCan
* Unary: treats individual constraints one at a time
* Does not do any zonking
* Lives in TcSolve monad so that it can create new skolem variables

 ****************************************************************
 * 
 *             Canonical constraints 
 *
 * These are the constraints the low-lever simplifier works with.
 ****************************************************************

\begin{code}
-- Types without TyFun inside 
type Xi = Type   


type QConstraintCan = ConstraintCan
 -- "Quantifiable" constraint; anything *but* a CSimpleImplic, and always Wanted

-- Canonical constraints 
-- NB: We have removed the flag for wanted or given, as the 
--     solver needs to manipulate bags of givens or wanteds. To see whether
--     it's a wanted or given we simply pattern match the MaybeWanted inside.
data ConstraintCan = CTrueCan 
		   | CAtomic AtomicConstraintCan
                   | CUnion ConstraintCan ConstraintCan

data AtomicConstraintCan
  -- Atomic canonical constraints 
  = forall f. CDictCan {      -- e.g.  Num ty 
                              c_name      :: MaybeWanted f DVar DTerm,
                              c_classname :: ClassName, 
                              c_tyargs    :: [Xi]
    }

  | forall f. CTyEqCan {      -- tv ~ xi 
                              -- Invariants:
                              --   tv not in definiteTvs(xi) 
                              --   metatv ~ rigidtv  and not other way around! 
                              --                     see Note [OrientationSkolemEscape]
                              c_coercion  :: MaybeWanted f CoVar Coercion, 
                              c_tyvarleft :: TcTyVar, 
                              c_tyright   :: Xi       
    }

  | forall f. CFunEqCan {     -- F xis ~ xi 
                              c_coercion  :: MaybeWanted f CoVar Coercion, 
                              c_funname   :: FunName, 
                              c_tyargs    :: [Xi], 
                              c_tyright   :: Xi 
    }
  | CDisjoint { c_mv        :: [MetaTyVar] -- gamma # sks 
              , c_sks       :: [TyVar] 
              }

singleCCan :: AtomicConstraintCan -> ConstraintCan 
singleCCan = CAtomic 

unionCCan :: ConstraintCan -> ConstraintCan -> ConstraintCan 
unionCCan CTrueCan c2 = c2 
unionCCan c1 CTrueCan = c1 
unionCCan c1 c2       = CUnion c1 c2 

emptyCCan :: ConstraintCan 
emptyCCan = CTrueCan 


-- Useful function to convert an atomic constraint to a given 
atomicToGiven :: AtomicConstraintCan -> ConstraintCan 
atomicToGiven (CDictCan (IsWanted dv) cn tys)     
  = singleCCan $ CDictCan (IsGiven (fromMetaDVar dv)) cn tys
atomicToGiven (CTyEqCan (IsWanted cv) tv ty)      
  = singleCCan $ CTyEqCan (IsGiven (fromMetaCoVar cv)) tv ty
atomicToGiven (CFunEqCan (IsWanted cv) fn tys ty) 
  = singleCCan $ CFunEqCan (IsGiven (fromMetaCoVar cv)) fn tys ty
atomicToGiven (CDisjoint mv sks) 
  = singleCCan $ CDisjoint mv sks 
-- Otherwise it is a given already 
atomicToGiven given = singleCCan $ given 

{- ******************************************************************
 * 
 *        Flattening (eliminating all function symbols) 
 *
 ****************************************************************** -} 

-- Domination ordering: moves top-level function symbols to the left
infixl 4 <+

(<+) :: Type -> Type -> Bool 
(TyFun fn tys) <+ ty = True 
(TcTyVar tv1) <+ (TcTyVar tv2)  = tv1 < tv2  -- See Note [OrientationSkolemEscape] 
(TcTyVar tv)  <+ (TyFun fn tys) = False 
(TcTyVar tv) <+ ty              = True 
ty1 <+ ty2                      = False 


{- Note [OrientationSkolemEscape] 
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A MetaTyVar has to always be < than a Rigid type variable in a canonical constraint. 
If not, the following situation may arise: 
   {  gamma ~ beta 
      b ~ beta 
      gamma # b 
   } 
The set is not inert, but transformed to: 
   { beta # b 
     gamma ~ beta 
     b ~ beta } 
which *is* inert. To reveal the escape check violation we need to have (b ~ beta) reordered.
Hence we always orient a variable-variable equation to have the unification on the left. -} 


data Flag f where
  Given  :: Flag G
  Wanted :: Flag W

flatten :: Flag f -> Type -> TcSolve (Xi, ICoercion, ConstraintCan) 
-- Flag f is either Given,  which forces f = G; 
--               or Wanted, which forces f = W.
--      (ico, xi, C) = flatten f ty
-- Then ico : ty ~ xi
--        C binds all the evidence variables in ico
--	  ie. if f=WantedF, C's MetaCoVars appear in ico
--	      if f=GivenF,  
-- If no flattening happened it is an IdCoercion, otherwise ACoercion

{- Note [Flattening]
~~~~~~~~~~~~~~~~~~~~
 flatten GivenF (List (F Int)) ==> xi  = List a1    where a fresh TyVar
                                   ico = List co1   where co1 fresh CoVar
                                   C = co1 : F Int ~ a
				      
----- Given case ------
  c : b ~ List (F (G Int))
Then we want to flatten to
  c      : b ~ List alpha
  G Int  : G Int ~ beta
  F beta : F beta ~ alpha
So alpha is a unification variable, already filled in with (F beta)!
And similarlt for beta. We call these variable Flattening Skolems.  The 
"already filled in" part is the un-flattening, done in advance as it were.

NB: Flattening Skolems only occur in canonical constraints, which
are never zonked, so we don't need to worry about zonking doing
accidental unflattening.

The witness term is the identity (ie (F Int)).

----- Wanted case ------
  gamma : b ~ List (F (G Int))
Then we want to flatten to
  gamma  : b ~ List alpha
  delta  : G Int ~ beta
  zeta   : F beta ~ alpha

But unlike the given case, alpha is not a Flattening Skolem, but rather an 
ordinary unification variable and needs not be filled in with anything in advance. 


End of note -}

flatten flag (Fun ty1 ty2) 
  = do { (xi1,ico1,c1) <- flatten flag ty1
       ; (xi2,ico2,c2) <- flatten flag ty2 
       ; return (Fun xi1 xi2, iFun ico1 ico2, c1 `unionCCan` c2) 
       } 
flatten flag sy@(ForAll tvs ty) 
  = do { debugS $ text "Flattening a polytype (nothing done):" <+> ppr sy 
       ; return (sy, IdCoercion sy, emptyCCan) 
       }
flatten flag (TyCon tn tys) 
  = do { (xis,icos,constr) <- flattenMany flag tys 
       ; return (TyCon tn xis, iTyCon tn icos, constr) 
       }
flatten flag (TcTyVar tv) 
  = return (TcTyVar tv, IdCoercion (TcTyVar tv), emptyCCan) 

flatten flag ty@(TyFun fn tys) 
  = do { (xis,icos,constr) <- flattenMany flag tys 
       ; case flag of 
           Wanted 
               -> do { xi <- newMetaTyVarTy -- A type which is a meta variable.
                     ; cv <- newMetaCoVar (TyFun fn xis, xi)
                     ; let ceq = CFunEqCan (IsWanted cv) fn xis xi 
                     ; return (xi, IdCoercion (fromMetaCoVar cv), constr `unionCCan` singleCCan ceq)  
                     -- Return variable type.
                     }
           Given  
               -> do { xi_skol <- newFlattenSkolemTy (TyFun fn xis) -- A new Flattening Skolem.
                     ; let ceq_given = CFunEqCan (IsGiven (TyFun fn xis)) fn xis xi_skol
                       -- ceq_given : F xis ~ xi_skol 
                           coercion  = (isym (iTyFun fn icos)) `icomp` (ACoercion (TyFun fn xis))
                     -- coercion : F tys ~ F xis ~ xi_skol
                     ; return (xi_skol, coercion, constr `unionCCan` singleCCan ceq_given) 
                     -- Return FlatteningSkolem variable type
                     }
       }

flatten flag sy = panicS $ text "flatten called on predicate or coercion:" <+> ppr sy 


flattenMany :: Flag f -> [Type] -> TcSolve ([Xi], [ICoercion], ConstraintCan)
-- Coercions are from each element of [Type] to the corresponding element in [Xi]
flattenMany flag [] = return ([],[],emptyCCan) 
flattenMany flag (ty:tys) = do { (xi,ico,c)    <- flatten flag ty 
                               ; (xis,icos,cs) <- flattenMany flag tys 
                               ; return (xi:xis, ico:icos, c `unionCCan` cs) }


{- **********************************************************************
 *
 *                  Canonicalization
 * 
 * The purpose of canonicalization is to convert wanted or given source 
 * level constraints (Constraint f) to low-level constraints appropriate 
 * for simplification (ConstraintCan f). 
 ************************************************************************ -} 


canGivens :: Constraint G -> TcSolve ConstraintCan 
-- Canonicalize given constraints
canGivens CTrue = return emptyCCan
canGivens (CAnd c1 c2) 
  = do { c1can <- canGivens c1; c2can <- canGivens c2
       ; return (c1can `unionCCan` c2can) }
canGivens (CDict (IsGiven d) cn tys)
  -- We flatten dictionaries
  = do { (xis,icos,ccan) <- flattenMany Given tys 
       ; let dtrm = d `dcast_by` iClassPred cn icos
       ; return $ singleCCan (CDictCan (IsGiven dtrm) cn xis) `unionCCan` ccan
       }
canGivens (CEq (IsGiven co) ty1 ty2) 
  = canEqGiven co ty1 ty2

canEqGiven :: Coercion -> Type -> Type -> TcSolve ConstraintCan
-- Canonicalize a given equality 
canEqGiven gco ty1 ty2 
  | ty1 == ty2 = return emptyCCan 
canEqGiven gco (TyCon tn1 tys1) (TyCon tn2 tys2) 
  | tn1 == tn2 
  = canEqGivenMany (map (proj gco) [1..]) tys1 tys2 
  where canEqGivenMany [] [] [] = return emptyCCan 
        canEqGivenMany (co:cos) (ty1:tys1) (ty2:tys2) 
          = do { constr <- canEqGiven co ty1 ty2
               ; constrs <- canEqGivenMany cos tys1 tys2
               ; return (constr `unionCCan` constrs) }


canEqGiven gco (Fun ty1 ty2) (Fun ty3 ty4) 
 = do { constr1 <- canEqGiven (funarg gco) ty1 ty3 
      ; constr2 <- canEqGiven (funres gco) ty2 ty4 
      ; return (constr1 `unionCCan` constr2) }
canEqGiven gco s1@(ForAll tvs1 ty1) s2@(ForAll tvs ty2) 
 = failS $ text "Cannot decompose given polytype equality: " <+> pprEq s1 s2 
canEqGiven cv s1@(PredTy pty1) s2@(PredTy pty2) 
 = panicS $ text "Given equality between predicate types: " <+> pprEq s1 s2 
-- Otherwise, orient, flatten out etc. 
canEqGiven gco s1 s2 
 = -- s1 is a variable or a type-function application
   orientFlattenGiven gco s1 s2 

orientFlattenGiven :: Coercion -> Type -> Type -> TcSolve ConstraintCan
orientFlattenGiven co s1 s2 
  = case s2 <+ s1 of 
      True  -> orientFlattenGiven (sym co) s2 s1
      False -> goFlattenGiven co s1 s2 

goFlattenGiven co s1@(TyFun fn tys) s2 
  = do { (xis,icos,constrs) <- flattenMany Given tys  -- flatten as givens
       ; (xi2,ico2,constr2) <- flatten Given s2       -- flatten as givens 
       ; let co_new = (isym $ iTyFun fn icos) `icomp` (ACoercion co) `icomp` ico2 
             final_constr = CFunEqCan { c_coercion = IsGiven (fromICoercion co_new)
                                      , c_funname  = fn
                                      , c_tyargs   = xis 
                                      , c_tyright  = xi2 }
       ; return $ constrs `unionCCan` constr2 `unionCCan` singleCCan final_constr }
goFlattenGiven co (TcTyVar tv) s2 
  = do { (xi2,ico2,constrs) <- flatten Given s2 
  -- xi2 is not a variable (unless it's correctly oriented and equal to s2), 
  --    because s2 cannot be a function (that's the only other case of flatten
  --	that produces a variable)
       ; canOccursCheck tv xi2    -- occurs check 
       ; let co_new = (ACoercion co) `icomp` (isym ico2)
             final_constr = CTyEqCan { c_coercion  = IsGiven (fromICoercion co_new)
                                     , c_tyvarleft = tv 
                                     , c_tyright   = xi2 } 
       ; return $ constrs `unionCCan` singleCCan final_constr }
goFlattenGiven mco ty1 ty2 
  = failS $ text "Cannot decompose given equality: " <+> pprEq ty1 ty2




canWanteds :: Constraint W -> TcSolve ConstraintCan
-- Canonicalize wanted constraints 
canWanteds CTrue = return emptyCCan 
canWanteds (CAnd c1 c2) 
  = do { c1can <- canWanteds c1
       ; c2can <- canWanteds c2; return (c1can `unionCCan` c2can) }
canWanteds (CDict (IsWanted dv) cn tys)
  = do { (xis,icos,ccan) <- flattenMany Wanted tys 
       ; let co = iClassPred cn icos -- ClassPred cn xis ~ ClassPred cn tys 
       ; dv_new <- newMetaDVar (PredTy (ClassPred cn xis)) 
       ; writeMetaDVar dv (DMeta dv_new `dcast_by` co) 
       ; return $ singleCCan (CDictCan (IsWanted dv_new) cn xis) `unionCCan` ccan 
       }
canWanteds (CEq (IsWanted cv) ty1 ty2) = canEqWanted cv ty1 ty2 
canWanteds (CImpl impl is_simple) 
    | is_simple  = do { constrs <- canWanteds (tci_wanted impl) 
                      ; let sks = tci_tyvars impl 
                            disj_constr = CDisjoint (tci_env_tvs impl) sks 
                      ; debugS $ text "Met disjointness constraint for skolems:" <+> pprMany sks 
                      ; return $ constrs `unionCCan` singleCCan disj_constr
                      }
    | otherwise = panicS $ text "Canonicalizer met proper implication constraint!"

canEqWanted :: MetaCoVar -> Type -> Type -> TcSolve ConstraintCan
-- Canonicalize wanted equalities
canEqWanted cv ty1 ty2 
  | ty1 == ty2 = writeMetaCoVar cv ty1 >> return emptyCCan 
canEqWanted cv ty1@(TyCon tn1 tys1) ty2@(TyCon tn2 tys2) 
  | tn1 == tn2 
  = do { (cos,constr) <- optCanEqWMany tys1 tys2 
       ; writeMetaCoVar cv (TyCon tn1 cos)
       ; return constr }
canEqWanted cv (Fun ty1 ty2) (Fun ty3 ty4)   
  = do { (co1,constr1) <- optCanEqW ty1 ty3 
       ; (co2,constr2) <- optCanEqW ty2 ty4 
       ; writeMetaCoVar cv (Fun co1 co2) 
       ; return (constr1 `unionCCan` constr2) } 
canEqWanted cv s1@(ForAll tvs1 ty1) s2@(ForAll tvs2 ty2) 
  | length tvs1 == length tvs2 
  = do { sks <- mapM (\v -> newTyVar (uidName v) TyKind) tvs1
       ; let sktys  = map fromRigidTyVar sks 
             subst1 = mkSubst (map RigidTyVar tvs1) sktys
             subst2 = mkSubst (map RigidTyVar tvs2) sktys
             ty1s = applySubst subst1 ty1 
             ty2s = applySubst subst2 ty2 
       ; (co,constrs) <- optCanEqW ty1s ty2s
       ; let disj_constr = CDisjoint (metaTvs [ty1,ty2]) sks
       ; writeMetaCoVar cv (ForAll sks co)
       ; return $ constrs `unionCCan` singleCCan disj_constr }
canEqWanted cv (PredTy (EqPred ty1 ty2)) (PredTy (EqPred ty3 ty4)) 
  = do { (co1,constr1) <- optCanEqW ty1 ty3
       ; (co2,constr2) <- optCanEqW ty2 ty4
       ; writeMetaCoVar cv (PredTy (EqPred co1 co2))
       ; return (constr1 `unionCCan` constr2) }
canEqWanted cv (PredTy (ClassPred cn1 tys1)) (PredTy (ClassPred cn2 tys2)) 
  | cn1 == cn2 
  = do { (cos,constrs) <- optCanEqWMany tys1 tys2 
       ; writeMetaCoVar cv (PredTy (ClassPred cn1 cos)) 
       ; return constrs }
-- Otherwise, orient, flatten out etc. 
canEqWanted cv s1 s2 = orientFlattenWanted cv s1 s2

orientFlattenWanted :: MetaCoVar -> Type -> Type -> TcSolve ConstraintCan
orientFlattenWanted cv s1 s2 
  = case (s2 <+ s1) of 
      True -> do { cv_new <- newMetaCoVar (s2,s1) 
                 ; writeMetaCoVar cv (sym $ fromMetaCoVar cv_new)
--                 ; debugS $ text "Wanted oriented to: " <+> ppr s2 <+> text "~" <+> ppr s1
                 ; goFlattenWanted cv_new s2 s1 
                 }
      False -> goFlattenWanted cv s1 s2 

goFlattenWanted cv s1@(TyFun fn tys) s2 
  = do { (xis,icos,constrs) <- flattenMany Wanted tys 
       ; (xi2,ico2,constr2) <- flatten Wanted s2 
       ; cv_new <- newMetaCoVar (TyFun fn xis, xi2) 
       ; let co = (iTyFun fn icos) `icomp` (ACoercion $ fromMetaCoVar cv_new) `icomp` (isym ico2) 
       ; writeMetaCoVar cv (fromICoercion co)
       ; let final_constr = CFunEqCan { c_coercion = IsWanted cv_new 
                                      , c_funname = fn
                                      , c_tyargs  = xis 
                                      , c_tyright = xi2 }
       ; return $ constrs `unionCCan` constr2 `unionCCan` singleCCan final_constr }
goFlattenWanted cv (TcTyVar tv) s2 
  = do { (xi2,ico2,constrs) <- flatten Wanted s2 
  -- See orientFlattenGiven about invariants on s2.
       ; cv_new <- newMetaCoVar (TcTyVar tv, xi2) 
       ; let co = (ACoercion $ fromMetaCoVar cv_new) `icomp` (isym ico2)
       ; writeMetaCoVar cv (fromICoercion co) 
       ; canOccursCheck tv xi2       -- occurs check 
       ; let final_constr = CTyEqCan { c_coercion  = IsWanted cv_new 
                                     , c_tyvarleft = tv 
                                     , c_tyright   = xi2 } 
       ; return $ constrs `unionCCan` singleCCan final_constr }
goFlattenWanted mco ty1 ty2 
  = failS $ text "Cannot canonicalize wanted equality: " <+> pprEq ty1 ty2

optCanEqW :: Type -> Type -> TcSolve (Coercion, ConstraintCan)
-- If the two input types are the same it simply returns the identity 
-- (saving us from allocating a trivial coercion unification variable). 
-- Otherwise it returns a coercion which is just a fresh unification variable. 
optCanEqW ty1 ty2 
  | ty1 == ty2 = return (ty1,emptyCCan) 
optCanEqW ty1 ty2 
  = do { cv <- newMetaCoVar (ty1,ty2) 
       ; constrs <- canEqWanted cv ty1 ty2 
       ; return (fromMetaCoVar cv, constrs) }
optCanEqWMany :: [Type] -> [Type] -> TcSolve ([Coercion],ConstraintCan)
optCanEqWMany [] [] = return ([],emptyCCan) 
optCanEqWMany (ty1:tys1) (ty2:tys2) 
  = do { (co,constr) <- optCanEqW ty1 ty2 
       ; (cos,constrs) <- optCanEqWMany tys1 tys2
       ; return (co:cos,constr `unionCCan` constrs) }


canOccursCheck :: TcTyVar -> Xi -> TcSolve () 
canOccursCheck tv xi | tv `elem` definiteTvs [xi] 
  = failS $ text "Occurs check error:" <+> pprEq (TcTyVar tv) xi
canOccursCheck tv xi 
  = return () 


orientWanted :: MetaCoVar -> TcTyVar -> Xi -> TcSolve AtomicConstraintCan 
orientWanted cv tv xi 
 = orientFlattenWanted cv (TcTyVar tv) xi >>= \(CAtomic constr) -> return constr 

orientGiven :: Coercion -> TcTyVar -> Xi -> TcSolve AtomicConstraintCan 
orientGiven coercion tv xi 
 = orientFlattenGiven coercion (TcTyVar tv) xi >>= \(CAtomic constr) -> return constr


-- Auxiliary function, transform given canonical to (source) given for debugging 
toSourceGiven :: ConstraintCan -> Constraint G
toSourceGiven CTrueCan       = CTrue 
toSourceGiven (CAtomic atom) = _fromGivenAtom atom 
toSourceGiven (CUnion c1 c2) = toSourceGiven c1 `mkCAnd` (toSourceGiven c2)

_fromGivenAtom :: AtomicConstraintCan -> Constraint G 
_fromGivenAtom (CDictCan (IsGiven g) cn xis) = CDict (IsGiven g) cn xis
_fromGivenAtom (CTyEqCan (IsGiven co) tv xi) = CEq (IsGiven co) (TcTyVar tv) xi 
_fromGivenAtom (CFunEqCan (IsGiven co) fn xis xi) = CEq (IsGiven co) (TyFun fn xis) xi
_fromGivenAtom (CDisjoint _ _) = CTrue -- no syntax for that ... 



\end{code} 
