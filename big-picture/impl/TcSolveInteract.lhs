\begin{code}
{-# OPTIONS_GHC -fglasgow-exts #-} 
-- #include "Macros.h"
-- #define DEBUG 

module TcSolveInteract ( solve ) where  

import BasicTypes
import BasicTypesUtils 
-- import TcMonad


import Text.PrettyPrint.HughesPJ
import List( (\\), intersect, union )
import Monad ( foldM)

import TcEnv 
import TcSolve                    -- Simplifier monad 
import TcCanonical                -- Canonicalizer and flat constraints 


{- ********************************************************************
 *                                                                    * 
 *                      Main Interaction Solver                       *
 *                                                                    *                                                                *
 ********************************************************************** -} 


{- Note [Basic plan] 
~~~~~~~~~~~~~~~~~~~~
 * Take one from work list 
 * Try all pair-wise interactions with each constraint in inert
   Each results in a pair (inerts, works)
 * Add the new works to the work-list, and inerts to inerts


  c1(inert) c2(wrk) --> NoReaction
  	    	    --> ConsumeC1 c2 [new]
  	    	    --> ConsumeC2 c1 [new]
NB: the consumed one is not always wanted
E.g.  a~Int, F a ~ b
-->   a~Int, F Int ~ b

We require that [new] are canonical; iff necessary, the
interaction rule calls the canonicaliser

The [new] things always go back in the work list

If we consumed the work guy (c2 above), then start afresh
with a new item from work list.

If we consumed the inert guy (c1 above), keep going down
the inert list with c2 (always adding [new] to work list).
At the end, c2 is inert wrt the inert set.

* Next try the work item wrt top-level rules.
	  --> NoReaction
	  --> Consumed [new]

  NB: Given (F Int ~ a) does react with top-level axiom for F Int
  but Given (Eq [a]) does NOT react with instance for Eq [a]
      (classes are unidirectional!)

  If NoReaction, add to inert.
  If Consumed, then add to inert as given (ie solved), 
     and [new] to work-list


1. Canonicalise (unary)
2. Pairwise interaction (binary)
3. Top-level interaction (binary wrt top-level)

Not clear whether superclass decomposition for givens 
belongs in (1) or (3).  (For wanteds we don't do superclass
decomposition.)
-} 


type InertList = ConstraintCan  -- A mixture of Given and Wanted, but:
     		       	        -- (a) guaranteed pair-wise inert
			        -- (b) inert wrt top-level axioms
                                -- Specific case of (a): 
                                -- if (a ~ t) in InertList and b in fv(t) 
                                -- then there is no *given* b ~ t' in the InertList
                                -- but could be wanted, in case (a ~ t) is given.

{-         Later....
data Inert = IS { classs_inerts :: FiniteMap Class Atomice
     	          tyfun_inerts  :: FiniteMap TyCon Atomics
		  tyvar_inerts  :: FiniteMap TyVar Atomics
-}
emptyInert :: InertList
emptyInert = emptyCCan 

type AtomicInert = AtomicConstraintCan  
type WorkList    = ConstraintCan       -- A mixture of Given and Wanted

-- Top-level exported function 
solve :: ConstraintCan ->      -- Given  (already canonical) 
         Constraint W  ->      -- Wanted (source) 
         TcSolve InertList
-- Solve the wanteds:  Any unsolved ones end up in the returned inert set
solve gs ws = do { can_ws <- canWanteds ws 
                 ; solveInteract (can_ws `unionCCan` gs) emptyInert }

data ConsumedTransformed a = Consumed | Transformed a 

-- Interaction results of  WorkItem <~> Inert
data InteractResults = IR { ir_cons_trans :: ConsumedTransformed AtomicConstraintCan
                          -- Consumed  
                          -- => Work item consumed.
                          -- Transformed transformed_work_item 
                          -- => Work item transformed but keep gathering interactions. The transformed 
                          --    item remains inert with respect to any previously encountered inerts.
                          , ir_new_work  :: WorkList
                          , ir_new_inert :: InertList }

solveInteract :: WorkList -> InertList -> TcSolve InertList
-- Main interaction solver: we fully solve the worklist 'in one go', 
-- returning an extended inert list
solveInteract (CTrueCan)    is  = return is
solveInteract (CUnion c1 c2) is = solveInteract c1 is >>= solveInteract c2
solveInteract (CAtomic atomic_constr) is 
  = do { inert_res <- tryInteractInert atomic_constr is 
       ; case ir_cons_trans inert_res of 
           Consumed 
               -- Consumed, solve newly generated work 
               -> solveInteract (ir_new_work inert_res) (ir_new_inert inert_res) 
           Transformed transformed_atomic_constr 
               -- Not consumed, try to solve him with top-level interactions
               -> do { top_res <- tryTopReact transformed_atomic_constr 
                     ; case top_res of 
                         NoTopReaction 
                             -> solveInteract (ir_new_work inert_res)
                                              (singleCCan transformed_atomic_constr `unionCCan` ir_new_inert inert_res)
                         ConsumedTop new_work_from_top 
                             -- Add to inert set *in given form*, in case the same
		             -- goal occurs a second time; and solve (all) new work 
		             -- Eg. atomic_constr = wanted:Eq [a]; then
		             --     		     new_work_from_top = wanted:Eq a
		             --		             atomicToGiven atomic_constr = given:Eq [a] 
                             -> solveInteract (new_work_from_top `unionCCan` ir_new_work inert_res) 
                                              (atomicToGiven transformed_atomic_constr `unionCCan` ir_new_inert inert_res)
                }
       }


tryInteractInert :: AtomicConstraintCan -> InertList -> TcSolve InteractResults 
tryInteractInert work_item (CUnion i1 i2) 
  = do { ir1 <- tryInteractInert work_item i1 
       ; case ir_cons_trans ir1 of 
           Consumed 
               -> return $ ir1 { ir_new_inert = ir_new_inert ir1 `unionCCan` i2 } 
           Transformed transformed_work_item 
                -> do { ir2 <- tryInteractInert transformed_work_item i2 
                      ; return $ IR { ir_cons_trans  = ir_cons_trans ir2 
                                    , ir_new_work  = ir_new_work ir1 `unionCCan` ir_new_work ir2
                                    , ir_new_inert = ir_new_inert ir1 `unionCCan` ir_new_inert ir2 
                                    }
                      }
       }
tryInteractInert work_item CTrueCan 
  = return $ IR { ir_cons_trans  = Transformed work_item
                , ir_new_work  = emptyCCan
                , ir_new_inert = emptyInert }
tryInteractInert work_item (CAtomic atomic_inert) 
  = do { res <- tryPairWiseReaction work_item atomic_inert 
       ; case res of 
           NoReaction                   
               -> return $ IR { ir_cons_trans = Transformed work_item
                              , ir_new_work   = emptyCCan 
                              , ir_new_inert  = singleCCan atomic_inert } 
           WorkConsumed new_work         
               -> return $ IR { ir_cons_trans = Consumed
                              , ir_new_work   = new_work 
                              , ir_new_inert  = singleCCan atomic_inert } 
           InertConsumed new_work        
               -> return $ IR { ir_cons_trans = Transformed work_item 
                              , ir_new_work   = new_work 
                              , ir_new_inert  = emptyCCan } 
           WorkTransformed new_work_item 
               -> return $ IR { ir_cons_trans = Transformed new_work_item 
                              , ir_new_work   = emptyCCan 
                              , ir_new_inert  = singleCCan atomic_inert }
       }

{- ********************************************************************
 *                                                                    * 
 *             Pairwise Reaction Rules                                *
 *                                                                    *
 ********************************************************************** -} 

data WorkInertResults 
   = NoReaction                          -- No reaction 
   | WorkConsumed    ConstraintCan       -- Work was consumed, here is the the new work 
   | InertConsumed   ConstraintCan       -- Inert was consumed, here is the new work 
   | WorkTransformed AtomicConstraintCan -- Almost like consumed, but new work is just an 
                                         -- atomic constraint and still inert wrt the 
                                         -- previous inerts, so keep going

noReaction         = return NoReaction
workConsumed nw    = return $ WorkConsumed nw 
inertConsumed nw   = return $ InertConsumed nw 
workTransformed tw = return $ WorkTransformed tw 

-- Reaction of WorkItem <~> AtomicInert 
--------------------------------------------------


tryPairWiseReaction :: AtomicConstraintCan       -- Work item 
                    -> AtomicInert               -- Inert item 
                    -> TcSolve WorkInertResults  
-- Dictionary ~ Dictionary 
tryPairWiseReaction (CDictCan mw1 cn1 tys1) (CDictCan mw2 cn2 tys2) 
  | cn1 == cn2 && tys1 == tys2 = tryDictSameReactant mw1 mw2
  | otherwise                  = noReaction 

-- Dictionary ~ Equality 
-- If there's a reaction, it can only consume the dictionary
tryPairWiseReaction (CDictCan mw_dict cn xis) (CTyEqCan mw_co tv xi) 
  = do { res <- tryDictEqReact_cf (mw_dict, cn, xis) (mw_co, tv, xi)
       ; maybe noReaction workConsumed res } 

-- Dictionary ~ Function Equality 
tryPairWiseReaction (CDictCan {}) (CFunEqCan {}) = noReaction 

-- Equality ~ Dictionary 
tryPairWiseReaction (CTyEqCan mw_co tv xi) (CDictCan mw_dict cn xis)
  = do { res <- tryDictEqReact_cf (mw_dict, cn, xis) (mw_co, tv, xi)
       ; maybe noReaction inertConsumed res }

-- Equality ~ Equality 
tryPairWiseReaction (CTyEqCan mw_co1 tv1 xi1) (CTyEqCan mw_co2 tv2 xi2) 
  | tv1 == tv2 = tryEqSameReactant (mw_co1,xi1) (mw_co2,xi2) 
  | otherwise  
  = do { res1 <- tryEqEqReact_cf (mw_co1,tv1,xi1) (mw_co2,tv2,xi2)
       ; case res1 of 
           Just new_work_item -> workTransformed new_work_item 
           Nothing 
               -> do { res2 <- tryEqEqReact_cf (mw_co2,tv2,xi2) (mw_co1,tv1,xi1)
                     ; maybe noReaction (inertConsumed.CAtomic) res2 } } 
       -- See Note [Inert equalities]

-- Equality ~ Function Equality 
tryPairWiseReaction (CTyEqCan mw_co1 tv1 xi1) (CFunEqCan mw_co2 fn xis xi2)
  = do { res <- tryFunEqReact_cf (mw_co2, fn, xis, xi2) (mw_co1, tv1, xi1) 
       ; maybe noReaction inertConsumed res} 

-- Function Equality ~ Dictionary 
tryPairWiseReaction (CFunEqCan {}) (CDictCan {}) = noReaction 

-- Function Equality ~  Equality 
tryPairWiseReaction (CFunEqCan mw_co1 fn1 xis1 xi1) (CTyEqCan mw_co2 tv2 xi2)
  = do { res <- tryFunEqReact_cf (mw_co1, fn1, xis1, xi1) (mw_co2, tv2, xi2) 
       ; maybe noReaction workConsumed res } 

-- FunEquality ~ FunEquality 
tryPairWiseReaction (CFunEqCan mw_co1 fn1 xis1 xi1) (CFunEqCan mw_co2 fn2 xis2 xi2)
  | (TyFun fn1 xis1 == TyFun fn2 xis2) 
  = tryEqSameReactant (mw_co1,xi1) (mw_co2,xi2)
  | otherwise = noReaction 


-- Disjoint reactions 
tryPairWiseReaction (CTyEqCan _ (MetaTyVar mv) xi) (CDisjoint mvs sks)
  | mv `elem` mvs 
  = (debugS $ text "Met skolem escape check reaction for equality: " <+> pprEq (TcTyVar $ MetaTyVar mv) xi) >> 
    if (null $ intersect (rigidTvs [xi]) sks) 
    then inertConsumed $ singleCCan disj_constrs 
    -- Since the work guy is inert with respect to all 
    -- previous inerts this means that no unification variable
    -- in xi1 belonged in the domain of any other inert equation. Hence
    -- it is safe to consume the inert and keep going.
    else failS $ text "Escape check violation!" 
  | otherwise 
  = noReaction 
  where disj_constrs = CDisjoint (mvs \\ [mv] `union` metaTvs [xi]) sks

tryPairWiseReaction (CDisjoint mvs sks) (CTyEqCan _ (MetaTyVar mv) xi) 
  | mv `elem` mvs 
  = (debugS $ text "Met skolem escape check reaction for equality: " <+> pprEq (TcTyVar $ MetaTyVar mv) xi) >> 
    if (null $ intersect (rigidTvs [xi]) sks) 
    then workTransformed disj_constrs else (failS $ text "Escape check violation!")
    -- Because of inert invariants, we can keep going, having transformed the work. 
  | otherwise 
  = noReaction 
  where disj_constrs = CDisjoint (mvs \\ [mv] `union` metaTvs [xi]) sks 

tryPairWiseReaction (CDisjoint {}) anything = noReaction 
tryPairWiseReaction anything (CDisjoint {}) = noReaction 



-- DONE! 

{- Reactions that try to consume the first constraint using the second, 
   hence the _cf suffix. If they succeed, they return Just the new work, else Nothing 
---------------------------------------------------------------------------------------------}
tryDictEqReact_cf :: forall f1 f2. 
                     (MaybeWanted f1 DVar DTerm, ClassName, [Xi]) -- Dictionary constraint 
                  -> (MaybeWanted f2 CoVar Coercion, TcTyVar, Xi) -- Equality constraint
                  -> TcSolve (Maybe ConstraintCan)          
tryDictEqReact_cf (mw_dict, cn, xis) (mw_co, tv, xi)
  | tv `elem` allTcTyVars xis 	     -- They interact
  = let xis'  = applySubstMany (unitSubst tv xi) xis 
        dict_coercion = PredTy $ 
                        ClassPred cn (applySubstMany (unitSubst tv (fromMaybeWantedCo mw_co)) xis)
    in
        -- dict_coercion :: Cn xis ~ Cn xis'
        case mw_dict of 
          IsGiven dict -> 
              case mw_co of -- Will rewrite a *given* dictionary *only* if equality is given
                            -- otherwise we may lose information
                IsWanted _ -> return Nothing 
                IsGiven _  -> return $ Just $ singleCCan $ 
                          CDictCan (IsGiven (DCoerce dict dict_coercion)) cn xis'
          IsWanted dv  -> do { dv' <- newMetaDVar (PredTy (ClassPred cn xis'))
                             ; writeMetaDVar dv (DCoerce (fromMetaDVar dv') (sym dict_coercion))
                             ; return $ Just $ singleCCan $ 
                               CDictCan (IsWanted dv') cn xis'
                             }
  | otherwise -- No reaction 
  = return Nothing 

tryFunEqReact_cf  :: forall f1 f2. 
                     (MaybeWanted f1 CoVar Coercion, FunName, [Xi], Xi) -- Function equality 
                  -> (MaybeWanted f2 CoVar Coercion, TcTyVar, Xi)       -- Equality constraint
                  -> TcSolve (Maybe ConstraintCan)
tryFunEqReact_cf (mw_co1, fn1, xis1, xi1) (mw_co2, tv2, xi2)
  | tv2 `elem` allTcTyVars [(TyFun fn1 xis1)] 
  = let xis1' = applySubstMany (unitSubst tv2 xi2) xis1 
        coercion = TyFun fn1 (applySubstMany (unitSubst tv2 (fromMaybeWantedCo mw_co2)) xis1) 
        -- coercion :: Fn xis ~ Fn xis' 
    in case mw_co1 of 
         IsGiven co1  -> 
             case mw_co2 of -- Will rewrite a given function equality *only* if equality is given
               IsWanted _ -> return Nothing 
               IsGiven _  -> return $ Just $ singleCCan $ 
                             CFunEqCan (IsGiven (sym coercion `comp` co1)) fn1 xis1' xi1
         IsWanted cv1 -> do { cv' <- newMetaCoVar (TyFun fn1 xis1', xi1) 
                            ; writeMetaCoVar cv1 (coercion `comp` fromMetaCoVar cv') 
                            ; return $ Just $ singleCCan $ 
                              CFunEqCan (IsWanted cv') fn1 xis1' xi1
                            }
  | otherwise 
  = return $ Nothing

tryEqEqReact_cf :: forall f1 f2. 
                   (MaybeWanted f1 CoVar Coercion, TcTyVar, Xi) -- tva ~ xia 
                -> (MaybeWanted f2 CoVar Coercion, TcTyVar, Xi) -- tvb ~ xib, tva =/= tvb 
                -> TcSolve (Maybe AtomicConstraintCan) 
-- Try to consume the first by substituting the second in the first 
tryEqEqReact_cf (mwa,tva,xia) (mwb,tvb,xib) 
  | tvb `elem` definiteTvs [xia] 
  = let xia' = applySubst (unitSubst tvb xib) xia 
        co = applySubst (unitSubst tvb (fromMaybeWantedCo mwb)) xia -- co : xia ~ xia' 
    in case mwa of 
         IsGiven coa -> 
             case mwb of -- Will rewrite given equality, only if the other is also given
               IsWanted _ -> return Nothing 
               IsGiven _  -> do { new_constr <- orientGiven (coa `comp` co) tva xia'
                                ; return $ Just new_constr } 
         IsWanted cva -> do { cva_new <- newMetaCoVar (TcTyVar tva, xia') 
                            ; writeMetaCoVar cva (fromMetaCoVar cva_new `comp` sym co) 
                            ; new_constr <- orientWanted cva_new tva xia'
                            ; return $ Just new_constr }
  | otherwise = return Nothing 

{- Reactions that accept a work item and an inert item that have the same reactant part 
   and return binary interaction results. For completeness we always rewrite the wanted
   from the given -- in the case of two givens there is no difference. 
---------------------------------------------------------------------------------------------}
tryDictSameReactant :: forall f1 f2. 
                       MaybeWanted f1 DVar DTerm -- Work item:  mw1 : X xis 
                    -> MaybeWanted f2 DVar DTerm -- Inert item: mw2 : X xis 
                    -> TcSolve WorkInertResults 
tryDictSameReactant wmw imw 
  = case (wmw,imw) of 
      (IsWanted dv1, _) 
          -> writeMetaDVar dv1 (fromMaybeWantedDict imw) >> workConsumed emptyCCan 
      (_, IsWanted dv2)
          -> writeMetaDVar dv2 (fromMaybeWantedDict wmw) >> inertConsumed emptyCCan 
      (IsGiven d1, IsGiven d2) -> failS $ text "Two given dictionaries in scope!" 

tryEqSameReactant :: forall f1 f2.  
                     (MaybeWanted f1 CoVar Coercion, Xi) -- Work item:  X ~ xi1
                  -> (MaybeWanted f2 CoVar Coercion, Xi) -- Inert item: X ~ xi2
                  -> TcSolve WorkInertResults
tryEqSameReactant (wmw, work_xi) (imw, inert_xi)  
  = case (wmw, imw) of 
     (IsWanted work_cv, _) 
         -> do { cv' <- newMetaCoVar (inert_xi,work_xi) 
               ; writeMetaCoVar work_cv $ fromMaybeWantedCo imw `comp` fromMetaCoVar cv'
               ; new_work <- canEqWanted cv' inert_xi work_xi -- No flattening
               ; workConsumed new_work 
               }
     (_, IsWanted cv2) -- mw_co1 :: X ~ ty1, cv2 :: X ~ ty2 
         -> do { cv' <- newMetaCoVar (work_xi,inert_xi)
               ; writeMetaCoVar cv2 $ fromMaybeWantedCo wmw `comp` fromMetaCoVar cv'
               ; new_work <- canEqWanted cv' work_xi inert_xi -- No flattening 
               ; inertConsumed new_work }
     (IsGiven co1, IsGiven co2) -- co1 :: X ~ xi1, co2 :: X ~ xi2 
         -> do { new_work <- canEqGiven (sym co1 `comp` co2) work_xi inert_xi
               ; workConsumed new_work }

{- 
Note [Inert equalities]
~~~~~~~~~~~~~~~~~~~~~~~
When the inert equality is transformed, we must put him back in the work-list
Example:  work-item  a~[d]
 	  inert      b~[a], d~Int
    Then when reacting (a~[d]) with (b~[a]) we get (b~[[d]]), 
    which is not inert wrt other items in the inert set
-} 


{- ********************************************************************
 *                                                                    * 
 *             Top-level Reaction Rules                               *
 *                                                                    *
 ********************************************************************** -} 

-- Reaction of  WorkItem <~> top-level
-----------------------------------------------
data TopReactResults = ConsumedTop WorkList | NoTopReaction

tryTopReact :: AtomicConstraintCan -> TcSolve TopReactResults
tryTopReact (CDictCan (IsWanted dv) classname tyargs) 
  = do { cinfo <- lookupClass classname
       ; maybe_match <- findInstMatch classname tyargs cinfo 
       ; case maybe_match of 
           Just (inst,subst) -- Found class instance 
               -> do { ev_constraints <- mapM (instPredType. applySubstP subst) (is_ctx inst)
                     ; let (evidence,constraints) = unzip ev_constraints 
                           dtrm = foldl DEvApp dfun_instantiated evidence 
                           dfun_instantiated = foldl DTyApp dvar ty_insts
                           dvar = DVar (is_dfun inst) 
                           ty_insts = map (applySubst subst . fromRigidTyVar) (is_tvs inst) 
                     ; writeMetaDVar dv dtrm 
                     ; new_work <- canWanteds (foldl CAnd CTrue constraints)
                     ; return (ConsumedTop new_work)
                     }
           Nothing          -- No matching instance 
               -> return $ NoTopReaction
       }

tryTopReact (CDictCan (IsGiven dt) classname tyargs) 
  = do { cinfo <- lookupClass classname 
       ; maybe_match <- findInstMatch classname tyargs cinfo
       ; case maybe_match of 
           Just _ -> failS $ text "Given constraint matches instance, no unique proof strategy" 
                     -- See Note [GivenReactTop]
           Nothing -> return NoTopReaction 
       }
  -- LATER: Superclasses 

{- Note [GivenReactTop] 
~~~~~~~~~~~~~~~~~~~~~~~
Assume we are given a top-level instance: 
  D Int => C x Int 
And we have a given constraint 
  g1 : C x beta 
Suppose we have a wanted: 
  w : C x Int 
Since w does not react with g1 we attempt in reacting it with the top-level, 
and we succeed yielding a new goal  w0 : D Int. 
However, later on we may come accros one more constraint in our work list: 
  g : beta ~ Int 
Which could have rewritten the given g1 to C x Int and then use that to 
discharge the wanted. But we have failed to do so and chosen the wrong strategy 
instead (and we are stuck with a goal we can't discharge, D Int). 

We could have detected this problem if we had observed that the g1
constraint, when rewritten using g actually conflicts with the
top-level axiom. We can then give an error because that would amount
to two different ways to show the same goal.

-} 

tryTopReact (CFunEqCan (IsWanted cv) fname xis xi_rhs) 
  = do { finfo <- lookupFun fname 
       ; maybe_match <- findFunInstMatch fname xis finfo 
       ; case maybe_match of 
           Just (finst,subst) -- Found matching function axiom 
               -> do { let ty_insts = map (applySubst subst . fromRigidTyVar ) (fis_tvs finst)
                           co = CoTyApp (fromRigidCoVar (fis_name finst)) ty_insts
                     ; let ty_left  = applySubst subst (fis_result finst) 
                           ty_right = xi_rhs
                     ; cv_new <- newMetaCoVar (ty_left, ty_right)
                     ; writeMetaCoVar cv (co `comp` fromMetaCoVar cv_new)
                     ; new_work <- canWanteds (CEq (IsWanted cv_new) ty_left ty_right) 
                     ; return $ ConsumedTop new_work 
                     }
           Nothing           -- No matching function axiom 
               -> return $ NoTopReaction
       }

tryTopReact (CFunEqCan (IsGiven co) fname xis xi_rhs) 
  = do { finfo <- lookupFun fname
       ; maybe_match <- findFunInstMatch fname xis finfo 
       ; case maybe_match of 
           Just (finst, subst) -- Found matching function axiom
               -> do { let ty_insts = map (applySubst subst . fromRigidTyVar) (fis_tvs finst) 
                           co_axiom = CoTyApp (fromRigidCoVar (fis_name finst)) ty_insts 
                           ty_left  = applySubst subst (fis_result finst)
                           ty_right = xi_rhs 
                           co_new   = sym co_axiom `comp` co
                     ; new_work <- canGivens (CEq (IsGiven co_new) ty_left ty_right) 
                     ; return $ ConsumedTop new_work
                     }
           Nothing            -- No matching function axiom 
               -> return $ NoTopReaction 
       }

tryTopReact other 
  = return $ NoTopReaction 


findFunInstMatch :: FunName -> [Type] -> FunInfo -> TcSolve (Maybe (FInstance, Substitution))
findFunInstMatch fn tyargs (FunInfo fin insts) 
  = go fn tyargs insts 
  where go fn tyargs [] = return Nothing 
        go fn tyargs (inst:insts) 
          = do { let inst_fun_ty = TyFun fn (fis_tyargs inst) 
                     our_fun_ty  = TyFun fn tyargs 
               ; mt <- matchType (map RigidTyVar $ fis_tvs inst) inst_fun_ty our_fun_ty 
               ; case mt of 
                   Nothing -> go fn tyargs insts 
                   Just subst -> return $ Just (inst, subst) 
               }

findInstMatch :: ClassName -> [Type] -> ClassInfo -> TcSolve (Maybe (Instance, Substitution))
-- Returns a substitution for *all* variables is_tvs of the Instance that makes the 
-- type of the instance match the arguments of findMatch. If no matching substitution can 
-- be found then findMatch returns Nothing 
findInstMatch cn tyargs (ClassInfo cl insts) 
  = go cn tyargs insts 
  where go cn tyargs [] = return Nothing 
        go cn tyargs (inst:insts) 
          = do { let inst_pred_ty = PredTy (ClassPred cn (is_tys inst)) 
                     our_pred_ty  = PredTy (ClassPred cn tyargs) 
               ; mt <- matchType (map RigidTyVar $ is_tvs inst) inst_pred_ty our_pred_ty
                       -- may create unification variables for variables not matched 
                       -- hence it is not pure 
               ; case mt of 
                   Nothing -> go cn tyargs insts 
                   Just subst -> return $ Just (inst, subst) -- is_tvs = dom(subst) 
               }

matchType :: [TcTyVar] -> Type -> Type -> TcSolve (Maybe Substitution) 
-- Precondition: ftv(tys1) <= vars1 
-- Nothing <- matchType vars1 tys1 tys2  -- no substitution s for vars1 so that S(tys1) = tys2
-- Just s  <- matchType vars1 tys1 tys2  -- s(tys1) = tys2 *and* dom(s) == vars1 
matchType vrs ty1 ty2 
  = case goMatch vrs emptySubst ty1 ty2 of 
      Nothing -> return Nothing 
      Just subst -> -- dom(subst) <= vrs 
        do { let unbound = vrs \\ domain subst 
           ; meta_tys <- mapM (\_ -> TcSolve.newMetaTyVarTy) unbound 
           ; return $ Just $ subst `appendSubst` mkSubst unbound meta_tys 
           }

goMatch :: [TcTyVar] -> Substitution -> Type -> Type -> Maybe Substitution
-- Just (s,ctx) <- goMatch vrs ty1 ty2 ==> 
--                  (i)  ctx (applySubst s ty1) == ty2 
--                  (ii) dom(s) == vrs 
goMatch vrs subst_in t1 t2 
  | t1 == t2  = Just subst_in 
goMatch vrs subst_in (TcTyVar x) t2 
  | not (x `elem` vrs) = Nothing 
goMatch vrs subst_in (TcTyVar x) t2 
  = case (lookup x subst_in) of 
      Just ty11 -> goMatch vrs subst_in ty11 t2 
      Nothing -> Just ((x,t2):subst_in) 
goMatch vrs subst_in (TyCon n1 tys1) (TyCon n2 tys2)
  | n1 == n2 = goMatchMany vrs subst_in tys1 tys2 
goMatch vrs subst_in (TyFun f1 tys1) (TyFun f2 tys2) 
  | f1 == f2 = goMatchMany vrs subst_in tys1 tys2 
goMatch vrs subst_in (Fun ty11 ty12) (Fun ty21 ty22) 
  = goMatchMany vrs subst_in [ty11,ty12] [ty21,ty22] 
goMatch vrs subst_in (PredTy (ClassPred cn1 tys1)) (PredTy (ClassPred cn2 tys2)) 
  | cn1 == cn2 
  = goMatchMany vrs subst_in tys1 tys2 
goMatch vrs subst_in (PredTy (EqPred ty1 ty2)) (PredTy (EqPred ty3 ty4)) 
  = goMatchMany vrs subst_in [ty1,ty2] [ty3,ty3] 
goMatch _ _ _ _ = Nothing 
-- TODO? Polymorphic matching?

goMatchMany :: [TcTyVar] -> Substitution -> [Type] -> [Type] -> Maybe Substitution 
goMatchMany vrs subst_in tys1 tys2 
  = foldM (\s (x,y) -> goMatch vrs s x y) subst_in (zip tys1 tys2)

\end{code} 


