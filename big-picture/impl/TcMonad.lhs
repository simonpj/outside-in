\begin{code}

module TcMonad ( Tc, SkolInfo(..), InstInfo(..), 
                  failTc, panicTc, runTc, warnTc, debugTc, check, printTc,           -- General utilities
                  newTcRef, readTcRef, writeTcRef,                                  -- Reference cells 
                  newId, newTyVar, newMetaTyVar, writeMetaTyVar, 
                  newMetaTyVarTy, newTyVarTy, newDVar, newCoVar,        -- Create and write meta variables 
                  writeMetaCoVar, newMetaCoVar, writeMetaDVar, newMetaDVar, 
                  getEnvTypes, getTyVarEnv, getTypeEnv,                 -- Get a handle in the environment
                  extendTermEnv, extendTermEnvMany, extendUntouchables, extendUntouchableMetaTvs, -- Extend and update environments       
                  extendClassEnv, updateInstEnv, extendFunEnv, 
                  updateFInstEnv, extendTypeEnv, extendTyVarEnv, 
                  lookupFun, lookupClass, lookupAtom,                   -- Lookups 
                  lookupType, lookupTyVar, lookupAtomMaybe, 
                  getWanteds,                                           -- Run action and get wanteds 
                  skolemizeDoWrap, givenInsts, instSigma, skolSigma,    -- Skolemization and instantiation 
                  escapeCheckQConstr, 
                  instPredType, 
                  quantify,                                             -- Top-level quantification 
                  zonkConstraint,                                       -- zonk a constraint
                  zonkType,
                  getUntouchables, 
                  emitImplConstraint, mkEq ) where                      -- The *only* way to emit constraints 
                  
                 
import BasicTypes
import BasicTypesUtils 

import TcEnv 

import qualified Data.Map as Map
import Text.PrettyPrint.HughesPJ
import Data.IORef
import List( nub, (\\), intersect )
import Monad ( zipWithM_ ) 

----------------------------------------------------------------------------------------------
-- The monad itself                                                                         -- 
----------------------------------------------------------------------------------------------
newtype Tc a = Tc { unTc :: TcEnv -> IO (Either ErrMsg a) } 

instance Monad Tc where 
   return x = Tc (\_ -> return (Right x))
   fail err = Tc (\_ -> return (Left (text err)))
   m >>= k  = Tc (\env -> do { r1 <- unTc m env
                             ; case r1 of
                                 Left err -> return (Left err)
                                 Right v  -> unTc (k v) env 
                             })

-- Fail, run, lift, warn, debug, print, check 
failTc :: Doc -> Tc a 
failTc d = fail (docToString d)

runTc :: TcEnv -> Tc a -> IO (Either ErrMsg a)
runTc env (Tc tc) = tc env

lift :: IO a -> Tc a 
lift st = Tc (\_env -> do { r <- st; return (Right r) })

warnTc :: Doc -> Tc () 
warnTc msg = (lift . putStrLn . docToString)  (text "WARNING:" <+> msg)

debugTc :: Doc -> Tc () 
debugTc msg = (lift . putStrLn . docToString) (text "DEBUG:  " <+> msg)

panicTc msg = error ("Typechecker bug: " ++ docToString msg) 


printTc :: Doc -> Tc () 
printTc msg = lift $ putStrLn (docToString msg)

check :: Bool -> Doc -> Tc ()
check True  _ = return ()
check False d = failTc d


-- New variables
newUId :: Name -> knd -> Tc (UId knd) 
newUId n k 
  = do { u <- newUnique 
       ; return (UId { uid = u, uidName = n, uidKind = k }) 
       } 
  where newUnique :: Tc Uniq
        newUnique = Tc (\(TcEnv {uniqs = ref}) ->
                            do { uniq <- readIORef ref
                               ; writeIORef ref (uniq + 1)
                               ; return (Right uniq)})
newId    = newUId 
newDVar  = newUId 
newTyVar = newUId  

{- [Note TcTyVarOrder] 
 ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~-----------------
 If y is created after x it is always the case that 
 fromRigidTyVar x <+ fromRigidTyVar y
-} 

newCoVar = newUId 


getCoVarTyLeft  = fst . uidKind 
getCoVarTyRight = snd . uidKind


-- Creating and reading IORefs in the Tc monad 
newTcRef :: a -> Tc (IORef a)
newTcRef v = lift (newIORef v)

readTcRef :: IORef a -> Tc a
readTcRef r = lift (readIORef r)

writeTcRef :: IORef a -> a -> Tc ()
writeTcRef r v = lift (writeIORef r v)

newMeta :: a -> Tc (Meta a cnt)
newMeta x = newTcRef Empty >>= \r -> return (Meta x r) 
readMeta :: Meta a cnt -> Tc (Bound cnt) 
readMeta (Meta a ref) = readTcRef ref 
writeMeta :: Meta a cnt -> cnt -> Tc () 
writeMeta (Meta a ref) x = writeTcRef ref (EqualTo x) 

newMetaDVar :: Type -> Tc MetaDVar
newMetaDVar  ty = newDVar internalMetaDictName ty >>= newMeta 

newMetaCoVar :: (Type,Type) -> Tc MetaCoVar 
newMetaCoVar knd = newCoVar internalMetaCoName knd >>= newMeta 

newMetaTyVar :: TyKind -> Tc MetaTyVar
newMetaTyVar knd = newTyVar internalMetaTyName knd  >>= newMeta 

cloneTyVar :: TyVar -> Tc MetaTyVar 
cloneTyVar v = do { tv <- newTyVar (internalMetaTyName ++ uidName v) (uidKind v); newMeta tv }


newMetaTyVarTy :: Tc Type 
newMetaTyVarTy = do { mv <- newMetaTyVar TyKind 
                    ; return (fromMetaTyVar mv) }

newTyVarTy :: Tc Type 
newTyVarTy = do { tv <- newTyVar "_" TyKind 
                ; return (fromRigidTyVar tv)  }



readMetaDVar  = readMeta 
readMetaCoVar = readMeta 
readMetaTyVar = readMeta 



writeMetaDVar  = writeMeta 
writeMetaCoVar = writeMeta 
writeMetaTyVar = writeMeta 

-- Updating and querying the environment 
updEnv :: (TcEnv -> TcEnv) -> Tc a -> Tc a 
updEnv upd (Tc f) = Tc (\env -> f (upd env))
getEnv :: Tc TcEnv 
getEnv = Tc (\env -> return (Right env)) 


extendTermEnv :: Name -> Id -> Tc a -> Tc a 
extendTermEnv x xid m 
  = updEnv (\env -> env { var_env = Map.insert x xid (var_env env) }) m

extendTermEnvMany :: [(Name, Id)] -> Tc a -> Tc a 
extendTermEnvMany [] m            = m 
extendTermEnvMany ((x,ty):bnds) m = extendTermEnv x ty (extendTermEnvMany bnds m) 


-- Get the types mentioned in the term environment
getEnvTypes :: Tc [Type]
getEnvTypes 
  = do { env <- getEnv 
       ; let tys = Map.fold (\xid sys -> (uidKind xid) : sys) [] (var_env env)
       ; return tys 
       } 

-- Extend and get type environment 
extendTypeEnv :: Name -> Arity -> Tc a -> Tc a 
extendTypeEnv tn arity = updEnv extend 
  where extend env = env { types_env = Map.insert tn arity (types_env env) }
getTypeEnv :: Tc (Map.Map Name Arity) 
getTypeEnv = getEnv >>= (return . types_env) 

extendTyVarEnv :: [(HsBoundTv,TcTyVar)] -> Tc a -> Tc a 
extendTyVarEnv ty_var_binds  = updEnv extend 
  where ty_var_map = Map.fromList ty_var_binds
        extend env = env { ty_var_env = Map.union ty_var_map (ty_var_env env) }
getTyVarEnv :: Tc (Map.Map HsBoundTv TcTyVar)
getTyVarEnv = getEnv >>= (return . ty_var_env) 

extendClassEnv :: Class -> Tc a -> Tc a 
-- Adds a new class definition
extendClassEnv cl = updEnv extend 
  where extend env = env { class_env = Map.insert cn cinfo (class_env env) } 
        cinfo = ClassInfo { ci_class = cl, ci_insts = [] } 
        cn = className cl 
updateInstEnv :: ClassName -> Instance -> Tc a -> Tc a 
-- Adds a new instance to an already declared class 
updateInstEnv cn inst = updEnv extend 
  where extend env 
          = let cenv = class_env env 
                cenv_upd = case Map.lookup cn cenv of 
                             Just cinfo -> 
                               let cinfo_upd = cinfo { ci_insts = inst:(ci_insts cinfo) } 
                               in Map.insert cn cinfo_upd cenv 
                             -- Nothing -> can't happen, class is declared 
            in env { class_env = cenv_upd }

extendFunEnv :: Function -> Tc a -> Tc a 
-- Adds a new function definition  
extendFunEnv fun = updEnv extend 
  where extend env = env { fun_env = Map.insert (funName fun) finfo (fun_env env) } 
        finfo = FunInfo { fi_fun = fun, fi_insts = [] } 
updateFInstEnv :: FunName -> FInstance -> Tc a -> Tc a 
-- Adds a new instance to an already declared function 
updateFInstEnv fn finst = updEnv extend 
  where extend env 
          = let fenv = fun_env env 
                fenv_upd = case Map.lookup fn fenv of 
                            Just finfo -> 
                              let finfo_upd = finfo { fi_insts = finst:(fi_insts finfo) } 
                              in Map.insert fn finfo_upd fenv 
                            -- Nothing -> can't happen, function is declared
            in env { fun_env = fenv_upd } 

-- Extend and get the untouchables evironment 
extendUntouchables :: [Type] -> Tc a -> Tc a 
extendUntouchables tys m 
  = do { ztys <- mapM zonkType tys 
       ; extendUntouchableMetaTvs (metaTvs ztys) m } 

extendUntouchableMetaTvs :: [MetaTyVar] -> Tc a -> Tc a 
extendUntouchableMetaTvs mvs m 
  = updEnv (extend mvs) m 
  where extend mvs env = env { untouchables = nub $ mvs ++ (untouchables env) } 


getUntouchables :: Tc [MetaTyVar] 
getUntouchables = getEnv >>= (return . untouchables) 

-- Lookup [warning: may fail] 
lookupAtom :: Name -> Tc Id 
lookupAtom n 
  = do { m <- lookupAtomMaybe n 
       ; case m of
           Just xid -> return xid
           Nothing -> failTc $ text "Not in scope:" <+> pprName n }
lookupAtomMaybe :: Name -> Tc (Maybe Id) 
lookupAtomMaybe n 
  = do { env <- getEnv; return (Map.lookup n (var_env env)) }

lookupType :: Name -> Tc Arity  
lookupType n 
  = do { env <- getTypeEnv
       ; case Map.lookup n env of
           Just arity -> return arity
           Nothing -> failTc $ text "Datatype not declared" <+> pprName n 
       }

lookupFun  :: FunName -> Tc FunInfo 
lookupFun fn 
  = do { env <- getEnv >>= return . fun_env 
       ; case Map.lookup fn env of 
           Just finfo -> return finfo 
           Nothing -> failTc $ text "Function not declared" <+> pprName fn
       }

lookupClass :: ClassName -> Tc ClassInfo 
lookupClass cn 
  = do { env <- getEnv >>= return . class_env 
       ; case Map.lookup cn env of 
           Just cinfo -> return cinfo
           Nothing -> failTc $ text "Class not declared" <+> pprName cn 
       }

lookupTyVar :: HsBoundTv -> Tc TcTyVar 
lookupTyVar x
  = do { env <- getTyVarEnv 
       ; case Map.lookup x env of 
           Just tv -> return tv 
           Nothing -> failTc $ text " Type variable not in scope:" <+> pprName x } 


-- Dealing with the wanteds of the environment 
getWanteds :: Tc a -> Tc (a, Constraint W)
-- (getWanteds tcAction) runs tcAction and returns the wanted constraints it generates
getWanteds tcAction
  = do { w_var <- newTcRef CTrue
       ; res <- updEnv (\env -> env { wanteds = w_var }) tcAction
       ; ws <- readTcRef w_var
       ; return (res, ws) }

readWanteds :: Tc (Constraint W) 
readWanteds = Tc (\env -> do { insts <- readIORef (wanteds env); return (Right insts) }) 

extendWanteds :: Constraint W -> Tc () 
-- NOT exported: Type checker should use specific API for updating the Wanteds 
extendWanteds insts 
  = Tc (\env -> do { current <- readIORef (wanteds env)
                   ; writeIORef (wanteds env) (insts `mkCAnd` current)
                   ; return (Right ())})

----------------------------------------------------------------------------------------------
-- Instantiation & Skolemization                                                            --
----------------------------------------------------------------------------------------------

data SkolInfo = SkolInfo { ski_skolems       :: [TyVar] 
                         , ski_given_binders :: [EvidenceVar] 
                         , ski_given_wrap    :: TWrap         -- See [Note SkolInfoTWrap]
                         , ski_skol_rho      :: Rho 
                         } 
givenInsts :: SkolInfo -> Constraint G
givenInsts skinfo 
  = foldl (\c evvar -> c `mkCAnd` (from_ev_var evvar)) CTrue (ski_given_binders skinfo)
  where from_ev_var (EvCoVar cv) 
            = CEq (IsGiven (fromRigidCoVar cv)) (getCoVarTyLeft cv) (getCoVarTyRight cv)
        from_ev_var (EvDictVar dv) 
            = let (PredTy (ClassPred cn tys)) = uidKind dv 
              in CDict (IsGiven (DVar dv)) cn tys 

{- [Note SkolInfoTWrap] 
~~~~~~~~~~~~~~~~~~~~~~~
   forall a. Eq a => forall b. Ord b => a -> b -> b
   We get  ski_skolems       = a', b'
           ski_given_binders = d1:Eq a', d2:Ord b'
           ski_given_wrap    = /\a' \d1 /\b' \d2. HOLE
-} 

data InstInfo = InstInfo { insti_wrap :: AWrap 
                         , insti_rho  :: Rho 
                         }

instPredType :: PredType -> Tc (Evidence, Constraint W)
instPredType (EqPred ty1 ty2) 
  = do { cv <- newMetaCoVar (ty1,ty2)
       ; return (EvCo (fromMetaCoVar cv), CEq (IsWanted cv) ty1 ty2)
       }
instPredType pty@(ClassPred cn tys) 
 = do { dv <- newMetaDVar (PredTy pty)
      ; return (EvDict (DMeta dv) , CDict (IsWanted dv) cn tys) 
      }

skolPredType :: PredType -> Tc (EvidenceVar, Constraint G) 
skolPredType (EqPred ty1 ty2) 
  = do { cv <- newCoVar internalCoName (ty1,ty2)
       ; return (EvCoVar cv, CEq (IsGiven (fromRigidCoVar cv)) ty1 ty2)
       }
skolPredType pty@(ClassPred cn tys) 
  = do { dv <- newDVar internalDictName (PredTy pty)
       ; return (EvDictVar dv, CDict (IsGiven (DVar dv)) cn tys) 
       }

instSigma :: Sigma -> Tc InstInfo 
instSigma (ForAll tvs ty)  -- tvs are TyVars 
  = do { assocs <- mapM (\v -> do { mv <- cloneTyVar v 
                                  ; return (RigidTyVar v, fromMetaTyVar mv) }) tvs
       ; let ty_inst  = applySubst (mkSubstAssocs assocs) ty 
             inst_tys = range assocs 
       ; instPi (foldl WpTyApp Hole inst_tys) CTrue ty_inst
       }

instSigma ty = instPi Hole CTrue ty 

instPi :: AWrap -> Constraint W -> Pi -> Tc InstInfo 
instPi w insts (Fun (PredTy pty) ty)
  = do { (evidence, wanted) <- instPredType pty 
       ; instPi (WpEvApp w evidence) (wanted `mkCAnd` insts) ty  
       }
instPi w insts ty = instRho w insts ty 

instRho :: AWrap -> Constraint W -> Rho -> Tc InstInfo 
instRho w insts ty 
  = do {  extendWanteds insts
       ;  return $ InstInfo { insti_wrap = w, insti_rho = ty } }

skolSigma :: Sigma -> Tc SkolInfo 
skolSigma (ForAll tvs ty) 
  = do { sks <- mapM (\tv -> newTyVar (uidName tv) TyKind) tvs 
       ; let subst = mkSubst (map RigidTyVar tvs) (map fromRigidTyVar sks) 
       ; let ty_subst = applySubst subst ty 
       ; skinfo <- skolPi ty_subst
       ; return (skinfo { ski_skolems   = sks
                        , ski_given_wrap = foldr WpTyLam (ski_given_wrap skinfo) sks })
       }
skolSigma ty = skolPi ty 

skolPi :: Pi -> Tc SkolInfo 
skolPi (Fun (PredTy pty) ty)
  = do { skinfo <- skolPi ty
       ; (evvar, constraint) <- skolPredType pty 
       ; return (skinfo { ski_given_wrap    = WpEvLam evvar (ski_given_wrap skinfo)
                        , ski_given_binders = evvar:(ski_given_binders skinfo) })
       }
skolPi ty 
  = return $ SkolInfo { ski_skolems       = []
                      , ski_given_wrap    = AWrap Hole
                      , ski_given_binders = [] 
                      , ski_skol_rho      = ty } 

----------------------------------------------------------------------------------------------
-- Zonking                                                                                  --
----------------------------------------------------------------------------------------------
zonkType :: Type -> Tc Type
-- Postcondition: only MetaTyVars with Empty Bound in the result
zonkType (TcTyVar (MetaTyVar tv))                   -- Meta-variable cases 
  = do { mb_ty <- readMetaTyVar tv
       ; case mb_ty of
           Empty -> return (fromMetaTyVar tv)
           EqualTo ty -> do { ty0 <- zonkType ty 
                            ; writeMetaTyVar tv ty0
                            ; return ty0 }               
       }
zonkType (TcTyVar (MetaCoVar tv))
  = do { mb_co <- readMetaCoVar tv
       ; case mb_co of
           Empty -> return (fromMetaCoVar tv) 
           EqualTo co -> do { co0 <- zonkType co 
                            ; writeMetaCoVar tv co0
                            ; return co0 }
       }
zonkType (TcTyVar tv)    = return (TcTyVar tv)      -- Rigid cases 
zonkType (ForAll ns ty) 
  = do { tyz <- zonkType ty; return (ForAll ns tyz) }
zonkType (Fun arg res)  
  = do { argz <- zonkType arg 
       ; resz <- zonkType res
       ; return (Fun argz resz) }
zonkType (TyCon tc tys) 
  = do { tysz <- mapM zonkType tys; return (TyCon tc tysz) } 
zonkType (TyFun fn tys) 
  = do { tysz <- mapM zonkType tys; return (TyFun fn tysz) } 

zonkType (PredTy pty) 
  = do { ptyz <- zonkPredTy pty; return (PredTy ptyz) } 
  where zonkPredTy :: PredType -> Tc PredType 
        zonkPredTy (ClassPred cn tys) 
          = do { tyz <- mapM zonkType tys; return (ClassPred cn tyz) } 
        zonkPredTy (EqPred ty1 ty2)   
          = do { ty1z <- zonkType ty1 
               ; ty2z <- zonkType ty2 
               ; return (EqPred ty1z ty2z) } 
zonkType (CoOp op co) = do { zco <- zonkType co; return (CoOp op zco) }
zonkType (Compose co1 co2) 
  = do { zco1 <- zonkType co1
       ; zco2 <- zonkType co2
       ; return (Compose zco1 zco2) } 
zonkType (CoTyApp co tys)  
  = do { zco <- zonkType co 
       ; ztys <- mapM zonkType tys 
       ; return (CoTyApp zco ztys) 
       }

zonkConstraint :: Constraint f -> Tc (Constraint f) 
zonkConstraint CTrue = return CTrue 
zonkConstraint (CAnd c1 c2) 
  = do { zc1 <- zonkConstraint c1 
       ; zc2 <- zonkConstraint c2 
       ; return (CAnd zc1 zc2) 
       } 
zonkConstraint (CDict name cname tyargs) 
  = do { ztyargs <- mapM zonkType tyargs 
       ; return (CDict name cname ztyargs) 
       }
zonkConstraint (CEq co left right) 
  = do { zleft <- zonkType left 
       ; zright <- zonkType right 
       ; return (CEq co zleft zright)  -- no need to zonk coercion / covar 
       }
zonkConstraint (CImpl impl is_simple) 
  = do { let env_tys = map fromMetaTyVar (tci_env_tvs impl)
             given   = tci_given impl 
             wanted  = tci_wanted impl 
       ; zenv_tys <- mapM zonkType env_tys 
       ; zgiven   <- zonkConstraint given 
       ; zwanted  <- zonkConstraint wanted 
       ; return (CImpl (impl { tci_env_tvs = metaTvs zenv_tys 
                             , tci_given   = zgiven 
                             , tci_wanted  = zwanted 
                             }) is_simple) 
       }




----------------------------------------------------------------------------------------------
--      Quantification over *all* the free variables of a type                              --
----------------------------------------------------------------------------------------------
quantify :: Constraint W ->        -- Wanted instances 
            Rho          ->        -- Type to quantify [Note: its a Rho type] 
            Tc (TWrap, Sigma)      -- Returns quantified typed and an abstraction wrapper 
       
-- Note: Quantifies over *all* free variables because 
--       it is only called for top-level unannotated bindings 
quantify insts ty 
  = do { (twrap, pi) <- do_wrap insts (AWrap Hole, ty)
       ; pi_zonked <- zonkType pi 
       ; let mvs         = metaTvs [pi_zonked] 
             qvars_names = take (length mvs) (all_binders \\ (bound_names pi_zonked))
       ; qvars <- mapM (\x -> newTyVar x TyKind) qvars_names 
       ; case qvars of 
           [] -> return (twrap, pi_zonked) 
           _  -> do { zipWithM_ (\tv qv -> writeMetaTyVar tv (fromRigidTyVar qv)) mvs qvars
                    ; pi_fin <- zonkType pi_zonked 
                    ; return (foldr WpTyLam twrap qvars, ForAll qvars pi_fin)
                    } 
       }
  where
    all_binders :: [Name] -- a,b,..z, a1, b1,... z1, a2, b2,... 
    all_binders =  [ [x]          | x <- ['a'..'z'] ] ++
                  [ (x : show i) | i <- [1 :: Integer ..], x <- ['a'..'z']]

    bound_names :: Type -> [Name] 
    bound_names ty = go [] ty 
      where go acc (ForAll tvs ty)  = go (map uidName tvs ++ acc) ty 
            go acc (Fun ty1 ty2)    = go (go acc ty1) ty2 
            go acc (TyFun fn tys)   = foldl go acc tys 
            go acc (TyCon tn tys)   = foldl go acc tys 
            go acc (TcTyVar _)      = acc 
            go acc (PredTy (EqPred ty1 ty2))   = go (go acc ty1) ty2 
            go acc (PredTy (ClassPred cn tys)) = foldl go acc tys 
            go acc (CoOp cop co)     = go acc co 
            go acc (Compose co1 co2) = go (go acc co1) co2 
            go acc (CoTyApp co tys)  = go (foldl go acc tys) co 

    do_wrap :: Constraint W -> (TWrap, Pi) -> Tc (TWrap, Pi) 
    do_wrap (CDict (IsWanted dv) cn tys) (w,pi) 
      = do { let pty = ClassPred cn tys
           ; dvar <- newDVar internalDictName (PredTy pty)
           ; writeMetaDVar dv (DVar dvar) 
           ; return (WpEvLam (EvDictVar dvar) w,  PredTy pty --> pi)
           }
    do_wrap (CEq (IsWanted cv) ty1 ty2) (w,pi) 
      = do { cvar <- newCoVar internalCoName (ty1,ty2)  
           ; writeMetaCoVar cv (fromRigidCoVar cvar)
           ; return (WpEvLam (EvCoVar cvar) w,  PredTy (EqPred ty1 ty2) --> pi) 
           }
    do_wrap (CTrue)      (w,pi) = return (w,pi) 
    do_wrap (CAnd c1 c2) (w,pi) = do_wrap c1 (w,pi) >>= do_wrap c2 
       
    do_wrap inst (w,pi) 
      = failTc $ text "Cannot quantify over implication constraint:" <+> ppr inst 


escapeCheckQConstr :: [TyVar] -> Constraint f -> Tc () 
escapeCheckQConstr sks (CDict (IsWanted dv) cn tys) 
  | (not . null $ rigidTvs tys `intersect` sks) 
  = failTc $ text "Escape check failure." 
escapeCheckQConstr sks (CEq _ ty1 ty2) 
  | (not . null $ rigidTvs [ty1,ty2] `intersect` sks) 
  = failTc $ text "Escape check failure." 
escapeCheckQConstr sks (CAnd c1 c2) 
  = escapeCheckQConstr sks c1 >> escapeCheckQConstr sks c2 
escapeCheckQConstr sks _ 
  = return ()



----------------------------------------------------------------------------------------------
-- Do an action that requires skolemization                                                 --
----------------------------------------------------------------------------------------------
skolemizeDoWrap :: Sigma               -- Type to skolemize 
                -> (Rho -> Tc a)       -- Action to do 
                -> Tc (TWrap, a)       -- Return result of computation and wrapper
-- Side-effect: updates the wanteds
skolemizeDoWrap sy doAction 
  = do { env_tys <- getEnvTypes 
       ; skInfo <- skolSigma sy
       ; let sks = ski_skolems skInfo      -- Quantified variables  

       ; -- Make scoped environment, see [Note ScopedEnv] 
       ; let local_ty_var_env = map (\sk -> (uidName sk, RigidTyVar sk)) sks

       -- Run computation in extended scoped environment
       ; (res, rhs_insts) <- getWanteds $ 
                             extendTyVarEnv local_ty_var_env $
                             doAction (ski_skol_rho skInfo)

       ; emitImplConstraint (sy : env_tys) sks (givenInsts skInfo) rhs_insts []
       ; return (ski_given_wrap skInfo, res)
       }

{- Note ScopedEnv 
~~~~~~~~~~~~~~~~~
  The uidNames of the skolems *are* the original source HsBoundTv names. 
  Hence we create a scoped environment using  the sks uidNames. 
-} 

-----------------------------------------------------------------------------------------------
-- Deferring equalities and implications                                                     -- 
-----------------------------------------------------------------------------------------------
emitImplConstraint :: [Type] ->         -- Environment variables (not necessarily zonked)
                      [TyVar] ->        -- Skolems 
                      Constraint G ->   -- Givens 
                      Constraint W ->   -- Wanteds 
                      [MetaTyVar] ->    -- *Flexible* scoped tvs (for existential patterns) 
                      Tc ()                 
-- Side-effect: extends wanteds 
emitImplConstraint envs skols gs ws scoped 
  = do { envsz <- mapM zonkType envs 
       ; let insts = if isCTrue ws then CTrue                   
                     else if isCTrue gs && null skols then ws   
                     else let impl = Implication { tci_env_tvs   = metaTvs envsz
                                                 , tci_tyvars    = skols 
                                                 , tci_given     = gs 
                                                 , tci_wanted    = ws 
                                                 , tci_scoped    = scoped }
                          in CImpl { tc_impl = impl, tc_is_simple = isCTrue gs }
         in extendWanteds insts 
       }

-- No need for normalization since we use only the smart CAnd constructor (mkCAnd)
isCTrue CTrue = True 
isCTrue c     = False 


mkEq :: Type -> Type -> Tc ICoercion 
mkEq ty1 ty2 
  = do { ty1z <- zonkType ty1 
       ; ty2z <- zonkType ty2 
       ; if (ty1z == ty2z)    -- Optimize away equalities with IdCoercion 
         then return (IdCoercion ty1z) else mk_coercion ty1z ty2z 
       } 
  where mk_coercion ty1z ty2z 
          = do { cv <- newMetaCoVar (ty1z,ty2z)
               ; extendWanteds $ CEq (IsWanted cv) ty1z ty2z
               ; return (ACoercion (fromMetaCoVar cv)) 
               }

\end{code}