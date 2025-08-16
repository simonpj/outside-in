% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
module TcMonad where 

import BasicTypes
import BasicTypesUtils 

import qualified Data.Map as Map
import Text.PrettyPrint.HughesPJ
import Data.IORef
import List( nub, (\\), partition, foldl, foldr )
import Monad ( foldM ) 

--------------------------------------------------------------------------------
--      The type checker monad                                                --
--------------------------------------------------------------------------------

type LIE = [Constraint] 

data TcEnv 
  = TcEnv { uniqs      :: IORef Uniq,                   -- unique name supply
            var_env    :: Map.Map Name Sigma,           -- type environment for term variables and constructors
                           
            scoped_env :: Map.Map TyVar MetaTv, 
                          -- [(TyVar,MetaTv)],          -- maps *BoundTv*s (scoped vars) to MetaTvs 
            types_env  :: Map.Map Name Arity,           -- records declared types and their arities 


            untouchables :: [MetaTv],              

            lie_env    :: IORef LIE                     -- local instance environment                               
          }

newtype Tc a = Tc (TcEnv -> IO (Either ErrMsg a))
unTc :: Tc a -> (TcEnv -> IO (Either ErrMsg a))
unTc (Tc a) = a

type ErrMsg = Doc

instance Monad Tc where
   return x = Tc (\_env -> return (Right x))
   fail err = Tc (\_env -> return (Left (text err)))
   m >>= k  = Tc (\env -> do { r1 <- unTc m env
                             ; case r1 of
                                 Left err -> return (Left err)
                                 Right v  -> unTc (k v) env })

-- A small error monad to allow us monadic syntax 
instance Monad (Either a) where 
  return x = Right x 
  m >>= f  = case m of 
               Left err -> Left err 
               Right v  -> f v 



-- running, lifting, warning, debugging, failing 

failTc :: Doc -> Tc a 
failTc d = fail (docToString d)

runTc :: TcEnv -> Tc a -> IO (Either ErrMsg a)
runTc env (Tc tc) = tc env

lift :: IO a -> Tc a
lift st = Tc (\_env -> do { r <- st; return (Right r) })

warnTc :: Doc -> Tc () 
warnTc msg = lift $ putStrLn (docToString (text "WARNING:" <+> msg))

debugTc :: Doc -> Tc () 
debugTc msg = lift $ putStrLn (docToString (vcat [text "DEBUG:", nest 2 $ msg]))

printTc :: Doc -> Tc () 
printTc msg = lift $ putStrLn (docToString msg)

check :: Bool -> Doc -> Tc ()
check True  _ = return ()
check False d = failTc d

-- creating and reading tc refs 
newTcRef :: a -> Tc (IORef a)
newTcRef v = lift (newIORef v)

readTcRef :: IORef a -> Tc a
readTcRef r = lift (readIORef r)

writeTcRef :: IORef a -> a -> Tc ()
writeTcRef r v = lift (writeIORef r v)


--------------------------------------------------
--      Dealing with the type environment       --
--------------------------------------------------

createEnv :: [(Name, Arity)]             -> -- type name binds 
             [(Name, Sigma)] -> IO TcEnv 
createEnv type_binds var_binds 
  = do { ref <- newIORef 0 
       ; lie_ref <- newIORef [] 
       ; let env = TcEnv { uniqs        = ref
                         , var_env      = Map.fromList var_binds
                         , types_env    = Map.fromList type_binds
                         , scoped_env   = Map.empty 
                         , untouchables = []
                         , lie_env      = lie_ref 
                         }
       ; return env }

updEnv :: (TcEnv -> TcEnv) -> Tc a -> Tc a 
updEnv upd (Tc f) = Tc (\env -> f (upd env))


getEnv :: Tc TcEnv 
getEnv = Tc (\env -> return (Right env)) 

extendTermEnv :: Name -> Sigma -> Tc a -> Tc a
extendTermEnv var sigma (Tc m) 
  = Tc (\env -> m (extend env))
  where
    extend env = env { var_env = Map.insert var sigma (var_env env) }

extendTermEnvMany :: [(Name,Sigma)] -> Tc a -> Tc a 
extendTermEnvMany binds (Tc m)
  = Tc (\env -> m (extend env))
  where 
    extend env = env { var_env = (Map.union (Map.fromList binds) (var_env env)) }


getTermEnv :: Tc (Map.Map Name Sigma)
getTermEnv = Tc (\ env -> return (Right (var_env env)))

getScopedEnv :: Tc [(TyVar,MetaTv)]
getScopedEnv = Tc (\env -> return (Right (Map.toList $ scoped_env env)))

lookupAtom :: Name -> Tc Sigma    -- May fail
lookupAtom n 
  = do { env <- getTermEnv
       ; case Map.lookup n env of
           Just mty -> return mty
           Nothing -> failTc (text "Not in scope:" <+> quotes (pprName n)) }


extendTypeNameEnv :: Name -> Arity -> Tc a -> Tc a 
extendTypeNameEnv tn arity (Tc m) 
  = Tc (\env -> m (extend env))
  where
    extend env = env { types_env = Map.insert tn arity (types_env env) }


extendScopedEnv :: [(TyVar,MetaTv)] -> Tc a -> Tc a 
extendScopedEnv tyVarsMap (Tc m) 
  = Tc (\env -> m (extend env)) 
  where 
    extend env = env { scoped_env = Map.union (Map.fromList tyVarsMap) (scoped_env env) }


-- untouchables environment
extendUntouchables :: [MetaTv] -> Tc a -> Tc a 
extendUntouchables mvs (Tc m) 
  = Tc (\env -> m (extend env))
  where 
    extend env = env { untouchables = mvs ++ (untouchables env) } 

getUntouchables :: Tc [MetaTv] 
getUntouchables = Tc (\env -> return (Right (untouchables env)))



-- type names environment 
getTypeNameEnv :: Tc (Map.Map Name Arity) 
getTypeNameEnv = Tc (\ env -> return (Right (types_env env))) 

lookupTypeName :: Name -> Tc Arity    -- May fail
lookupTypeName n 
  = do { env <- getTypeNameEnv
       ; case Map.lookup n env of
           Just arity -> return arity
           Nothing -> failTc (text "Datatype not declared" <+> quotes (pprName n)) }


--------------------------------------------------------------------------------------
--- Dealing with the local instance environment 
--------------------------------------------------------------------------------------

emptyLIE :: LIE 
emptyLIE = [] 

getLIE :: Tc a -> Tc (a, LIE)
-- (getLIE tcAction) runs tcAction 
-- and returns the type constraints it generates
getLIE tcAction
  = do { lie_var <- newTcRef emptyLIE
       ; res <- updEnv (\ env -> env { lie_env = lie_var }) tcAction
       ; lie <- readTcRef lie_var
       ; return (res, lie) }


readLIE :: Tc LIE 
readLIE = Tc (\env -> do { insts <- readIORef (lie_env env) 
                         ; return (Right insts) }) 

extendLIE :: LIE -> Tc () 
extendLIE insts 
  = Tc (\env -> do { current_lie <- readIORef (lie_env env)
                   ; writeIORef (lie_env env) (insts ++ current_lie)
                   ; return (Right ())})

----------------------------------------------------
--      Creating, reading, writing MetaTvs        --
----------------------------------------------------

newTyVarTy :: Tc Type
newTyVarTy 
    = do { tv <- newMetaTyVar
         ; return (MetaTv tv) }


createMetaTyVar :: Tc MetaTv
createMetaTyVar 
    = do { uniq <- newUnique                     -- fresh identity
         ; tref <- newTcRef(None)                -- no bounds
         ; return (Meta uniq tref) } 

newMetaTyVar :: Tc MetaTv 
newMetaTyVar = createMetaTyVar

newSkolemTyVar :: TyVar -> Tc TyVar
newSkolemTyVar tv 
  = do { uniq <- newUnique 
       ; return (SkolemTv (tyVarName tv) uniq) }

newSkolemTyVarAny :: a -> Tc TyVar 
newSkolemTyVarAny x 
  = do { uniq <- newUnique 
       ; return (SkolemTv "_r" uniq) } 


readTv  :: MetaTv -> Tc Bound
readTv  (Meta _ ref) = readTcRef ref

writeTv :: MetaTv -> Bound -> Tc () 
writeTv (Meta _ ref) = writeTcRef ref

newUnique :: Tc Uniq
newUnique = Tc (\ (TcEnv {uniqs = ref}) ->
                    do { uniq <- readIORef ref
                       ; writeIORef ref (uniq + 1)
                       ; return (Right uniq) })

-------------------------------------------------------
--    Instantiation & Skolemization                  --
-------------------------------------------------------

instantiate :: Sigma -> Tc Type 
instantiate (ForAll tvs constrs ty) 
  = do { mvs <- mapM (\_ -> newMetaTyVar) tvs 
       ; let tys = map MetaTv mvs 
             -- cunning way of performing the substitution 
             -- to both constraint and type 
             (ForAll [] constrs_inst ty_inst) 
                = substTy (zip tvs tys) (ForAll [] constrs ty)

       ; extendLIE (map tyConstrToConstr constrs_inst) 
       ; return ty_inst 
       }
instantiate ty = return ty 

skolemizeWithSkols :: Sigma -> [TyVar] -> ([Constraint],Rho) 
-- skolemisation 
skolemizeWithSkols (ForAll tvs constrs ty) sks
  = let ty_fresh = substTy (zip tvs (map TyVar sks)) ty 
    in (map tyConstrToConstr constrs, ty_fresh)

skolemise :: Sigma -> Tc ([TyVar], [TyVar], [Constraint], Rho)
skolemise sigma@(ForAll tvs _ _)
  = do { sks <- mapM newSkolemTyVar tvs
       ; let (insts,ty_skol) = skolemizeWithSkols sigma sks
       ; return (sks,tvs,insts,ty_skol)
       }
skolemise ty = return ([], [], [], ty)


-- Zonking: eliminates any substitution in the type
zonkType :: Type -> Tc Type
-- Postcondition: only MetaTvs with None or Flexi in the result
zonkType (ForAll ns constrs ty) 
  = do { ty' <- zonkType ty
       ; zconstrs <- mapM zonkTyConstraint constrs
       ; return (ForAll ns zconstrs ty') }
zonkType (Fun arg res)  
  = do { arg' <- zonkType arg 
       ; res' <- zonkType res
       ; return (Fun arg' res') }
zonkType (TyCon tc tys) 
  = do { tys' <- mapM zonkType tys
       ; return (TyCon tc tys') } 
zonkType (TyVar n)      = return (TyVar n)
zonkType (MetaTv tv)    -- mutable type variable
  = do { mb_ty <- readTv tv
       ; case mb_ty of
           None -> return (MetaTv tv) 
           EqualTo ty -> 
              do { ty0 <- zonkType ty 
                 ; writeTv tv (EqualTo ty0)
                 ; return ty0 
                 }               
       }

zonkTyConstraint :: TyConstraint -> Tc TyConstraint
zonkTyConstraint (TyC ty1 ty2) 
  = do { zty1 <- zonkType ty1
       ; zty2 <- zonkType ty2 
       ; return (TyC zty1 zty2) } 

-- ------------------------------------------
-- --      Quantification                  --
-- ------------------------------------------

quantify :: [MetaTv] -> Rho -> Tc ([TyVar],Sigma)

-- Quantify over the specified type variables. 
-- The invariant is that all these variables have empty bindlists
quantify tvs ty
  = do { ty0 <- zonkType ty
       ; let nb = new_bndrs ty0
       ; mapM_ bind (tvs `zip` nb)
       ; ty1 <- zonkType ty0
       ; case nb of 
           [] -> return ([],ty1)
           _ ->  return (nb,ForAll nb [] ty1) }
  where
    new_bndrs s = take (length tvs) (allBinders \\ (tyVarBndrs s))
    bind (tv, name) = writeTv tv (EqualTo (TyVar name)) 

    tyVarBndrs :: Tau -> [TyVar]
    tyVarBndrs = nub.bndrs
        where
          bndrs (ForAll vrs _ body)    = vrs ++ bndrs body
          bndrs (Fun arg res)          = (bndrs arg) ++ (bndrs res) 
          bndrs (TyCon _ stys)         = nub $ concat (map bndrs stys)
          -- even for meta-variables, their type bounds 
          -- should be zonked out at this point
          bndrs _                 = [] 

allBinders :: [TyVar] -- a,b,..z, a1, b1,... z1, a2, b2,... 
allBinders =  [ BoundTv [x]          | x <- ['a'..'z'] ] ++
              [ BoundTv (x : show i) | i <- [1 :: Integer ..], x <- ['a'..'z']]






------------------------------------------------------------------
--      Getting the free tyvars: assumes type is zonked         --
------------------------------------------------------------------

metaTvs :: [Type] -> [MetaTv]
-- All reachable MetaTvs, including ones inside its bounds
metaTvs tys = foldl go [] tys
  where 
    go :: [MetaTv] -> Type -> [MetaTv]
    go acc (MetaTv tv) 
	| tv `elem` acc    = acc
	| otherwise        = tv:acc
    go acc (TyVar _)       = acc
    go acc (TyCon _ taus)  = foldl go acc taus
    go acc (Fun arg res)   = go (go acc res) arg
    go acc (ForAll _ constrs ty) 
      = let vrs_aux = foldl (\acc (TyC ty1 ty2) -> foldl go acc [ty1,ty2]) acc constrs
        in go vrs_aux ty

-- all (rigid) variables mentioned in a type: assumes type is zonked 
tvs :: [Type] -> [TyVar]
tvs tys = foldl (go []) [] tys
  where 
    go :: [TyVar] -- Ignore occurrences of bound type variables
       -> [TyVar] -- Accumulates result
       -> Type    -- Type to look at
       -> [TyVar]
    go bnd acc (TyVar tv)
	| tv `elem` bnd = acc
	| tv `elem` acc = acc
        | otherwise     = tv:acc
    go bnd acc (MetaTv tv) = acc 
    go bnd acc (TyCon _ taus)   = foldl (go bnd) acc taus
    go bnd acc (Fun arg res)    = go bnd (go bnd acc res) arg
    go bnd acc (ForAll tvs constrs ty)  
        = let init_binds = tvs ++ bnd 
              vrs_aux    =  foldl (\acc (TyC ty1 ty2) -> 
                                       foldl (go init_binds) acc [ty1,ty2]) acc constrs
          in go init_binds vrs_aux ty 



getEnvTypes :: Tc [Type]
  -- Get the types mentioned in the environment
getEnvTypes = do { tm_env <- getTermEnv
                 ; return $ (Map.elems tm_env) } 

getMetaTyVars :: [Type] -> [MetaTv] 
-- Assumes argument is zonked 
getMetaTyVars =  metaTvs


-- translate a source type (with free BoundTv's) to an internal type 
toInternal :: Type -> Tc Type
toInternal ty 
  = do { scoped_env <- getScopedEnv 
       ; let sty = substTy (map (\(x,mv) -> (x,MetaTv mv)) scoped_env) ty 
       ; return sty } 



\end{code}
