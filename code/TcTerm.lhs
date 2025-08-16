% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
module TcTerm where

import BasicTypes
import BasicTypesUtils
import TcMonad 
import TcDecompose ( eqCheck, skolemizeDoWrap, subsCheck, deferImpl, deferImplWithScopedEx )
import List( (\\), nub )
import Monad ( zipWithM ) 
import Data.IORef 
import Text.PrettyPrint.HughesPJ

import TcSimplifyTypes
import TcSimplify 

------------------------------------------
--      The top-level wrapper           --
------------------------------------------
typecheck :: Term Name -> Tc Sigma 
typecheck e = inferSigma e Nothing

----------------------------------------------------------------
--   The expected type                                        --
----------------------------------------------------------------
data Expected a = Infer (IORef a) | Check a


inferFun :: Term Name -> Tc (Type,Type) 
inferFun e 
  = do { ty <- inferRho e 
       ; case ty of 
           Fun arg_ty res_ty -> return (arg_ty, res_ty) 
           _ -> do { ty1 <- newTyVarTy 
                   ; ty2 <- newTyVarTy
                   ; TcDecompose.eqCheck (ty1 --> ty2) ty 
                   ; return (ty1, ty2) }
       }
                                   


instSigma :: Tc Type -> Expected Sigma -> Tc () 
instSigma doAction (Infer ref) 
  = do { ty <- doAction >>= instantiate 
       ; debugTc $ text "Instantiated type is:" <+> ppr ty 
       ; writeTcRef ref ty }

instSigma doAction (Check ty) 
  = doAction >>= (`subsCheck` ty)


---------------------------------------------------------------
-- inferSigma and checkSigma                                 --
---------------------------------------------------------------


checkSigma :: Term Name -> Sigma -> Tc () 

-- -- rule out pathological case: this way we can never have 
-- -- checkRho called on a function with a single box

-- checkSigma e rty@(MetaTv _) 
--   = do { (ctx, e_f) <- genAndSubsCheck (inferRho e) rty 
--        ; return (Wrap ctx e_f) } 

checkSigma e ty
  = do { env_tys  <- getEnvTypes 
       ; let env_tvs  = getMetaTyVars (ty : env_tys) 
       ; TcDecompose.skolemizeDoWrap env_tvs ty (\_ _ -> checkRho e) }


inferSigma :: Term Name -> Maybe Type -> Tc Sigma 
-- second argument is needed for recursion
inferSigma e mty_rec
  = do { (ty, constrs) <- getLIE $ do { ty <- inferRho e 
                                      ; case mty_rec of 
                                          Just ty_rec -> eqCheck ty ty_rec >> return ty 
                                          Nothing -> return ty }

       ; zconstrs <- zonkConstrs constrs

       -- call the simplifier        
       ; (rest, subst) <- simplifyTc $ do { cconstrs <- constrsToCConstrs zconstrs
                                          ; let (simples,propers) = splitCConstrs cconstrs
                                          ; subst <- solveSimples All simples
                                          ; return (propers, subst) }

       ; zty <- zonkType ty >>= return.(applySubst subst) 
       ; let res_tvs = getMetaTyVars [zty] 

       ; env_tys <- getEnvTypes 
       ; env_tvs <- mapM (\ty -> zonkType ty >>= 
                                     return.(applySubst subst)) env_tys 
                                 >>= (return.getMetaTyVars)


       ; let forall_tvs = nub $ (res_tvs \\ env_tvs) 
       ; (bound_vrs, sigma) <- quantify forall_tvs zty

                  
       ; sks <- mapM newSkolemTyVar bound_vrs 
       ; let thetak = zip (map M forall_tvs) (map TyVar sks) 
             qsubst = thetak `composeSubst` subst 
             impls = map (substToConstr qsubst) rest

       ; deferred_eqs <- eqCheckSubst qsubst
       ; deferImpl env_tvs sks [] (impls ++ deferred_eqs) 
       ; return sigma 
       }
  where composeSubst s1 s2 
             = map (\(tv,ty) -> (tv, applySubst s1 ty)) s2


----------------------------------------------------------
-- inferRho, checkRho                                   --
----------------------------------------------------------                   

checkRho :: Term Name -> Rho -> Tc ()
checkRho expr ty = tcRho expr (Check ty) 

inferRho :: Term Name -> Tc Rho 
inferRho expr 
  = do { ref <- newTcRef (error "inferRho: empty result")
       ; tcRho expr (Infer ref)
       ; e_ty <- readTcRef ref 
       ; return e_ty }

tcRho :: Term Name -> Expected Rho -> Tc ()

tcRho (Lit i) exp_ty 
  = instSigma (return intType) exp_ty

tcRho (Var v) exp_ty 
  = instSigma (lookupAtom v) exp_ty  

tcRho (Con c) exp_ty 
  = instSigma (lookupAtom c) exp_ty 

tcRho e@(App e1 e2) exp_ty 
  = instSigma tyApp exp_ty 
  where tyApp = do { (arg_ty, res_ty) <- inferFun e1 
                   ; checkSigma e2 arg_ty 
                   ; return res_ty 
                   }

tcRho (Let x u e) exp_ty 
  = do { xty0 <- newTyVarTy 
       ; xty <- extendTermEnv x xty0 (inferSigma u (Just xty0))
       ; extendTermEnv x xty (tcRho e exp_ty) } 

tcRho t@(AnnLet x ty u e) exp_ty 
  = do { ty_internal <- toInternal ty
       ; extendTermEnv x ty_internal (checkSigma (Ann u ty_internal) ty_internal)
       ; extendTermEnv x ty_internal (tcRho e exp_ty) } 

tcRho (Ann e annty) exp_ty 
  = do { annty_internal <- toInternal annty 
       ; instSigma (checkSigma e annty_internal >> return annty_internal) exp_ty 
       }

-- Abstractions 
tcRho (Lam p e) (Check (Fun ty1 ty2)) = tcAlt (p,e) ty1 ty2
tcRho (Lam p e) (Check ty)            = inferRho (Lam p e) >>= TcDecompose.eqCheck ty
tcRho (Lam p e) (Infer ref)           
  = do { sigma   <- newTyVarTy 
       ; body_ty <- newTyVarTy 
       ; tcAlt (p,e) sigma body_ty
       ; writeTcRef ref (sigma --> body_ty) }

-- Case expressions 
tcRho e@(Case scr alts) exp_ty 
  = do { scr_ty <- inferRho scr 
       ; rhs_ty <- case exp_ty of 
                     Infer ref -> do { ty <- newTyVarTy 
                                     ; writeTcRef ref ty 
                                     ; return ty }
                     Check ty  -> return ty 
       ; mapM_ (\alt -> tcAlt alt scr_ty rhs_ty) alts } 



instAndSkolCType :: Sigma ->  -- the type of the data constructor 
                    Tc ([TyVar], [Constraint], [Sigma], Name, [Sigma]) 
-- Returns: skolems (existentials), constraints, argument types, type arguments
instAndSkolCType sty 
  = do { let (bound_tvs,constrs,rty) = case sty of 
               ForAll vrs constrs rty -> (vrs,constrs,rty)
               _ -> ([], [], sty)
       ; case splitCType rty of 
           (_,Nothing) -> failTc $ text "Invalid data constructor type:" <+> ppr sty
           (_,Just (tn, ty_args)) -> 
                do { 
                   -- create universal and existential substitution
                   ; let universal_tvs   = tvs ty_args 
                   ; mvs <- mapM (\_ -> newMetaTyVar) universal_tvs
                   ; let universal_tys = map MetaTv mvs

                   ; let existential_tvs = bound_tvs \\ universal_tvs 
                   ; skols <- mapM newSkolemTyVar existential_tvs
                   ; let existential_tys = map TyVar skols 

                   ; let substitution = (zip (map SK existential_tvs) existential_tys) ++ 
                                        (zip (map SK universal_tvs) universal_tys)
                   ; let subst_ty = applySubst substitution (ForAll [] constrs rty)

                   ; (ty_final,constrs) <- getLIE $ instantiate subst_ty 
                   -- get the components 
                   ; case splitCType ty_final of 
                       (args_ty, Just (tn, ty_args)) -> return (skols, constrs, args_ty, tn, ty_args) 
                   }
           }

tcSimplePat :: Pattern Name -> Type -> Tc [(Name,Type)]
tcSimplePat PAny     ty     = return []
tcSimplePat (PVar x) ty     = return [(x,ty)]
tcSimplePat (PAnn p pty) ty =   
  do { pty_internal <- toInternal pty 
     ; eqCheck pty_internal ty 
     ; env <- tcSimplePat p ty 
     ; return env
     }

tcSimplePat p ty            = failTc $ text "Not a variable / annotated-variable pattern:" <+> ppr p


tcSimplePatMany :: [Pattern Name] -> [Type] -> Tc [(Name,Type)] 
tcSimplePatMany ps tys
  = do { envs <- Monad.zipWithM tcSimplePat ps tys
       ; return $ concat envs }
 

tcAlt :: (Pattern Name, Term Name) -> Type -> Type -> Tc () 
-- type check a case alternative:
-- tcAlt (p,e) ty1 ty2 checks:   |- p -> e : t1 -> t2 
tcAlt (PAny, e)       ty1 ty2 = tcRho e (Check ty2)
tcAlt (PVar x, e)     ty1 ty2 = extendTermEnv x ty1 $ tcRho e (Check ty2)
tcAlt (PAnn p pty, e) ty1 ty2 
  = do { pty_internal <- toInternal pty -- translate scoped variables 
       ; eqCheck pty_internal ty1 >> tcAlt (p,e) ty1 ty2 } 
tcAlt (PCon c ps, e)  ty1 ty2 
  = do { cty <- lookupAtom c 
       ; (existential_tvs, givens, ty_args, tn, args_ty) <- instAndSkolCType cty
       ; eqCheck ty1 (TyCon tn args_ty) 
       -- correctly calculate the untouchables: the ones in the environment that have 
       -- not been unified by someone else already: this is why we zonk below. 
       ; env_tys <- getEnvTypes >>= mapM zonkType 
       ; let env_tvs = metaTvs (ty2:(args_ty ++ env_tys))

       -- deal with existentially bound scoped variables 
       ; let all_pat_vars = patternTvs ps
       ; scoped_env <- getScopedEnv 
       ; let newly_bound_vars = all_pat_vars \\ (map fst scoped_env) 

       -- create MetaTvs to populate the environment
       ; scoped_mvs <- mapM (\_ -> newMetaTyVar) newly_bound_vars 
       ; let scoped_env = zip newly_bound_vars scoped_mvs 

       
       ; extendScopedEnv scoped_env $ 
             do { -- calculate untouchables 
                ; let untchbls = if (null givens) then [] else env_tvs 
                ; (_,rhs_constrs) <- getLIE $ 
                                        extendUntouchables untchbls $ do { arg_env <- tcSimplePatMany ps ty_args 
                                                                         ; extendTermEnvMany arg_env (tcRho e (Check ty2)) 
                                                                         }
                                                                    
                ; deferImplWithScopedEx scoped_mvs env_tvs existential_tvs givens rhs_constrs

                }
       }

   where patternTvs :: [Pattern a] -> [TyVar] 
         patternTvs [] =  [] 
         patternTvs (PAny:ps)       = patternTvs ps 
         patternTvs (PVar x:ps)     = patternTvs ps 
         patternTvs (PAnn p pty:ps) 
           = let v1s = tvs [pty] 
                 v2s = patternTvs (p:ps)
             in nub (v1s ++ v2s)


-- The way to deal with existentially bound annotations: 
-- (1) find all free variables of ps that do *not* belong in the scoped vars env. 
-- (2) for all those variables create fresh unification variables and extend the 
--     scoped-vars env
-- (3) record all those variables in the implication constraint
-- (4) in the solver, when you are done solving an implication constraint
-- (5) make sure each of those variables was mapped to a distinct one from the existentials (skolems) 
       


\end{code}
