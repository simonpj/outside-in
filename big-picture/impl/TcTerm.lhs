\begin{code}
module TcTerm where

import BasicTypes
import BasicTypesUtils
import TcEnv 
import TcMonad 
-- import List( (\\), nub )
import Data.IORef 
import Text.PrettyPrint.HughesPJ

-- import Data.Map ( assocs ) 
import Control.Monad ( zipWithM ) 


-- Kind check types and translate to core 
tcType :: HsType -> Tc Type 
tcType (ForAll bvs ty) 
  = do { tvs <- mapM (\x -> newTyVar x TyKind) bvs 
       ; let local_ty_var_env = zipWith (\bv tv -> (bv, RigidTyVar tv)) bvs tvs
       ; ty' <- extendTyVarEnv local_ty_var_env $ tcType ty 
       ; return (ForAll tvs ty') 
       } 
tcType (Fun ty1 ty2)    
  = do { ty1' <- tcType ty1 
       ; ty2' <- tcType ty2 
       ; return (Fun ty1' ty2') } 
tcType ty@(TyFun fn tys)   
  = do { finfo <- lookupFun fn 
       ; check (length (funArity (fi_fun finfo)) == length tys) 
               (text "Function expecting different number of arguments: " <+> ppr ty)
       ; tys' <- mapM tcType tys
       ; return (TyFun fn tys') 
       } 
tcType ty@(TyCon tn tys)   
  = do { arity <- lookupType tn 
       ; check (length arity == length tys) 
               (text "Datatype expecting different number of arguments: "<+> ppr ty) 
       ; tys' <- mapM tcType tys
       ; return (TyCon tn tys') 
       } 
tcType (PredTy pty)     = do { pty' <- tcPredType pty;  return (PredTy pty')   } 
tcType (TcTyVar x) 
  = do { tv <- lookupTyVar x
       ; return (TcTyVar tv) 
       } 
tcPredType :: HsPredType -> Tc PredType
tcPredType (EqPred ty1 ty2) 
  = do { ty1' <- tcType ty1 
       ; ty2' <- tcType ty2 
       ; return (EqPred ty1' ty2') 
       } 
tcPredType pty@(ClassPred cn tys)  
  = do { cinfo <- lookupClass cn 
       ; check (length (classArity (ci_class cinfo)) == length tys) 
               (text "Class expecting different number of arguments:" <+> ppr pty) 
       ; tys' <- mapM tcType tys
       ; return (ClassPred cn tys') 
       }

-----------------------------------------------------------------------------------------------
-- General utilities                                                                         --
-----------------------------------------------------------------------------------------------

arrowUnify :: Type -> Tc (ICoercion, Type, Type) 
arrowUnify (Fun ty1 ty2) 
  = return (IdCoercion (ty1 --> ty2), ty1, ty2) 
arrowUnify ty            
  = do { ty1 <- newMetaTyVarTy
       ; ty2 <- newMetaTyVarTy
       ; ico  <- mkEq ty (ty1 --> ty2)
       ; return (ico, ty1, ty2) 
       }

conUnify :: TyName -> Type -> Tc (ICoercion, [Type]) 
conUnify tyN (TyCon d sys) 
  | d == tyN 
  = return (IdCoercion $ TyCon d sys, sys) 
conUnify tyN ty 
  = do { arity <- lookupType tyN
       ; tys <- mapM (\_ -> newMetaTyVarTy) arity 
       ; ico <- mkEq ty (TyCon tyN tys) 
       ; return (ico, tys) 
       }

peekCon :: Pattern Name -> Tc (Maybe Name)
-- Look into a pattern to find out what data type you are pattern matching against
peekCon (PAny)         = return Nothing 
peekCon (PVar x)       = return Nothing 
peekCon (PCon k _ _ _) 
  = do { kid <- lookupAtom k 
       ; case splitConSigma (uidKind kid) of
           Nothing -> failTc $ text "Ill-formed constructor" <+> pprName k 
           Just conInfo -> return (Just (coni_name conInfo)) 
       }

peekConMany :: [Pattern Name] -> Tc (Maybe Name)
peekConMany []     = return Nothing 
peekConMany (p:ps) 
  = do { m <- peekCon p 
       ; case m of 
           Just tyN -> return (Just tyN) 
           Nothing -> peekConMany ps }

-----------------------------------------------------------------------------------------------
--   The expected type                                                                       --
-----------------------------------------------------------------------------------------------
data Expected a = Infer (IORef a) | Check a

checkSigma :: Term Name -> Sigma -> Tc (Term Id) 
checkSigma e sigma
  = do { (w,t) <- skolemizeDoWrap sigma (checkRho e)
       ; return (mkWrap w t) 
       }

-----------------------------------------------------------------------------------------------
--  |-inst                                                                                   --
-----------------------------------------------------------------------------------------------

instCheck :: Sigma -> Expected Rho -> Tc AWrap
-- (instCheck s1 s2) checks if s1 is more polymorphic than s2
instCheck sigma (Infer ref) 
  = do { info <- instSigma sigma      
       ; writeTcRef ref (insti_rho info) 
       ; return (insti_wrap info)
       } 
instCheck sigma (Check ty) 
  = do { info <- instSigma sigma      
       ; ico <- mkEq (insti_rho info) ty 
       ; return (mkWpCast (insti_wrap info) ico)
       }

-----------------------------------------------------------------------------------------------
-- inferRho, checkRho                                                                        --
-----------------------------------------------------------------------------------------------

checkRho :: Term Name -> Rho -> Tc (Term Id) 
checkRho e ty = tcRho e (Check ty) 

inferRho :: Term Name -> Tc (Rho, Term Id) 
inferRho e 
  = do { ref <- newTcRef (error "inferRho: empty result")
       ; t <- tcRho e (Infer ref)
       ; ty <- readTcRef ref 
       ; return (ty, t) }

tcRho :: Term Name -> Expected Rho -> Tc (Term Id) 
tcRho (Lit i) exp_ty 
  = do { w <- instCheck intType exp_ty 
       ; return ((Lit i) `inst_by` w) 
       }
tcRho (Var v) exp_ty 
  = do { -- debugTc $ text "term variable: " <+> ppr v
       ; id <- lookupAtom v 
       ; w <- instCheck (uidKind id) exp_ty
       ; return (Var id `inst_by` w)
       } 
tcRho (Con c) exp_ty 
  = do { id <- lookupAtom c 
       ; w <- instCheck (uidKind id) exp_ty 
       ; return ((Con id) `inst_by` w) 
       }
tcRho e@(App e1 e2) exp_ty 
  = do { (rho,t1) <- inferRho e1 
       ; (ico, sy1, sy2) <- arrowUnify rho 
       ; t2 <- checkSigma e2 sy1
       ; instw <- instCheck sy2 exp_ty 
       ; return ((App (t1 `cast_by` ico) t2) `inst_by` instw) 
       }
tcRho (Let x u e) exp_ty 
  = do { (ty,t1) <- inferRho u 
       ; xid <- newId x ty 
       ; t2 <- extendTermEnv x xid (tcRho e exp_ty)
       ; return (Let xid t1 t2) 
       } 
tcRho t@(AnnLet x hs_ty u e) exp_ty 
  = do { ty' <- tcType hs_ty
       ; xid <- newId x ty'
       ; t1 <- checkSigma u ty' 
       ; t2 <- extendTermEnv x xid (tcRho e exp_ty) 
       ; return (AnnLet xid hs_ty t1 t2) 
       } 
tcRho (Ann e hs_ty) exp_ty 
  = do { ty' <- tcType hs_ty 
       ; t <- checkSigma e ty'
       ; wrap <- instCheck ty' exp_ty 
       ; return (t `inst_by` wrap) 
       } 

-- Case expressions 
tcRho e@(Case scr alts) exp_ty 
  = do { (scr_ty,scr_t) <- inferRho scr 
       ; rhs_ty <- case exp_ty of 
                     Infer ref -> do { ty <- newMetaTyVarTy
                                     ; writeTcRef ref ty 
                                     ; return ty 
                                     }
                     Check ty  -> return ty 
       ; m <- peekConMany $ patterns alts 
       ; case m of 
           Just tyN -> do { (scr_co, tys) <- conUnify tyN scr_ty 
                          ; alts_t <- mapM (tcAlt tyN tys rhs_ty) alts 
                          ; return (Case (scr_t `cast_by` scr_co) alts_t) 
                          }
           Nothing  -> case scr_ty of 
                         TyCon tyN tys -> do { alts_t <- mapM (tcAlt tyN tys rhs_ty) alts 
                                             ; return (Case scr_t alts_t) }
                         _ -> failTc $ 
                              text "Case scrutinee does not have a constructor type: " <+> 
                              ppr e <+> text ":" <+> ppr scr_ty 
       }
  where patterns :: [(Pattern a,Term a)] -> [Pattern a] 
        patterns = map fst 

tcRho (Lam (PVar x) e) (Infer ref)           
  = do { ty1 <- newMetaTyVarTy
       ; xid <- newId x ty1 
       ; (ty2,t) <- extendTermEnv x xid $ inferRho e 
       ; writeTcRef ref (ty1 --> ty2) 
       ; return (Lam (PVar xid) t)
       }
tcRho (Lam (PAnn x hs_sy) e) (Infer ref) 
  = do { sy <- tcType hs_sy 
       ; xid <- newId x sy 
       ; (ty2,t) <- extendTermEnv x xid $ inferRho e 
       ; writeTcRef ref (sy --> ty2)
       ; return (Lam (PVar xid) t)
       }
tcRho (Lam (PVar x) e) (Check ty) 
  = do { (ico, ty1, ty2) <- arrowUnify ty 
       ; xid <- newId x ty1 
       ; t <- extendTermEnv x xid $ checkSigma e ty2 
       ; return $ (Lam (PVar xid) t) `cast_by` (isym ico) 
       }
tcRho (Lam (PAnn x hs_sy) e) (Check ty) 
  = do { sy <- tcType hs_sy 
       ; (ico, ty1, ty2) <- arrowUnify ty 
       ; xid_sy  <- newId x sy 
       ; xid_ty1 <- newId x ty1 
       ; t <- extendTermEnv x xid_sy $ checkSigma e ty2 
       ; arg_ico <- mkEq ty1 sy
       ; return $ (Lam (PVar xid_ty1)
                       (Let xid_sy (Var xid_ty1 `cast_by` arg_ico) t)
                  ) `cast_by` (isym ico) 
       -- (\(x:ty1) -> let x::sy' = (x `cast` arg_co) in t) `cast` co 
       }
tcRho (Lam p e) _ 
  = failTc $ text "Only simple patterns supported for abstractions" 


-----------------------------------------------------------------------------------------------
-- tcAlt [branch type checking]                                                              --
-----------------------------------------------------------------------------------------------

tcAlt :: TyName -> [Type] -> Type -> (Pattern Name, Term Name) -> Tc (Pattern Id, Term Id) 
tcAlt _ _ ty2 (PAny,e)    
  = do { t <- tcRho e (Check ty2); return (PAny, t) } 
tcAlt tn tys1 ty2 (PVar x, e) 
  = do { xid <- newId x (TyCon tn tys1) 
       ; t <- extendTermEnv x xid $ tcRho e (Check ty2)
       ; return (PVar xid, t) } 
tcAlt tn tys1 ty2 (PAnn x hs_sy, e) 
  = do { let ty1 = TyCon tn tys1
       ; sy <- tcType hs_sy 
       ; xid <- newId x sy
       ; t <- extendTermEnv x xid $ tcRho e (Check ty2)
       ; xid1 <- newId x ty1 
       ; arg_co <- mkEq ty1 sy
       ; return (PVar xid1, Let xid (Var xid1 `cast_by` arg_co) t)
       } 

tcAlt n tys ty_res (PCon c _ _ ps, e) 
  = do { let ty_scr = TyCon n tys 
       ; cid <- lookupAtom c 
       ; let conType = uidKind cid
       ; case splitConSigma conType of 
           Nothing -> failTc $ text "Ill-formed constructor:" <+> ppr n 
           Just coninfo -> 
             do { check (n == coni_name coninfo) (text "Constructor doesn't match datatype!")
                ; let pi = case conType of ForAll _ ty -> ty 
                                           otherwise   -> conType 
                      uni_tvs = map RigidTyVar (coni_uni_tvs coninfo) 
                      pi_inst = applySubst (mkSubst uni_tvs tys) pi
                      
                      instConType = ForAll (coni_ex_tvs coninfo) pi_inst

                ; skinfo <- skolSigma instConType 

                ; envTys <- getEnvTypes
                ; arg_env <- _tcSimplePatMany ps (_getArgs (ski_skol_rho skinfo)) 

                ; (t,rhs_insts) <- getWanteds $ extendUntouchables (ty_scr:ty_res:envTys) $ 
                                                extendTermEnvMany arg_env (tcRho e (Check ty_res))

                ; emitImplConstraint (ty_scr:ty_res:envTys) 
                                     (ski_skolems skinfo) 
                                     (givenInsts skinfo) rhs_insts []         -- no scoped for now

                ; return (PCon cid (ski_skolems skinfo)                       -- skolems 
                                   (ski_given_binders skinfo)                 -- evidence bindings 
                                   (map (\(x,xid) -> (PVar xid)) arg_env), t) -- argument patterns & rhs 
                }
       }
  where _getArgs (Fun ty1 ty2) = ty1:(_getArgs ty2) 
        _getArgs ty            = [ty]

        _tcSimplePat :: Pattern Name -> Type -> Tc [(Name,Id)]
        _tcSimplePat (PAny)       ty = return []
        _tcSimplePat (PVar x)     ty = do { xid <- newId x ty; return [(x,xid)] } 
        _tcSimplePat (PAnn p pty) ty 
          = failTc $ text "Nested annotated patterns not yet supported:" <+> ppr (PAnn p pty)  
        _tcSimplePat p ty            
          = failTc $ text "Nested constructor patterns not yet supported:" <+> ppr p 

        _tcSimplePatMany :: [Pattern Name] -> [Type] -> Tc [(Name,Id)] 
        _tcSimplePatMany ps tys = zipWithM _tcSimplePat ps tys >>= (return . concat)

\end{code}


