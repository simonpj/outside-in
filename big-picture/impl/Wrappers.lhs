% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
module Wrappers where 

import BasicTypes
import BasicTypesUtils 
import TcEnv
import TcMonad 
import List ( (\\) ) 
import Text.PrettyPrint.HughesPJ 

import TcTerm 

import TcSimplify 
import TcCanonical 


type TmBinds = [(Id, Term Id)] 

tcDeclsTop :: [Decl] -> Tc ()
tcDeclsTop ds = tcDecls ds [] [] >> return ()


tcDecls :: [Decl]  -> 
           [Name]  -> -- accumulator of names entering context 
           TmBinds -> -- accumulator of (Term Id) bindings 
           Tc TmBinds

tcDecls [] _ binds = return binds

tcDecls (FunDecl fun:ds) sig_names binds  
  = extendFunEnv fun $ tcDecls ds sig_names binds 

tcDecls (ClassDecl cl:ds) sig_names binds 
  = extendClassEnv cl $ tcDecls ds sig_names binds 

tcDecls (ClassInstance hs_ctx cn hs_tys : ds) sig_names binds 
  = do { cinfo <- lookupClass cn 
       ; let arity = classArity (ci_class cinfo) 
       ; check (length arity == length hs_tys) 
               (text "Class instance declaration with wrong arity for:" <+> pprName cn) 

       ; let qvs = concatMap (freeHsTvs [] []) (hs_tys ++ map PredTy hs_ctx)
       ; tvs <- mapM (\v -> newTyVar v TyKind) qvs 

       ; let local_ty_var_env = zip qvs (map RigidTyVar tvs) 
       ; (ctx,tys) <- extendTyVarEnv local_ty_var_env $ do { ctx <- mapM tcPredType hs_ctx 
                                                           ; tys <- mapM tcType hs_tys 
                                                           ; return (ctx,tys) }
       ; let dt = ForAll tvs (foldl (\ty p -> (PredTy p --> ty)) (PredTy (ClassPred cn tys)) ctx)
       ; dv <- newDVar ("_dict"++ cn) dt
       ; let cinst = Instance { is_tvs  = tvs 
                              , is_ctx  = ctx
                              , is_dfun = dv 
                              , is_cls  = cn
                              , is_tys  = tys } 
       ; updateInstEnv cn cinst $ tcDecls ds sig_names binds 
       }

tcDecls (FunInstance fn hs_args hs_rhs : ds) sig_names binds 
  = do { finfo <- lookupFun fn 
       ; let arity = funArity (fi_fun finfo) 
       ; check (length arity == length hs_args) 
               (text "Family instance declaration with wrong arity for:" <+> pprName fn) 
       ; let qvs = concatMap (freeHsTvs [] []) (hs_rhs:hs_args) 
       ; tvs <- mapM (\v -> newTyVar v TyKind) qvs 
       ; let local_ty_var_env = zip qvs (map RigidTyVar tvs) 
       ; (args, rhs) <- extendTyVarEnv local_ty_var_env $ do  { args <- mapM tcType hs_args
                                                              ; rhs <- tcType hs_rhs 
                                                              ; return (args,rhs) 
                                                              }
       ; let ty_left  = ForAll tvs (TyFun fn args) 
             ty_right = ForAll tvs rhs 
       ; cv <- newCoVar ("_C" ++ fn) (ty_left, ty_right) 

       ; let finst = FInstance { fis_tvs    = tvs
                               , fis_name   = cv 
                               , fis_fun    = fn 
                               , fis_tyargs = args
                               , fis_result = rhs }
       ; updateFInstEnv fn finst $ tcDecls ds sig_names binds 
       }

tcDecls ((Data typeName vars ctors):ds) sig_names binds
  = extendTypeEnv typeName vars cont
  where cont = let tcCon (Ctor conName conHsSigma)
                    = do { conSigma <- tcType (smartForAll vars conHsSigma) 
                         ; case (splitConSigma conSigma) of 
                             Nothing -> failTc (text "Ill-formed constructor:" <+> ppr conName) 
                             Just (conInfo@(TyConInfo uni_tvs exi_tvs pres args tyn))
                                         | (tyn == typeName) && (length vars == length uni_tvs) ->
                                               do { conId <- newId conName conSigma; 
--                                                  ; debugTc $ text "Adding constructor: " 
--                                                              <+> pprName conName <+> text ":" <+> ppr conSigma
                                                  ; return (conName, conId) 
                                                  }
                                         | otherwise -> failTc $ text "Ill-formed constructor: " 
                                                                 <+> pprName conName <+> text ":" <+> ppr conSigma
                         }
               in do { cIds <- mapM tcCon ctors 
                     ; extendTermEnvMany cIds (tcDecls ds sig_names binds) 
                     } 

        smartForAll [] ty                = ty 
        smartForAll tvs (ForAll tvs' ty) = ForAll (tvs ++ tvs') ty 
        smartForAll tvs ty               = ForAll tvs ty

tcDecls ((AnnDef n hs_sigma):ds) sig_names binds
  = do { m <- lookupAtomMaybe n 
       ; case m of 
           Just _ -> failTc (text "Duplicate binding of term" <+> vcat [pprName n]) 
           Nothing -> do { (sigma, insts) <- getWanteds $ tcType hs_sigma
--                       ; debugTc $ text "Constraint is:" <+> ppr insts 
                         ; simplifyCheck [] emptyCCan insts    -- CHECK IT :-) 
                         ; nid <- newId n sigma 
                         ; extendTermEnv n nid $ (tcDecls ds (n:sig_names) binds) 
                         }
       }

tcDecls ((Def n plist term):ds) sig_names binds
    = do { let term' = foldr (\p r -> (Lam p r)) term plist
         ; m <- lookupAtomMaybe n 
         ; case m of 
             -- annotation exists 
             Just nid -> 
               case (filter (\x -> x == n) sig_names)of 
                 [] -> failTc (text "Duplicate binding of term:" <+> vcat [pprName n]) 
                 _ -> -- binding came from signature 
                      do { printTc $ vcat [ text "Checking term:" <+> text n
                                          , nest 2 $ text "Against:" <+> ppr (uidKind nid) ] 
                         ; (t,insts) <- getWanteds $ checkSigma term' (uidKind nid)
                         ; debugTc $ text "Constraint is: " <+> ppr insts 
                         ; simplifyCheck [] emptyCCan insts 
                         ; tcDecls ds (sig_names \\ [n]) ((nid,t):binds) }
             -- otherwise infer a type
             Nothing -> 
               do { printTc $ vcat [ text "Infering type for term:" <+> text n ]
                  ; ((rho,t),insts) <- getWanteds $ inferRho term' 
                  ; debugTc $ text "Constraint is: " <+> ppr insts 
                  ; qinsts <- simplifyInfer [] insts 
                  ; (qwrap,sigma) <- quantify qinsts rho   -- Quantify should be defined in *this* file and call TcSimplify instead. 
                  ; printTc $ vcat [ nest 2 $ text "Infered:" <+> ppr sigma ] 
                  ; nid <- newId n sigma 
                  ; extendTermEnv n nid $ tcDecls ds sig_names ((nid, Wrap qwrap t):binds)
                  } 
    }

\end{code} 