% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
-- #include "Macros.h"
-- #define DEBUG 

module TcSimplify where  -- TODO: add export list here 

import BasicTypes
import BasicTypesUtils 
import TcMonad

import TcUnify 
import TcDecompose 

import Text.PrettyPrint.HughesPJ
import List( (\\), nub, partition, intersect )
import Monad ( zipWithM_, foldM, zipWithM )
import Data.IORef 


import qualified Data.Map as M


import TcSimplifyTypes 

--------------------------------------------------------------------------------------------
-- Zonking a set of Constraints
---------------------------------------------------------------------------------------------
zonkConstrs:: [Constraint] -> Tc [Constraint]
zonkConstrs = mapM zonkConstr

zonkConstr :: Constraint -> Tc Constraint 
zonkConstr (ImplicConstraint envs sks gs ws scoped) 
  = do { (zenvs,zsks,zgs,zws) <- zonkImplication envs sks gs ws 
       ; return (ImplicConstraint zenvs zsks zgs zws scoped) } 
zonkConstr (ImplicConstraintNoAsm envs sks ws scoped) 
  = do { (zenvs,zsks,_,zws) <- zonkImplication envs sks [] ws
       ; return (ImplicConstraintNoAsm zenvs zsks zws scoped) } 
zonkConstr (EqConstraint tyl tyr) 
  = do { ztyl <- zonkType tyl 
       ; ztyr <- zonkType tyr 
       ; return (EqConstraint ztyl ztyr) } 

zonkImplication :: [MetaTv] -> [TyVar] -> [Constraint] -> [Constraint] -> 
                                       Tc ([MetaTv],[TyVar],[Constraint],[Constraint])
zonkImplication envs sks gs ws 
  = do { zws <- zonkConstrs ws 
       ; zgs <- zonkConstrs gs 
       ; env_tys <- mapM zonkType (map MetaTv envs) 
       -- do a skolem escape check because you just zonked 
       ; let env_tyvars = tvs env_tys 
       ; let bad_tvs = filter (`elem` env_tyvars) sks 
       ; if (null bad_tvs) 
         then return (metaTvs env_tys,sks,zgs,zws)
         else failTc $ text "Skolem escape check failed!" 
       }

escapeCheck :: [MetaTv] -> [TyVar] -> Substitution -> Either Doc () 
escapeCheck envs sks subst
  = let env_tvs = tvs (map (applySubst subst.MetaTv) envs)          
        bad_tvs = filter (`elem` env_tvs) sks 
    in case bad_tvs of 
         [] -> return () 
         (tv:_) -> Left (text "Skolem variable escaped in environment:" <+> ppr (head bad_tvs))


----------------------------------------------------------------------------------------------
-- Converting (canonicalizing) a (zonked) Constraint to a CConstraint 
----------------------------------------------------------------------------------------------

constrToCConstrs :: Constraint -> Either SimplifierError [CConstraint] 
constrToCConstrs (EqConstraint tyl tyr)                     = eqConstrToCConstr tyl tyr 
constrToCConstrs (ImplicConstraint envs sks gs ws scoped)   = implConstrToCConstr envs sks gs ws scoped
constrToCConstrs (ImplicConstraintNoAsm envs sks ws scoped) = implConstrNoAsmToCConstr envs sks ws scoped

constrsToCConstrs :: [Constraint] -> Either SimplifierError [CConstraint]
constrsToCConstrs cs = mapM constrToCConstrs cs >>= (return . concat) 

-- Converting equality constraints to canonical equality constraints 
-- This is a mini unifier, reducing equality constraints to
-- the form    tyvar ~ type
--     	       F tys ~ type	(later)
-- Moreover always:  meta_tv ~ ty_var   (never  ty_var ~ meta_tv) 
-- And no side effects!
eqConstrToCConstr :: Type -> Type -> Either SimplifierError [CConstraint]
-- Precondition: inputs are zonked types 
eqConstrToCConstr (MetaTv tv1) (MetaTv tv2) 
  | tv1 == tv2 = return []
eqConstrToCConstr (MetaTv tv1) (MetaTv tv2) 
  | tv1 < tv2  
  = do { let tcTyVars = map (M) [tv1,tv2] 
       ; return ([(CEqConstraint (M tv1) (MetaTv tv2) tcTyVars)]) } 
eqConstrToCConstr (MetaTv tv1) (MetaTv tv2) 
  | tv2 < tv1  
  = do eqConstrToCConstr (MetaTv tv2) (MetaTv tv1) 
eqConstrToCConstr (TyVar tv1) (TyVar tv2) 
  | tv1 == tv2 = return [] 
eqConstrToCConstr (MetaTv tv) ty 
  = let ty_mvs = metaTvs [ty] 
        ty_tvs = tvs [ty] 
        tcTyVars = (map (M) (tv:ty_mvs)) ++ (map (SK) ty_tvs)
    in if (tv `elem` ty_mvs) 
       then Left (SE (text "Occurs check error") (EqConstraint (MetaTv tv) ty))
       else return [(CEqConstraint (M tv) ty tcTyVars)] 

eqConstrToCConstr ty (MetaTv tv) = eqConstrToCConstr (MetaTv tv) ty 
eqConstrToCConstr (Fun ty1 ty2) (Fun sy1 sy2) 
  = do { eqs1 <- eqConstrToCConstr ty1 sy1 
       ; eqs2 <- eqConstrToCConstr ty2 sy2 
       ; return (eqs1 ++ eqs2) }
eqConstrToCConstr (TyCon n1 tys1) (TyCon n2 tys2) 
  | n1 == n2 
  = zipWithM eqConstrToCConstr tys1 tys2 >>= (return.concat) 

eqConstrToCConstr sy1@(ForAll avs _ r1) sy2@(ForAll bvs _ r2) 
  = Left (SE (text "Equalities between polymorhic types not supported") 
             (EqConstraint sy1 sy2)) 

eqConstrToCConstr (TyVar tv) ty 
  = let ty_mvs = metaTvs [ty] 
        ty_tvs = tvs [ty] 
        tcTyVars = (map (M) (ty_mvs)) ++ (map (SK) (tv:ty_tvs))
    in if (tv `elem` ty_tvs) 
       then Left (SE (text "Occurs check error!") 
                     (EqConstraint (TyVar tv) ty))  
       else return [(CEqConstraint (SK tv) ty tcTyVars)]

eqConstrToCConstr ty (TyVar tv) = eqConstrToCConstr (TyVar tv) ty 

eqConstrToCConstr ty1 ty2 
  = Left (SE (text "Failed to produce equality constraint") 
             (EqConstraint ty1 ty2)) 


-- converting implication constraints to canonical implication constraints 
implConstrToCConstr :: [MetaTv] -> [TyVar] -> [Constraint] -> 
                      [Constraint] -> [MetaTv] -> Either SimplifierError [CConstraint] 
implConstrToCConstr envs sks gs ws scoped
  = do { cgs <- constrsToCConstrs gs
       ; cws <- constrsToCConstrs ws
       ; let tcTyVars = (nub.concat) $ (map cinst_vrs cgs) ++ (map cinst_vrs cws)
       ; return [(CImplicConstraint envs sks cgs cws tcTyVars scoped)] } 


implConstrNoAsmToCConstr :: [MetaTv] -> [TyVar] -> [Constraint] -> 
                              [MetaTv] -> Either SimplifierError [CConstraint] 
implConstrNoAsmToCConstr envs sks ws scoped
  = do { cws <- constrsToCConstrs ws
       ; let tcTyVars = nub $ concatMap cinst_vrs cws
       ; return [(CImplicConstraintNoAsm envs sks cws tcTyVars scoped)] } 


substToConstr :: Substitution ->  -- the substitution 
                 CConstraint ->   -- canonical 
                 Constraint       -- result is not necessarily canonical 
-- Applies the substitution to a CConstraint, producing potentially a Constraint 
substToConstr subst (CEqConstraint (M tv) ty _) 
 = EqConstraint (applySubst subst (MetaTv tv)) (applySubst subst ty)
substToConstr subst (CEqConstraint (SK tv) ty _) 
 = EqConstraint (applySubst subst (TyVar tv)) (applySubst subst ty) 

substToConstr subst (CImplicConstraint envs sks gs ws _ scoped) 
 = ImplicConstraint new_envs sks new_gs new_ws scoped
 where new_envs = metaTvs (map (applySubst subst.MetaTv) envs)
       new_gs   = map (substToConstr subst) gs 
       new_ws   = map (substToConstr subst) ws 

substToConstr subst (CImplicConstraintNoAsm envs sks ws _ scoped) 
 = ImplicConstraintNoAsm new_envs sks new_ws scoped
   -- leave envs alone. we will be doing the escape check later 
 where new_envs = metaTvs (map (applySubst subst.MetaTv) envs)
       new_ws   = map (substToConstr subst) ws 

cConstrsToConstrs :: [CConstraint] -> [Constraint] 
cConstrsToConstrs cs = map (substToConstr []) cs

cConstrToConstr :: CConstraint -> Constraint 
cConstrToConstr = substToConstr [] 


substToCConstrs :: Substitution -> [CConstraint] -> Either SimplifierError [CConstraint] 
-- apply the substitution to CConstraint, and re-canonicalize to a list of new CConstraints
substToCConstrs subst cs
  = mapM (constrToCConstrs . substToConstr subst) cs >>= (return . concat)


-----------------------------------------------------------------------------------------------
-- Main Constraint Solver 
-----------------------------------------------------------------------------------------------
extendSubstByMode :: SimplifierMode -> TcTyVar -> Type -> [TcTyVar] 
                             -> Substitution -> Either SimplifierError Substitution
-- preconditions: (1) CEqConstraint tv ty satisfy all the invariants of CEqConstraint 
--                (2) types are zonked, and do not intersect with domain of substitution
-- if our mode of operation forbids the current unification, we simply fail 
extendSubstByMode (All) tv ty vrs subst 
  = return $ extendSubst (tv,ty) subst
extendSubstByMode (Unif untch) tv ty vrs subst
  = case tv of 
      M mv | (not $ mv `elem` untch) -> return (extendSubst (tv,ty) subst)
      M mv | otherwise -> 
        case ty of 
          MetaTv mtv 
            | (not $ mtv `elem` untch) -> return (extendSubst (M mtv, MetaTv mv) subst) 
          _ -> Left errinfo
      _ -> Left errinfo
  where errinfo = SE (text "Can't unify skolem to type") (EqConstraint (tyFromTcTyVar tv) ty) 



splitCConstrs :: [CConstraint] -> ([CConstraint], [CConstraint])
splitCConstrs [] = ([],[]) 
splitCConstrs ((c@(CEqConstraint _ _ _)):cs) 
   = let (simples,propers) = splitCConstrs cs in (c:simples,propers)
splitCConstrs ((c@(CImplicConstraint _ _ _ _ _ _)):cs) 
   = let (simples,propers) = splitCConstrs cs in (simples,c:propers)
splitCConstrs ((c@(CImplicConstraintNoAsm envs sks ws vrs scoped)):cs)  
   = let (simples,propers) = splitCConstrs cs 
         (ws_simples,ws_propers) =  splitCConstrs ws 
     in ((CImplicConstraintNoAsm envs sks ws_simples vrs scoped):simples, ws_propers ++ propers)

-- Modes of operation of equational solver 
data SimplifierMode = Unif [MetaTv]  -- Produce a substitution with only MetaTvs 
                                     --     in its domain and disjoint from the untouchables. 
                    | All            -- Produce a substitution for TyVars and MetaTvs
                                     --     [for solving assumptions of implication constraints]

solveSimples :: SimplifierMode -> [CConstraint] -> 
                      Either SimplifierError Substitution
-- pre-condition:
--   argument is a list of *proper* constraints
-- post-condition:
--   if Mode = All        then (domain subst) contains MetaTvs and Skolems 
--   if Mode = Unif untch then (domain subst) contains MetaTvs
solveSimples mode cs = foldM (solveSimple mode) emptySubst cs 

solveSimple :: SimplifierMode -> Substitution -> CConstraint
                         -> Either SimplifierError Substitution
solveSimple mode subst current
   | (not.null) $ (domain subst) `intersect` cinst_vrs current 
   = do { new_cs <- substToCConstrs subst [current]
        ; foldM (solveSimple mode) subst new_cs } 
-- otherwise: no reaction with current substitution 
solveSimple mode subst current@(CEqConstraint tv ty vrs) 
   = extendSubstByMode mode tv ty vrs subst 
solveSimple mode subst current@(CImplicConstraintNoAsm envs sks ws vrs scoped)
    = do { subst0 <- foldM (solveSimple mode) subst ws 
         ; case escapeCheck envs sks subst >> bijectionCheck scoped sks subst of 
             Left msg -> Left (SE msg (cConstrToConstr current)) 
             Right _  -> return subst0 } 

solvePropers :: [CConstraint] -> Either SimplifierError ()
-- precondition: argument is zonked 
-- we could return a substitution, but recall that the substitution from solving a proper
-- constraint does not affect anything else in the world. So let's return just ()
solvePropers = mapM_ solveProper 
-- because of the fact that implication constraints never unify anything about 
-- the environment we never have to zonk the next implication constraint after 
-- we solve the current one.
solveProper :: CConstraint -> Either SimplifierError ()
-- an ordinary implication 
solveProper curr@(CImplicConstraint envs sks gs ws _ scoped)
   = do { subst <- solveSimples All gs
        ; ws_cs <- substToCConstrs subst ws 
        ; let all_envs = metaTvs (map (applySubst subst.MetaTv) envs)
        ; solveConstraints all_envs ws_cs
        ; case bijectionCheck scoped sks subst of 
            Left msg -> Left (SE msg (cConstrToConstr curr))
            -- we should never need return the substitution 
            Right _  -> return ()  
        }

solveConstraints :: [MetaTv] -> [CConstraint] -> Either SimplifierError () 
-- precondition:
--    solveConstraints cs | cs is zonked 
solveConstraints untch cs 
  = do { let (simples, propers) = splitCConstrs cs 
       ; subst <- solveSimples (Unif untch) simples 
       ; spropers <- substToCConstrs subst propers
       ; solvePropers spropers }


solveTop :: [Constraint] -> Tc () 
-- precondition: 
--    cs are zonked 
solveTop cs 
  = simplifyTc $ constrsToCConstrs cs >>= solveConstraints []

bijectionCheck :: [MetaTv] -> [TyVar] -> Substitution -> Either Doc ()
bijectionCheck [] _ _ = return () 
bijectionCheck (tv:tvs) sks subst 
  = do { case applySubst subst (MetaTv tv) of 
           TyVar v -> do { skols' <- _aux v sks 
                         ; bijectionCheck tvs skols' subst }
           MetaTv tv' | tv == tv' -> Left (text "Unbound scoped variable!") 
           ty -> Left (text "Scoped variable bound to non-variable type!") 
       }
  where _aux :: TyVar -> [TyVar] -> Either Doc [TyVar] 
        _aux tv sks = case filter (\x -> tv == x) sks of 
                        [x] -> return (sks \\ [x]) 
                        _ -> Left (text "Unbound scoped variable!")


\end{code}
