\begin{code}

-- #include "Macros.h"
-- #define DEBUG 

module TcSimplify( simplifyInfer, 
                   simplifyCheck 
                 ) where

import BasicTypes
import BasicTypesUtils 
import TcMonad

import Text.PrettyPrint.HughesPJ

import Data.List ( intersect ) 

import TcMonad 
import qualified TcSolve as TcS              -- simplifier monad 
import TcCanonical                           -- canonicalizer and flat constraints 
import TcSolveInteract  ( solve )            -- pure interaction solve 


{- *********************************************************************************
 *                                                                                 * 
 *                                 Main Simplifier                                 *
 *                                                                                 *
 *********************************************************************************** -} 

simplifyInfer :: [MetaTyVar]          -- Untouchables
              -> Constraint W         -- Wanted               (precondition : zonked) 
              -> Tc (QConstraint W)   -- Residual constraints (postcondition: zonked, can quantify over them)
-- Fails if it can't solve some implication
-- Returned (ConstraintCan W) are flat (no simple implications) and zonked 
simplifyInfer untch ws 
  = do { let (simps, props) = splitSimpleProper ws 
       ; res_ws <- TcS.runTcSolve $ solve CTrueCan simps 
                   -- NB: res_ws already zonked wrt its variables and (maybe?) flat
       ; simplifyProper untch (toGivens res_ws) props -- Pass top-level wanteds as givens
                                                      -- NB: notice that we did no zonking and no mkQConstraint whatsoever! Not needed
       -- NOW its the right time to zonk away equalities in res_ws to give back a more readable constraint to quantifiy over.
       -- In fact, the resulting constraint may involve unflattening, and hence will be a Constraint and not a ConstraintCan!
       ; final_wanteds <- mkQConstraintTop untch res_ws
       ; return final_wanteds } 

simplifyCheck :: [MetaTyVar] -- Untouchables 
               -> ConstraintCan -> Constraint W -> Tc ()
-- Fails if can't solve something in the input wanteds
-- ConstraintCan are all *given* 
simplifyCheck untch gs ws 
  = do { let (simps, props) = splitSimpleProper ws 
       ; res_ws <- TcS.runTcSolve $ solve gs simps
       ; simplifyProper untch (gs `unionCCan` toGivens res_ws) props

       ; final_wanteds <- mkQConstraintTop untch res_ws 
       ; check_is_empty final_wanteds }

  where check_is_empty CTrue = return () 
        check_is_empty c     = failTc $ text "Unable to discharge constraint: " <+> ppr c


simplifyProper :: [MetaTyVar] -- Untouchables 
               -> ConstraintCan -> PConstraint W -> Tc ()
-- Wanted constraints are sets of proper constraints *only* 
-- ConstraintCan are givens only
simplifyProper untch gs CTrue = return () 
simplifyProper untch gs (c1 `CAnd` c2) 
  = do { simplifyProper untch gs c1 
       ; simplifyProper untch gs c2 }
simplifyProper untch gs con@(CImpl p_impl is_simple) 
  = -- = ASSERT( not is_simple )
    let Implication env_tvs tyvars given wanted scoped = p_impl 
    in do { given_can <- TcS.runTcSolve $ canGivens given 
--          ; debugTc $ text "Trying to solve: " <+> ppr con
--          ; debugTc $ text "From givens:     " <+> (ppr $ toSourceGiven gs) 
          ; simplifyCheck (untch ++ env_tvs) (gs `unionCCan` given_can) wanted }

splitSimpleProper :: Constraint W -> (Constraint W, Constraint W) 
-- (simple,proper) = splitSimpleProper wanteds 
splitSimpleProper CTrue = (CTrue,CTrue) 
splitSimpleProper (c1 `CAnd` c2) 
  = let (s1,p1) = splitSimpleProper c1 
        (s2,p2) = splitSimpleProper c2 
    in  (s1 `CAnd` s2, p1 `CAnd` p2) 
splitSimpleProper (CImpl impl is_simple) 
  | is_simple 
  = let (rhs_simpl, rhs_proper) = splitSimpleProper (tci_wanted impl)
    in  (CImpl (impl { tci_wanted = rhs_simpl }) is_simple, rhs_proper) 
  | otherwise 
  = (CTrue,CImpl impl False) 
splitSimpleProper constr = (constr,CTrue)


toGivens :: QConstraintCan -> ConstraintCan
-- Precondition: input is a flat wanted or given constraint (no simple implications)
-- Postcondition: output is a flat *given* constraint
toGivens CTrueCan           = CTrueCan 
toGivens (c1 `CUnion` c2)   = toGivens c1 `CUnion` toGivens c2
toGivens (CAtomic ac)       = atomicToGiven ac


mkQConstraintTop :: [MetaTyVar] -> ConstraintCan -> Tc (QConstraint W)
-- (a) Discards all Givens 
--
-- (b) Solves all wanteds of form a~ty, where a is not untouchable
--     (may need to flip a wanted of form a~b)
--     The need to look at the untouchables is why we have not solved
--     these constraints already
-- (c) Makes sure that all the remaining wanteds *do not mention any skolems*
--
-- Preconditions: 
--    (*) Incoming ws is Wanted or Given results of the simplifier 
--    (*) No infinite types can be constructed in the input constraints 
--        NB: Prove the latter to be a postcondition of the simplifier! 
mkQConstraintTop untch constr 
  = do { let sks = get_skols constr
       ; qconstr <- mkQConstraint untch constr
       ; zqconstr <- zonkConstraint qconstr 
       ; escapeCheckQConstr sks zqconstr 
       ; return zqconstr
       }
  where get_skols CTrueCan                    = [] 
        get_skols (CUnion c1 c2)              = get_skols c1 ++ get_skols c2 
        get_skols (CAtomic (CDisjoint _ sks)) = sks 
        get_skols _ = [] 

mkQConstraint untch CTrueCan        = return CTrue
mkQConstraint untch (CUnion c1 c2) 
  = do { zc1 <- mkQConstraint untch c1
       ; zc2 <- mkQConstraint untch c2 
       ; return (zc1 `mkCAnd` zc2) }
mkQConstraint untch (CAtomic ca) 
  = canToQConstraint untch ca 

canToQConstraint :: [MetaTyVar] -> AtomicConstraintCan -> Tc (QConstraint W) 
canToQConstraint untch (CTyEqCan (IsWanted cv) tv ty)
  = do { ztv_ty <- zonkType (TcTyVar tv) -- This can happen iff tv is a FlattenSkolem
       ; zty    <- zonkType ty 
       ; zap_equality untch cv ztv_ty zty }
canToQConstraint untch (CFunEqCan (IsWanted cv) fn tyargs tyrhs) 
  = do { ztyrhs <- zonkType tyrhs 
       ; ztyargs <- mapM zonkType tyargs 
       ; zap_equality untch cv (TyFun fn ztyargs) ztyrhs }
canToQConstraint untch (CDictCan (IsWanted dv) cn args) 
  = do { zargs <- mapM zonkType args
       ; return (CDict (IsWanted dv) cn zargs)
       }
canToQConstraint untch c@(CDisjoint _ _) = return CTrue -- never quantify over disjoint check 
canToQConstraint untch given = return CTrue -- We never quantify over given constraints 

zap_equality :: [MetaTyVar] -> MetaCoVar -> Type -> Type -> Tc (QConstraint W) 
zap_equality untch cv ty1 ty2 
  | ty1 == ty2 = writeMetaCoVar cv ty1 >> return CTrue 
zap_equality untch cv (TcTyVar (MetaTyVar mv1)) ty2 
  | not (mv1 `elem` untch) 
  = writeMetaTyVar mv1 ty2 >> writeMetaCoVar cv ty2 >> return CTrue 
zap_equality untch cv ty1 (TcTyVar (MetaTyVar mv2)) 
  | not (mv2 `elem` untch) 
  = do { writeMetaTyVar mv2 ty1 >> writeMetaCoVar cv ty1 >> return CTrue } 
-- Finally, if equality cannot be discharged and needs be quantified over, 
-- we have to make sure that no skolem constant is mentioned in it. 
-- Equality does not mention any skolems, hence it is quantifiable 
zap_equality untch cv ty1 ty2 = return (CEq (IsWanted cv) ty1 ty2)


\end{code}