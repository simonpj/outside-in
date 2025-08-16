% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}

module TcDecompose where 

import BasicTypes
import BasicTypesUtils 
import TcMonad
import TcUnify  ( unify ) 

import Text.PrettyPrint.HughesPJ
import Monad ( zipWithM_ ) 

import IO
----------------------------------------------------------------------------------------------
-- Defer Constraints                                                                        --
----------------------------------------------------------------------------------------------

deferImplWithScopedEx :: [MetaTv] ->        -- existential scoped
                         [MetaTv] ->        -- environment variables / untouchables 
                         [TyVar]  ->        -- skolems 
                         [Constraint]   ->  -- givens 
                         [Constraint]   ->  -- wanteds 
                         Tc ()
deferImplWithScopedEx existential_scoped env_tvs sks [] ws 
  = extendLIE [ImplicConstraintNoAsm env_tvs sks ws existential_scoped] 

deferImplWithScopedEx existential_scoped env_tvs sks gs ws
  = extendLIE  [ImplicConstraint env_tvs sks gs ws existential_scoped] 


deferImpl ::  [MetaTv] ->      -- environment variables 
              [TyVar]  ->      -- skolems 
              [Constraint] ->  -- givens 
              [Constraint] ->  -- wanteds 
              Tc ()
deferImpl = deferImplWithScopedEx []


deferEq :: Type -> Type -> Tc () 
-- deferEq ty1 ty2: 
-- defers equality (tyl ~ tyr) in the LIE 
deferEq ty1 ty2
  = extendLIE [EqConstraint ty1 ty2] 


----------------------------------------------------------------------------------------------
-- Do an action that requires skolemization                                                 --
----------------------------------------------------------------------------------------------
skolemizeDoWrap :: [MetaTv]  ->               -- environment variables 
                   Sigma     ->               -- type to skolemize 
                   -- computation that accepts skolems, givens, and the skolemized type
                   ([TyVar] -> [Constraint] -> Rho -> Tc a) ->      
                   Tc a                       -- return result of computation

-- side-effect: updates the LIE with an implication constraint to be resolved later 
skolemizeDoWrap env_tvs  sy doAction 
  = do { (skol_tvs, bound_tvs, insts, ty_skol) <- skolemise sy 
       -- create new scoped variable environment
       ; mvs_tys <- mapM (\sk -> newMetaTyVar >>= 
                             \mv -> writeTv mv (EqualTo (TyVar sk)) >> return mv)
                         skol_tvs 
       ; let new_scoped_env = zip bound_tvs mvs_tys 
       -- run computation in extended scoped environment
       ; (res,rhs_insts) <- getLIE $ (extendScopedEnv new_scoped_env (doAction skol_tvs insts ty_skol))
       
       ; zenv_tys <- mapM zonkType (map MetaTv env_tvs) 
       ; let esc_tvs = tvs zenv_tys
       -- The escape check below should be deferrable to the very end. 
       -- The test below is just an early check and could be omitted.  
       ; let bad_tvs = filter (`elem` esc_tvs) skol_tvs
       ; check (null bad_tvs) 
                (vcat [ text "Type is not polymorphic enough"
                      , nest 2 (ppr sy)]) 

       -- Form implication constraint and defer it
       ; deferImpl env_tvs skol_tvs insts rhs_insts
       ; return res
       }

----------------------------------------------------------------------------------------------
-- Equivalence and subsumption decomposition                                                --
----------------------------------------------------------------------------------------------
eqCheck :: Sigma -> Sigma -> Tc () 
-- This is the function called by the type checker 
-- 	(not the unifier)
--
-- eqCheck ty1 ty2: 
--     Decomposes an equality check (ty1 ~ ty2) to simpler checks which are deferred.
--     It is sound to always call deferEq, but we may do some decomposition and eager
--     unification [if we never unify something in the untouchables] to produce more 
--     comprehensive constraint sets. 

eqCheck ty1 ty2
-- do eager unification if one is a variable and not in the untouchables  
  = do { deferred <- unify ty1 ty2
       ; extendLIE deferred }


subsCheck :: Sigma -> Sigma -> Tc () 
-- subsCheck sy1 sy2 
-- checks whether sy1 <= sy2 by converting the subsumption 
-- check to an implication constraint
subsCheck sy1 sy2 
  = do { zsy1 <- zonkType sy1 
       ; zsy2 <- zonkType sy2 
       ; let env_tvs = metaTvs [zsy1,zsy2] 
       ; skolemizeDoWrap env_tvs zsy2 $ 
             \sks insts2 ry2 -> 
                do { (_,insts_rhs) <- getLIE $ instantiate zsy1 >>= \ry1 -> eqCheck ry1 ry2
                   ; deferImpl env_tvs sks insts2 insts_rhs } 
      }
\end{code}