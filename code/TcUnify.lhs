% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}

module TcUnify( unify, occursCheckErr ) where 

import BasicTypes
import BasicTypesUtils 
import TcMonad

import Text.PrettyPrint.HughesPJ
import Monad ( zipWithM ) 

----------------------------------------------------------------------------------------------
-- A stand-alone unifier for *monomorphic* types                                            --
----------------------------------------------------------------------------------------------

unify :: Sigma -> Sigma -> Tc [Constraint] 
-- unify ty1 ty2 
--   ty1,ty2: types to unify 
--   Constraint   : remaining EqConstraint constraints that could not get unified
--                  e.g. because they map untouchables, or bad unifications

unify (TyVar tv1)  (TyVar tv2)  | tv1 == tv2 = return []
unify (MetaTv tv1) (MetaTv tv2) | tv1 == tv2 = return []
unify (MetaTv tv) ty = unifyVar tv ty
unify ty (MetaTv tv) = unifyVar tv ty
unify (Fun arg1 res1) (Fun arg2 res2)
  = do { i1 <- unify arg1 arg2
       ; i2 <- unify res1 res2
       ; return (i1++i2) 
       }
unify (TyCon tc1 tys1) (TyCon tc2 tys2) 
  | tc1 == tc2 
  = zipWithM unify tys1 tys2 >>= (return.concat)
unify ty1 ty2 = return [EqConstraint ty1 ty2] 


-----------------------------------------
unifyVar :: MetaTv -> Type -> Tc [Constraint]
unifyVar tv1 ty2  -- Check whether tv1 is bound
  = do { b1 <- readTv tv1   
       ; case b1 of
           EqualTo ty1 -> unify ty1 ty2
           None        -> unifyUnboundVar tv1 ty2 }

unifyUnboundVar :: MetaTv -> Type -> Tc [Constraint]
-- Precondition: tv1 is not bound
unifyUnboundVar tv1 ty2@(MetaTv tv2)
  = do { -- We know that tv1 /= tv2 (else the 
         -- top case in unify would catch it)
         b2 <- readTv tv2
       ; untch <- getUntouchables 
       ; case b2 of
           EqualTo ty2' -> unify (MetaTv tv1) ty2'
           None         -> 
              do { if (not $ tv1 `elem` untch) 
                   then writeTv tv1 (EqualTo ty2) >> return [] 
                   else if (not $ tv2 `elem` untch) 
                        then writeTv tv2 (EqualTo (MetaTv tv1)) >> return []
                        else return [EqConstraint (MetaTv tv1) ty2]
                 }
       }
 
unifyUnboundVar tv1 ty2
  = do { zty2 <- zonkType ty2 
       ; untch <- getUntouchables 
       ; let tvs2 = getMetaTyVars [zty2]
       ; if tv1 `elem` tvs2 then
            occursCheckErr tv1 ty2
         else do { if (not $ tv1 `elem` untch) then writeTv tv1 (EqualTo ty2) >> return []
                   else return [EqConstraint (MetaTv tv1) ty2] 
                 }
       }

occursCheckErr :: MetaTv -> Tau -> Tc a
-- Raise an occurs-check error
occursCheckErr tv ty
  = failTc (text "Occurs check for" <+> quotes (ppr tv) <+> 
            text "in:" <+> ppr ty)


\end{code}