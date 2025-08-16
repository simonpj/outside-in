% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
-- #include "Macros.h"
-- #define DEBUG 

module TcSimplifyTypes where  

import BasicTypes
import BasicTypesUtils 
import TcMonad

import TcDecompose 

import Text.PrettyPrint.HughesPJ
import List( (\\), nub, partition, intersect )
import Monad ( zipWithM_, foldM, zipWithM )
import Data.IORef 


import TcUnify

import qualified Data.Map as M


----------------------------------------------------------------------------------------------
-- The Simplifier data structures 
----------------------------------------------------------------------------------------------


-- A small substitution API 
data TcTyVar =  M { unM :: MetaTv } | SK { unSK :: TyVar } 
type Substitution = [(TcTyVar, Type)] 

instance Eq TcTyVar where 
 (M mv)  == (M mv')  = (mv == mv') 
 (SK sv) == (SK sv') = (sv == sv') 
 _ == _              = False 

instance Ord TcTyVar where 
 (M mv)  < (SK sv)  = True
 (M mv)  < (M mv')  = mv < mv' 
 (SK sv) < (M mv)   = False 
 (SK sv) < (SK sv') = sv < sv' 


instance Outputable TcTyVar where 
 ppr (M mv)  = ppr mv 
 ppr (SK tv) = ppr tv 

tyFromTcTyVar :: TcTyVar -> Type 
tyFromTcTyVar (SK sk) = TyVar sk
tyFromTcTyVar (M tv)  = MetaTv tv 

domain :: Substitution -> [TcTyVar]  
domain = map fst
range  = map snd 

isMeta :: TcTyVar -> Bool 
isMeta (M _) = True 
isMeta _     = False 

isSkolem :: TcTyVar -> Bool 
isSkolem (SK _) = True 
isSkolem _      = False 

emptySubst :: Substitution
emptySubst = [] 

unitSubst  :: TcTyVar -> Type -> Substitution 
unitSubst tv ty = [(tv,ty)] 

applySubst :: Substitution -> Type -> Type 
applySubst subs ty 
 = let (sk_subs,mv_subs) = partition (isSkolem.fst) subs 
   in substTy (map (\(SK s,sty) -> (s, sty)) sk_subs) $ 
          substMetaTy (map (\(M m,mty) -> (m, mty)) mv_subs) ty 


extendSubst :: (TcTyVar, Type) -> Substitution -> Substitution
-- extendSubs (x,ty) subs
-- precondition: x,fv(ty) # dom(subs) 
extendSubst (SK skv, ty) subs 
  = (SK skv, ty):(map (\(y,ty0) -> (y,substTy [(skv,ty)] ty0)) subs) 
extendSubst (M mv, ty) subs 
  = (M mv, ty):(map (\(y,ty0) -> (y, substMetaTy [(mv,ty)] ty0)) subs)



----------------------------------------------------------------------------------------------
-- Canonical Constraints
-- Used *just during solving*
-- Just like the BasicTypes.Constraint datatype with extra invariants

data CConstraint     -- Invariant: a CConstraint must be zonked 
     	             -- Invariant: cinst_vrs are the free variables of the CConstraint
  = CImplicConstraint {                    -- Implication constraints

      cimpl_env_tvs :: [MetaTv],     -- Free in the environment; must not
      		       		     -- be unified with any of the skolems

      cimpl_tyvars  :: [TyVar],      -- Skolems
      cimpl_given   :: CConstraints, 

      cimpl_wanted  :: CConstraints, -- Wanteds

      cinst_vrs     :: [TcTyVar], 

      cinst_scoped  :: [MetaTv]      -- Existentially bound scoped variables
    }

  | CImplicConstraintNoAsm {               -- Implication constraints with no assumptions

      cimpl_env_tvs :: [MetaTv],     -- Free in the environment; must not
      		       		     -- be unified with any of the skolems

      cimpl_tyvars  :: [TyVar],      -- Skolems

      cimpl_wanted  :: CConstraints, -- Wanteds

      cinst_vrs     :: [TcTyVar], 
   
      cinst_scoped  :: [MetaTv]      -- existentially bound scoped variables 
    }

  | CEqConstraint { 		-- Of form: tv ~ ty
      ceq_tv :: TcTyVar,    -- *Never* of the form (S sk ~ MetaTv tv) 
      ceq_ty :: Type,       -- i.e. always (M mv, TyVar sk)
      cinst_vrs  :: [TcTyVar]       
    }

type CConstraints = [CConstraint]  

data SimplifierError = SE Doc Constraint 


------------------------------------------------------------------------------------------------
-- Interface of the simplifier monad to the Tc monad 
------------------------------------------------------------------------------------------------
simplifyFail :: SimplifierError -> Tc a 
simplifyFail (SE msg constr) 
    = failTc $ vcat [ text "Failed to simplify:" <+> ppr constr
                    , nest 2 msg] 


simplifyTc :: Either SimplifierError a -> Tc a 
simplifyTc m 
  = case m of 
      Left errinfo -> simplifyFail errinfo
      Right x -> return x 


eqCheckSubst :: Substitution -> Tc [Constraint] 
eqCheckSubst subst 
  = mapM (\(tv,ty) -> unify (tyFromTcTyVar tv) ty) subst >>= (return . concat)


\end{code}