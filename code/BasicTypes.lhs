% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
{-# OPTIONS_GHC -fglasgow-exts #-} 

module BasicTypes where

-- This module defines the basic types used by the type checker
-- Everything defined in here is exported
import Data.IORef

infixr 4 -->     -- The arrow type constructor
infixl 4 `App`   -- Application

-----------------------------------
--      Ubiquitous types        -- 
-----------------------------------

type Name      = String    -- names are very simple
type TyName    = String    -- names for types, such as Bool, Int, List etc 
type ClassName = String    -- names for classes, such as Eq 

-- declarations and constructors 
type Arity = Int 

data Decl = Data TyName [Name] [Ctor]  -- name, arity vars, constructors
          | AnnDef Name Sigma 
          | Def Name [Pattern Name] (Term Name)

data Ctor = Ctor Name Sigma

--------------------------------------------------------------
--      Expressions                                         --
--------------------------------------------------------------
-- Expressions are parameterized by the types of the term variables
-- Parser returns (Term Name)
-- Type-checker returns (Term Id) (see below for Id definition)  
                             
data Term a = Var a                               -- x
            | Con a                               -- C 
            | Lit Int                             -- 3
            | App (Term a) (Term a)               -- e1 e2 
            | Lam (Pattern a) (Term a)                -- \p -> e
            | Let Name (Term a) (Term a)          -- let x = u in e 
            | AnnLet Name Sigma (Term a) (Term a) -- let x :: sigma = u in e 
            | Ann (Term a) Sigma                  -- (e :: sigma) 
            | Case (Term a) [(Pattern a,Term a)]  -- case e of { ... } 


data Id = Id Name Type

atomicTerm :: Term a -> Bool
atomicTerm (Var _) = True
atomicTerm (Lit _) = True
atomicTerm (Con _) = True 
atomicTerm _       = False

-- Patterns                    
data Pattern a = PAny                   -- _ 
               | PVar a                 -- x 
               | PCon a [Pattern a]     -- C x1 x2 
               | PAnn (Pattern a) Sigma -- (x::sigma) 

-- Types 
type Sigma = Type
type Rho   = Type  		  -- Invariant: no foralls on top, no top-level class context 
type Tau   = Type		  -- Invariant: no foralls at all, no top-level class context
type Pi    = Type                 -- Invariant: no foralls on top, but maybe with top-level clas context

data Type  = ForAll [TyVar] [TyConstraint] Pi   -- As you can see, ForAll never binds a MetaTv
	   | Fun Sigma Sigma    	 
	   | TyCon TyName [Sigma] 
	   | TyVar TyVar          -- Either (a) bound by a forall or (b) skolems
           | MetaTv MetaTv        -- Meta type variables

data TyVar = BoundTv String
           | SkolemTv String Uniq -- skolems 

data MetaTv = Meta Uniq TyRef
type Uniq = Int

data TyConstraint = TyC Type Type -- tau1 ~ tau2 



instance Eq MetaTv where
  (Meta u1 _) == (Meta u2 _) = u1 == u2

instance Eq TyVar where
  (BoundTv s1)    == (BoundTv s2)    = s1 == s2
  (SkolemTv _ u1) == (SkolemTv _ u2) = u1 == u2
  _               == _ = False 


instance Ord MetaTv where 
 (Meta u1 _) <= (Meta u2 _) = (u1 <= u2)

instance Ord TyVar where 
 (SkolemTv _ u1) <= (SkolemTv _ u2) = (u1 <= u2) 
 _ <= _ = False 

type TyRef = IORef Bound

-- Information about a unification variable 
data Bound  
  = EqualTo Sigma     -- An exact type
  | None    	      -- Still un-unified variable 

----------------------------------------------------------------------------------------------
-- Shallow type equality                                                                    -- 
-- [ does not include alpha-equivalence, nor reordering of quantifiers ]                    -- 
----------------------------------------------------------------------------------------------

-- Constraints of the type checker
data Constraint 
  = ImplicConstraint {               -- Implication constraints

      tci_env_tvs :: [MetaTv],       -- Environment variables in which skolems (tci_tyvars)
                                     -- must not escape
      tci_tyvars  :: [TyVar], 
      tci_given   :: [Constraint], 
      tci_wanted  :: [Constraint], 

      tci_scoped  :: [MetaTv]        -- a list of variables to be unified *bijectively* 
                                     -- with a subset of tci_tyvars
    }
  | ImplicConstraintNoAsm { 
      tci_env_tvs :: [MetaTv],       -- Environment variables in which skolems (tci_tyvars)
                                     -- must not escape
      tci_tyvars  :: [TyVar], 
      tci_wanted  :: [Constraint], 

      tci_scoped  :: [MetaTv]       -- a list of variables to be unified *bijectively* 
                                    -- with a subset of tci_tyvars
    }
  | EqConstraint {                   -- delayed unification of the form 
				     -- ty1 ~ ty2
	tci_left  :: Type,           -- ty1
	tci_right :: Type            -- ty2
    }




-- Some constructors 
(-->) :: Sigma -> Sigma -> Sigma
arg --> res = Fun arg res

intType, boolType :: Tau
intType  = TyCon "Int" []
boolType = TyCon "Bool" []

type Env = [(TyVar, Tau)]


\end{code}