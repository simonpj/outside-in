\begin{code}
{-# OPTIONS_GHC -fglasgow-exts #-} 

module BasicTypes where
import Data.IORef

infixr 4 -->     -- arrow type constructor
infixl 4 `App`   -- application




-- **************************************************
--                                                  *
--              Type syntax                         *
--                                                  *
-- **************************************************

type Name      = String    -- Names are very simple

type VarName   = String    -- Names for variables and data constructors
type TyName    = String    -- Names for type constructors 
type FunName   = String    -- Names for type functions 
type ClassName = String    -- Names for classes, such as Eq 

type Arity = [HsBoundTv]  -- Arity is just a list of names 

data Class    = Class { className :: ClassName, classArity :: Arity } 
data Function = Function { funName :: FunName,  funArity   :: Arity } 

instance Eq Function where 
  f1 == f2 = funName f1 == funName f2 
instance Eq Class where 
  c1 == c2 = className c1 == className c2
instance Ord Class where 
  c1 <  c2 = className c1 < className c2 
instance Ord Function where 
  f1 < f2  = funName f1 < funName f2 

data Decl = Data TyName Arity [Ctor]                       -- Name, arity, constructors
          | FunDecl Function                               -- Type family declaration
          | FunInstance FunName [HsType] HsType            -- Type family instance
          | ClassDecl Class                                -- Class declaration
          | ClassInstance [HsPredType] ClassName [HsType]  -- Instance declaration
          | AnnDef VarName HsType                          -- Top level type signature
          | Def VarName [Pattern VarName] (Term VarName)   -- Un-annotated bindings 
                -- We allow a) AnnDef alone (no defn)
                --          b) Def alone (infer type)
                --          c) Both (check type)

data Ctor = Ctor Name HsType 

--------------------------------------------------------------
--      Expressions                                         --
--------------------------------------------------------------
-- Expressions parameterized by the types of the term variables
-- Parser returns (Term Name)
-- Type-checker returns (Term Id) (see below for Id definition)  
                             
data Term a = Var a                               -- x
            | Con a                               -- C 
            | Lit Int                             -- 3
            | App (Term a) (Term a)               -- e1 e2 
            | Lam (Pattern a) (Term a)            -- \p -> e
            | Let a (Term a) (Term a)             -- Monomorphic let: let x = u in e 
            | AnnLet a HsType (Term a) (Term a)   -- let x :: sigma = u in e 
            | Ann (Term a) HsType                 -- (e :: sigma) 
            | Case (Term a) [(Pattern a,Term a)]  -- case e of { ... } 
            | Wrap TWrap (Term a)

-- Introduction & elimination wrappers 
data TWrap = WpTyLam TyVar TWrap       -- /\a.E 
           | WpEvLam EvidenceVar TWrap -- \(x:D sigmas) -> E or \(c: t1 ~ t2) -> E 
           | AWrap AWrap               -- Elimination wrapper
           -- WpRef (IORef TWrap)      -- We don't need WpRefs unless we do MLF unification

-- Elimination only wrappers 
data AWrap = WpTyApp AWrap Type     -- E ty 
           | WpEvApp AWrap Evidence -- E dictexpr or E coercion 
           | WpCast AWrap Coercion  -- E `cast` coercion
           | Hole                   -- <.>

-- Dictionary expressions
data DTerm = DMeta MetaDVar          -- Dictionary metavariable
           | DVar  DVar              -- Variable
           | DEvApp DTerm Evidence   -- Application
           | DTyApp DTerm Type       -- Type application 
           | DCoerce DTerm Coercion  -- Coercions of dictionaries
                                     -- Later: superclass selectors and more 

data TyKind = TyKind      -- Kind *; later add *->* etc

-- Uniq ids 
data UId kind  = UId { uid :: Uniq, uidName :: Name, uidKind :: kind } 
type Uniq = Int
instance Eq  (UId kind) where id1 == id2 = uid id1 == uid id2 
instance Ord (UId kind) where id1 < id2  = uid id1 < uid id2 

type Id      = UId Type         -- Terms and constructor ids 
type DVar    = UId Type         -- Dictionary variables or functions (Hence Type and not simply PredType)

type TyVar   = UId TyKind       -- Type variable 
type CoVar   = UId (Type,Type)  -- Coercion variable of kind tyleft ~ tyright

-- A "Meta id cts" variable has identity id, and contents cts
-- It "stands for" its contents; zonking replaces the Meta variable by the contents
data Meta id cts = Meta id (IORef (Bound cts))

type MetaDVar   = Meta DVar DTerm     -- Meta dictionary variables
type MetaCoVar  = Meta CoVar Coercion -- Meta coercion variables 
type MetaTyVar  = Meta TyVar Type     -- Meta type variables 

data Bound cnt  = Empty | EqualTo cnt 
instance Eq u => Eq (Meta u cnt) where 
  (Meta x1 _) == (Meta x2 _) = x1 == x2 
instance Ord u => Ord (Meta u cnt) where 
  (Meta x1 _) <  (Meta x2 _) = x1 < x2 

-- Evidence variables and evidence 
data EvidenceVar = EvCoVar CoVar | EvDictVar DVar 
data Evidence    = EvCo Coercion | EvDict DTerm 


data TcTyVar = RigidTyVar TyVar      -- Rigid (skolem) type variable 
             | RigidCoVar CoVar      -- Rigid (skolem) coercion variable
             | MetaTyVar MetaTyVar   -- Unification type variable
             | MetaCoVar MetaCoVar   -- Unification coercion variable 

instance Ord TcTyVar where 
  (RigidTyVar tv1) < (RigidTyVar tv2) = uid tv1 < uid tv2 
  (RigidCoVar cv1) < (RigidCoVar cv2) = uid cv1 < uid cv2 
  (MetaCoVar (Meta cv1 _)) < (MetaCoVar (Meta cv2 _)) = uid cv1 < uid cv2 
  (MetaTyVar (Meta tv1 _)) < (MetaTyVar (Meta tv2 _)) = uid tv1 < uid tv2 
  (MetaTyVar _) < (RigidTyVar _) = True
  _ < _  = False 


-- Lift variables to types 
fromRigidTyVar :: TyVar -> Type 
fromRigidTyVar = TcTyVar . RigidTyVar 
fromRigidCoVar :: CoVar -> Coercion 
fromRigidCoVar = TcTyVar . RigidCoVar 
fromMetaTyVar :: MetaTyVar -> Type 
fromMetaTyVar  = TcTyVar . MetaTyVar 
fromMetaCoVar :: MetaCoVar -> Type 
fromMetaCoVar  = TcTyVar . MetaCoVar 

fromMetaDVar :: MetaDVar -> DTerm 
fromMetaDVar dv = DMeta dv 


instance Eq TcTyVar where 
 (RigidTyVar tv1) == (RigidTyVar tv2) = tv1 == tv2 
 (RigidCoVar cv1) == (RigidCoVar cv2) = cv1 == cv2 
 (MetaTyVar mv1)  == (MetaTyVar mv2)  = mv1 == mv2 
 (MetaCoVar mv1)  == (MetaCoVar mv2)  = mv1 == mv2 
 _                == _             = False 


atomicTerm :: Term a -> Bool
atomicTerm (Var _) = True
atomicTerm (Lit _) = True
atomicTerm (Con _) = True 
atomicTerm _       = False

-- Patterns                    
data Pattern a = PAny   -- _ 
               | PVar a -- x 
               | PCon a [TyVar] [EvidenceVar] [Pattern a]     
                    -- C as binds x1 x2 ... 
                    -- Note: "as" and "binds" are absent from source -- 
                    -- They appear only in the translated syntax
               | PAnn a HsType -- (x::sigma) 

-- **************************************************
--                                                  *
--              Type syntax                         *
--                                                  *
-- **************************************************

-- TyCo is short for "Type or Coercion"
--   TyCo b o -- b are binding occurrences
--            -- o are occurences 
data TyCo b o
  = ForAll [b] (TyCo b o)		-- Invariant: inner TyCo not a forall
  | Fun (TyCo b o) (TyCo b o) 
  | TyFun FunName [TyCo b o] 
  | TyCon TyName [TyCo b o]  
  | TcTyVar o    
  | PredTy (PredTyCo b o)
  | CoOp CoercionOp (TyCo b o)
  | Compose (TyCo b o) (TyCo b o)
  | CoTyApp (TyCo b o) [TyCo b o]

-- Type classes and predicates 
data PredTyCo b o = ClassPred ClassName [TyCo b o] 
                  | EqPred (TyCo b o) (TyCo b o)

data CoercionOp     -- Unary coercion combinator 
  = Sym             -- sym g 
  | FunArg          -- arg g 
  | FunRes          -- res g 
  | Proj Int        -- proj i 

-- Source types 
type HsBoundTv  = Name                 
type HsType     = TyCo HsBoundTv HsBoundTv     -- Source types 
type HsPredType = PredTyCo HsBoundTv HsBoundTv -- Source pred. types

-- Core types 
type Type     = TyCo     TyVar TcTyVar  -- After kind checking we know the kinds of bound variables
type PredType = PredTyCo TyVar TcTyVar  -- so they become TcTyVars from HsBoundTv
type Sigma = Type
type Rho   = Type    -- No foralls on top, no top-level class context 
type Tau   = Type    -- No foralls at all, no top-level class context
type Pi    = Type    -- No foralls on top, but maybe with top-level class / equality context

-- Coercions
type Coercion  = Type 

isTcTyVar (TcTyVar _) = True 
isTcTyVar _ = False 

-- Source expressions 
type HsTerm = Term Name 


-- Shallow type equality [no alpha-conversion, no looking inside MetaTyVars]
instance Eq PredType where 
 (ClassPred c1 [ty1]) == (ClassPred c2 [ty2]) = (c1 == c2) && (ty1 == ty2) 
 (EqPred ty1 ty2)     == (EqPred ty3 ty4)     = (ty1 == ty3) && (ty2 == ty4) 
 _               == _ = False 

instance Eq Sigma where 
 (Fun ty1 ty2)     == (Fun sy1 sy2)     = (ty1 == sy1) && (ty2 == sy2) 
 (TyFun f1 tys1)   == (TyFun f2 tys2)   = (f1 == f2) && (tys1 == tys2)
 (TyCon n1 tys1)   == (TyCon n2 tys2)   = (n1 == n2) && (tys1 == tys2) 
 (TcTyVar v1)      == (TcTyVar v2)      = (v1 == v2) 
 (ForAll vrs1 ty1) == (ForAll vrs2 ty2) = (vrs1 == vrs2) && (ty1 == ty2) 
 (PredTy pty1)     == (PredTy pty2)     = (pty1 == pty2) 
 _                 == _                 = False



-- **************************************************
--                                                  *
--              Constraint syntax                   *
--                                                  *
-- **************************************************

data Implication given wanted
  = Implication { 
      tci_env_tvs   :: [MetaTyVar], -- environment variables ALL Meta's 

      tci_tyvars    :: [TyVar],     -- introduced skolems 
      tci_given     :: given, 
      tci_wanted    :: wanted,    
      tci_scoped    :: [MetaTyVar]  -- List of scoped variables to be unified 
                                    -- bijectively to a subset of tci_tyvars
				    -- Note [Scoped pattern variables]
    }

{- Note [Scoped pattern variables]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
   data T where K :: forall a,b. a -> b -> T

   ...(case x of K (p::c) (q::d) -> ...)...

We create fresh MetaTvs for c,d, and later check that they are
bound bijectively to the skolems we created for a,b.  So the
implication constraint looks like
	    tci_tyvars = {a',b'}  -- Skolem tvs created from a,b
	    tc_scoped  = {c',d'}  -- Meta tvs created from c,d
-}

-- Constraints, given or wanted 
data G 
data W 
data MaybeWanted gw var term where 
  IsWanted :: Meta var term -> MaybeWanted W var term
  	   -- Invariant: the Meta is always empty
  IsGiven  :: term -> MaybeWanted G var term

-- f index shows if we are given or wanted 
data Constraint f where  
  CTrue :: Constraint f 
  CAnd  :: Constraint f -> Constraint f -> Constraint f 
  CDict { 
      -- Invariant: if IsWanted then MetaDVar -> Empty
      tc_name      :: MaybeWanted f DVar DTerm, 
      tc_classname :: ClassName,
      tc_tyargs    :: [Type] 
    } :: Constraint f 

  CEq { 
      -- invariant: if IsWanted then MetaCoVar -> Empty
      tc_coercion :: MaybeWanted f CoVar Coercion,
      tc_left     :: Type, -- tci_left ~ tci_right 
      tc_right    :: Type                   
    } :: Constraint f 

  CImpl { 
      tc_impl :: Implication (Constraint G) (Constraint W),
      tc_is_simple :: Bool        -- tc_is_simple == True  ==> tci_given tc_impl = [] 
                                  -- tc_is_simple == False ==> UNTOUCHABLE(tci_env_tvs) 
    } :: Constraint W  -- implications always wanted 


type QConstraint f = Constraint f
     -- Used for constraints we can quantify over; 
     -- i.e. no CImpls at all 
     -- Not statically guaranteed, but useful for documentation

type PConstraint f = Constraint f
     -- Proper implication constraints; ie CImpl { is_simple = True }, 
     --        		   		plus CTrue, CAnd of course

-- Some constructors 
(-->) :: TyCo b o -> TyCo b o -> TyCo b o 
arg --> res = Fun arg res

intType :: Tau
intType  = TyCon "Int" []

-- Internal names 
internalDictName     = "_d" 
internalCoName       = "_c"

internalMetaDictName = "_$d"
internalMetaCoName   = "_$c" 
internalMetaTyName   = "$" 



-- Smart constructors for coercions and wrappers 
-----------------------------------------------------

fromMaybeWantedCo :: MaybeWanted f CoVar Coercion -> Coercion 
fromMaybeWantedCo (IsWanted cv) = fromMetaCoVar cv
fromMaybeWantedCo (IsGiven co ) = co 

fromMaybeWantedDict :: MaybeWanted f DVar DTerm -> DTerm 
fromMaybeWantedDict (IsWanted dv) = fromMetaDVar dv 
fromMaybeWantedDict (IsGiven dict) = dict 

-- Optimized coercions for identity
data ICoercion = IdCoercion Type | ACoercion Coercion  

isym :: ICoercion -> ICoercion 
isym (IdCoercion ty) = IdCoercion ty 
isym (ACoercion co ) = ACoercion (CoOp Sym co) 

sym :: Coercion -> Coercion 
sym = CoOp Sym 

comp :: Coercion -> Coercion -> Coercion 
comp = Compose 

icomp :: ICoercion -> ICoercion -> ICoercion 
icomp (IdCoercion ty1) co2 = co2 
icomp co1 (IdCoercion co2) = co1 
icomp (ACoercion co1) (ACoercion co2) = ACoercion (comp co1 co2)


proj :: Coercion -> Int -> Coercion 
proj co i = CoOp (Proj i) co

funarg :: Coercion -> Coercion
funarg  = CoOp FunArg

funres :: Coercion -> Coercion 
funres = CoOp FunRes 

fromICoercion :: ICoercion -> Coercion 
fromICoercion (IdCoercion ty) = ty 
fromICoercion (ACoercion co)  = co 

isIdCo (IdCoercion ty) = True 
isIdCo _ = False 

iFun :: ICoercion -> ICoercion -> ICoercion 
iFun (IdCoercion ty1) (IdCoercion ty2) = IdCoercion (Fun ty1 ty2) 
iFun ico1 ico2 = ACoercion (Fun (fromICoercion ico1) (fromICoercion ico2)) 

iTyCon :: TyName -> [ICoercion] -> ICoercion 
iTyCon tn icos 
  | all isIdCo icos = IdCoercion (TyCon tn (map fromICoercion icos))
  | otherwise       = ACoercion (TyCon tn (map fromICoercion icos)) 

iTyFun :: FunName -> [ICoercion] -> ICoercion 
iTyFun fn icos 
  | all isIdCo icos = IdCoercion (TyFun fn (map fromICoercion icos))
  | otherwise       = ACoercion (TyFun fn (map fromICoercion icos))

iClassPred :: ClassName -> [ICoercion] -> ICoercion 
iClassPred cn icos 
  | all isIdCo icos = IdCoercion (PredTy (ClassPred cn (map fromICoercion icos))) 
  | otherwise       = ACoercion (PredTy (ClassPred cn (map fromICoercion icos)))


mkWpCast w (IdCoercion _) = w 
mkWpCast w (ACoercion co) = WpCast w co 

mkWrap (AWrap Hole) t = t 
mkWrap w t = Wrap w t 

cast_by :: Term a -> ICoercion -> Term a 
cast_by t (IdCoercion _) = t 
cast_by t (ACoercion c)  = Wrap (AWrap (Hole `WpCast` c)) t 

dcast_by :: DTerm -> ICoercion -> DTerm
dcast_by d (IdCoercion _) = d 
dcast_by d (ACoercion c)  = DCoerce d c

inst_by :: Term a -> AWrap -> Term a 
inst_by t Hole =  t
inst_by t w    = Wrap (AWrap w) t 


-- Smart CAnd constructor so that we never have to normalize 
mkCAnd CTrue c2 = c2 
mkCAnd c1 CTrue = c1 
mkCAnd c1 c2    = CAnd c1 c2






\end{code}