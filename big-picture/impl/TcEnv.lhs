\begin{code}
module TcEnv where 

import BasicTypes

import qualified Data.Map as Map
import Text.PrettyPrint.HughesPJ
import Data.IORef

-- class instance declarations
data Instance 
 = Instance { is_tvs  :: [TyVar]      -- ty vars 
            , is_ctx  :: [PredType]  
            , is_dfun :: DVar         -- dictionary name that goes in the typing environment 
            , is_cls  :: ClassName    -- the class 
            , is_tys  :: [Type]       -- argument types
            } -- is_dfun :: forall is_tvs. is_ctx => is_cls is_tys 

instance Eq Instance where 
 i1 == i2 = (is_dfun i1 == is_dfun i2)

-- function instance declarations 
data FInstance 
 = FInstance { fis_tvs    :: [TyVar] 
             , fis_name   :: CoVar     -- the identity of the coercion 
             , fis_fun    :: FunName  
             , fis_tyargs :: [Type]
             , fis_result :: Type 
             } -- fis_name : forall fis_tvs. fis_fun fis_tyargs ~ fis_result 
instance Eq FInstance where 
 f1 == f2 = (fis_name f1 == fis_name f2) 

data ClassInfo = ClassInfo { ci_class :: Class,    ci_insts :: [Instance] } 
data FunInfo   = FunInfo   { fi_fun   :: Function, fi_insts :: [FInstance] } 

data TcEnv 
  = TcEnv { uniqs        :: IORef Uniq,                   -- Unique name supply
            var_env      :: Map.Map VarName Id,           -- Term variables and constructors
            types_env    :: Map.Map TyName Arity,         -- Declared types and arities  

            class_env    :: Map.Map ClassName ClassInfo,  -- Declared classes and instances
            fun_env      :: Map.Map FunName FunInfo,      -- Declared families and instances 

            wanteds      :: IORef (Constraint W),         -- Wanted constraints 

            ty_var_env   :: Map.Map HsBoundTv TcTyVar,    -- Maps source to core variables
            untouchables :: [MetaTyVar] 
          }

type ErrMsg = Doc


createEnv = do { ref <- newIORef 0 
               ; w_ref <- newIORef CTrue
               ; let env = TcEnv { uniqs        = ref 
                                 , var_env      = Map.empty 
                                 , types_env    = Map.empty 
                                 , class_env    = Map.empty 
                                 , fun_env      = Map.empty 
                                 , wanteds      = w_ref
                                 , ty_var_env   = Map.empty 
                                 , untouchables = [] }
               ; return env 
               }
                                             





\end{code}
