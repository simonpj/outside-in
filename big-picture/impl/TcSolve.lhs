\begin{code}
 
module TcSolve ( TcSolve, runTcSolve, 
                 newTyVarTy, newTyVar, newMetaCoVar, newCoVar, writeMetaCoVar, panicS, debugS, failS, 
                 newFlattenSkolemTy, writeMetaDVar, instPredType, newMetaDVar, 
                 newMetaTyVarTy,
                 lookupClass, lookupFun
               ) where  
 
import BasicTypes 

import TcEnv 
import qualified TcMonad as TcM 


newtype TcSolve a = TcSolve { unTcSolve :: (TcM.Tc a) } 

instance Monad TcSolve where 
  return x            = TcSolve (return x) 
  fail err            = TcSolve (fail err) 
  m >>= k             = TcSolve (unTcSolve m >>= (unTcSolve . k))



failS d  = TcSolve (TcM.failTc d) 
debugS d = TcSolve (TcM.debugTc d) 
panicS d = TcSolve (TcM.panicTc d)


newTyVar :: Name -> TyKind -> TcSolve TyVar
newTyVar n k         = TcSolve (TcM.newTyVar n k) 

newTyVarTy :: TcSolve Type
newTyVarTy           = TcSolve (TcM.newTyVarTy) 

newMetaCoVar :: (Type,Type) -> TcSolve MetaCoVar
newMetaCoVar k       = TcSolve (TcM.newMetaCoVar k) 

newMetaDVar :: Type -> TcSolve MetaDVar 
newMetaDVar k = TcSolve (TcM.newMetaDVar k) 


writeMetaCoVar :: MetaCoVar -> Coercion -> TcSolve ()
writeMetaCoVar cv co = TcSolve (TcM.writeMetaCoVar cv co) 

writeMetaDVar :: MetaDVar -> DTerm -> TcSolve () 
writeMetaDVar dv dtrm = TcSolve (TcM.writeMetaDVar dv dtrm) 


newMetaTyVarTy :: TcSolve Type
newMetaTyVarTy       = TcSolve (TcM.newMetaTyVarTy)

newCoVar :: Name -> (Type,Type) -> TcSolve CoVar
newCoVar n k         = TcSolve (TcM.newCoVar n k)

instPredType :: PredType -> TcSolve (Evidence, Constraint W) 
instPredType pty = TcSolve (TcM.instPredType pty) 


newFlattenSkolemTy :: Type -> TcSolve Type
-- (newFlattenSkolemTy ty) makes a fresh MetaTyVar, *already filled in with ty*,
-- and returns the fresh MetaTyVar (as a type) 
newFlattenSkolemTy ty  = TcSolve $ do { mv <- TcM.newMetaTyVar TyKind
                                    ; TcM.writeMetaTyVar mv ty 
                                    ; return (fromMetaTyVar mv) } 
                         
lookupClass :: ClassName -> TcSolve ClassInfo       
lookupClass cn = TcSolve (TcM.lookupClass cn) 

lookupFun :: FunName -> TcSolve FunInfo
lookupFun fn = TcSolve (TcM.lookupFun fn) 

     

runTcSolve :: TcSolve a -> TcM.Tc a 
runTcSolve  = unTcSolve 
\end{code}