% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
{-# OPTIONS_GHC -fglasgow-exts #-} 

module BasicTypesUtils where 

-- This module defines various utilities on BasicTypes, 
-- such as substitutions, free variable collection, pretty 
-- printing. 

import Text.PrettyPrint.HughesPJ 
import Maybe ( fromMaybe ) 

import BasicTypes

tyVarName :: TyVar -> String
tyVarName (BoundTv n)    = n
tyVarName (SkolemTv n _) = n

-- Replace the specified quantified type variables by 
-- given meta-type variables. In the case of meta-variable
-- we do not perform any substitution, because of the invariant
-- that no meta-variable may contain any quantified variable. 


substTy :: Env -> Type -> Type
substTy env (Fun arg res)   = Fun (substTy env arg) (substTy env res)
substTy env (TyVar n)       = fromMaybe (TyVar n) (lookup n env)
substTy _   (MetaTv tv)     = MetaTv tv   
substTy env (TyCon tc tys)  = TyCon tc (map (substTy env) tys)
substTy env (ForAll ns constrs tau) 
  = ForAll ns (substConstr (substTy env') constrs) (substTy env' tau)
  where env' = [(n,ty') | (n,ty') <- env, not (n `elem` ns)]


substMetaTy :: [(MetaTv,Type)] -> Type -> Type
substMetaTy env (Fun arg res)   = Fun (substMetaTy env arg) (substMetaTy env res)
substMetaTy env (TyVar n)       = TyVar n
substMetaTy env (MetaTv tv)     = fromMaybe (MetaTv tv) (lookup tv env) 
substMetaTy env (TyCon tc tys)  = TyCon tc (map (substMetaTy env) tys)
substMetaTy env (ForAll ns constrs tau) = ForAll ns (substConstr (substMetaTy env) constrs) (substMetaTy env tau)


substConstr :: (Type -> Type) -> [TyConstraint] -> [TyConstraint] 
substConstr tyFun constrs 
 = map substOneConstr constrs
 where substOneConstr (TyC ty1 ty2) = TyC (tyFun ty1) (tyFun ty2) 


-- split a monotype to its components 
splitCType :: Rho -> ([Sigma],Maybe (Name,[Sigma])) 
splitCType (Fun t1 t2) = (t1:t2args,x) 
  where (t2args,x) = splitCType t2
splitCType (TyCon n taus) = ([],Just (n,taus)) 
splitCType (TyVar _)      = ([],Nothing)



-- return a type checker instance constraint from a syntactic type constraint 
tyConstrToConstr :: TyConstraint -> Constraint 
tyConstrToConstr (TyC ty1 ty2) = EqConstraint ty1 ty2 


isTyVar :: Sigma -> Bool
isTyVar (TyVar _) = True 
isTyVar _ = False 

-----------------------------------
--      Pretty printing class   -- 
-----------------------------------

class Outputable a where
  ppr :: a -> Doc

docToString :: Doc -> String
docToString = render

dcolon, dot :: Doc
dcolon = text "::"
dot    = char '.'


-- pretty print your terms 
instance Outputable a => Outputable (Term a) where
   ppr (Var n)       = ppr n
   ppr (Con n)       = ppr n 
   ppr (Lit i)       = int i
   ppr (App e1 e2)   = pprApp (App e1 e2)
   
   ppr (Lam p t)     = sep [char '\\' <> ppr p <+> text "->", ppr t] 
   ppr (Let v rhs b) = vcat [text "let" <+> (pprName v <+> equals <+> ppr rhs),
                             text "in" <+> ppr b]
   ppr (AnnLet v ty rhs b) = vcat [ text "let" <+> vcat [ pprName v <+> text "::" <+> ppr ty
                                                        , pprName v <+> equals <+> ppr rhs] 
                                  , text "in" <+> ppr b]

   ppr (Ann e sigma) = pprParendTerm e <+> dcolon <+> pprParendType sigma
   ppr (Case e alts) = vcat[ hsep [text "case", ppr e, text "of"]
                           , vcat (map (\(p,t) -> nest 2 $ hsep [ppr p, text "->", ppr t]) alts)]

instance Outputable a => Outputable (Pattern a) where 
   ppr (PAny)      = text "_" 
   ppr (PVar n)    = ppr n 
--   ppr (PCon n []) = ppr n 
   ppr (PCon n plist) = parens $ hsep [ ppr n, rest ]
      where rest = foldr (\p r -> hsep[ppr p,r]) empty plist 
   ppr (PAnn p tau) = parens $ ppr p <> dcolon <> ppr tau

instance Outputable Name where 
  ppr = text
instance Outputable Id where 
  ppr (Id n ty) = parens $ (pprName n <+> text ":" <+> ppr ty) 

pprParendTerm :: Outputable a => Term a -> Doc
pprParendTerm e | atomicTerm e = ppr e
                | otherwise    = parens (ppr e)

pprApp :: Outputable a => Term a -> Doc
pprApp e = go e []
  where
    go (App e1 e2) es = go e1 (e2:es)
    go e' es           = pprParendTerm e' <+> sep (map pprParendTerm es)
pprName :: Name -> Doc
pprName n = text n

pprNoType :: Id -> Doc 
pprNoType (Id x ty) = text x 

-------------- Pretty-printing types ---------------------

instance Outputable Type where
    ppr ty = pprType topPrec ty

instance Outputable MetaTv where
    ppr (Meta u _) = text "$" <> int u

instance Outputable TyVar where
    ppr (BoundTv n)    = text n
    ppr (SkolemTv n u) = text n <> int u


type Precedence = Int
topPrec, arrPrec, tcPrec, atomicPrec :: Precedence
topPrec    = 0  -- Top-level precedence
arrPrec    = 1  -- Precedence of (a->b)
tcPrec     = 2  -- Precedence of (T a b)
atomicPrec = 3  -- Precedence of t

precType :: Type -> Precedence
precType (ForAll _ _ _)  = topPrec
precType (Fun _ _)     = arrPrec
precType (TyCon _ [])  = atomicPrec 
precType (TyCon _ _)   = tcPrec 
precType _             = atomicPrec   

pprParendType :: Type -> Doc
pprParendType ty = pprType tcPrec ty


pprType :: Precedence -> Type -> Doc
-- Print with parens if precedence arg > precedence of type itself
pprType p ty | p >= precType ty = parens (ppr_type ty)
             | otherwise        = ppr_type ty

ppr_type :: Type -> Doc         -- No parens
ppr_type (ForAll ns constrs ty) 
  = sep [text "forall" <+> 
           hsep (map ppr ns) <> dot, 
         ppr constrs, 
         ppr ty]
ppr_type (Fun arg res)  = sep [pprType arrPrec arg <+> arrow_sym, 
                               pprType (arrPrec-1) res]
    where arrow_sym = text "->"  
ppr_type (TyCon c tys)  = pprName c <+> foldr (\ty r -> hsep[pprType tcPrec ty,r]) empty tys
ppr_type (TyVar n)      = ppr n
ppr_type (MetaTv tv)    = ppr tv


instance Outputable Ctor where 
  ppr (Ctor n sigma) = sep [pprName n <+> text "::" <+> ppr sigma] 

instance Outputable Decl where 
  ppr (Data n vars ctrs) = 
      hsep [text "data", pprName n, 
           foldr (\v r -> hsep[pprName v, r]) empty vars, 
           text "where", 
           vcat (map (nest 2.ppr) ctrs)]
  ppr (AnnDef n sigma) = 
      sep [pprName n <+> text "::" <+> ppr sigma]
  ppr (Def n plist def) = 
      hsep [pprName n <+> 
             (foldr (\p r -> hsep[ppr p,r]) empty plist) <+> text "=", 
            ppr def] 

instance Outputable [Decl] where 
  ppr decls = vcat (map ppr decls) 

instance Outputable TyConstraint where 
  ppr (TyC ty1 ty2) = ppr ty1 <+> text "~" <+> ppr ty2

instance Outputable [TyConstraint] where 
  ppr []     = empty 
  ppr [h]    = sep [ppr h, text "=>"] 
  ppr (h:hs) = sep [ppr h <> text ",", ppr hs] 

instance Outputable Constraint where 
  ppr (ImplicConstraint envs []  [] [] _) = empty
  ppr (ImplicConstraint envs []  [] ws _) = pprConstraints ws 
  ppr (ImplicConstraint envs sks [] ws _) = hsep [ parens (hsep (map ppr envs))
                                                 , text "|-"
                                                 , brackets (hsep $ map ppr sks)
                                                 , braces (pprConstraints ws) ]

  ppr (ImplicConstraint envs sks gs ws _) = hsep [ parens (hsep (map ppr envs))
                                                 , text "|-"
                                                 , brackets (hsep $ map ppr sks)
                                                 , braces (pprConstraints gs)
                                                 , text "=>"
                                                 , braces (pprConstraints ws) ]
  ppr (ImplicConstraintNoAsm envs vrs ws exs) = ppr (ImplicConstraint envs vrs [] ws exs) 
  ppr (EqConstraint tyl tyr) 
      = ppr tyl <+> text "~" <+> ppr tyr


pprConstraints = vcat.(map ppr) 

-- debug utils 
disjointFrom :: Eq a => [a] -> [a] -> Bool 
disjointFrom xs ys = 
  (all (\x -> not $ x `elem` ys) xs) && 
  (all (\x -> not $ x `elem` xs) ys)


\end{code}
