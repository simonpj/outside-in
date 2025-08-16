\begin{code}
{-# OPTIONS_GHC -fglasgow-exts #-} 

module BasicTypesUtils where 
-- Utilities on BasicTypes

import Text.PrettyPrint.HughesPJ 
import Maybe ( fromMaybe ) 

import BasicTypes

import Data.List ( (\\) )  
 
----------------------------------------------------------------------------------------------
-- A small (pure) substitution API 
----------------------------------------------------------------------------------------------

type Substitution = [(TcTyVar, Type)] 

domain :: Substitution -> [TcTyVar]  
domain = map fst
range  = map snd 

emptySubst :: Substitution
emptySubst = [] 

unitSubst  :: TcTyVar -> Type -> Substitution
unitSubst tv ty = [(tv,ty)] 

-- Substitution 
applySubst :: Substitution -> Type -> Type 
applySubst subst (Fun arg res)     = Fun (applySubst subst arg) (applySubst subst res) 
applySubst subst (TcTyVar tv)      = fromMaybe (TcTyVar tv) (lookup tv subst)
applySubst subst (TyCon tc tys)    = TyCon tc (applySubstMany subst tys)
applySubst subst (TyFun fn tys)    = TyFun fn (applySubstMany subst tys)
applySubst subst (ForAll qvrs tau) = ForAll qvrs (applySubst subst tau)
-- Note [Barendregt convention] 
applySubst subst (PredTy pty)      = PredTy (applySubstP subst pty) 
applySubst subst (CoOp comb co)    = CoOp comb (applySubst subst co) 
applySubst subst (Compose co1 co2) = Compose (applySubst subst co1) (applySubst subst co2) 
applySubst subst (CoTyApp co tys)  = CoTyApp (applySubst subst co) (map (applySubst subst) tys)

applySubstP subst (ClassPred cn tys) = ClassPred cn (applySubstMany subst tys) 
applySubstP subst (EqPred ty1 ty2)   = EqPred (applySubst subst ty1) (applySubst subst ty2) 

applySubstMany subst tys = map (applySubst subst) tys 


mkSubst :: [TcTyVar] -> [Type] -> Substitution 
mkSubst = zip 


appendSubst :: Substitution -> Substitution -> Substitution 
-- precondition: domains are disjoint 
appendSubst = (++) 


mkSubstAssocs :: [(TcTyVar,Type)] -> Substitution 
mkSubstAssocs bnds = bnds 

{- Note [Barendgregt convention] 
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A Type satisfies the Barendregt convention. 
This will be enforced by the translation (kind checking) that converts an HsType to a Type. 
Nevertheless, when we print out a type, we need not print the unique id's of bound variables 
-- only the unique ids of the skolems. Bound variables can be simply printed out as names. 
-} 



-- Getting the skolem, unification, free or bound variables 
allTvs :: forall b c. Bool -> (TcTyVar -> [c] -> [c]) -> [Type] -> [c] 
-- onlyDefinite == True ==> do not count variables under TyFun's
allTvs onlyDefinite onTcTyVar   = foldl go []
  where go acc (TcTyVar tv)     = onTcTyVar tv acc 
        go acc (TyCon _ taus)   = foldl go acc taus
        go acc (Fun arg res)    = go (go acc res) arg
        go acc (TyFun _ taus)   = if onlyDefinite then acc else foldl go acc taus 
        go acc (ForAll tvs ty)  = go acc ty 
        go acc (PredTy (ClassPred cn tys)) = foldl go acc tys
        go acc (PredTy (EqPred ty1 ty2))   = go (go acc ty1) ty2 

        go acc (CoOp comb co)    = go acc co 
        go acc (Compose co1 co2) = go (go acc co1) co2 
        go acc (CoTyApp co tys)  = go (foldl go acc tys) co
                                 

definiteTvs :: [Type] -> [TcTyVar] 
definiteTvs = allTvs True on_tctyvar 
  where on_tctyvar :: TcTyVar -> [TcTyVar] -> [TcTyVar]
        on_tctyvar tv acc | tv `elem` acc = acc 
        on_tctyvar tv acc | otherwise     = tv:acc 


allTcTyVars = allTvs False on_tctyvar
  where on_tctyvar :: TcTyVar -> [TcTyVar] -> [TcTyVar]
        on_tctyvar tv acc | tv `elem` acc = acc 
        on_tctyvar tv acc | otherwise     = tv:acc 

metaTvs :: [Type] -> [MetaTyVar] 
metaTvs = allTvs False on_tctyvar 
  where on_tctyvar :: TcTyVar -> [MetaTyVar] -> [MetaTyVar] 
        on_tctyvar (MetaTyVar mv) acc | mv `elem` acc = acc 
        on_tctyvar (MetaTyVar mv) acc | otherwise     = mv:acc 
        on_tctyvar tv acc                             = acc 


rigidTvs :: [Type] -> [TyVar] 
rigidTvs = allTvs False on_tctyvar 
  where on_tctyvar :: TcTyVar -> [TyVar] -> [TyVar] 
        on_tctyvar (RigidTyVar tv) acc | tv `elem` acc = acc 
        on_tctyvar (RigidTyVar tv) acc | otherwise     = tv:acc 
        on_tctyvar _ acc = acc 

freeHsTvs :: [HsBoundTv] -> [HsBoundTv] -> HsType -> [HsBoundTv] 
freeHsTvs bnd acc (TcTyVar tv) | tv `elem` bnd = acc 
                               | tv `elem` acc = acc 
                               | otherwise     = tv:acc 
freeHsTvs bnd acc (TyCon _ tys)   = foldl (freeHsTvs bnd) acc tys 
freeHsTvs bnd acc (Fun arg res)   = freeHsTvs bnd (freeHsTvs bnd acc arg) res 
freeHsTvs bnd acc (TyFun _ tys)   = foldl (freeHsTvs bnd) acc tys
freeHsTvs bnd acc (ForAll tvs ty) = freeHsTvs (bnd ++ tvs) acc ty 
freeHsTvs bnd acc (PredTy (ClassPred cn tys)) = foldl (freeHsTvs bnd) acc tys 
freeHsTvs bnd acc (PredTy (EqPred ty1 ty2))   = freeHsTvs bnd (freeHsTvs bnd acc ty1) ty2
-- No other cases in source 


-- Splitting a constructor type into its components 
data DataConInfo = TyConInfo { coni_uni_tvs :: [TyVar]
     		   	     , coni_ex_tvs  :: [TyVar]
                             , coni_preds   :: [PredType]
                             , coni_args    :: [Type]
                             , coni_name    :: TyName
                             }
-- forall as bs. Q => args -> T as 
-- gives:    coni_uni_tvs = as 
--           coni_ex_tvs  = bs 
--           coni_preds   = Q 
--           coni_args    = args 
--           coni_name    = T 
--------------------------------------------------------

splitConSigma :: Type -> Maybe DataConInfo 
splitConSigma (ForAll tvs ty) 
  =  case (splitConRho ty [] []) of 
       Nothing -> Nothing 
       Just info -> Just (info { coni_ex_tvs = tvs \\ (coni_uni_tvs info) })
splitConSigma ty = splitConRho ty [] []

splitConRho :: Type -> [PredType] -> [Type] -> Maybe DataConInfo 
splitConRho (Fun (PredTy pty) ty) predAcc argAcc = splitConRho ty (pty:predAcc) argAcc 
splitConRho (Fun ty1 ty2) predAcc argAcc         = splitConRho ty2 predAcc (ty1:argAcc)
splitConRho (TyCon tn tys) predAcc argAcc        
  = case (get_uni_tvs tys) of 
      Nothing -> Nothing 
      Just uni_tvs -> Just (TyConInfo { coni_uni_tvs  = uni_tvs 
                                      , coni_ex_tvs   = []  
                                      , coni_preds    = predAcc
                                      , coni_args     = argAcc
                                      , coni_name     = tn
                                      })
  where get_uni_tvs [] = Just [] 
        get_uni_tvs (TcTyVar (RigidTyVar tv):tys) 
           = case (get_uni_tvs tys) of 
               Just acc | not (tv `elem` acc) -> Just (tv:acc) 
               otherwise -> Nothing 
        get_uni_tvs (ty:tys) = Nothing 

splitConRho _ _ _ = Nothing 


-- Pretty printing [Note: not printing evidence on terms] 
class Outputable a where
  ppr :: a -> Doc

docToString :: Doc -> String
docToString = render

dcolon, dot :: Doc
dcolon = text "::"
dot    = char '.'


instance Outputable TcTyVar where 
  ppr (RigidTyVar tv) = pprUId tv
  ppr (RigidCoVar cv) = pprUId cv
  ppr (MetaTyVar  (Meta tv _)) = pprUId tv 
  ppr (MetaCoVar  (Meta cv _)) = pprUId cv 

pprUId :: UId k -> Doc 
pprUId u = ppr (uidName u) <> int (uid u) 

instance Outputable Name where 
  ppr = text

instance Outputable (UId k) where 
  ppr u = pprUId u 


-- Pretty print terms 
instance Outputable a => Outputable (Term a) where
   ppr (Var n)       = ppr n
   ppr (Con n)       = ppr n 
   ppr (Lit i)       = int i
   ppr (App e1 e2)   = pprApp (App e1 e2)
   
   ppr (Lam p t)     = sep [char '\\' <> ppr p <+> text "->", ppr t] 
   ppr (Let v rhs b) = vcat [text "let" <+> (ppr v <+> equals <+> ppr rhs),
                             text "in" <+> ppr b]
   ppr (AnnLet v ty rhs b) = vcat [ text "let" <+> vcat [ ppr v <+> text "::" <+> ppr ty
                                                        , ppr v <+> equals <+> ppr rhs] 
                                  , text "in" <+> ppr b]

   ppr (Ann e sigma) = pprParendTerm e <+> dcolon <+> pprParendType sigma
   ppr (Case e alts) 
     = vcat[ hsep [text "case", ppr e, text "of"]
           , vcat (map (\(p,t) -> nest 2 $ hsep [ppr p, text "->", ppr t]) alts)]
   ppr (Wrap w e)   = ppr e 

instance Outputable a => Outputable (Pattern a) where 
   ppr (PAny)             = text "_" 
   ppr (PVar n)           = ppr n 
   ppr (PCon n _ _ plist) = parens $ hsep [ ppr n, rest ] -- warning: ignores other bindings
      where rest = foldr (\p r -> hsep[ppr p,r]) empty plist 
   ppr (PAnn x tau) = parens $ ppr x <> dcolon <> ppr tau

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


-- Pretty print types 
instance (Outputable tvb, Outputable tvo) => Outputable (TyCo tvb tvo) where
    ppr ty = pprType topPrec ty

type Precedence = Int
topPrec, arrPrec, tcPrec, atomicPrec :: Precedence
topPrec    = 0  -- Top-level precedence
arrPrec    = 1  -- Precedence of (a -> b)
tcPrec     = 2  -- Precedence of (T a b)
atomicPrec = 3  -- Precedence of t

precType :: TyCo tvb tvo -> Precedence
precType (ForAll _ _)    = topPrec
precType (Fun _ _)       = arrPrec
precType (TyCon _ [])    = atomicPrec 
precType (TyFun _ [])    = atomicPrec 
precType (TyCon _ _)     = tcPrec 
precType (PredTy _)      = tcPrec 
precType ty | isCoCon ty = tcPrec 
  where isCoCon (CoOp _ _)      = True 
        isCoCon (Compose _ _)    = True 
        isCoCon (CoTyApp _ _) = True 
        isCoCon _             = False 
precType _               = atomicPrec


pprParendType :: (Outputable tvb, Outputable tvo) => TyCo tvb tvo -> Doc
pprParendType ty = pprType tcPrec ty


pprType :: (Outputable tvb, Outputable tvo) => Precedence -> TyCo tvb tvo -> Doc
-- print with parens if precedence arg > precedence of type itself
pprType p ty | p >= precType ty = parens (ppr_type ty)
             | otherwise        = ppr_type ty

ppr_type :: (Outputable tvb, Outputable tvo) => TyCo tvb tvo -> Doc         -- no parens
ppr_type (ForAll ns ty) 
  = sep [text "forall" <+> 
           hsep (map ppr ns) <> dot,
         ppr ty]
ppr_type (Fun arg res)  = sep [pprType arrPrec arg <+> arrow_sym, 
                               pprType (arrPrec-1) res]
    where arrow_sym = case arg of 
                        PredTy _ -> text "=>" 
                        _ -> text "->" 

ppr_type (TyCon c tys)   = pprName c <+> foldr (\ty r -> hsep[pprType tcPrec ty,r]) empty tys
ppr_type (TyFun f tys)   = pprName f <+> foldr (\ty r -> hsep[pprType tcPrec ty,r]) empty tys
ppr_type (TcTyVar tv)    = ppr tv
ppr_type (PredTy pty)    = ppr pty 

-- print coercions 
ppr_type (CoOp comb co)      = ppr_ucomb comb <+> ppr co 
ppr_type (CoTyApp co tys)    = ppr co <> text "@" <> brackets (hsep $ map ppr tys) 
ppr_type (Compose co1 co2)   = ppr co1 <> dot <> ppr co2 

ppr_ucomb (Sym)        = text "sym" 
ppr_ucomb (FunArg)     = text "arg" 
ppr_ucomb (FunRes)     = text "res"
ppr_ucomb (Proj i)     = text "proj" <> int i 

instance Outputable Ctor where 
  ppr (Ctor n sigma) = sep [pprName n <+> text "::" <+> ppr sigma] 

instance Outputable Decl where 
  ppr (Data n vars ctrs) 
    = hsep [text "data", pprName n, 
            foldr (\v r -> hsep[pprName v, r]) empty vars, 
            text "where", 
            vcat (map (nest 2.ppr) ctrs)]
  ppr (AnnDef n sigma) 
    = sep [pprName n <+> text "::" <+> ppr sigma]
  ppr (Def n plist def) 
    = hsep [pprName n <+> 
             (foldr (\p r -> hsep[ppr p,r]) empty plist) <+> text "=", 
            ppr def] 
  ppr (FunDecl (Function fn vars)) 
    = hsep [text "type function", pprName fn, 
            foldr (\v r -> hsep [pprName v, r]) empty vars]
  ppr (ClassDecl (Class cn vars)) 
    = hsep [text "class", pprName cn, 
            foldr (\v r -> hsep [pprName v, r]) empty vars]
  ppr _ = text "axiom"

instance Outputable [Decl] where 
  ppr decls = vcat (map ppr decls) 

instance (Outputable tvb, Outputable tvo) => Outputable (PredTyCo tvb tvo) where 
  ppr (ClassPred cn tys) = pprName cn <+> hsep (map (pprType tcPrec) tys)
  ppr (EqPred ty1 ty2)  = ppr ty1 <+> text "~" <+> ppr ty2

instance (Outputable tvb, Outputable tvo) => Outputable [PredTyCo tvb tvo] where 
  ppr []     = empty 
  ppr [h]    = sep [ppr h, text "=>"] 
  ppr (h:hs) = sep [ppr h <> text ",", ppr hs] 


pprEq ty1 ty2 = ppr (PredTy (EqPred ty1 ty2))


pprProper :: (Outputable a, Outputable b) => Implication a b -> Doc 
pprProper impl                        = pprImpl impl

pprSimple :: (Outputable a, Outputable b) => Implication a b -> Doc 
pprSimple impl                        = text "simple" <+> (parens $ pprImpl impl)


pprImpl (Implication envs sks gs ws _) = hsep [ parens (hsep (map ppr envs))
                                              , text "|-"
                                              , brackets (hsep $ map ppr sks)
                                              , braces (ppr gs)
                                              , text "=>"
                                              , braces (ppr ws) ]

-- print your constraints 
instance Outputable (Constraint f) where 
  ppr (CDict (IsWanted dr) dict tys) = ppr dr  <> text ":w:" <> ppr dict <> hsep (map ppr tys)
  ppr (CDict (IsGiven dt)  dict tys) = pprDTerm dt <> text ":g:" <> ppr dict <> hsep (map ppr tys)
  ppr (CImpl impl True)              = pprSimple impl
  ppr (CImpl impl False)             = pprProper impl
  ppr (CEq (IsWanted cr) ty1 ty2)    = ppr cr <> text ":" <+> ppr (EqPred ty1 ty2) 
  ppr (CEq (IsGiven ct) ty1 ty2)     = ppr ct <> text ":" <+> ppr (EqPred ty1 ty2) 
  ppr (CTrue)                        = empty 
  ppr (CAnd c1 c2)                   = ppr c1 <> text "," <+> ppr c2 


pprMany :: Outputable a => [a] -> Doc
pprMany = vcat.(map ppr) 

instance Outputable (Meta (UId knd) cnt) where 
  ppr (Meta u _) = pprUId u 

-- to print dterms we use the same precedence as for terms, so we print them
-- by translating to terms and calling ppr on terms 
pprDTerm dt = ppr (toTm dt) 
 where toTm (DMeta dv)               = Var (metaStrUId dv) 
       toTm (DEvApp dt1 ev)          = Wrap (AWrap (WpEvApp Hole ev)) (toTm dt1)
       toTm (DTyApp dt1 ty)          = Wrap (AWrap (WpTyApp Hole ty)) (toTm dt1)
       toTm (DCoerce dt co)   = Wrap (AWrap (WpCast Hole co)) (toTm dt) 
       toTm (DVar v)          = Var (uidName v) 
                                
       metaStrUId (Meta x _)  = (uidName )x ++ show (uid x)




\end{code}
