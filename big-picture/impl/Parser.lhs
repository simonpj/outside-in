% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
module Parser where

import BasicTypes

import List ( nub ) 

import Text.ParserCombinators.Parsec
import qualified Text.ParserCombinators.Parsec.Token as P
import Text.ParserCombinators.Parsec.Language( haskellDef )

-- instead of Parser a 
type FunDefs  = [String]  -- function definitions 
type HsParser a = GenParser Char FunDefs a 

langDef :: P.LanguageDef st
langDef = haskellDef { P.reservedNames = ["let", "in", "forall","data","case","of", "where", "instance",  "class", "type family", "type instance"],
                       P.reservedOpNames = ["::", "\\", ".", "->", "|", "=>", "~", ",", "=" ]
                     , P.identStart = lower }

lexer      :: P.TokenParser st
lexer       = P.makeTokenParser langDef
    
parens     :: CharParser st a -> CharParser st a
parens      = P.parens lexer
integer    :: CharParser st Integer
integer     = P.integer lexer
reservedOp :: String -> CharParser st ()
reservedOp  = P.reservedOp lexer
reserved   :: String -> CharParser st ()
reserved    = P.reserved lexer
identifier :: CharParser st String
identifier  = P.identifier lexer 

constructor :: CharParser st String 
constructor  = 
  do { h <- upper 
     ; t <- many alphaNum
     ; whiteSpace 
     ; return (h:t) } 

dot        :: CharParser st String
dot	        = P.dot lexer
whiteSpace :: CharParser st ()
whiteSpace  = P.whiteSpace lexer
lexeme     :: CharParser st ()
lexeme      = P.whiteSpace lexer

-- parserToReadS :: HsParser a -> ReadS a
-- parserToReadS p s = case parse (whiteSpace >> p) "" s of
-- 			Left _err -> []
-- 			Right a  -> [(a,"")]

-- -- Patterns 
-- instance Read Pattern where
--   readsPrec _ = parserToReadS readPat

readPat :: HsParser (Pattern Name)
readPat = choice [try annpat, try conpat, atomPat Nothing]

atomPat :: Maybe Column -> HsParser (Pattern Name)
atomPat Nothing = choice [try varpat, try defpat, parens readPat]
atomPat (Just cp) 
  = do { whiteSpace
       ; pos <- getPosition 
       ; if (cp < sourceColumn pos) then 
             choice [try varpat, try defpat, parens readPat]
         else pzero } 

varpat :: HsParser (Pattern Name)
varpat = do { v <- identifier; return (PVar v) }

defpat :: HsParser (Pattern Name)
defpat = do { reservedOp "_"; return (PAny) }

annpat :: HsParser (Pattern Name)
annpat = do { v <- identifier 
	    ; reservedOp "::" 
	    ; ty <- readSigma 
	    ; return (PAnn v ty) }

conpat :: HsParser (Pattern Name)
conpat = do { whiteSpace 
            ; p <- getPosition  
            ; cn <- constructor 
            ; pts <- many (atomPat (Just (sourceColumn p))) 
            ; return (PCon cn [] [] pts) }

-- Declarations 

parseDecls :: HsParser [Decl]
parseDecls
  = do { whiteSpace
       ; ds <- many readDecl
       ; eof
       ; return ds }

readDecl :: HsParser Decl
readDecl = choice [dataDecl, try classDecl, classInstDecl, try famDecl, famInstDecl, try anndefDecl, defDecl ]


atomVar cp 
  = do { whiteSpace
       ; pos <- getPosition 
       ; if (cp < sourceColumn pos) then identifier else pzero 
       }

classDecl :: HsParser Decl
classDecl = do { reserved "class"
               ; whiteSpace 
               ; pos <- getPosition 
               ; n <- constructor
               ; vars <- many (atomVar (sourceColumn pos))
               ; return (ClassDecl (Class n vars)) } 

classInstDecl :: HsParser Decl 
classInstDecl = do { reserved "instance" 
                   ; cstr <- choice [try (readConstraintTop >>= \cstr -> (reservedOp "=>" >> return cstr)), return []] 
                   ; whiteSpace 
                   ; pos <- getPosition 
                   ; c <- constructor 
                   ; args <- many (atomSigma (Just (sourceColumn pos)))
                   ; return (ClassInstance cstr c args) } 

famDecl :: HsParser Decl
famDecl = do { reserved "type family" 
             ; whiteSpace 
             ; pos <- getPosition 
             ; f <- constructor 
             ; vars <- many (atomVar (sourceColumn pos))
             ; updateState (\st -> f:st) -- update the state 
             ; return (FunDecl (Function f vars)) } 

famInstDecl :: HsParser Decl 
famInstDecl = do { reserved "type instance" 
                 ; pos <- getPosition 
                 ; f <- constructor
                 ; args <- many (atomSigma (Just (sourceColumn pos))) 
                 ; reservedOp "=" 
                 ; ty <- readSigma 
                 ; return (FunInstance f args ty) } 

dataDecl :: HsParser Decl 
dataDecl = do { reserved "data";
              ; n <- constructor; 
              ; vars <- readTvs 
              ; reserved "where"
              ; whiteSpace 
              ; cs <- many (conDecl vars)
              ; return (Data n vars cs) } 
  where conDecl :: [Name] -> HsParser Ctor
        conDecl vars = do { cn <- constructor 
                          ; reservedOp "::" 
                          ; ty <- readSigma 
                          ; return (Ctor cn ty) 
                          }

defDecl :: HsParser Decl
defDecl = do { f <- identifier 
             ; xs <- many readPat
             ; reservedOp "=" 
             ; rhs <- readTerm 
             ; return (Def f xs rhs) }

anndefDecl :: HsParser Decl 
anndefDecl = do { f <- identifier 
                ; reservedOp "::" 
                ; ty <- readSigma 
                ; return (AnnDef f ty) }

-- instance Read Term where
--   readsPrec _ = parserToReadS readTerm

-- instance Read Type where
--   readsPrec _ = parserToReadS readSigma


readTerm :: HsParser (Term Name)
readTerm = choice [try ann, non_ann]

non_ann :: HsParser (Term Name)
non_ann = choice [lam, try rlet, rannlet, rcase, app]

atom :: Maybe Column -> HsParser (Term Name)
atom Nothing   = choice [parens readTerm, lit, var]
atom (Just hp) = do { whiteSpace 
                    ; pos <- getPosition
                    ; if (hp < sourceColumn pos) then 
                            choice [parens readTerm, lit, var]
                          else pzero }

lit :: HsParser (Term Name)
lit = do { i <- constructor; return (Con i) }

var :: HsParser (Term Name)
var = do { v <- identifier; return (Var v) }


app :: HsParser (Term Name)
app = do { whiteSpace
         ; pos <- getPosition
         ; fun <- atom Nothing
         ; args <- many (atom (Just (sourceColumn pos))) 
	 ; return (foldl App fun args) }

lam :: HsParser (Term Name)
lam = do { reservedOp "\\"
         ; ps <- many $ atomPat Nothing
-- ps <- many (atomPat Nothing)
-- (Just (sourceColumn pos)))
	 ; reservedOp "->" 
	 ; body <- readTerm 
	 ; return (foldr Lam body ps)
         }

rlet :: HsParser (Term Name)
rlet = do { reserved "let" 
          ; v <- identifier
          ; ps <- many $ atomPat Nothing 
          ; reservedOp "=" 
          ; rhs <- readTerm
          ; let real_rhs = foldr Lam rhs ps 
   	  ; reserved "in"
	  ; body <- readTerm 
	  ; return (Let v real_rhs body) }

rannlet :: HsParser (Term Name)
rannlet = do { reserved "let" 
             ; v <- identifier
             ; reservedOp "::"
             ; ty <- readSigma
             ; v' <- identifier
             ; ps <- many $ atomPat Nothing
             ; reservedOp "=" 
             ; rhs <- readTerm
             ; let real_rhs = foldr Lam rhs ps 
   	     ; reserved "in"
	     ; body <- readTerm 
             ; if (v == v') then return (AnnLet v ty real_rhs body) 
               else pzero }

ralt :: Column -> HsParser (Pattern Name,Term Name) 
ralt cp = do { whiteSpace
             ; pos <- getPosition 
             ; if (cp < sourceColumn pos) then 
                 do { p <- readPat
                    ; reservedOp "->" 
                    ; rhs <- readTerm
                    ; return (p,rhs) }
               else pzero } 

rcase :: HsParser (Term Name)
rcase = do { whiteSpace
           ; pos <- getPosition 
           ; reserved "case" 
 	   ; scrut <- readTerm
	   ; reserved "of"
           ; alts <- many (ralt (sourceColumn pos)) 
	   ; return (Case scrut alts) }

ann :: HsParser (Term Name)
ann = do { term <- non_ann
	  ; reservedOp "::"
	  ; ty <- readSigma 
	  ; return (Ann term ty) }

---------------------------------
--	Types
---------------------------------

readSigma :: HsParser HsType	-- Not necessarily with parens
readSigma = choice [try rpredfun, try readRho, try (parens readSigma), sigma ]

atomSigma :: Maybe Column -> HsParser HsType
atomSigma Nothing = choice [try (parens sigma), atomRho Nothing]
atomSigma (Just cp) = do { whiteSpace; 
                         ; pos <- getPosition 
                         ; if (cp < sourceColumn pos) then 
                               choice [try (parens sigma), atomRho Nothing]
                           else pzero } 
sigma :: HsParser HsType
sigma = do { reserved "forall" 
	    ; tvs <- readTvs 
	    ; dot
	    ; body <- choice [ try rpredfun, readRho ] 
	    ; return (ForAll (nub $ tvs) body) }

readRho :: HsParser HsType -- Not necessarily with parens
readRho = choice [try rfun, try tcon, atomRho Nothing]

rfun :: HsParser HsType
rfun = do { arg <- choice [try tcon, atomSigma Nothing]
          ; reservedOp "->"
 	  ; res <- readSigma; return (Fun arg res) }

rpredfun :: HsParser HsType 
rpredfun = do { constrs <- readConstraintTop
              ; reservedOp "=>" 
              ; res <- readRho; 
              ; return (foldl (\ty p -> (PredTy p --> ty)) res constrs)
              } 

readConstraintTop :: HsParser [HsPredType] 
readConstraintTop 
  = choice [try readManyConstraint, try readConstraint, parens readConstraintTop]

readManyConstraint :: HsParser [HsPredType] 
readManyConstraint = do { h <- readConstraint
                        ; reservedOp "," 
                        ; hs <- readConstraintTop 
                        ; return (h ++ hs) } 

readConstraint ::  HsParser [HsPredType]
readConstraint = choice [try readConstraintEq, readConstraintClass] 

readConstraintEq :: HsParser [HsPredType] 
readConstraintEq 
    = do { ty1 <- readRho
         ; reservedOp "~" 
         ; ty2 <- readRho
         ; return [EqPred ty1 ty2] }

readConstraintClass :: HsParser [HsPredType] 
readConstraintClass 
   = do { whiteSpace
        ; pos <- getPosition 
        ; n <- constructor
        ; args <- many (atomSigma (Just (sourceColumn pos))) 
        ; return [ClassPred n args]
        }

atomRho :: Maybe Column -> HsParser HsType
atomRho Nothing = choice [try unaryCons, try tvar, (parens readRho)]
atomRho (Just cp) = do { whiteSpace
                        ; pos <- getPosition 
                        ; if (cp < sourceColumn pos) then 
                              choice [try unaryCons, try tvar, parens readRho]
                          else pzero }
tcon :: HsParser HsType
tcon = do { whiteSpace
          ; pos <- getPosition 
          ; n <- constructor
          ; args <- many (atomSigma (Just (sourceColumn pos))) 
          ; fdefs <- getState 
          ; if (n `elem` fdefs) then return (TyFun n args) 
            else return (TyCon n args) 
          }

tvar :: HsParser HsType
tvar = do { v <- identifier
	  ; return (TcTyVar v) }

unaryCons :: HsParser HsType 
unaryCons = try $ do { c <- constructor; 
                     ; st <- getState 
                     ; if (c `elem` st) then return (TyFun c []) 
                       else return (TyCon c []) 
                     }

--------------
readTvs :: HsParser [Name]
readTvs = many identifier

\end{code}
