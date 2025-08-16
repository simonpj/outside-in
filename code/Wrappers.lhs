% 
% (c) Dimitrios Vytiniotis, 2009 
%     LICENCE included in source distribution
%
\begin{code}
module Wrappers where 

import BasicTypes
import BasicTypesUtils 
import qualified Data.Map as Map 
import TcMonad 
import List ( (\\) ) 
import Text.PrettyPrint.HughesPJ 

import qualified Control.Monad as CM 

import TcTerm 

import TcSimplify ( solveTop, zonkConstrs ) 


tcDeclsTop :: [Decl] -> Tc ()
tcDeclsTop ds 
  = do { 
       ; (_,cs) <- getLIE $ tcDecls ds [] [] 
       ; printTc $ text "Simplifying top-level constraints" 

       -- debugging 
       ; zcs <- zonkConstrs cs 
       ; debugTc $ vcat [ text "Constraints (prior to simplification) are:"  
                        , nest 2 $ pprConstraints zcs ] 
       -- solve zonked 
       ; solveTop zcs 
       } 

type Binds = [(Id, Term Name)] 

tcDecls :: [Decl]  -> 
           [Name]  -> -- accumulator of names entering context 
           Binds   -> -- accumulator of (Term Id) bindings 
           Tc Binds

tcDecls [] _ binds = return binds

tcDecls ((Data typeName vars ctors):ds) sig_names binds
 = do { env <- getTypeNameEnv 
      ; case Map.lookup typeName env of 
          Just _ -> failTc (text "Multiple definition of datatype" <+>
                            vcat [pprName typeName])
          Nothing -> extendTypeNameEnv typeName (length vars) cont }
 where cont = do { cNamesTypes <- mapM ( \(Ctor conName conSigma) -> 
                                   do { env <- getTermEnv
                                      ; case Map.lookup conName env of 
                                          Just _ -> failTc (text "Multiple bindings for constructor" <+> 
                                                            vcat [pprName conName])
                                          Nothing -> 
                                              do { (sks,_,_,conTau) <- skolemise conSigma
                                                 ; case splitCType conTau of 
                                                      (_, (Just (n', tyArgs)))  
                                                        | (n' == typeName) && (length tyArgs == length vars) && all isTyVar tyArgs -> 
                                                            do { -- find universal variables and make sure the 
                                                                 -- ty_args are in bijection with those 
                                                                 if (all ((`elem` sks).(\(TyVar v) -> v)) tyArgs) 
                                                                 then return (conName, conSigma)
                                                                 else failTc $ text "Ill-formed constructor: " <+> pprName conName
                                                               }
                                                      _ -> failTc $ text "Ill-formed constructor:" <+> pprName conName
                                                  }
                                    } ) ctors 
                 ; extendTermEnvMany cNamesTypes (tcDecls ds sig_names binds) }

tcDecls ((AnnDef n sigma):ds) sig_names binds
  = do { env <- getTermEnv 
       ; case Map.lookup n env of 
           Just _ -> failTc (text "Duplicate binding of term" <+> 
                             vcat [pprName n]) 
           Nothing -> 
             do { 
                 -- debugTc $ text "Environment contains" <+> pprName n <+> text "::" <+> ppr sigma 
                ; extendTermEnv n sigma (tcDecls ds (n:sig_names) binds) 
             }
       }

tcDecls ((Def n plist term):ds) sig_names binds
  = do { env <- getTermEnv
       ; let term' = foldr (\p r -> (Lam p r)) term plist
       ; case Map.lookup n env of 
           Just sigma -> 
               case (filter (\x -> x == n) sig_names)of 
                 [] -> failTc (text "Duplicate binding of term" <+> 
                               vcat [pprName n]) 
                 _ -> -- binding came from signature 
                      do { -- convert it to annotation! 
                         ; printTc $ vcat [ text "Checking term: " <+> text n, 
                                            nest 2 $ text "against type:" <+> ppr sigma]
                         ; checkSigma term' sigma
                         ; tcDecls ds (sig_names \\ [n]) ((Id n sigma, term'):binds) }
           -- infer it 
           Nothing -> -- not in environment 
             do { 
                ; printTc $ vcat [ text "Inferring type for term:" <+> text n ]
                ; sigma <- typecheck term' 
                ; printTc $ vcat [ nest 2 $ text "type was:" <+> ppr sigma ] 
                ; extendTermEnv n sigma $ tcDecls ds sig_names ((Id n sigma, term'):binds)}   
    }


\end{code} 