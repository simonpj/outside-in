GHC=ghc -fwarn-incomplete-patterns -fwarn-dodgy-imports -fwarn-unused-imports -fglasgow-exts
LATEX=latex
DVISPS=dvips

FILES=`ls *lhs` 
GHCRTS=-K300m
all:
	$(GHC) -cpp -I. --make $(FILES)


clean:
	$(RM) *.hi *.o *~ .*swp a.out *.exe
