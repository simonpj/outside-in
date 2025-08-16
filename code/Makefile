GHC=ghc -Wall -fglasgow-exts
LATEX=latex
DVISPS=dvips

FILES=`ls *lhs` 
GHCRTS=-K300m
all:
	$(GHC) -cpp -I. --make $(FILES)


clean:
	$(RM) *.hi *.o *~ .*swp a.out *.exe
