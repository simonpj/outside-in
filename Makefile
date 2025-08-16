#	General makefile for Latex stuff

.SUFFIXES: .tib .verb .tex .fig .dvi .ps


#MAIN = implication_constraints
MAIN = normalised_equations_algorithm
#MAIN = single_phase_algorithm
#MAIN = icfp
#MAIN = tom
#MAIN = basic-algo-and-proofs 

# Styles are in papers/styles
TEXINPUTS := .:../styles//:$(TEXINPUTS)

# Bibliographies are in papers/bibs
BIBINPUTS := .:../bibs//:$(BIBINPUTS)

default: $(MAIN).pdf
# basic-algo-and-proofs.ps chr-based-approach.ps

$(MAIN).pdf : always

# Depending on 'always' ensures that the work is redone
.PHONY : always
always:  

######## General rules

# Makefile-fig is a Makefile written by transfig
#
# It contains rules to build thing.tex, for every figure "thing",
# based on thing.fig
#
# For the postscript case, thing.tex contains the magic to
# include the postscript, and Makefile-fig also builds the postscript
# file.
#
Makefile-fig:	Makefile
	transfig -L ps -M Makefile-fig $(FIGURES)

# Use -L ps for Postscript figures
# Use -L latex for Latex figures

$(FIGURES:.fig=.tex) : Makefile-fig

.fig.tex: 
	make -f Makefile-fig $*.tex
	# This builds the postscript files if necessary too

.verb.tex:
	expand $*.verb | verbatim > $*.tex

%.pdf : %.tex
	pdflatex $*.tex
	-bibtex $*
#	AcroRd32 $*.pdf
	touch always

# Cancel this
%.dvi : %.tex

%.ps : %.pdf
	pdf2ps $*.pdf $*.ps

%.ps : %.dvi
	dvips -f -t a4 < $*.dvi > $*.ps
	ps2pdf $*.ps

