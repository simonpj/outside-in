#  NB: manually replace ~ by \; in bbl file

# $Id: Makefile,v 1.3 2010-04-23 11:11:37 dimitriv Exp $

# main file
MAIN = jfp-outsidein


# Remaining files
REST = constraints discussion future-work introduction lmng local-assumptions \
       outside-in related-work solver type-inference-general

#  sec_exploiting_annotations \
#    fig_simple_well_typed_terms_III \
#  sec_from_checking_to_inference \
#    fig_simple_inference_subsumption \
#    fig_simple_inference_terms \
#  sec_practical_inference \
#    fig_simple_practical_inference_terms \
#  sec_extensions \
#    fig_extended_syntax \
#    fig_extended_well_typed_terms \
#    fig_extended_inference_terms


# Bibliography files
BIB = mbs.bib

# Paper size
PAPER = a4

######################################################################

SRC = $(MAIN).tex $(REST:%=%.tex)


default: $(SRC)
	pdflatex $(MAIN)
	pdflatex $(MAIN)

all : default

bib: $(SRC)
	bibtex $(MAIN)

clean:
	rm -f $(MAIN).dvi $(MAIN).ps $(MAIN).pdf
	rm -f $(MAIN).aux $(MAIN).log $(MAIN).bbl $(MAIN).blg

