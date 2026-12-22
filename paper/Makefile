# Use the date of the evidence revision for the PDF metadata.
export SOURCE_DATE_EPOCH = 1797978409
export FORCE_SOURCE_DATE = 1
TEX = pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex

.PHONY: pdf check clean
pdf: check
	$(TEX)
	bibtex paper
	$(TEX)
	$(TEX)
	! grep -E 'Overfull|undefined references|undefined citations|Rerun to get|multiply defined|Missing character' paper.log
	! grep -E 'Warning--|error message' paper.blg

check:
	@set -e; temp=$$(mktemp); trap 'rm -f "$$temp"' EXIT; \
		python3 data.py > "$$temp"; diff -u data.tex "$$temp"

clean:
	rm -f paper.aux paper.bbl paper.blg paper.log paper.out paper.vtc paper.synctex.gz
