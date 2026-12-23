# Native Reflection in HOL Light and a Single-Session Proof of the Kepler Conjecture

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Bibliography](paper.bib) · [Table generator](data.py)

This is a public draft in the LIPIcs format used by ITP. It describes how a
trusted inference consumes a program theorem and one observed execution,
why a breakpoint works with an eventual postcondition, and how the
resulting theorems discharged both remaining premises in Flyspeck.
The paper distinguishes the [completed incremental proof](../results/kepler-theorem.txt)
from the [second process](../results/kepler-replay.txt), which reached the
graph premise. The proof uses an extended HOL Light kernel.

The evidence is pinned to
[`a8c9a118`](https://github.com/JUrban/hl-native-reflection/tree/a8c9a11830eb25464c40df550053aa70f3d0e90e).
That revision predates this directory. The project measurements and proof
links refer to the original files at that revision. The additional 6 min
18 s timing in Section 4.2 comes from a reader who ran `make vm-proof` on
a separate two-core machine. No log was supplied for that run. It covers
the interpreter proof only and is excluded from the generated tables. See
[KEPLER.md](../KEPLER.md) for proof replay and
[TRUST.md](../TRUST.md) for the observation assumptions.

## How to check the figures

Run these commands from the repository root on the branch containing
the paper. The first requires Python 3.11 or later and the standard library.
The second also needs pdfLaTeX and BibTeX with `plainurl.bst`, TikZ,
`fontawesome5`, `booktabs`, Latin Modern and the LIPIcs dependencies.
A full TeX Live installation includes these.

```sh
make -C paper check
make paper
```

The first command regenerates [data.tex](data.tex) in a temporary file
and compares it with the committed copy. The build runs that check before
typesetting. It uses the evidence commit's timestamp in the PDF metadata.
All three diagrams are drawn in [paper.tex](paper.tex).

| Table | What the generator uses |
| --- | --- |
| 1 | [Arithmetic trials](../results/a1.csv), preserving the timeout |
| 2 | [Small grid](../results/a2.csv) and [large grid](../results/a2-scale.csv) trials |
| 3 | The [general](../results/nl-join-small.json) and [shared-expression](../results/nl-series-small.json) runs on the same small records |
| 4 | The [Kepler event log](../results/kepler-events.log.gz), checked against the graph job inventories and [session report](../results/kepler-session.json) |
| 5 | The [joint run](../results/kepler-lp.txt), [second process](../results/kepler-replay.txt) and [control](../results/kepler-lp-baseline.txt), checked against [all 39 files](../results/lp.tsv) |
| 6 | The [input audit summary](../results/kepler-audit.json) and [second summary](../results/kepler-replay-audit.json) |

The generator also checks the SHA-256 of the interpreter bytes extracted
from [the machine proof](../proof/vm_code.ml), the ordered nonlinear
diagnostics and the closing transcript markers. It cannot reconstruct
the kernel log from the summaries. To check the summary against a raw
audit produced by a local run of `make kepler`, use

```sh
python3 scripts/kepler_audit.py --full build/kepler/full.audit | diff -u results/kepler-audit.json -
```

The order of completion is immaterial. A different successful graph retry
can change the input multiset. The scripts compare evidence about runs.
Only HOL Light constructs the theorems.

The LIPIcs class and accompanying graphics are included unmodified from
[Dagstuhl Publishing](https://github.com/dagstuhl-publishing/styles)
under the LaTeX Project Public License. This draft has no proceedings
volume or assigned DOI.
