# Which part of the linear program proof could run natively?

The [Flyspeck verifier](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/formal_lp/hypermap/main/prove_flyspeck_lp.hl)
takes a hypermap and a tree of case splits. At a terminal case it generates
inequalities under the hypotheses for that branch. It combines them to
derive a contradiction. Each split also needs a proof that its children
cover all possibilities. The final theorem still uses the nonlinear
inequalities, main estimate and a hypermap isomorphism as hypotheses.
See the [original description](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/formal_lp/README.txt)
and [Candle's focused replay](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/docs/progress/2026-09-17-v1.5-real-lp-certificate-probe.md).

## How big is the input?

After `make setup`, run `make lp-survey`. The [survey](scripts/lp_inventory.py)
reads the 39 files directly from the pinned Git tree and compares the
[per-file results](results/lp.tsv). It counts the contents of the single
uncompressed member of `hard_7.tar.gz`. The OCaml reader uses Marshal on
these trusted Git objects only. Never feed untrusted data to it.

| Input | Roots | Splits | Leaves | Weights |
| --- | ---: | ---: | ---: | ---: |
| All files | 19,715 | 24,656 | 43,078 | 31,986,091 |
| `hard_2.dat` | 1 | 4 | 17 | 12,048 |
| `hard_10.dat` | 1 | 71 | 58 | 49,036 |
| `hard_7.dat` | 1 | 11,119 | 9,080 | 7,402,033 |

These counts describe the certificates, with no logical validation.
The weights refer to constraints, target variables and bounds. Each
index has a corresponding weight. The largest observed weight is
158,903,190,000,000 and the largest leaf has 1,058 weights. Expanded
rows, products and partial sums need separate bounds. There are 189
leaves marked infeasible. For the other leaves the verifier also adds
an inequality from `lnsum_ineqs`.

## What should the program certify?

The [stock HOL lemma](proof/lp.ml) `NC_LP_REFUTES` gives an interface for
the last arithmetic step. Run `make lp-proof`. For finite sets of rows
and columns, a nonnegative vector `w` with `wᵀA = 0` and `wᵀb < 0`
excludes every real solution of `Ax ≤ b`. It suffices to multiply each
row inequality by its weight, sum and swap the two sums. All coefficients
of the unknowns cancel.

1. Keep the case split proofs and the generation of row theorems in HOL.
   Resolve constraint names and indices there. Reuse the verifier's
   precision scaling, variable bounds, target rows and conditional extra
   inequality. Prove a common positive scaling to integers. Include all
   variables when deriving the finite column set.
2. Encode these proved rows as signed sparse integer vectors over that
   column set. Give the machine a second, advisory input for nonnegative
   integer weights. Its success relation should imply the existence of
   weights for exactly the first input after embedding into the reals.
   A witness need never identify the particular weights in the archive.
3. Prove the decoder and accumulator together. Reject invalid indices,
   missing entries, overflow or incomplete processing. Accumulate every
   repeated column, require every final coefficient to vanish and check
   the strict sign of the combined bound. Use the lemma with the proved
   row inequalities, then discharge the branch hypotheses in HOL.

A first integration test would be the 17 leaves of `hard_2.dat`, then
`hard_10.dat` to exercise the other terminal case. Measure row generation
separately before choosing a machine representation. This repository
currently supplies the survey and interface theorem. Row reification,
native execution and the Flyspeck LP proofs remain future work.

## How will we time the first full replay?

The [joint driver](proof/kepler_lp.ml) runs Flyspeck's own
`Verify_all.verify_file` for every file. It starts with `hard_2.dat`,
`hard_10.dat` and `easy_1.dat`. It keeps each result in the current
HOL session, checks the complete set of 19,715 identifiers without
duplicates and passes the results to Flyspeck's proof of `ALL` over the
actual archive. No result file is imported.

The [source adapter](scripts/kepler.py) adds two timers. Each
`NC_LP_FILE` line reports the file, number of roots, number of leaves,
seconds obtaining row theorems with `get_ineqs`, seconds in the rest of
`prove_flyspeck_lp_step1`, verifier wall seconds, and elapsed seconds
including reading the input and compacting the heap. The second timing
includes the arithmetic, sorting and construction of the contradiction.
It gives an upper bound on what replacing that arithmetic could save.
These are planned measurements until the joint session reaches the LPs.
