# Which part of the linear program proof could run natively?

The [Flyspeck verifier](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/formal_lp/hypermap/main/prove_flyspeck_lp.hl)
takes a hypermap and a tree of case splits. At a terminal case it generates
inequalities under the hypotheses for that branch. It combines them to
derive a contradiction. Each split also needs a proof that its children
cover all possibilities. The resulting proposition includes the nonlinear
inequalities, main estimate and a hypermap isomorphism in its antecedent.
The [theorem](results/kepler-lp.txt) itself has no hypotheses.
See the [original description](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/formal_lp/README.txt)
and [Candle's focused replay](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/docs/progress/2026-09-17-v1.5-real-lp-certificate-probe.md).

## How long did the full LP proof take?

The HOL Light process holding `|- the_nonlinear_inequalities` also
produced `|- linear_programming_results`. Its three standard axioms and
5,735 observations were unchanged. The LP verification used ordinary
HOL inference throughout. Each of the 19,715 archive identifiers occurred
exactly once in the results of the 39 files.

| Seconds | [Joint run](results/kepler-lp.txt) | [Second replay](results/kepler-replay.txt) | [Original arithmetic](results/kepler-lp-baseline.txt) |
| --- | ---: | ---: | ---: |
| Sum of elapsed times for the files | 18,053.2 | 19,556.2 | 26,842.2 |
| Inside the verifier | 17,311.4 | 18,468.9 | 26,401.0 |
| Obtaining row theorems | 5,632.1 | 6,012.6 | 6,406.2 |
| Other terminal work, including the two sums | 11,264.5 | 11,932.1 | 19,464.8 |
| Just the two sums per leaf | 6,835.2 | 7,234.6 | 11,966.2 |

These intervals overlap. In the joint run the sums took 1 h 54 min over all 43,078
leaves. Even eliminating the entire terminal step after row generation
would save at most 3 h 8 min here. The cache reused 102,225,682 products
and computed 10,430,736 on misses.

These are wall times on the shared Xeon. In the incremental joint run
the first three files were checked before the call that finished the archive.
The 5 h 1 min total includes reading certificates and garbage collection.
It excludes building the archive, initialising the inequalities, the
separate trials and the final assembly of the theorem.

The first two runs used the product cache and pairwise sums. Each file
had the same counts of leaves, hits and misses in both. The third used
the original multiplication conversion and left folds, with the same
direct graph constructor. It also proved `|- linear_programming_results`
in a fresh session with three axioms and zero native observations. Its
files took 7 h 27 min. The complete `linear_programming_results.hl`
step took 7 h 30 min. These runs overlapped other work and the host
load varied. The differences include both arithmetic changes and load
effects. To reproduce the columns from the log excerpts, run

```sh
python3 scripts/kepler_lp.py results/kepler-lp.txt
python3 scripts/kepler_lp.py results/kepler-replay.txt
python3 scripts/kepler_lp.py --baseline results/kepler-lp-baseline.txt
```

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

We timed the 17 leaves of `hard_2.dat`, then the 58 of `hard_10.dat`
to exercise both terminal cases. The [results below](#what-did-the-two-trials-show)
led us to use ordinary HOL proofs for the LPs. Reifying the rows and
verifying a native arithmetic program would be separate work.

## How do we time the full replay?

The [joint driver](proof/kepler_lp.ml) runs Flyspeck's own
`Verify_all.verify_file` for every file. It starts with `hard_2.dat`,
`hard_10.dat` and `easy_1.dat`. It keeps each result in the current
HOL session, checks the complete set of 19,715 identifiers without
duplicates and passes the results to Flyspeck's proof of `ALL` over the
actual archive. No result file is imported.

The [source adapter](scripts/kepler.py) adds timers. Each
`NC_LP_FILE` line reports the file, number of roots, number of leaves,
seconds obtaining row theorems with `get_ineqs`, seconds in the rest of
`prove_flyspeck_lp_step1`, verifier wall seconds, and elapsed seconds
including reading the input and compacting the heap. The second timing
includes the arithmetic, sorting and construction of the contradiction.
It gives an upper bound on what replacing that arithmetic could save.
`NC_LP_SUM` measures time in the two row sums within that interval.
Run `python3 scripts/kepler_lp.py build/join-kepler.log` to compare each
file's root and leaf counts with the survey and check the totals. Use
`--partial` while the verifier is running to see completed files.

For an all-file comparison of the two ends of the trial below, run
these separately after `make setup candle`.

```sh
make kepler-probe STOP=lp-baseline
python3 scripts/kepler_lp.py --baseline build/kepler-lp-baseline.log
make kepler-probe STOP=lp
python3 scripts/kepler_lp.py build/kepler-lp.log
```

The baseline disables the product cache and uses the original left
fold for both sums. Both runs keep the same direct graph constructor,
file order and timers. Neither needs native observations. Comparing
these runs measures both arithmetic changes together. The smaller
trial includes a third configuration to separate their contributions.

## Can we reuse the arithmetic proofs?

The [bounded cache](proof/kepler_products.ml) keeps closed multiplication
theorems. A hash of the two operands selects one slot. Before reuse, the
entire requested product must equal the left side of the theorem.
On a miss the checker runs Flyspeck's original conversion. A collision
only evicts a theorem. The cache starts disabled.

`make lp-products` tests this in stock HOL Light. For each of five
multipliers it times the unmodified conversion, then two passes with a
fresh 524,288-slot cache over 20,000 distinct inputs. The first pass has
only misses. The second pass has about 96% hits, with a few misses from
collisions. A separate two-slot test compares full theorems on signed
inputs including zero. These are [synthetic timings](results/lp-products.txt)
in microseconds per product on the shared Xeon. They exclude term
construction and the rest of the LP proof.

| Multiplier | Original | First pass | Second pass |
| --- | ---: | ---: | ---: |
| 1 | 20.17 | 23.65 | 3.67 |
| 1,000 | 43.93 | 48.53 | 4.75 |
| 12,345 | 109.56 | 115.61 | 7.48 |
| 100,000 | 94.98 | 100.32 | 7.34 |
| 100,000,000 | 107.91 | 113.98 | 7.60 |

Run `make kepler-probe STOP=lp-trial` to load the LP checker and run
the [full-file trial](proof/kepler_lp_trial.ml) on `hard_2.dat` and
`hard_10.dat`. This takes the long route through the geometry proofs.
Each file gets six passes in the order A, B, C, C, B, A.

* A uses the original multiplication conversion and order of addition.
* B adds a fresh cache of 1,048,576 products.
* C also sorts the rows within each group by leading variable and adds
  neighbours in pairs, repeating until one theorem remains. Flyspeck's
  `add_step'` proves each addition. Pairing may reduce the number of
  times HOL has to traverse a long partial sum.

The trial checks the resulting conclusions and hypotheses against the
first pass. In `build/kepler-lp-trial.log` each `NC_LP_TRIAL` line gives
file, cache bits (0 disables it), pairing flag, leaves, hits, misses,
then seconds for row generation, the two sums, all terminal work
excluding row generation (including the sums), and the complete verifier.
The main LP replay checked those certificates again.

All six passes use the [same graph constructor](proof/kepler_lists.ml).
It looks up the typed HOL list constructors once and builds the vertices
directly in the base-200 notation of `good_list_archive`. The trial first
checks each input term against both the original conversion of the
certificate and the argument of the corresponding `good_list` theorem.
`make kepler-archive` compares all 19,715 graph terms against the original
archive construction in a separate stock HOL session.

## What did the two trials show?

The [joint session log excerpt](results/kepler-lp-trial.txt) has two
passes per variant. All six passes on each file produced the same
conclusions and hypotheses up to alpha-equivalence. These are means in
seconds on the shared Xeon while a separate nonlinear replay was running.
They exclude loading the certificates and the initial preparation of
the 301 inequalities.

| File | A | B | C | C obtaining rows | C remaining terminal work |
| --- | ---: | ---: | ---: | ---: | ---: |
| `hard_2.dat` | 9.57 | 9.08 | 7.62 | 2.81 | 4.67 |
| `hard_10.dat` | 34.49 | 31.43 | 25.13 | 6.42 | 18.44 |

We chose C for the full run, keeping one product cache across files.
Pairwise addition saved more than product reuse on both samples. If the
remaining terminal work cost as much per leaf across all 43,078 leaves
as in these samples, it would take 3.3 or 3.8 hours. Even that includes
sorting and theorem construction. A native arithmetic routine would
still need a proof connecting the rows to its inputs. The samples give
little reason to expect a ten-hour saving from that change. They cover
only two roots and cannot predict the cost of processing every graph.
