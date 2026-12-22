# Which graphs must the computation cover?

The [joint Kepler proof](KEPLER.md) has now proved all four cases with
Flyspeck's own graph predicates. The [transcript](results/kepler-theorem.txt)
includes `|- import_tame_classification` and `|- the_kepler_conjecture`.
The development runs below used the Candle port's predicates.

The [upstream development](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/tame-candle/REPORT.md)
splits tame plane graphs according to the size of their largest face.
A single extended HOL Light session has now combined all four cases.
The [theorem transcript](results/tame-theorem.txt) ends with the closed
result `NC_ALL_CLASSIFIED`.

```
|- !g. g IN PlaneGraphs /\ tame g
       ==> ?y. MEM y nc_flyspeck_archive /\ iso_fgraph (fgraph g) y
```

Every tame plane graph has an isomorphic representative in a particular
list of 19,715 graphs. We [identified the list](#is-the-concatenation-the-original-flyspeck-archive)
with the pinned export of Flyspeck's archive in order. The graph
predicates here are the Candle port's copies. The joint proof reran
the enumeration under Flyspeck's definitions. Neither result claims uniqueness,
minimality or tameness of every archive entry.

| Largest face | Archive entries | Jobs proved | Planned worklist pops | Visits to final graphs |
| --- | ---: | ---: | ---: | ---: |
| Triangle | 9 | 11 | 322,945 | 501 |
| Quadrilateral | 1,253 | 969 | 135,774,924 | 29,318 |
| Pentagon | 16,080 | 10,645 | 1,349,200,701 | 302,410 |
| Hexagon | 2,373 | 4,364 | 563,760,178 | 29,740 |
| Total | 19,715 | 15,989 | 2,049,058,748 | 361,969 |

The [session summary](results/tame-session.json) accounts for 15,990
successful observations including one shared table check. The last two
columns describe the untrusted scheduler. An enumeration can reach
isomorphic copies many times. Only the coverage proofs enter the join.

## What do the C programs measure?

Run `make tame-bench`. The [driver](scripts/tame_bench.py) builds two
unmodified C programs from the pinned revision and times six alternating
pairs on one logical CPU. Each traversal writes its list of final graphs.
The [measurements](results/tame-bench.json) are on CPU 87 of the shared
development Xeon under parallel proof load, GCC with `-O3`.

| C program | Median wall time | Visited | Machine 7 worklist pops | Final graphs |
| --- | ---: | ---: | ---: | ---: |
| `tame_enum.c` | 0.573 s | 312,763 | — | 501 |
| `sp_enum7.c` | 1.531 s | 312,763 | 322,945 | 501 |

The first program drops some children before putting them on the worklist.
Machine 7 also pops 10,182 final candidates that it rules out. The second
program records this count as `x_step6`, since machines 6 and 7 share
this traversal. Its larger count 488,424 includes additional discarded
children of an earlier machine. All twelve lists have the same SHA-256.

These are unverified enumerations. The second program also checks
diagnostics about the pruning advice. Neither timing includes a proof
of coverage or verification of the isomorphisms to the archive.
The reported 67.7 s in Candle for this case includes kernel computation on
another host. A direct timing ratio would mix different processors,
methods and proof boundaries.

## How does the triangle case work?

The extended kernel has returned this theorem with no hypotheses.

```
|- !g. g IN planeGraphsP 0 /\ tame g
       ==> ?y. MEM y tri_archive /\ iso_fgraph (fgraph g) y
```

`tri_archive` is a [definition](proof/tame_zero.ml) containing nine
explicit face lists from the pinned triangle data. The graph definitions
are those of the Candle port. This result covers the triangle case only.
The other cases have their own seeds, archives and proofs.

The [port](scripts/tame.py) replays the upstream monotonicity arguments
and the proof of `STEP7_INV`. The pruning table property `tabprop 18`
is an explicit hypothesis throughout the steps that need it.
[The traversal proof](proof/tame_walk.ml) applies that invariant to one
graph at a time. Children are visited first, then siblings. A nonzero
return certifies coverage and supplies a cursor for the isomorphism hints.
Even a wrong cursor still has to pass the isomorphism test. Returning a
number allows [the interpreter](src/vm.S) to release temporary pairs when
a subtree finishes. A depth limit can cause refusal.

The [table](proof/tame_tabcheck.ml) and [traversal](proof/tame_entry.ml)
compile to separate programs for the same 987 interpreter bytes used by
the nonlinear checker. Stock HOL can derive the implications from
successful program runs. [Two observations](proof/tame_native.ml) then
supply the missing premises. In particular, the first discharges
`tabprop 18`. Neither the C enumerator nor the hint generator is trusted.

After `make setup candle` run the following separately.

```sh
make tame-stock
make tame-native CPU=87    # choose a CPU available to you
```

Both print the image hashes. The native run checks the bootstrap pin,
the axiom list, the exact conclusion, absence of hypotheses and the
number of successful observations. It uses the 900-second monitor.

| Program | 64-bit words | SHA-256 of the little-endian program |
| --- | ---: | --- |
| Table | 948 | `f40c735940447f6fd35d714e02cf6cf034043a6b781869d1c4f0187b147f3236` |
| Triangle | 22,528 | `0c5e3b8f7ffbc102bce64bad055ebebd49497737d4a28c818eb80c35a874c377` |

The initial interactive replay spent 13.53 s on the table observation
and 101.66 s on the traversal observation under load. These wall times
include the monitor and the inference, and exclude loading HOL Light,
the general proofs and construction of the two programs.

A clean stock replay took 11 min 30 s. The separate clean native replay
on CPU 87 took 12 min 55 s including startup and proofs, of which
14.574 s was the table call and 93.281 s was the traversal call.
Both replays exported the hashes above. These are individual runs on
a shared machine.

## Can one HOL session combine independent traversals?

`make tame-parts CASE=0 WORKERS=6` tests this. A [modified C enumerator](scripts/tame_tree.py)
writes a stream of child counts. The [planner](scripts/tame_plan.py)
groups adjacent subtrees and selects small local archives and hints.
For case zero this gives five branches and six subtree groups.
The C stream is advisory. Each program computes its own starting point
from the seed and the path in the tree. Each branch must pass the
one-step check on at most one graph, using an empty archive. This
prevents an isomorphism test at a split from claiming any hidden result.

The [joining theorem](proof/tame_join.ml) combines adjacent pieces
using a start and a width. Width zero means **all remaining children**.
Hence a proposed split that undercounts children still has to cover
the suffix. HOL Light proves each local archive is included in the
[common archive](proof/tame_archive.ml). The [driver](proof/tame_rejoin.ml)
uses modus ponens to derive coverage from the leaf results and split
checks, all in the same session.

The [workers](proof/tame_workers.ml) start only the existing `X86_RUN`
calls in OCaml threads. The main thread builds programs and applies
the resulting theorems. With OCaml 4.14, the monitor processes run
in parallel while OCaml releases its runtime lock for I/O. There is
no cross-process theorem import. An interactive replay returned the
same triangle theorem both sequentially and with six workers. Reversed
proofs and a missing root were refused.

A [clean six-worker replay](results/tame-parts0.json) at `21b5d63`
passed both negative controls. The 39.52 seconds for the pieces include
proof preparation, the parallel observations, the join and the controls.
The table observation took 14.42 seconds separately. From a prepared
checkout the script took 12 min 15 s including enumeration, HOL startup
and program proofs. The per-call times overlap. Run
`python3 scripts/tame_results.py 0 6` after that command to inspect
the records and the SHA-256 values of its three inputs.

For the larger cases, the [encoder](proof/tame_encode.ml) specializes
the list and pair equations at the types used in the traversal. It
derives each encoding equality by congruence and caches small numeral
terms and constructors. The literal compiler now applies two premises
in succession. In development we compared the programs and HOL theorems
with the preceding encoder on triangle jobs 0, 5 and 8 and quadrilateral
jobs 0 and 62. All five matched. On quadrilateral job 62, preparing the
40,858 words and proof took 1.93 CPU seconds against 8.34 previously.
These are single observations in a restored stock HOL process.

## Did this scale to quadrilaterals?

Yes. The [case 1 run](results/tame-parts1.json) produced this closed theorem
in an extended HOL Light session.

```
|- !g. g IN planeGraphsP 1 /\ tame g
       ==> ?y. MEM y quad_archive /\ iso_fgraph (fgraph g) y
```

The archive contains 1,253 graphs. The untrusted scheduler counted
135,774,924 worklist pops and 29,318 visits to final graphs. The trusted
result is the coverage statement above. No premise mentions the counts.

With 36 workers the 301 branch checks and 668 subtree jobs took 1,336.43 s.
Including the archive inclusion proofs and join, the elapsed time was
1,417.39 s. The separate table observation took 15.20 s. The 34,812 s sum
of individual call times includes overlap and contention. The short elapsed
time comes mainly from running many monitors at once. The
[upstream report](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/tame-candle/REPORT.md#L271)
gives 9.0 h for one Candle session. These measurements do not establish
a single-core speedup over Candle. This was an
incremental session with the earlier job preparation code and numeral
audit, and the faster archive join. It excludes enumeration and loading
the general proofs. Reproduce the case with `make tame-parts CASE=1 WORKERS=36`.

## What happened on the hexagon case?

One extended HOL session has now returned the following third closed
case theorem, in the same process as the first two.

```
|- !g. g IN planeGraphsP 3 /\ tame g
       ==> ?y. MEM y hex_archive /\ iso_fgraph (fgraph g) y
```

The archive contains 2,373 graphs. The planner counted 563,760,178
worklist pops and 29,740 final visits. Each job ended in a theorem,
including the 1,007 branch checks. The case proof used 4,364 successful
observations and the common table theorem. The audit now held 5,345
entries, one for the table and 11, 969 and 4,364 for the three cases.

| Method | Submitted | Proved | Refused | Planned pops covered by successes |
| --- | ---: | ---: | ---: | ---: |
| Original traversal | 4,364 | 4,183 | 181 | 518,630,792 |
| New traversal on remaining jobs | 181 | 89 | 92 | 27,712,694 |
| Checked intermediate stacks | 92 | 92 | 0 | 17,416,692 |

This [development run](results/tame-parts3.json.gz) used 72 monitor
threads. The first pass ended with an incomplete result. After loading
the new traversal into the same process, retrying the 181 missing jobs
and assembling the theorem took 846.37 s. This excludes the first pass
and the new traversal proof. Across both passes successful calls summed
to 49.92 hours, including overlap and contention. The first driver did
not time refusals. The [report reader](scripts/tame_hexagon.py) checks
each round against the jobs still awaiting a proof. A fresh
`make tame-parts CASE=3 WORKERS=72` starts with the new traversal.

## How long did the pentagon case take?

The [largest case](results/tame-parts2.json.gz) used up to 68 concurrent
monitors on the shared host. All 2,488 branch checks and 8,157 subtree
jobs succeeded with the new traversal on the first attempt. Preparing
the programs, making the calls and proving the join took **3 h 1 min 6 s**.
This excludes library loading, archive indexing, scheduling, the common
table call and the last combination with the other cases. Successful
call times summed to 136.14 hours with overlap and contention.
Use `make tame-parts CASE=2 WORKERS=68` to repeat the case.

## How did the four proofs fit together?

The [combination rule](proof/tame_all.ml) has replayed in stock HOL Light.
It converts each classification back into seed coverage and uses the
upstream `CLASSIFICATION4` theorem. Four results for cases 0, 1, 2 and 3
in the same session imply that every tame graph in `PlaneGraphs` has an
isomorphic representative in the concatenation of the four archives.
The archives can overlap. No uniqueness or minimality follows.

Both `make tame-stock` and `make tame-native` include this implication.
In the combined session we applied it to four actual HOL theorems
and then rewrote the conclusion with the archive equality. We checked
the target up to bound variable names, the empty hypothesis list,
the axioms and the exact audit count. No observation was added by
the final combination.

The first combined run was incremental. We kept the triangle and
quadrilateral theorems in the session while developing the new traversal
for hexagons and pentagons. Its triangle and quadrilateral timings differ
from the separate runs above. The hexagon retries are included in the
[filtered events](results/tame-session.log.gz). Check the counts and
job identities from a clone with just Python, without replaying HOL.

```sh
python3 scripts/tame_session.py | diff -u results/tame-session.json -
```

The [reader](scripts/tame_session.py) requires exactly one success per
job, retries only after refusal, matching program sizes and a final
audit covering all four cases. The reports carry no proof authority.

## Is the concatenation the original Flyspeck archive?

Yes, in the same order. The [OCaml export](scripts/tame_export.ml) selects
the third component of every entry in Flyspeck's
[archive_all.ml](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/formal_graph/archive/archive_all.ml).
This follows the unfiltered branch of
[good_list_archive.hl](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/tame/good_list_archive.hl).
The [script](scripts/tame-archive.sh) pins source and export separately.
Compiling the large literal needed a larger
compiler stack. The export has 19,715 graphs and SHA-256
`00f96f478a02b2860fd3a75903c318c09ed6e8a483f8869dd0ab95a3346027e8`.

We loaded that list independently of the four case definitions. In a
restored stock HOL Light session the [append proof](proof/tame_original.ml)
returned

```
|- APPEND tri_archive (APPEND quad_archive (APPEND pent_archive hex_archive))
   = nc_flyspeck_archive
```

The equality concerns the two ways of specifying the **list**. Its
right-hand side is a new definition using ordinary HOL numerals. This
session uses the Candle port's copies of the graph predicates. It does
not load the full Flyspeck development or discharge its Kepler premises.
The [standalone replay](scripts/tame-identify.sh) is `make tame-identify`.
It needs neither enumeration nor native observations. A fresh stock
replay also proved the equality and checked the four-premise target in
13 min 17 s, after 48 s to compile and run the independent archive export.

## How can I run the combined proof?

`make tame-parts CASE=all WORKERS=36` is the [combined driver](proof/tame_cases.ml).
It makes one table observation, checks and joins each case, combines
the results with `NC_ALL_TAME`, and rewrites the conclusion using the
archive equality. Its final check requires an empty hypothesis list,
the intended statement with `nc_flyspeck_archive`, and one audit entry
per job plus the table. The timing report goes to
`build/tame/parts-all.json`. Leave at least 4 GiB of disk space for the
child counts alone. This is a long run. A single case uses the same
driver and has its own output file.

A fresh run of the new driver for case 0 passed both negative tests
and returned the expected theorem with 12 observations. A second clean
run of this wrapper at the same pin and image hash finished in 16 min
35 s under heavier load. The table took 15.23 s and the pieces including
the join took 75.58 s. The four-case result above comes from the
incremental session. A fresh run of the single command for all four
cases remains a separate reproducibility check.

## What happens when a graph job runs out of space?

During the first hexagon run, some jobs needed more than the original
256 recursive steps along one path. Others filled the interpreter's
48 MiB pair area even with more steps available. On job 14, the
untrusted scheduling tree predicted depth 728. A diagnostic interpreter
with a larger heap used over 73 MB just reconstructing the starting
stack. A refusal makes no audit entry and gives no theorem.

For cases 2 and 3 the [new traversal](src/forest7.sx) finishes each
sibling with a numeric return, releasing its temporary pairs. Its
[proof](proof/tame_forest.ml) uses the same step invariant. It uses
lists of length 512 for pentagons and 1,024 for hexagons as recursion
bounds. On refusal the driver
can try again with [proposed intermediate stacks](proof/tame_guess.ml).
The [path check](proof/tame_path.ml) recomputes each edge independently,
checks the full resulting stack and releases the temporaries. The final
stack must be exactly the original path computation. Both versions use
the same proved 987 bytes and imply the same local coverage statement.

An extended HOL session accepted job 14 with the 51,326-word program
including these hints. On branch 1 it rejected a false intermediate
stack without adding to the audit. Both valid methods gave the same
closed conclusion. These are individual tests. To exercise the two
methods and the negative control on the smaller triangle tree, run
`make tame-path-test WORKERS=6`.

A fresh process passed this test and proved the full triangle case
with intermediate stacks on all eleven jobs. The audit contained
14 calls, one for the table, two for the comparison and eleven for
the classification. The false stack yielded no observation. The test
checks the target and the empty hypothesis list after joining the jobs.

The [untrusted planner](scripts/plan_tree.c) now also predicts the
required length for `forest7`. It charges one step for an empty list,
one plus the child depth for a singleton, and one plus the larger of
the two recursive depths for a head and a nonempty tail. The maxima
on the scheduled pieces were 330 for pentagons and 733 for hexagons.
These refer to the new traversal. The earlier 728 figure concerned
`walk7`. The planner emitted the same cuts as before on all four
inputs, checked byte for byte. An underestimate can lead to rejection.

## Does the LP verifier use the same graph list?

Yes. A separate stock HOL Light proof gives

```
|- tame_archive_lists = nc_flyspeck_archive
```

Run `make kepler-archive` after setup. The [driver](scripts/kepler-archive.sh)
loads the two [archive constructors](scripts/kepler_archive.py). The first
comes from Flyspeck's [good_list_archive.hl](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/tame/good_list_archive.hl),
with its empty selection of test IDs. It constructs the full list from
`Archive_all.tame_list` with the LP arithmetic library at base 200.
The second reads our exported file and uses ordinary HOL numerals. For
example, the LP constructor represents vertex 12 by `D12 _0`. The
[conversion](proof/kepler_archive.ml) uses `Arith_num.NUM_THM` and
`Arith_num.NUM_TO_NUMERAL_CONV` to prove each distinct numeral equality,
then applies congruence through all three list levels. `TRANS` checks
the resulting terms against the two definitions. The proof covers all
19,715 entries in order.

This equality concerns the list alone. It leaves the equivalence of the
graph predicates open. No LP certificates or graph enumeration jobs run
during this test.
