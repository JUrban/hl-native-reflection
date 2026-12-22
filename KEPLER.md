# How close is a single HOL Light proof of Kepler?

In [one HOL Light session](results/kepler-theorem.txt) we have reached
`|- import_tame_classification ==> the_kepler_conjecture`. The LPs
and nonlinear inequalities have been discharged. The triangle and
quadrilateral cases passed with Flyspeck's definitions. We still need
the pentagon and hexagon cases and the final inference.

## How is the joint run set up?

After `make setup candle`, `make kepler WORKERS=24` starts the
[development driver](proof/kepler.ml). This is an in-progress replay
target. It builds the graph jobs, proves the nonlinear premise, continues
through the full Flyspeck build including LPs, and requests a second
round of graph computation under Flyspeck's definitions. Allow many
hours. The log is `build/join-kepler.log`.

The [final inference](proof/kepler_final.ml) checks the literal archive
equality, folds the graph theorem into the named classification premise,
and applies the main implication. It checks both the name and the full
packing bound, with no hypotheses. The [audit](TRUST.md#what-goes-into-the-kepler-audit)
must cover 5,735 nonlinear and 15,990 graph observations. The driver
requires the original three axioms throughout. These are acceptance
criteria for the run.

The joint run keeps its HOL process alive between stages. In development
we used DMTCP for separate compatibility tests. A successful restore
resumes the same kernel state, including the observation history. This
also means trusting the checkpoint and restore machinery for that run.
Some large restores failed here. We started a second fresh replay for
recovery and keep the proofs from different processes separate.

A [fresh second process](results/kepler-replay.txt) on the same host
repeated the nonlinear proof with 24 workers. It then completed all
245 build entries after `nonlinear/merge_ineq.hl` through the final
implication and loaded the graph proofs. This process reached
`|- import_tame_classification ==> the_kepler_conjecture` with
[5,735 nonlinear observations](results/kepler-replay-audit.json).
It stopped before the graph computations. It used the working tree
during development, with no checkpoint restore or proof imports.

A separate test with the extracted definitions used a prior table
observation. The standalone driver refused the nonempty log. The
joint driver preserved the original entry and added exactly 12 successful
calls for the triangle case, including a new table proof. It returned
the closed classification for `planeGraphsP 0` and `tri_archive`.

## What does Flyspeck require?

The [last file](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/general/the_kepler_conjecture.hl#L70-L94)
uses `Linear_programming_results.linear_programming_results_th` to
simplify the antecedent of its main implication. We obtained
`The_kepler_conjecture.tame_nonlinear_imp_kepler_conjecture` in the joint run.

```
|- import_tame_classification /\ the_nonlinear_inequalities
   ==> the_kepler_conjecture
```

The [LP proof](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/tame/linear_programming_results.hl)
runs Flyspeck's verifier over the archive. The [file checks](LP.md#how-long-did-the-full-lp-proof-take)
took 5 h 1 min with no additional native calls. The shorter
`Build.build_sequence_main_statement` skips the LP proof.

| Piece | Evidence | What remains |
| --- | --- | --- |
| Nonlinear premise | [One theorem](FLYSPECK.md#how-do-the-cases-imply-the-nonlinear-premise-of-kepler) from all 23,242 cases, using 5,735 observations | Discharged |
| Archive | [Equality](proof/kepler_import.ml) between the LP and graph lists in the joint session | Prove equality with the concatenation of the four case archives in this session |
| Graphs | [All four cases](TAME.md) for the port's definitions, [first two cases](results/kepler-theorem.txt) for Flyspeck's definitions | Finish the enumeration under Flyspeck's declarations |
| LP and main implication | Archive well-formedness, [all LP certificates](LP.md), full geometry through the final implication | Discharged LPs |
| Final application | Proposed | Apply `MP` to that implication and the conjunction of the two premise theorems, check the exact conclusion, hypotheses, axioms and observation history |

The 28-worker replay covered individual nonlinear records. The fresh
clone checked a mixed subset, the triangle classification and the graph
archive join, among [other tests](RESULTS.md#which-checks-passed-in-a-fresh-clone).
Neither replay repeated the four-case enumeration from scratch.

## Can the two libraries coexist?

Simply loading `Multivariate/flyspeck.ml` after the x86 contract failed
in `metric.ml`. The parser interpreted `top` as a list component from
the x86 library. The [existing loader](proof/nl_spaces.ml) hides that
spelling. It also [separates the two meanings of `eventually`](scripts/port.py)
and [disambiguates matrix scaling](proof/nl_background.ml).
The native rule's bootstrap is unchanged.

With these adaptations the session holding the nonlinear theorem
continued past `nonlinear/merge_ineq.hl` through `volume/vol1.hl`
and `hypermap/hypermap.hl`. Both loaded with the switch off, three
standard axioms and the same 5,735 observations. The
[driver](proof/kepler_compat.ml) checks the axioms and audit after
each file. It stops before the old serialization path. The
[selected log lines](results/kepler-probe.txt) include the failed direct
load, the two successful files, and a refusal to continue through the
serialization file. The indices in this log count build entries from
zero. The build list includes repeated files.

The same session reached entry 183, `../formal_lp/hypermap/verify_all.hl`.
It still had three axioms and 5,735 observations. This was incremental,
with failed proof scripts repaired and retried. The [source adapter](scripts/kepler.py)
generates the changed files from the pinned Flyspeck sources. In
particular, the nonlinear and LP libraries both name a constant
`list_sum`. The LP code uses `foldr` and the nonlinear code uses
`ITLIST`. List induction proves the equation expected by the LP code
for the constant already defined by the nonlinear library. This keeps
all later statements about the same function.

Flyspeck took 1,848 seconds in `tame/good_list_archive.hl`, including
construction of the archive term and the proof that every list meets
the LP verifier's structural requirements. The graph classification,
which quantifies over *all* tame plane graphs, is a different claim.

After `make setup candle`, start a separate process with an empty audit.
Choose one endpoint. The longer runs may take many hours and are
development probes.

```sh
make kepler-probe                         # through hypermap
make kepler-probe STOP=before-lp          # load the LP checker
make kepler-probe STOP=reduction          # geometry, with all computations as premises
make kepler-probe STOP=lp-trial           # compare two LP proof optimisations
make kepler-probe STOP=lp-baseline        # all LPs, original sums, no product cache
make kepler-probe STOP=lp                 # also verify the certificates
make kepler-probe STOP=implication        # continue to the final implication
```

The [shell driver](scripts/kepler-probe.sh) records the first failure
or the last successful file in `build/kepler-<endpoint>.log`. The LP
and implication endpoints also check the expected theorem and empty hypotheses.
For incremental development with a private DMTCP installation, the
first two stages can be separated as follows. Use fresh checkpoint names.

```sh
make nl-sources overlay
scripts/checkpoint.py --native --save kepler-merge proof/nl_merge.ml
scripts/checkpoint.py --from kepler-merge --save kepler-hypermap proof/kepler_next.ml
```

## What changed in Flyspeck?

The [source adapter](scripts/kepler.py) reads pinned files and writes
local copies under `build/kepler`. The joint run uses Flyspeck's original
`general/the_main_statement.hl` and `general/the_kepler_conjecture.hl`.
After proving the named proposition it unfolds the former's definition
and checks the [explicit formula](proof/kepler_import.ml) up to renaming
bound variables. This checks the statement in the loaded theory. The
definitions of `packing` and the other symbols still matter.

| Kind of adaptation | What the joint proof uses |
| --- | --- |
| Proof scripts | `WRGCVDR`, `local_lemmas`, `counting_spheres`, `CKQOWSA_3`, `tame_opposite`, `FNJLBXS`, `deformation`, `HIJQAHA`, `tame_list` and `reduction4` have proof repairs for current tactics or library lemmas. The theorem statements stay in place. |
| Parser and names | [Hide](proof/nl_spaces.ml) `top` and register names. [Matrix scaling](proof/nl_background.ml), [net convergence](scripts/port.py) and the local fan order use the separate constants `nc_matrix_cmul`, `nc_net_eventually` and `nc_fan_order`. [Graph proofs](proof/kepler_graph.ml) hide `last`, `tgt` and `root` when parsing local variables. |
| Shared definitions | The `ssrfun`, `ssrbool` and `ssrnat` module bodies agree after removing loader directives, the `Ssreflect` open and whitespace. The adapter loads each once. It proves the `foldr` equation for `list_sum` by induction. The graph code derives the option equations for `Ssrfun.omap` by unfolding its definition. |
| Graph interface | [The interface](proof/kepler_defs.ml) derives the equations for `sumn`, `flatten` and `cat`. It uses Flyspeck's `map_MAP`, `C_EL` and `not_equal` to rewrite three theorems. All use the original graph constants. |
| Archive and LPs | OCaml compiles the archive data separately. HOL proves equality of the two literal lists. The [LP driver](proof/kepler_lp.ml) changes file order, graph term construction, product reuse and addition order. Flyspeck's proof of `ALL` combines the results. |
| Focused tests only | [The small graph test](scripts/kepler_defs.py) extracts definitions, replaces `new_definition'` with `new_definition` and proves `map = MAP` by induction. The [geometry test](proof/kepler_reduction.ml) stops before the last LP rewrite. Neither shortcut is in the joint run. |

## What still needs a graph proof?

The graph session used the [Candle port's definitions](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/tame-candle/proof/defs.ml).
The
[interface](proof/kepler_defs.ml) instead opens Flyspeck's three
modules. It derives the recursion equations for `sumn` and `flatten`
from `Seq.foldr`, proves `cat = APPEND`, and uses the original
`C_EL`, `not_equal` and `map_MAP` equations to put three definitions
in the form expected by the enumeration proofs. The rotations and
`iso_fgraph` also come from Flyspeck. The geometry session proved
[both isomorphism lemmas](results/kepler-reduction.txt) with those
definitions. For example, `ISOTEST_SOUND` says
`!f1 f2 ph. x_isotest f1 f2 ph ==> iso_fgraph f1 f2`. The proposed
vertex map `ph` can come from an untrusted search.

`make kepler-graph-bridge` passed in a fresh stock HOL Light process.
This [focused test](scripts/kepler_defs.py) extracts the relevant
definitions from the pinned files, replaces the guarded
`new_definition'` with HOL Light's `new_definition`, and proves
`map = MAP` directly. It runs the enumeration lemmas through
[the four-case implication](proof/tame_all.ml) and checks the final
statement after rewriting the combined archive to the literal
19,715-graph list. The conclusion still has **four antecedents**.
This test makes no native observations.

The [geometry probe](proof/kepler_reduction.ml) goes further. It loads
the actual modules through the LP verifier, skips the certificate run
and continues through `general/audit_formal_proof.hl`. It takes the
prefix of Flyspeck's final file up to the rewrite by the LP theorem.
The full build uses the entire file. The graph proofs use the existing
`Ssrfun.omap`, with its recursion equations derived by unfolding three
definitions. The [archive proof](proof/kepler_import.ml) uses
`IN_SET_OF_LIST` and a proved equality of literal lists to turn the
classification into exactly `import_tame_classification`.

An incremental run and a fresh `scripts/kepler-probe.sh reduction`
proved [the reduction](results/kepler-reduction.txt) with three axioms
and zero native observations. Both checked the expanded packing bound.
All four graph cases and both arithmetic premises
remain in the implication. The joint run must prove them in one process.
No saved digest, output log or theorem from another HOL process
can supply these premises.
