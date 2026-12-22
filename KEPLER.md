# How close is a single HOL Light proof of Kepler?

The session that proved the nonlinear premise has loaded Flyspeck's
LP verifier and proved `ALL good_list` for the 19,715 graph archive
entries. A separate geometry session has proved an implication from
the four graph cases, LPs and nonlinear inequalities to Kepler using
Flyspeck's own graph definitions. We have **not** proved
`|- the_kepler_conjecture`.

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

A separate test with the extracted definitions used a prior table
observation. The standalone driver refused the nonempty log. The
joint driver preserved the original entry and added exactly 12 successful
calls for the triangle case, including a new table proof. It returned
the closed classification for `planeGraphsP 0` and `tri_archive`.

## What does Flyspeck require?

The [last file](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/general/the_kepler_conjecture.hl#L70-L94)
uses `Linear_programming_results.linear_programming_results_th` to
simplify the antecedent of its main implication. We expect
`The_kepler_conjecture.tame_nonlinear_imp_kepler_conjecture` to have the form

```
|- import_tame_classification /\ the_nonlinear_inequalities
   ==> the_kepler_conjecture
```

The [LP proof](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/tame/linear_programming_results.hl)
runs Flyspeck's verifier over the archive. We can use that proof for
the first attempt. A [native arithmetic check](LP.md) can wait until
we know where the verifier spends its time. The shorter
`Build.build_sequence_main_statement` skips the LP proof.

| Piece | Evidence | What remains |
| --- | --- | --- |
| Nonlinear premise | [One theorem](FLYSPECK.md#how-do-the-cases-imply-the-nonlinear-premise-of-kepler) from all 23,242 cases, using 5,735 observations | Use the theorem directly in the final inference |
| Archive | [Equality](proof/kepler_import.ml) between the LP archive and the concatenation of the four case archives in the geometry session | Repeat in the joint session |
| Graphs | [All four cases](TAME.md) for the port's definitions, plus [the implication](#what-still-needs-a-graph-proof) with Flyspeck's definitions | Run the enumeration again under the actual declarations in the joint session |
| LP and main implication | Archive well-formedness, [LP experiments](LP.md), geometry through Flyspeck's theorem audit | Finish the LP certificates and repeat the geometry in the joint session |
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

## What still needs a graph proof?

The graph session used the [Candle port's definitions](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/tame-candle/proof/defs.ml).
The
[interface](proof/kepler_defs.ml) instead opens Flyspeck's three
modules. It derives the recursion equations for `sumn` and `flatten`
from `Seq.foldr`, proves `cat = APPEND`, and uses the original
`C_EL`, `not_equal` and `map_MAP` equations to put three definitions
in the form expected by the enumeration proofs. The rotations and
`iso_fgraph` also come from Flyspeck. The isomorphism test still has
to prove its soundness with these definitions.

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

An incremental run proved [the reduction](results/kepler-reduction.txt)
with three axioms and zero native observations. It checked the expanded
packing bound too. All four graph cases and both arithmetic premises
remain in the implication. The joint run must prove them in one process.
No saved digest, output log or theorem from another HOL process
can supply these premises.
