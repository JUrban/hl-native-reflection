# How close is a single HOL Light proof of Kepler?

We have proved the nonlinear premise in a focused extended HOL Light
session. The remaining work is to check the main development with the LP
verifier, connect the graph predicates, and combine the actual theorems
in one session. We have **not** proved `|- the_kepler_conjecture`.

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
| Nonlinear premise | [One theorem](FLYSPECK.md#how-do-the-cases-imply-the-nonlinear-premise-of-kepler) from all 23,242 cases, using 5,735 observations | Load the same declarations and prove the premise in the joint theory |
| Archive | [Stock HOL equality](TAME.md#does-the-lp-verifier-use-the-same-graph-list) for both constructions of the 19,715 entries | Apply the conversion to the full build's archive definition |
| Graphs | [All four cases](TAME.md), using 15,990 observations in a separate session | Prove classification for Flyspeck's actual predicates |
| LP and main implication | Upstream source, [input survey](LP.md) | Run and check the resulting theorems here |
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
zero. The build list includes repeated files. Compatibility of the full
sequence and the total time remain open.

After `make setup candle`, start a separate process with an empty audit.
Choose one endpoint. The longer runs may take many hours and are
development probes.

```sh
make kepler-probe                         # through hypermap
make kepler-probe STOP=before-lp          # load the LP checker
make kepler-probe STOP=lp                 # also verify the certificates
make kepler-probe STOP=implication        # continue to the final implication
```

The [shell driver](scripts/kepler-probe.sh) records the first failure
or the last successful file in `build/kepler-<endpoint>.log`. The two
longest options also check the expected theorem and empty hypotheses.
For incremental development with a private DMTCP installation, the
first two stages can be separated as follows. Use fresh checkpoint names.

```sh
make nl-sources overlay
scripts/checkpoint.py --native --save kepler-merge proof/nl_merge.ml
scripts/checkpoint.py --from kepler-merge --save kepler-hypermap proof/kepler_next.ml
```

## What still needs a graph proof?

The graph session used the [Candle port's definitions](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/tame-candle/proof/defs.ml).
For a joint run, load the Flyspeck declarations first. Supply the
enumeration proofs with the equations they use, proved from those
declarations. In particular check `Seq.map_MAP`, `Tame_list.filter_FILTER`,
`Tame_defs2.C_EL`, and the recursion equations for `sumn`. Also compare
the definitions of rotations and `iso_fgraph` used in the isomorphism
test. A matching name alone cannot identify two predicates.

Then repeat the four-case proof with the resulting interface and use
the archive equality and `IN_SET_OF_LIST` to obtain the membership
statement. No saved digest, output log or theorem from another HOL
process can supply either premise.
