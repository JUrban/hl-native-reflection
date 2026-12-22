# How did one HOL Light session prove Kepler's conjecture?

The [paper](paper/paper.pdf) explains the rule and the proof. Sections 5–8
trace the nonlinear, graph and linear programming results through the final
inference. See [the accompanying scripts](paper/) to check the tables.

On 22 December 2026 the extended kernel returned
[`|- the_kepler_conjecture`](results/kepler-theorem.txt). The same
process unfolded Flyspeck's definition and proved

```
|- !V. packing V
       ==> ?c. !r. &1 <= r
                   ==> &(CARD (V INTER ball (vec 0,r))) <=
                       pi * r pow 3 / sqrt (&18) + c * r pow 2
```

Here `V` is a set of centres in three-dimensional Euclidean space.
For each packing, the same constant `c` works for every radius at
least one. The term in `r pow 2` becomes negligible relative to the
cubic term as the radius grows. Both the named and expanded theorems
have **zero hypotheses and zero free term variables**.

## What does the result rest on?

* HOL Light's kernel and OCaml execution. `check_axioms()` passed
  with the three standard axioms of infinity, choice and extensionality.
* The trusted [`X86_RUN` inference](kernel/run.ml.inc) and its
  [observation boundary](TRUST.md), including the monitor, OS and
  processor agreement with the x86 model. The program correctness
  proof for the 987 interpreter bytes can run in stock HOL Light.
  The Kepler derivation itself requires the extension.
* The [source pins](scripts/fly.sh) for Flyspeck and the Candle port,
  the [HOL Light and s2n-bignum revisions](scripts/setup.sh), and the
  [adaptations](#what-changed-in-flyspeck) determine the definitions
  and proof scripts. In particular, the theorem uses Flyspeck's
  graph predicates and its packing statement.
* The [session audit](results/kepler-audit.json) contains 5,735
  nonlinear and 15,990 graph observations. The session constructed
  all theorems used in the join. It imported no theorems from other
  processes. The log accounts for successful calls in the process,
  without claiming that every call was necessary.

## How were the premises discharged?

The [last Flyspeck file](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/general/the_kepler_conjecture.hl#L70-L94)
uses `Linear_programming_results.linear_programming_results_th` to
rewrite its main implication. The resulting theorem was

```
|- import_tame_classification /\ the_nonlinear_inequalities
   ==> the_kepler_conjecture
```

| Piece | Evidence from the joint session |
| --- | --- |
| Nonlinear inequalities | [All 23,242 cases](FLYSPECK.md#how-do-the-cases-imply-the-nonlinear-premise-of-kepler) supplied 812 prepared inequalities and 541 original inequalities. Flyspeck's own merge proofs gave `|- the_nonlinear_inequalities`. |
| Linear programs | [All 39 files](LP.md#how-long-did-the-full-lp-proof-take) gave 43,078 leaves and every one of the 19,715 archive identifiers exactly once. Ordinary HOL inferences gave `|- linear_programming_results`. |
| Graph classification | The [four case proofs](results/kepler-theorem.txt) used Flyspeck's own graph constants. The kernel identified their concatenated lists with the LP archive by [equality of the literal lists](proof/kepler_import.ml). This yielded `|- import_tame_classification`. |
| Final inference | [Conjunction and modus ponens](proof/kepler_final.ml) discharged both premises. [The closing script](proof/kepler_close.ml) checks the results and the audit. |

The successful run was **incremental**. We continued the 12-worker
nonlinear session through the LPs and geometry, repairing failed proof
scripts and retrying them. We ran each graph case interactively with
up to 68 monitors, retaining its proofs in the same process, then used
the [same join](proof/tame_cases.ml) as the combined driver. Rerunning
the closing script on those theorem values reproduced the conclusion
and a byte-for-byte identical audit.

| Largest face | Jobs proved | Successful retries | Seconds for jobs and case join |
| --- | ---: | ---: | ---: |
| Triangle | 11 | 0 | 31.38 |
| Quadrilateral | 969 | 0 | 2,414.58 |
| Pentagon | 10,645 | 0 | 19,237.60 |
| Hexagon | 4,364 | 92 | 8,599.48 |

The [filtered events](results/kepler-events.log.gz) give these
[case totals](results/kepler-session.json). The 92 hexagon jobs
that were refused on the first attempt succeeded with checked
intermediate stacks. Refusals yielded no theorem. The shared table
took one additional observation and 10.95 seconds. The case timers
exclude preparation of the archive indices, library loading and the
last combination of the four cases. For the last two cases we set
OCaml's `minor_heap_size` to 4,194,304 words and `space_overhead` to
300, compacting once before the pentagon case. These are measurements
on a shared Xeon. Development pauses and proof repairs make the
session lifetime unsuitable as an end-to-end benchmark.

## What can I reproduce?

With Python alone, check the event counts, retry sets, successful job
identifiers and LP inventory against the stored reports.

```sh
python3 scripts/kepler_session.py results/kepler-events.log.gz | diff -u results/kepler-session.json -
python3 scripts/kepler_lp.py results/kepler-lp.txt
```

To construct the proof, follow the [system requirements](README.md#how-can-i-try-it)
and run the [combined driver](proof/kepler.ml) on a trusted Linux x86-64
machine. Allow many hours and substantial RAM and disk space. The
child-count files alone take about 4 GiB. The raw input audit takes
another 1.89 GB. The worker count controls the maximum number of
concurrent monitors.

```sh
make setup candle
make kepler WORKERS=24
grep -E '^NC_(CLOSED|FINAL_OK|KEPLER_OK)' build/join-kepler.log
diff -u results/kepler-audit.json build/kepler/audit.json
```

Expect `NC_FINAL_OK 3 21725` and `NC_KEPLER_OK 3 5735 15990`.
The raw audit stays in `build/kepler/full.audit`. Its
[summary](TRUST.md#what-goes-into-the-kepler-audit) ignores completion
order. Different successful fallback paths can change the input hashes.

**Replay status.** A complete unattended replay of `make kepler` from
a clean checkout remains to be done. A [fresh second process](results/kepler-replay.txt)
on the same host repeated the nonlinear proof with 24 workers. It
then completed all 245 build entries after `nonlinear/merge_ineq.hl`
through the final implication and loaded the graph proofs. This
process reached `|- import_tame_classification ==> the_kepler_conjecture`.
Its [nonlinear audit](results/kepler-replay-audit.json) matched all
5,735 inputs with multiplicity. It stopped before the graph computations.
It used the working tree during development, with no checkpoint restore
or proof imports.

We used DMTCP for separate compatibility tests. A successful restore
resumes the same kernel state, including the observation history. This
also means trusting the checkpoint and restore machinery for that run.
Some large restores failed here. The joint proof kept its HOL process
alive through the stages.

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

## How did the graph proofs transfer?

The earlier standalone graph session used the [Candle port's definitions](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/tame-candle/proof/defs.ml).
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
All four graph cases and both arithmetic premises remain in this test
implication. The joint run discharged them all.
