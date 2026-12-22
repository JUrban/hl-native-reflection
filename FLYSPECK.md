# Can we use the rule on Flyspeck?

## What is the input?

We use the [Candle project's frozen NL corpus](https://github.com/JUrban/flyspeck-candle-project/tree/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4).
A source can generate many individual inequalities. A record identifies one
of them by source name and index. In the ordinary case the record supplies
a box in six real variables and a list of programs. A certificate describes
a tree of subdivisions of the box. Each leaf chooses a program whose value
must be negative throughout that sub-box.

After `make setup` run

```sh
make corpus
python3 scripts/corpus.py | diff -u results/nl-inventory.json -
```

The [inventory](results/nl-inventory.json) is a file check only. The script
joins the parameter list, final table and two result archives by record.
For 5,196 older certificates there is a replacement V4 result with the same
source, index and reported statement digest. The replacements keep the
statements fixed according to those reports. The replay reconstructs the HOL
terms and compares each theorem to its target. The digests serve only
as cross-checks.

| Route | Records | Work to check |
|---|---:|---|
| Ordinary V4 | 23,182 | 17,986 original V4 streams plus 5,196 replacements |
| Sharp | 5 | Monotonicity, point values and six ordinary sub-boxes |
| Arc | 4 | Transformation to arctangent and side conditions |
| Legacy | 51 | Source verifier |
| Total | 23,242 | 812 sources |

For each ordinary stream `scripts/corpus.py` checks that each split chooses
an axis in 1 through 6, each leaf a valid program index and the last token
empties the work list for the first time. The 86,889,799 bytes describe
17,391,869 leaves, at most 34,610 per record and at most 56 pending cells.
We follow the upstream [route selection](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4/onesess/ksreplay.py).
Counting token files would include obsolete files and partial proofs.

`build/corpus.tsv` contains the selected stream paths, SHA-256 digests and
both original and selected `prove_seconds` from the **upstream Candle runs**.
The selected ordinary records sum to 234,654.54 seconds. This is a different
workload from the original mixed fleet. Seven special records have no
`prove_seconds` field. We leave those cells empty. These figures exclude
certificate search. See the [host and load notes](RESULTS.md#a3--can-a-native-call-prove-a-real-inequality).

## What has replayed?

`make candle nl-sources` after setup materializes ordinary definitions
from Candle's `compute.ml` and the pinned NL proofs under `build/nl/`.
The checker represents a value as either a natural number or a pair.
A ball `((p,n),r)` denotes midpoint `(p-n)/s` and radius `r/s`. At
scale `s = 2^40` the arithmetic includes a proof about outward rounding
of products. [The first port](proof/nl_cval.ml) replays through `NL_BSUBN`
with ordinary HOL Light inference. Register spellings such as `al` and `bp`
are hidden during parsing so that local variable names have their intended
meaning. No Candle proof object or evaluation rule is imported.

The [full port](proof/nl_v4.ml) replayed through `NL_CERT_SOUND_V4`
in a fresh stock HOL Light process. Real analysis, the V4 proof and
the numerical test program together took 32 min 44 s on this host. This is the ordinary HOL theorem for a nonempty stack
containing one initial cell. A well-formed list of programs and successful
execution of `nl_cert4` imply that at every point of the real box at least
one of the represented functions is strictly negative. It quantifies over
the subdivision witness. This lets a machine supply *any* successful
witness. The source proof below instantiates this theorem, and the machine proof
justifies using a successful execution.

## How can we run the arithmetic?

After `make setup candle` try `make jet-proof`. The shorter test loads
the arithmetic equations only. `make nl-proof` also loads the real
analysis behind them. Both run in stock HOL Light, extract a bytecode
image from a theorem, then run that image in a separate monitor test.
Logs go to `build/jet.log` and `build/nl-proof.log`.

The [translator](proof/vm_compile.ml) proves a theorem about an abstract
stack machine for each equation. It uses induction on the machine's
remaining instruction count. A successful call must agree with the
equation. Invalid offsets, arithmetic overflow and resource limits can
all lead to rejection. The [linker](proof/vm_prefix.ml) proves a common
prefix of 92 functions once and leaves the application as a parameter.
The [sample](proof/nl_sample.ml) closes the program for the 26 operations
of record 10171 in the expression dump, with a one-leaf witness. Its
12,456 little-endian words have SHA-256
`c699bf5772727d946c87ece9c7c874222fd2d8605f8234c09732ba0b541a4c93`.
The conclusion says that success of the abstract machine on these words
implies `nl_cert4` returns the number one. The numeric inputs here come
from an external file. The theorem does not identify their source.

The [987-byte interpreter](src/vm.S) passes the test and rejects an empty
witness, a trailing leaf, a wrong disjunct and an unfinished split.
`make vm-test` includes the final whole slot of the pair arena and one
allocation too many. An earlier prototype allowed a half slot at the
end of the arena. The corrected bound is 50,331,584 bytes.

## What connects the bytecode to an actual inequality?

`make nl-source-proof` loads Flyspeck's definitions and generates the cases
of `prep-8631418063`. In an incremental HOL Light session we checked the
following implication for case zero, record 10171.

```
(?tokens fuel. nc_run (nc_fetch program) fuel 0 [tokens])
==> ineqm [x1; x2; x3; x4; x5; x6] bounds
          (delta_x4 x1 x2 x3 x4 x5 x6 * -- &1 < &0)
```

Here `bounds` and `program` abbreviate literal terms. The [source step](proof/nl_statement.ml)
proves that the rounded box covers the original domain and the programs
represent the required real expressions. It checks the resulting conclusion
against the generated term up to renaming bound variables. The [link step](proof/nl_link.ml)
composes this implication with the bytecode proof. The V4 reifier produces
12,452 words, SHA-256
`1213608d1afaf03e4d02de2aa9d261de6875bc268c1501f19179c0255c0496e3`.
The monitor accepted the stored one-leaf certificate and rejected the same
four controls as above. A fresh stock HOL Light replay took 62 min 40 s on this shared host,
including the export and the separate numerical tests. The exported program
had the same SHA-256 as in development.

## What did HOL Light prove about the interpreter?

Run `make vm-proof` to replay the [machine theorem](proof/vm_machine.ml)
without the inference enabled. This took 5 min 39 s in a fresh stock HOL
Light on the development host. The interpreter image has SHA-256
`6ef55d95de808b0a06aa85b2cac9489f961252ca20aca2be922bb9943d7fbe09`.
With the ABI and disjointness conditions in [the contract](proof/contract.ml),
the theorem is

```
!m n. m < 2 EXP 64 /\ n < 2 EXP 64
  ==> nc_computes nc_vm_mc m n 0 67108864 T
        (\program stream output. nc_accept program)
```

A zero status at the return address implies that **some** witness and
fuel give an accepting abstract run on the supplied program. The code
gets 64 MiB of stack and returns no output limbs. The witness comes from
the second input, but the theorem deliberately leaves it existential.
A corrupt stream can still succeed if it supplies a valid alternative
witness. A run that exceeds a resource limit gives us no theorem.

HOL Light decodes [the bytes](proof/vm_code.ml). The [storage lemmas](proof/vm_storage.ml)
establish when rewinding the pair arena is safe. [NC_LONG](proof/vm_long.ml)
proves the x86 quotient and remainder loop on two input limbs when the
high limb is smaller than the divisor. The [loop proof](proof/vm_loop.ml)
combines the local proofs for [instruction fetch](proof/vm_fetch.ml),
[operand reads](proof/vm_access.ml), [dispatch](proof/vm_route.ml),
[arithmetic](proof/vm_alu.ml) and [writes](proof/vm_effect.ml).
The [input proof](proof/vm_input.ml) and the [call theorem](proof/vm_machine.ml)
extend the guarantee through initialization and return.

## Which inequalities have we actually proved?

After setup and `make candle`, run `make nl-native`. This includes the
machine and source proofs. Only then does [the test](proof/nl_native.ml)
enable the experimental rule, which imports one observation per successful
case. It checks the resulting HOL theorem against the target produced by
Flyspeck's own case generator up to bound variable names, requires no
hypotheses and checks the audit count. It does not import a statement by
digest. The [trust boundary](TRUST.md) applies to each observation.

The [clean run](results/nl-family-clean.json) repeated the [development
run](results/nl-family.json) for record 10171 and all eight cases of
`prep-QZECFIC wt0` (13067–13074). It took 72 min 24 s on CPU 68 including
startup, the library proofs, four refusal tests and all nine calls. This
target uses the original instruction-by-instruction preparation for
comparison. The [faster method](RESULTS.md#can-we-reuse-the-proof-of-the-calling-convention)
is used in the larger run. The nine theorems establish individual
inequalities, with no recombination of the source cases.

## How does the larger run work?

`make nl-fleet WORKERS=4 FOLDER=v4` starts a fresh HOL Light session and
uses a new directory under `build/`. Choose a fresh name for each run.
Both the development run and a [fresh replay](#did-every-record-pass-in-a-fresh-run)
using the wider reciprocal for every ordinary case have finished.

The [scheduler](scripts/nl_batch.py) groups up to 24 stored certificates
or about 16,000 leaves per worker invocation. Each worker inherits the
library proofs by `fork`, constructs its own theorems, checks the kernel
audit, then exits. [The collector](scripts/nl_report.py) verifies the job
files against the pinned input hashes and counts each record once. The
result is evidence for individual theorems in separate sessions. A job log
cannot be imported as a theorem. The fleet overlay pins a separately built
monitor with a 900 s alarm. The usual monitor's limit is 10 s.

Two closed expressions (8831 and 13504) use the upstream `nl_record0`
adapter. The [wider reciprocal calculation](proof/vm_divrem.ml) addresses
another limit. In `prep-7796879304` the denominator of a fixed-point
reciprocal can exceed one limb. The new equation doubles the denominator
until it exceeds the numerator, then reconstructs the quotient and
remainder. It is proved equivalent to natural division and remainder.
The [linker](proof/nl_wide.ml) changes the bytecode for the reciprocal.
The x86 interpreter and observation rule stay fixed.

### How are the other 60 cases handled?

* Five sharp inequalities attain equality at a corner. We checked derivative
  signs with a [second entry point](proof/nl_gradient.ml), proved the value
  at the corner by ordinary HOL inference, and checked six additional
  sub-boxes with V4. The source proofs rejoin the pieces.
* Four inequalities use inverse trigonometric functions. We checked the
  rewritten expressions and seven side conditions with V4, then used
  [the arc proof](proof/nl_special.ml) to get the original statements.
  The [eleven token streams](data/arc) were regenerated with the untrusted
  upstream search program. To repeat the search after a run, compile
  `build/fly/nl-fleet-v4/csearch/nlsearch4.c` with GCC and `-lm` to
  `build/nlsearch4` and run
  `python3 scripts/arc_search.py build/v4/replay.log build/new-arc`.
* The 51 legacy inequalities use Solovyev's source verifier. The
  [driver](proof/nl_extra.ml) requires no machine observations on this route.

All 60 results passed in three development sessions. See the
[per-case table](results/nl-extras.tsv) and the [log audit](scripts/nl_aux_report.py).
The legacy run completed with zero observations. The formal interval
verifier needs the dimensions of Cartesian powers. The [adapter](scripts/formal.py)
uses HOL Light's type numeral decoder for this bootstrap, where dimensions
can have nested bit constructors.

| Route | Cases | Successful observations | Sum of wall times (s) | Available upstream times |
| --- | ---: | ---: | ---: | ---: |
| Legacy | 51 | 0 | 187.27 | 49 |
| Arc | 4 | 11 | 9.46 | 4 |
| Sharp | 5 | 11 | 171.51 | 0 |

The timers start after source case generation and reading token files.
They include the per-case HOL proof, including any native calls. These
development sessions already had the common program proofs, including
the gradient entry used by the sharp cases. A cold run pays that cost
once. The seven missing upstream times are empty fields. The final
digest is of our printed theorem and depends on printer settings. It is
not compared with Candle's digest. The actual statement check in HOL is
alpha-equivalence to the generated case, with no hypotheses.

## How many records passed?

All **23,242** records passed across the development sessions. The
[summary](results/nl-summary.json) accounts for 23,204 native observations.
These are successes contributing to the recorded results. Earlier probes,
the nine-case regression run and unsuccessful attempts are excluded.
A [separate single-session proof](#can-one-session-combine-nonlinear-theorems)
uses the same certificates.
The inventory, logging and timing tools are separate from the HOL proofs.

| Leaves per ordinary record | Records | Prepare in HOL (s) | Native inference and final MP (s) | Upstream Candle (s) |
| --- | ---: | ---: | ---: | ---: |
| 1 | 15 | 17.85 | 3.56 | 6.17 |
| 2–50 | 1,219 | 2,521.45 | 512.11 | 1,323.81 |
| 51–500 | 14,934 | 20,558.85 | 22,106.66 | 64,031.80 |
| 501–1,150 | 3,356 | 5,626.16 | 12,754.64 | 36,320.85 |
| 1,151–34,610 | 3,658 | 9,421.80 | 52,607.90 | 132,971.91 |
| Total | 23,182 | 38,146.12 | 87,984.88 | 234,654.54 |

The **35.04 hours** here and **65.18 hours** in the selected upstream V4
rows are sums of per-record wall times. The smaller trees cost more here.
For large trees the relation reverses. See [the host and load notes](RESULTS.md#a3--can-a-native-call-prove-a-real-inequality).
Workers overlapped on a shared host, in groups of up to 36. These totals
exclude startup, the common proof, generating the source family, reading
certificates, printing and checking the final statement, and retry time.
Record 16608 had the largest tree and the longest successful call
(187.48 s). It was one of 959 records in the final 454 batches.
No batch in that last group reported a failure.

Of the ordinary records, 16,146 used the original fast compiler and the
rest used the wider reciprocal. Two closed cases and twenty other early
refusals were repaired before collection. We retained only successful
proofs and reran cases which hit the short timeout using the longer
monitor. The [full ordinary table](results/nl-v4.tsv.gz) has one line per
record in global order. SHA-256 of the decompressed TSV is
`0e584f5ba474c637c4e27066934046726adff4a2a42503263c3861057c623c38`.

After `make corpus`, check the stored tables independently of the prover.

```sh
python3 scripts/nl_summary.py results/nl-v4.tsv.gz results/nl-extras.tsv | diff -u results/nl-summary.json -
```

This checks the disjoint union, selected inputs, source indices,
available upstream timings and observation counts. Rebuilding the
theorems requires the fleet replay.

## Did every record pass in a fresh run?

Yes. The [fleet script](scripts/nl-fleet.sh) started a new HOL Light
process with the extended kernel and compact audit. All 1,601 batches
finished with **zero failures**. The parent then proved the other 60
inequalities. This gave 23,242 individual theorems with 23,204 contributing
observations, plus nine preliminary test calls excluded from the count.
The [new ordinary table](results/nl-replay-v4.tsv.gz) and
[exceptional cases](results/nl-replay-extras.tsv) match the development
tables on every record number, source, certificate hash, upstream timing
and printed conclusion digest. The HOL checks use terms directly.

The script took **3 h 39 min 3 s** on `ar-1` with 28 workers. This
includes loading HOL, the program proofs, the preliminary tests, job
creation, all replays and the reports. The pinned inputs and dependencies
were already present. Graph jobs and other proof sessions ran concurrently.
To repeat it after setup, use `make nl-fleet WORKERS=28 FOLDER=clean-v4`
with an unused folder. This was a fresh process during development.
The run started at `cd819ac` and loaded the updated template helper
from `2e68977` as well. It used the original source derivation.

The [new sums](results/nl-replay-summary.json) for the ordinary records
were 55,251.11 s for preparation and 145,696.73 s for the calls and
final proof steps, **55.82 hours** together. The development run took
35.04 hours by the same accounting. Both totals include overlap.
The new run used the wider reciprocal everywhere, adding 82 program
words on 16,146 records. The other program lengths were unchanged.
The change of host load and configuration prevents attributing the
difference to that compiler change.

After `make corpus`, check the [summary](scripts/nl_summary.py) and
compare the two runs in Bash. These comparisons omit local timings
and the ordinary program lengths.

```bash
python3 scripts/nl_summary.py results/nl-replay-v4.tsv.gz results/nl-replay-extras.tsv | diff -u results/nl-replay-summary.json -
diff -u <(gzip -cd results/nl-v4.tsv.gz | cut -f1-4,8-) <(gzip -cd results/nl-replay-v4.tsv.gz | cut -f1-4,8-)
diff -u <(cut -f1-4,6- results/nl-extras.tsv) <(cut -f1-4,6- results/nl-replay-extras.tsv)
```

## Can one session combine nonlinear theorems?

Yes. **All 23,242 source inequalities occur in one universally quantified
theorem.** A fresh extended HOL Light session started with an empty audit.
It used up to twelve monitors at a time. Every proof used in the join
was built in that session. Run the following after setup and `make candle`.

```sh
make nl-join GROUP=all METHOD=series WORKERS=12
```

| Block | Cases | Successful observations | Elapsed seconds |
| --- | ---: | ---: | ---: |
| [Ordinary](results/nl-series-v4.json.gz) | 23,182 | 5,713 | 7,742.83 |
| [Legacy, arc and sharp, then final join](results/nl-series-extras.tsv) | 60 | 22 | 508.52 |
| Total | 23,242 | 5,735 | 8,251.35 |

The two phases took **2 h 17 min 31 s** on the shared Xeon. This excludes
loading the libraries, compiling the common ordinary program, the
subsequent explicit quantification and the diagnostic split. From starting
the prover through the initial join took about 4 h 18 min. The special
cases include compiling the gradient program. The 51 legacy inequalities
used the source verifier with the native switch off. The arc and sharp
cases used eleven observations each. The 28-worker replay of individual
proofs was a different experiment.

The two ways to group the work are complementary.

* [One interpreter call](proof/nl_many.ml) can check several certificates.
  The result implies a conjunction of source statements. In
  [two groups of eight](RESULTS.md#can-one-observation-check-eight-small-records)
  this reduced total time including the common source proofs by about
  24% and 14% respectively.
* [Several calls](proof/vm_parallel.ml) can run in OCaml threads within
  one HOL session. Only `X86_RUN` runs in a worker. The parent prepares
  proofs and [combines the results](proof/nl_pipeline.ml) in the original
  order. The proof of the conjunction uses ordinary `CONJ`. The parent
  checks the statement against the original case list and verifies that
  there are no hypotheses and one audit entry per successful call.

A first test joined four calls on the eight one-leaf examples. Run
`make nl-join GROUP=small WORKERS=4` for the 1,234 V4 records with
at most 50 leaves. `GROUP=v4` selects all 23,182 ordinary cases.
Both settings group up to eight records per observation, putting
a long stream in its own group. The monitor can still refuse a call.
Inspect `build/join-small.json` after a successful small run.

The [threaded route](scripts/nl-join.sh) needs one process to generate
all the source proofs. Only the monitor work overlaps. The compact audit
reduces memory, while source preparation still costs significant time.
In an [interactive session](results/nl-join-small.json) all 1,234 small
records were joined with no hypotheses in 1,777.18 seconds using
four monitor threads. The 155 successful calls used the direct compiler
and the earlier numeral audit. The time includes reading the records,
preparing source proofs, calling the monitor and assembling the theorem.
It excludes loading the library and compiling the common prefix.
Other jobs were active. The script replays with the compact audit.

For a second strategy, add `METHOD=series`. It reuses a [theorem for
variable bounds](proof/nl_bounds.ml) when possible, starts a new group
at each change of expression program, and supplies that program just
once per group. On the [same 1,234 cases](results/nl-series-small.json)
this took 573.08 seconds with four threads and 258 calls. Most of the
difference came from the [HOL proof stages](RESULTS.md#how-much-did-batching-save-on-the-smallest-records).
The result file for this method is `build/join-series-small.json`.

With up to twelve monitors the [complete ordinary run](results/nl-series-v4.json.gz)
proved **one conjunction of 23,182 inequalities with no hypotheses**. The parent
used the variable-bounds proof 22,366 times, the shorter reconstruction
816 times and the original fallback zero times. It checked the goals
and hypotheses after each group and the full conclusion at the end.
The 5,713 successful observations consumed 34,760,556 input tokens.
The ordinary phase took 7,742.83 wall seconds after library and common
program loading. See the [timing breakdown](RESULTS.md#how-much-work-did-the-full-ordinary-join-take).
Use `make nl-join GROUP=v4 METHOD=series WORKERS=12` to stop there.

For a separate [stock HOL comparison](proof/nl_routes_test.ml), use
`make nl-routes`. This selects the first ordinary record from each
of 752 sources, plus the last from each of the 323 sources with at least
eight ordinary records. For each of these 1,075 examples, the test
compares the two interpreter calls as HOL terms, the two implications,
and the source conclusion. It never runs those calls. The report in
`build/nl-routes.json` lists the record numbers and counts the uses
of the variable-bounds proof, shorter reconstruction and original route.

The [development run](results/nl-routes.json) compared the same sample
in a loaded extended session with the native switch off and an unchanged
audit. All 1,075 agreed up to alpha-equivalence. The variable-bounds
rule applied 644 times and the shorter derivation 431 times. None
needed the last fallback in this sample. A fresh stock HOL Light
replay on CPU 78 took 108 min 44 s including loading the libraries
and produced a byte-for-byte identical report. Check with
`cmp results/nl-routes.json build/nl-routes.json` after the replay.
The comparison says nothing about acceptance of the subdivision
witnesses.

`GROUP=mixed` adds all 60 special cases to the small records. `GROUP=all`
adds them to the complete ordinary list. [The last step](proof/nl_combine.ml)
joins four blocks in order, ordinary, legacy, arc and sharp. It keeps
the native switch off during the legacy part and requires 22 additional
observations for the remaining nine cases. The ordinary timing report
and the extras TSV are separate.

Appending [the 60 special cases](results/nl-mixed-extras.tsv) to the
155-call proof took another 737.95 seconds in the same interactive
session. This includes first use of the gradient program. We obtained
one theorem for **1,294 records**, with 177 observations for
the contributing proofs. The session also contained earlier tests.

### What does the conjunction say?

The source formulas can have free variables even when the theorem has
no hypotheses. In HOL those variables are arbitrary. For example, the
mixed conjunction had six free real variables, `x1` through `x6`. The
[final step](proof/nl_close.ml) uses ordinary `GEN_ALL` to quantify every
free variable over the entire conjunction. It checks that no hypotheses,
free term variables or type variables remain, that the audit length is
unchanged and that specialization with `SPEC_ALL` recovers the source
conjunction. This step succeeded on both small conjunctions, the mixed
result, the ordinary conjunction and the full result. It refused a test
theorem with an added hypothesis.

The full theorem quantifies the six real variables `x1` through `x6`.
One can specialize the theorem at any six real arguments and then
extract any one of the recorded inequalities. Different inequalities
may be used with different arguments. This statement concerns the
specific cases produced by the source generator. A [further proof](#how-do-the-cases-imply-the-nonlinear-premise-of-kepler)
assembles the unsplit inequalities used elsewhere in Flyspeck.

After the timed join, [a HOL routine](proof/nl_inventory.ml) splits
the specialized conjunction with `CONJ_PAIR`. A [report](scripts/nl_inventory.py)
compares the printed theorem digests in order with the two individual
replay tables. All 23,242 matched for the full theorem, all 1,294
for the mixed theorem and all 1,234 for the small shared-program proof.
This is a regression test tied to the printer. HOL checks the actual terms during the proof. Neither the
digests nor the stored measurements are premises.

### How can I check the record order?

Run this with Python alone from a clone.

```sh
python3 scripts/nl_inventory.py all results/nl-series-all.log.gz | diff -u results/nl-series-all.json -
```

The [filtered log](results/nl-series-all.log.gz) records input order,
completion of each group, the special cases and one printed digest
per conjunct. It preserves the development session's order of checks.
We first split the original conjunction, then quantified the ordinary
and full theorems separately. Both checks saw the final audit of 5,735.
We repeated the split after specializing the quantified result. All
23,242 digests were identical in order. The [script](scripts/nl-join.sh)
now quantifies the final result before splitting it. In HOL, `get_result ()` returns the theorem. The function
prevents the interactive printer from displaying all 23,242 formulas
on definition.

The following also reproduce the group timings and exceptional table
from the stored events after `make corpus` and `make vm-test`. Use Bash.

```bash
gzip -cd results/nl-series-all.log.gz >build/unified-events.log
python3 scripts/nl_join.py v4
python3 scripts/nl_extra.py
python3 scripts/nl_join_report.py v4 build/unified-events.log | cmp <(gzip -cd results/nl-series-v4.json.gz) -
python3 scripts/nl_aux_report.py build/unified-events.log --table build/audited-extras.tsv
cmp results/nl-series-extras.tsv build/audited-extras.tsv
```

## How do the cases imply the nonlinear premise of Kepler?

The session that proved the 23,242 cases has now also derived

```
|- prepared_nonlinear
|- nonlinear
|- the_nonlinear_inequalities
```

The last constant is defined by the six groups in
[Flyspeck's main statement](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/general/the_main_statement.hl#L55-L59).
The inference switch is off for reconstruction. The final theorem has
no hypotheses, `check_axioms()` passes and the audit still has 5,735
entries at this point. The same process then continued through
Flyspeck's LP and geometry proofs and the graph classification.
The [final inference](proof/kepler_final.ml) used this theorem directly
to prove [Kepler's conjecture](KEPLER.md).

1. [Split the universal theorem](proof/nl_reassemble.ml) with `SPEC_ALL`
   and `CONJ_PAIR`. Check the names and indices from `corpus.tsv` against
   all 23,242 entries of `Break_case_exec.all_parameters`. Reorder the
   actual theorems by source and index. No saved result is imported.
2. Run Flyspeck's [preparation and subdivision proofs](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/nonlinear/break_case_exec.hl)
   for each of the 812 sources. At each requested leaf check the
   conclusion up to alpha-equivalence and check for no hypotheses.
   Supply the theorem to `PROVE_HYP`. This approach follows the
   [Candle one-session reconstruction](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4/onesess/ks_step3.ml).
   A control replacing case zero of `prep-8631418063` by `TRUTH` failed
   at the conclusion check.
3. [Extract the proofs](scripts/nl_reassemble.py) from the pinned
   [mk_all_ineq.hl](https://github.com/flyspeck/flyspeck/blob/1ce0353008eba83d3c76ae9a25c3c242e4802d53/text_formalization/nonlinear/mk_all_ineq.hl),
   skipping the serialization interface. Four prepared theorems prove
   `delta_ineq_v6`, needed by some of the other proofs. Discharge it
   and combine the prepared theorems in `Prep.prep_ineqs` order.
   Flyspeck's tactics derive 541 inequalities from this conjunction,
   omitting deprecated quadrilateral inequalities as upstream does.
   [The final proof](proof/nl_conclusion.ml) applies the implication
   from `nonlinear` to the six groups.

The [filtered transcript](results/nl-reassembled.txt) shows both passes.
Loading the 541 implications took 248.44 CPU seconds. With those lemmas
loaded, repeating the source reconstruction with per-source leaf counts
and deriving the final result took 211.19 CPU seconds. The input check
also rejected the joined theorem with an added hypothesis.

After `make setup candle`, use `make nl-reassemble WORKERS=12`. This
extends the full join and writes `build/join-series-all-reassembled.log`.
Allow hours for a fresh run. The development proof ran interactively
in the existing session. The new one-command replay has yet to be
timed from scratch.
