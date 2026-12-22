# What have we measured?

## A1 · How much does a complete inference cost?

Each cell gives the median wall time in seconds for three successful
conversions on one pinned logical CPU of a shared Xeon Platinum 8173M.
The [raw observations](results/a1.csv) include timeouts. Inputs are two
deterministic dense natural numbers of the given bit length. The
[benchmark](scripts/bench.ml) checks the exact conclusion and empty
hypotheses against an independent Zarith calculation **after** timing.

| Bits per input | Native add | Derived add | Native multiply | Derived multiply |
| ---: | ---: | ---: | ---: | ---: |
| 64 | 0.01006 | 9.704e-05 | 0.009218 | 0.00227 |
| 256 | 0.01007 | 0.0003209 | 0.009421 | 0.03438 |
| 1,024 | 0.01043 | 0.001246 | 0.00969 | 0.222 |
| 4,096 | 0.01134 | 0.004421 | 0.01138 | 1.743 |
| 16,384 | 0.01681 | 0.01927 | 0.01874 | 13.66 |
| 65,536 | 0.04179 | 0.07934 | 0.05912 | 30 s cutoff |
| 262,144 | 0.1434 | 0.3713 | 0.2253 | 30 s cutoff |
| 1,000,000 | 0.5333 | 1.95 | 1.015 | 30 s cutoff |

The native columns include program specialization, input traversal,
monitor verification and launch, actual arithmetic, output term construction
and the derived conversion. Preparing the input HOL terms, loading HOL and
proving the generic program theorems are outside both timers. The comparison
is with `NUM_ADD_CONV` and `NUM_MULT_CONV` in the same process image.
Each timed conversion starts in a fresh fork, with a 12 GiB address-space
limit and a 30 s alarm. The order alternates within each pair. A timed-out
route has no further trials at that size. The next size is still attempted.
The 30 s entries give no estimate of the time to finish.

Small additions are much cheaper with the standard conversion. At a million
bits, addition took 0.53 s through the native rule and 1.95 s through the
standard route. Native multiplication took about one second. These data
describe this implementation, including its one-process-per-call costs.
They do not measure raw multiplication throughput.

To repeat, use `make setup` and `make bench CPU=68` on a host where CPU 68
is available, or choose another available CPU. The output is `build/a1.csv`.
The recorded run used a loaded development session, after the arithmetic
proofs and before the complete test suite. The clean benchmark rebuilds the
same arithmetic interface. The generated benchmark helper had a different
module name in that first session.

## A1 · Which results are proofs?

[The ordinary interface](proof/a1.ml) includes the first-stop argument,
encoding and decoding, and six machine-code contracts. Copy and byte sum
handle one 64-bit limb. Search accepts any set-bit index and refuses zero.
The GCD routine uses subtractive Euclid on two 64-bit naturals including
zero. Its termination proof uses the sum of the operands. Extreme ratios
can exceed the monitor's wall-time limit. Addition and multiplication use
arbitrary limb counts subject to the proven inequalities and loader limits.

The [integration suite](proof/test_run.ml) exercises ten actual successful
calls including a carry past 64 bits, a two-limb factor, zero lengths,
GCD and a non-unique search specification. It also checks the switch, theorem
shape, hypotheses, literal form, fit, closure, status and audit. The
[monitor suite](scripts/test_monitor.py) separately exercises fault, timeout,
stack, guard page, system call and framing controls. See the [trust
boundary](TRUST.md) for what these tests cannot establish.

[The image inventory](results/forms.md) gives the checked bytes by program
and the sampling strategy for processor comparison. These samples are
tests of selected instruction forms. They cannot establish agreement on
all states or instruction sequences.

### Independent process replays

On the same host, both `make prove` and `make check` passed from fresh
processes without checkpoints. `make verify-pin` reproduced the
[bootstrap digest](kernel/bootstrap.sha256) in a kernel with the rule
omitted. A separate [lookalike definition](scripts/test_altered.ml)
that made every call admissible was refused.

The [clean rerun of the benchmark](results/a1-clean.csv) on CPU 68 gave
medians of 0.548 s and 1.979 s for million-bit native and derived addition,
respectively. Native multiplication took 1.028 s and the derived trial
hit the 30 s limit again. Other proof loads ran on this shared host.

The [processor comparison log](results/cosim.txt) records 114 passing
cases against the pinned s2n-bignum simulator. The [inventory](results/forms.md)
covers the six A1 programs, the A2 loop and the interpreter shared by
A3 and A4. There were 37 register examples, six memory examples with addresses redirected to a test buffer,
68 short branch sequences, two stack sequences and one call/return sequence.
The counter includes branch forms beyond those required here. The
[driver](scripts/cosim.ml) rejects traps, skipped cases and mismatches.
It uses the simulator's comparison modulo undefined results.

## A2 · How expensive is subdivision?

We proved that for every real number between 0 and 1,

```
x * (1 - x) < 2501 / 10000.
```

A direct algebraic proof would be short. We chose the example to exercise
the same numerical work in all three engines. With `k` equal subintervals
use scale `2*k`. At box `i` the two integer midpoints are `2*i+1` and
`2*k-(2*i+1)`. Both radii are one. Multiplying gives a radius of `2*k+1`
at scale `(2*k)^2`. [The coverage proof](proof/mini.ml) shows that the
maximum of all the upper endpoints suffices, including at the boundaries.

Each timing ends when the engine returns the same closed theorem
`|- nc_max 8192 8192 = 67125248`. The two HOL Light sessions also derive
the real inequality from each result outside the timed interval. Candle
proves its [reflected evaluator](candle/mini.ml) correct for every grid
size and iteration count and checks the numerical equality.

| Engine | Median wall time for 8,192 boxes | Timed work |
|---|---:|---|
| Stock HOL Light | 6.153 s | [Derived conversion](proof/mini_derived.ml) with a primitive proof of each step |
| HOL Light with `X86_RUN` | 4.532 ms | [Numerical inference](proof/mini_native.ml), including launching and checking one external call |
| Candle | 3.023 ms | Reflected computation and derivation of the numerical equality |

[Five trials per engine](results/a2.csv) used CPU 72 on the same shared
machine as A1. [The timing script](scripts/mini.py) uses one external
monotonic clock and reads markers from each prover's output pipe, so
scheduling and pipe latency matter at this scale. Sessions ran separately,
with other jobs on the host. Startup, program proofs and setup are excluded.
The native session also checked small grids and both out-of-range guards
before timing. Candle uses the [local build recipe](scripts/candle.sh)
including its upstream FFI build. Its time here describes this executable.

The [machine proof](proof/mini_machine.ml) covers all inputs to the 72-byte
[loop](src/mini.S). Success implies `1 <= k <= 2^30` and equality to the
specified maximum. It replays in a fresh stock HOL Light process as part
of `make mini-stock`. The only new step in the other HOL Light session is
the observation under [the same trust assumptions](TRUST.md) as A1.
No Candle result enters HOL Light. The [processor samples](results/forms.md) now include the loop.

### What if the loop has 32 times as many boxes?

On CPU 74, `make mini-scale` compared the numerical theorem
`|- nc_max 262144 262144 = 68720001024`. Over [five trials](results/a2-scale.csv)
the median was **4.764 ms** for the native route and **79.643 ms** for
Candle. The native range was 3.55 to 6.04 ms. Candle took 138.54 ms
on its first trial and 79.20 to 83.93 ms thereafter. That first trial
is included. The machine proof is unchanged. The small change in native
time is consistent with the fixed cost of a new monitor per observation.
This comparison omits the stock conversion and the final real inequality.
It gives no estimate of the cost of the general Flyspeck interpreter.

## A3 · Can a native call prove a real inequality?

The first [nine results](results/nl-family.json) were measured in an
incremental session on `ar-1`, a shared Intel Xeon Platinum 8173M host
with 112 logical CPUs. Each HOL process used one thread. The upstream
times are the selected V4 `prove_seconds` from the [Candle project](FLYSPECK.md).
Josef reports identical hardware. The pinned tables do not establish the
CPU assignment or concurrent load for each record. The [upstream log](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4/NOTES.md)
describes changing worker counts and memory pressure. Other proofs ran
concurrently here too. This comparison pairs records across independent
runs. The A2 comparison used separate sessions on the
same CPU here.

| Records | Generate cases (s) | Prepare proofs (s) | Native inference and final MP (s) | Upstream Candle (s) |
| --- | ---: | ---: | ---: | ---: |
| 10171 | 0.024 | 5.85 | 0.49 | 0.10 |
| 13067–13074 combined | 0.034 | 367.43 | 8.68 | 17.23 |

Preparation includes the proof about the domain and expressions and a
translation proof for the literal data of each task. The next column
includes specializing the x86 theorem, encoding the tokens, checking the
monitor and running the program, importing the result, and applying it
to the source implication. The rows exclude startup, the common 92-function
library proof, reading files, and printing or auditing the final theorem.
Record 10171 had been run once before in that session. The family results
include every case. See [the reproduction path](FLYSPECK.md#which-inequalities-have-we-actually-proved).

### Can we reuse the proof of the calling convention?

A profile of case 13067 put 28.74 s in the instruction-by-instruction
proof of loading the data, then 15.31 s in the proof of the packed
numeral. The [replacement](proof/vm_literal.ml) proves a loading rule
for a whole tree of constants with arbitrary start address and stack.
A [fixed return address](proof/vm_task.ml) lets the prover use the same
entry and return proof for every case. The new program is one word longer.
The interpreter image and kernel are unchanged.

| Method on the eight cases | Prepare (s) | Native inference and final MP (s) |
| --- | ---: | ---: |
| [Individual instructions](results/nl-family.json) | 367.43 | 8.68 |
| [Literal trees](results/nl-fast.json) | 7.27 | 8.65 |
| [Also align bound names](results/nl-aligned.json) | 7.26 | 5.41 |

The last step gives the existential variables the names used in the
interpreter theorem. HOL can then recognize the shared program numeral by
pointer equality in its alpha-equivalence check. These are successive runs
in one warm session. The source reifier caches some intermediate theorems.
We checked the conclusions against the first run and against each generated
target. The last two runs include a one-time template proof outside the
timed rows (about 0.35 s of CPU time).

## A3 · Where does the time go?

The [ten-record profile](results/vm-profile.json) used a warm session on
CPU 67 of `ar-1` while the nonlinear and graph workers were active.
It uses the wider reciprocal in all ten records. The timers cover the
[proof steps](proof/nl_profile.ml) separately. Each result had the expected
conclusion and no hypotheses. Case generation, loading and the common
program proof precede the timers. The final MP took less than 1 ms in
each row, including the eight-record sum.

| Record | Leaves | Source proof (s) | Program proof (s) | Call theorem (s) | Token numeral (s) | Application (s) | Of which child CPU (s) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10171 | 1 | 0.345 | 0.876 | 0.072 | 0.003 | 0.408 | 0.006 |
| 13067–13074 | 574 | 13.908 | 8.062 | 0.505 | 0.063 | 15.684 | 12.200 |
| 16608 | 34,610 | 0.855 | 1.034 | 0.058 | 2.935 | 166.259 | 163.988 |

The application includes the kernel checks and converting the observed
relation into the antecedent of the source theorem. The final column is
the change in child CPU time during application, including the hash process,
monitor and guest. All preceding time columns are wall times.
The [packing calibration](scripts/pack_profile.ml) ran the same OCaml
bit-packer separately five times, checking its output against each export.
The median program cost ranged from 0.135 to 0.160 s. Packing the 69,219
tokens of 16608 took 0.655 s. These estimates overlap the application
column. The development session had the earlier numeral audit. The
reproduction target uses the compact byte audit.

| Record | Executed bytecode instructions | Per leaf | Share in `nl_bmul` and `nl_bmulraw` |
| --- | ---: | ---: | ---: |
| 10171 | 47,850 | 47,850 | 32.4% |
| 13067 | 162,138,372 | 1,110,537 | 40.8% |
| 16608 | 14,270,404,836 | 412,320 | 35.7% |

The [offline driver](scripts/vm_probe.c) ran on exported input identical
to the data used by HOL. One build counts executions at each bytecode
address. The [report](scripts/vm_profile.py) attributes each visit to the
function owning that address. The count includes the top-level program,
internal nodes and all leaves. It excludes time in callees when reporting
a function's own count. On 16608, copies and the two pair selectors together
account for 59.9% of executed instructions.

A separate `perf` run on CPU 89 sampled user cycles every 1,000,003
events in the original 987 interpreter bytes, compared at run time with
`build/vm.bin`. Of 483,865 samples, 267,978 fell between `.Lloop` and
`.Lcond` (fetch, stack reads, bounds checks and dispatch), 129,589
between `.Lpush` and `.Lhalt` (result writes and loop back edge), and
3,643 in the multiplication handler. These are approximate instruction
locations, subject to sampling skid. The two large regions together
account for 82.2%. This motivates using more of the addressing modes
already present in each bytecode instruction.

Run `make nl-profile CPU=67 PERF=--perf` after setup and `make candle`.
Use a logical CPU available to your process. Omit `PERF=--perf` to skip
cycle sampling. The target runs a fresh HOL session and writes
`build/vm-profile.json`. Both offline builds run locally exported
programs directly, outside the monitor. Use trusted local files. Neither
offline execution supplies a theorem.

### Can the compiler remove stack copies?

Yes. The [second compiler](proof/vm_direct.ml) lets arithmetic and pair
instructions read variables in place. It also pops dead temporary slots
as part of the last instruction of an expression. Both features already
existed in the proved interpreter. Each new block has to prove the same
stack effect and result as before.

The [new profile](results/vm-direct.json) is from the same warm session
and CPUs as [the first](results/vm-profile.json), later under a different
load. All ten regenerated programs produced the intended closed source
theorems. All token files had identical SHA-256 across the two runs.
The new programs each use 1,569 fewer words.

| Record | Old instructions | New instructions | Reduction | Copies before | Copies after |
| --- | ---: | ---: | ---: | ---: | ---: |
| 10171 | 47,850 | 34,417 | 28.1% | 13,644 | 211 |
| 13067 | 162,138,372 | 112,888,618 | 30.4% | 51,633,938 | 2,384,184 |
| 16608 | 14,270,404,836 | 10,100,492,374 | 29.2% | 4,347,264,916 | 177,352,454 |

On 16608 the two loop regions still account for 78.2% of the samples
(185,286 of 236,974). The instruction counts are reproducible. Comparing
the two profile times directly would be misleading. For example, child
CPU time on 16608 rose from 164 to 203 seconds as graph work ramped up.

Run `make nl-profile PROFILE=direct CPU=67 PERF=--perf` for this variant.
After generating both sets of files, `python3 scripts/vm_pairs.py --cpu 77`
alternates the two programs in the offline driver, with equal numbers of
runs in each order. Only use locally generated programs with this driver.
The [individual replays](FLYSPECK.md#did-every-record-pass-in-a-fresh-run) used the original compiler.

In [four alternating pairs per record](results/vm-pairs.json) on CPU 77
of `ar-1`, the new programs used less CPU time in all eight pairs. Each
ratio divides the new program's CPU time by its control in the same pair.

| Record | Ratios in run order | Median ratio |
| --- | --- | ---: |
| 13067 | 0.831, 0.816, 0.824, 0.815 | 0.820 |
| 16608 | 0.747, 0.746, 0.454, 0.515 | 0.630 |

The graph workers were active throughout. The absolute CPU times of
the control on 16608 ranged from 128.8 to 213.4 seconds. The spread
makes the size of the gain uncertain. These pairs measure only execution
of the interpreter, including its input loop. They exclude HOL work and
monitoring. We have no matched full-corpus comparison isolating this pass.

### Can one observation check eight small records?

Yes. The [bundled program](proof/nl_bundle.ml) takes a list of records
and splits one token stream at proposed lengths. It calls `nl_cert4`
on each piece. `NC_MANY_SPLIT` proves that success supplies a witness for
the first record and for the remaining list. The [linker](proof/nl_many.ml)
uses those witnesses to prove a conjunction in source order. The kernel
checks one observation for the entire program. It needs no new rule.

The [experiment](results/nl-many.json) compares eight calls against one.
Both paths use the direct compiler, the same source implications, tokens
and checked interpreter, and the same final HOL statement. The two
[groups](scripts/nl_many.py) are the first eight one-leaf V4 records
in corpus order and the first eight small records from the source with
the most records of at most 50 leaves. Tests ran in a warm session on
CPU 77 of `ar-1` with the earlier numeral audit and other jobs active.

| Group | Leaves | Program words, eight calls | Words, one call | Median time ratio | Including source work |
| --- | ---: | ---: | ---: | ---: | ---: |
| One leaf each | 8 | 91,010 | 15,906 | 0.264 | 0.758 |
| Records 7853–7860 | 50 | 116,816 | 41,712 | 0.597 | 0.855 |

Ratios divide one call by eight, within each of four alternating pairs.
They include proving the program instances and applying them through
the monitor. We timed the common source implications once per group
(7.33 s and 17.95 s) and added that cost to both sides for the last
column. This excludes generating the family, reading certificates and
the common interpreter and compiler proofs. Upstream Candle times for
the same statements sum to 1.35 s and 4.41 s. HOL source work alone
cost more here, even though batching saved time in every pair.

The [test](proof/nl_many_test.ml) joined the 16 statements
without hypotheses. It checked the 72 successful observations and verified
that removing the final token of each combined stream caused refusal
and left the audit unchanged. Run `make nl-many CPU=77` to replay from
a fresh process with the current compact audit. This takes a full
library load. The result file is `build/nl-many.json`.

### Can related records reuse a proof of loading their expressions?

Within one group, [a second linker](proof/nl_shared.ml) keeps the last
repeated expression program and its HOL loading theorem. It instantiates
the theorem with the new tail of the program numeral. A miss rebuilds
the proof. The interpreter still receives the full original program.

In [four alternating pairs](results/nl-loaders.txt) on the same groups
and CPU 77, the median ratio of CPU times was 0.615 on the family
(one distinct program) and 1.006 on the one-leaf group (six distinct
programs). Columns after the tag are group, pair number, program words,
distinct expressions, ordinary seconds and sharing seconds. The ordinary
linker ran first in even pairs. Each group had one warm-up. These times
cover deriving the group implication in a loaded process under contention.
They exclude the source proofs and execution. [The test](proof/nl_shared_test.ml)
compares all program bits, token lists and the resulting implications and checks
that no observations were added. It now runs at the end of `make nl-many`.

### How many times does a jet field have to be read?

An optional [compiler pass](proof/vm_share.ml) binds repeated accesses
through pairs, starting with the longest paths. A later binding can
supply the common prefix of several paths. The pass also shares large
constants such as the fixed-point scale. It expands the proposed
bindings with HOL's `let_CONV` and chains that equality with the
original function equation. The ordinary block proofs and interpreter
then apply to the shorter expression.

The first version at `eadfc2d` generated 6,444 words including the
entry slot. It proved record 10171 and all eight cases of
`prep-QZECFIC wt0`. An offline run on the 69,219 tokens of record
16608 **rejected**. A diagnostic copy reported a stack pointer of
16,777,216 at the failing push, exactly the value-stack limit.
Sharing had kept five more slots live across each recursive call of
`nl_cert4`. Its frame alone would use nine slots per token, exceeding
the available 524,288 slots. The monitor and proof allow refusals.

The [revised pass](proof/nl_fields.ml) leaves recursive functions
alone. The fixed program now occupies 6,447 words, down from 10,739
with direct operands alone. Run
`make nl-profile PROFILE=fields CPU=79 PERF=--perf` for the separate
ten-record profile including the largest certificate. The offline
comparison after running both profiles is
`python3 scripts/vm_pairs.py --baseline direct --variant fields --cpu 80`.

[Four alternating pairs](results/vm-fields-pairs.json) on CPU 80 of
`ar-1` compared the revised program against direct operands alone.
These are offline runs of the unchanged interpreter on the same tokens,
with concurrent graph jobs, excluding all prover and monitor work.

| Record | Instructions, direct | Instructions, shared | Shared / direct CPU time, in pair order | Median |
| --- | ---: | ---: | --- | ---: |
| 13067 | 112,888,618 | 85,531,247 | 0.633, 0.420, 0.778, 0.778 | 0.705 |
| 16608 | 10,100,492,374 | 7,516,593,808 | 0.641, 0.737, 0.729, 0.751 | 0.733 |

All runs returned success. The separate counting build saw 2,164,923,317
field selections on 16608, down from 4,201,206,609. Counts refer to
interpreter instructions. Absolute CPU times varied considerably under
load, especially on 13067. The pair file records both image hashes,
the common token hash and each CPU and wall time.

In a [fresh extended session](results/vm-fields.json) with the compact
audit, all ten records yielded the intended theorems without hypotheses. All token
streams matched both earlier profiles. The three counted programs,
inputs and per-function counts match the product experiments below.
On 16608, the prover spent 2.98 s deriving the source implication, 0.70 s
linking the bytecode, 0.04 s specializing the contract, 1.55 s making the
token numeral and 96.68 s applying the program theorem. The last stage
included 95.27 s of child CPU time. These times exclude library loading.
The run shared the host with graph and nonlinear replays.

Even after reducing the instruction count, most sampled cycles still
fell in the interpreter loop. In a separate run of 16608 on CPU 79,
195,450 of the 341,054 samples fell in the fetch and dispatch region,
71,575 in the output and loop region, together **78.3%**. The multiply
handler accounted for 3,334 samples (0.98%). A ball product also needs
many other instructions, including extracting fields and allocating
the result. This is why its full cost is much larger.

### How much time goes into deriving the original inequality?

The [shorter derivation](proof/nl_conclude.ml) specializes the result for
the whole list of functions. This avoids appending a second copy, proves
the propositional steps with small atoms, and reuses the saved expansion
and reconstruction equalities. It changes no certificate or machine code.

[On 58 records](results/nl-prepare.json) the ordinary route used 63.00
CPU seconds and the shorter route 39.07. The median within-pair ratio
was 0.680. The [test](proof/nl_prepare_test.ml) first warmed up the
reifier on each record, then alternated which route came first. It
compared the checker arguments and resulting implications up to
alpha-equivalence and checked the targets against the original list.
The [selection](scripts/nl_prepare.py) includes the two batches of eight,
the source family, the largest certificate and an evenly spaced sample.
The run used CPU 77 of the shared host in a loaded session. Timings
exclude generating the source cases, linking, execution and initial
cache fills. Run `make nl-prepare CPU=78` for the stock HOL replay.

The [fresh stock replay](results/nl-prepare-stock.json) on CPU 78 passed
all 58 comparisons. The shorter derivation took less CPU time on every
record, with a median ratio of 0.679 and sums of 44.00 s versus 71.31 s.
The entire script took 71 min 49 s of wall time including startup,
library loading, generation of the cases and warm-up. Neither comparison
used any native execution for the source derivations.

[The family version](proof/nl_bounds.ml) goes a step further for
six-variable inequalities. A single theorem has variables for the
twelve endpoints and the checking cell. Each use proves inclusion of
the specific box in the cell and equality to the intended source term.
Only the expression proof can be shared. The certificate for the
current box still has to pass.

### How much did batching save on the smallest records?

All 1,234 ordinary records with at most 50 leaves had upstream times.
They sum to 1,329.98 s in Candle. In the [earlier individual
replays](results/nl-v4.tsv.gz), native proof preparation took
2,539.30 s summed over the records and calls took another 515.67 s.
This confirmed the reader's suspicion that the fixed costs mattered.

Two subsequent experiments each produced one **conjunction without
hypotheses** in a single extended HOL session, with four monitor threads. Both used
the same input table, 26,963 leaves, 52,692 tokens, the same 987-byte
interpreter and the earlier numeral audit. Groups had up to eight
records. Times below are wall seconds.

| Grouping | Calls | Program words | Source proofs | Program proofs | Sum of observation times | Elapsed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Any eight](results/nl-join-small.json) | 155 | 5,875,576 | 1,367.03 | 332.14 | 330.25 | 1,777.18 |
| [Shared expression program](results/nl-series-small.json) | 258 | 2,485,514 | 392.68 | 113.71 | 324.48 | 573.08 |

The second driver starts a group whenever the expression program
changes. It made 99 single-record calls. It used the variable-bounds
rule 1,140 times and the shorter reconstruction for the other 94.
The [new program](proof/nl_series.ml) takes one expression program
and many different cells. The [test](proof/nl_series_test.ml) compared
its result with eight ordinary bundled records and rejected an
incomplete stream. Run `make nl-series` for that test.

Most of the difference was in the two proof stages. Observation time
overlaps with proof work and with other observations. Elapsed time
also includes source generation, file reading and the final join.
It excludes loading the library and compiling the common prefix.
The runs took place under different loads and combined several changes.
They do not isolate the effect of any one change or give single-core
comparisons with Candle. The two conjunctions group their leaves
differently and have the same ordered list of source statements.
Reproduce with `make nl-join GROUP=small WORKERS=4` and then add
`METHOD=series`.

### How much work did the full ordinary join take?

The [5,713 groups](results/nl-series-v4.json.gz) in the shared-program
run covered 17,391,869 leaves from all 23,182 ordinary records. Of these
groups, 2,036 contained one record each and 1,805 contained eight.
The largest record (16608) occupied a group by itself. Its observation
took 55.56 s, the longest in this run.

| Stage | Seconds | Accounting |
| --- | ---: | --- |
| Source implications | 4,634.78 | Sum over records in the parent |
| Linking the program | 1,419.15 | Sum over groups in the parent |
| Native observations | 39,285.61 | Sum over up to twelve concurrent workers |
| Ordinary phase | 7,742.83 | Elapsed time in one HOL process, including the final conjunction |

The first three rows overlap. The elapsed time includes preparing
families, file handling, token encoding and the audit checks. It excludes
loading the libraries, compiling the common program, exceptional records
and printing the individual results. The [driver](proof/nl_pipeline.ml)
also checks the order and number of theorems. This session on `ar-1`
overlapped the end of the graph proof and a fresh-clone test. Its load,
concurrency, compiler, grouping and proof preparation all differ from
the individual runs. The elapsed time cannot be compared directly
with summed per-record times on either system.

### What would one native product operation save?

The [offline experiment](scripts/vm_ball.py) recognizes the exact bytecode
of `nl_bmulraw` and `nl_bmul` in the shared-field profile. One build runs
that bytecode normally. At every return it independently computes
[the product](scripts/vm_ball.c) using two-limb integers, compares the
tagged result and both new pairs in the heap, and checks the calling
convention. It also checks the number of each kind of product against
the separate instruction counts. A control with the rounding allowance
changed from two to one must fail on record 10171.

A second [experimental build](scripts/vm_ball.S) goes directly to that
C function on jumps to either entry. It retains the VM's boxed inputs,
allocation and result representation. This measures a possible saving
on the whole program including the cost of recognizing those two
addresses. It requires the observed operand shapes and sizes. The
timing control checks its interpreter against `build/vm.bin` byte for
byte. Both modified builds are unverified, live outside HOL and the
monitor, and cannot supply observations. No instruction in `src/vm.S`
has changed.

After `make nl-profile PROFILE=fields CPU=79`, use
`python3 scripts/vm_ball.py --cpu 80` with a CPU available on your
machine. Use trusted local exports only. The driver needs at least
128 MiB of stack and runs four alternating pairs on each larger case.

The [first comparison](results/vm-ball.json) used CPU 80 of `ar-1`
with graph and NL jobs running. All 75,069,215 products agreed across
the three inputs, including 196 on the one-leaf test. The changed
radius was detected. The larger cases used exactly the same programs
and streams as the [field sharing study](results/vm-fields-pairs.json).

| Record | Raw products | Rounded products | Share of bytecode | Product shortcut / control CPU time in order | Median |
| --- | ---: | ---: | ---: | --- | ---: |
| 13067 | 586,044 | 429,617 | 35.7% | 0.369, 0.735, 0.709, 0.653 | 0.681 |
| 16608 | 31,752,288 | 42,301,070 | 31.4% | 0.576, 0.738, 0.504, 0.560 | 0.568 |

Keep the ratios within pairs. The identical interpreter and inputs on
16608 took 136–149 CPU seconds for the control in these pairs and
53–56 seconds in the earlier study. This variation is larger than the
effect under test. Counts of executed bytecode instructions need not
be proportional to cycle counts. The ratios exclude the prover, monitor
and all certificate preparation. Add `--counters` for user-mode
`perf stat` counts over the whole process in the timing runs.

The [second series](results/vm-ball-perf.json) used CPU 81 with
`--counters` and the same hashes and product counts. All three counters
ran for 100% of each measurement according to `perf`. Each entry below
is a median of four within-pair ratios, including for branch misses.
The instruction column counts retired **x86** instructions.

| Record | CPU time ratios, in order | CPU time | Instructions | Cycles | Branch misses |
| --- | --- | ---: | ---: | ---: | ---: |
| 13067 | 0.663, 0.672, 0.642, 0.667 | 0.665 | 0.662 | 0.666 | 0.922 |
| 16608 | 0.773, 0.832, 0.683, 0.659 | 0.728 | 0.700 | 0.718 | 0.977 |

The shortcut eliminated about a third of the instructions on these
records. The instruction ratios were stable to three decimal places
across the four pairs. Branch misses changed much less and even rose
in one pair. This supports investigating a proved product handler.
Its proof would have to cover the input shape and size tests, both
allocations, the arithmetic and the continuation. A whole-jet routine
would be a separate experiment.

## Which checks passed in a fresh clone?

A fresh local clone at [9f27c30](https://github.com/JUrban/hl-native-reflection/commit/9f27c307e34312be5522674bed650d26ae53359f)
on `ar-1` used cached copies of the pinned repositories and compiler
archive. We rebuilt the dependencies and started new HOL processes
without checkpoints. The [selected log lines, hashes and subdivision
trials](results/replay-9f27c30.txt) cover the following tests.

* The six A1 program proofs, independent bootstrap pin, native tests
  and altered-definition rejection passed. All 114 processor tests
  passed and the decoded instruction sequences matched the stored file.
* Stock HOL derived `NC_VM_MACHINE` without hypotheses in 5 min 57 s
  including loading. The interpreter image matched. The subdivision
  test passed all five trials in each of native HOL, Candle and stock HOL.
* `make nl-join GROUP=mixed METHOD=series WORKERS=4` produced one
  conjunction without hypotheses for the 1,234 small nonlinear records
  and all 60 special cases. All 1,294 printed conclusions matched the
  individual replays in order. All 258 ordinary groups matched the
  [earlier run](results/nl-series-small.json) apart from timings.
  The special cases used another 22 observations. This clone predates
  [explicit quantification](proof/nl_close.ml), which we checked in the
  [full session](FLYSPECK.md#what-does-the-conjunction-say).
* The triangle classification passed with 12 observations. The separate
  path test passed with 14, including the comparison of the two traversal
  methods and a refusal of incorrect advice. Stock HOL derived the
  archive equality and the implication from four case theorems.
  The [full classification](TAME.md) was proved in the earlier
  incremental session.
* The LP survey reproduced its stored table and stock HOL checked the
  general arithmetic lemma. No LP certificates were verified.

The tests shared the host with other replays. The timings are checks
on the scale of the work, with no attempt to isolate the processor.

## What did the Part A effort figure count?

At completion of the initial Part A goal through [d70d6e2](https://github.com/JUrban/hl-native-reflection/commit/d70d6e29c59b71a1e3c1bba989bb2e0ad9588d6f),
the Codex goal tracker returned `tokensUsed = 3113711` and
`timeUsedSeconds = 35740` (9 h 55 min 40 s). These are the tracker
fields for that goal. The report did not break tokens down by cached
input, fresh input or output. It does not support a price estimate
or direct comparison with totals from request logs that include
cached input. Elapsed time includes concurrent jobs and differs from
summed processor time. The later Kepler integration work is outside
this count.
