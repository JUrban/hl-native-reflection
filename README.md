# Verified native computation in HOL Light

**One extended HOL Light process proved Kepler's conjecture.** It returned
[`|- the_kepler_conjecture` and the expanded packing bound](results/kepler-theorem.txt)
with no hypotheses. The proof combines Flyspeck's geometry, nonlinear
inequalities, linear programs and tame graph classification in one session.
See [the proof, assumptions and replay instructions](KEPLER.md).

**Paper** · [Native Reflection in HOL Light and a Single-Session Proof of the Kepler Conjecture](paper/paper.pdf)
([source and reproducible tables](paper/)). The draft follows one native
inference from the x86 contract to its use in Flyspeck.

How can a proof use a large computation without replaying every arithmetic
step? A HOL Light theorem specifies an x86 program for **all** its inputs.
The experimental `X86_RUN` inference uses that theorem and one observed
execution to produce a theorem about particular data. The [Kepler audit](results/kepler-audit.json)
records 21,725 successful observations of the same 987-byte interpreter.

The native computation rule is trusted. The program proofs run in stock HOL Light.
Only the extended kernel can import an observation. See the [design](PLAN.md),
[trust boundary](TRUST.md) and [measurements](RESULTS.md). This repository
is independent of [verified-holtrace](https://github.com/JUrban/verified-holtrace).
There is no new trace rule in this phase.

## What has been proved?

* **The nonlinear premise of Kepler.** One extended HOL Light process
  proved [all 23,242 cases](FLYSPECK.md#can-one-session-combine-nonlinear-theorems)
  using 5,735 observations of a proved 987-byte interpreter. Flyspeck's
  reconstruction proofs then gave [`|- the_nonlinear_inequalities`](FLYSPECK.md#how-do-the-cases-imply-the-nonlinear-premise-of-kepler)
  without further native calls.
* **All linear programs.** The same process continued through Flyspeck's
  verifier to [`|- linear_programming_results`](LP.md#how-long-did-the-full-lp-proof-take).
  It checked 43,078 leaves for 19,715 graphs using ordinary HOL inferences.
* **The tame graph classification.** Using Flyspeck's own predicates,
  [every tame plane graph](results/kepler-theorem.txt) has an isomorphic
  representative in the LP archive. The [four cases](results/kepler-session.json)
  used 15,990 observations including one shared table check. The kernel
  proved the two archive lists equal and discharged `import_tame_classification`.
* **A small example to start with.** The [subdivision proof](RESULTS.md#a2--how-expensive-is-subdivision)
  uses a 72-byte loop to bound a polynomial over a real interval.
  You can compare the same calculation with stock HOL Light and Candle.

The successful run was incremental. A second fresh process on the same
host [repeated the proof up to the graph computations](results/kepler-replay.txt).
A fresh replay of the entire one-command target is still outstanding.

## How can I try it?

Use Linux on x86-64, a trusted checkout, GNU Make, GCC, GNU binutils,
Python 3.11 or later, Git, GMP headers, OCaml with findlib and Camlp5.
We used OCaml 4.14.1. The monitor needs 4 KiB pages, the integer features
listed in [the loader](src/monitor.c), seccomp, tracing of its own child
and `process_vm_readv`. Some containers disallow these. The extended kernel
uses `/usr/bin/sha256sum`.

```sh
make setup             # fetch and build pinned sources under build/
make prove             # stock HOL, all six program proofs and the observation theorem
make verify-pin        # independently rebuild the pin with the inference absent
make check             # transport tests, extended HOL replay and positive/negative calls
make test-altered      # altered definition in a disposable HOL process
make cosim             # sample instruction forms against the processor
make bench             # arithmetic comparison, override e.g. CPU=2
make candle            # optional, build the comparison prover
make mini              # native loop and Candle on 8,192 boxes
make mini-stock        # the same maximum by a stock HOL Light conversion
make jet-proof         # after make candle, translate the numerical test
make nl-proof          # longer replay including real analysis
make nl-source-proof   # link a program to the Flyspeck statement
make vm-proof          # stock HOL proof about the 987 interpreter bytes
make nl-native         # one record and a full eight-case source family
make nl-fleet WORKERS=4 FOLDER=v4  # individual proofs in a new directory
make nl-profile        # time the proof stages and count bytecode instructions
make nl-prepare        # compare two proofs of the same source implication
make nl-routes         # compare source implications across all V4 families
make nl-series         # check eight cells with a shared expression program
make nl-many           # paired tests of eight records per call
make nl-join GROUP=small WORKERS=4 # one session for the small V4 records
make nl-join GROUP=all METHOD=series WORKERS=12 # one theorem for all 23,242
make nl-reassemble WORKERS=12 # continue to the nonlinear premise
make kepler-archive    # compare the two archive terms in stock HOL
make kepler WORKERS=24 # full extended proof, allow many hours
make tame-bench        # both C controls for triangles
make tame-identify     # compare the four lists with the full Flyspeck archive
make tame-stock        # the two program implications for the triangle case
make tame-native       # discharge both and check the classification theorem
make tame-parts CASE=0 WORKERS=6  # recombine independent graph checks
make tame-path-test    # check proposed intermediate graph stacks
make tame-parts CASE=all WORKERS=36 # all four cases in one session (hours)
make lp-survey lp-proof  # count the LP inputs and prove the general lemma
```

To check the stored record and graph inventories in a clone with just
Python, run

```sh
python3 scripts/nl_inventory.py all results/nl-series-all.log.gz | diff -u results/nl-series-all.json -
python3 scripts/tame_session.py | diff -u results/tame-session.json -
python3 scripts/kepler_session.py results/kepler-events.log.gz | diff -u results/kepler-session.json -
```

These compare reports. Only a HOL replay constructs the theorems.
Logs and generated files stay in `build/`. The basic HOL replays take
several minutes. The Flyspeck targets can take hours. The [nonlinear](FLYSPECK.md)
and [graph](TAME.md) notes give the scope of each run.
For an interactive session after `make setup overlay` run `scripts/hol.sh` and enter

```ocaml
needs "../../proof/contract.ml";;
needs "../../proof/conversions.ml";;
set_x86_run true;;
NATIVE_ADD_CONV `18446744073709551615 + 1`;;
NATIVE_MULT_CONV `12345 * 1234`;;
set_x86_run false;;
length (x86_log());;
```

The result of the multiplication is `|- 12345 * 1234 = 15233730`.
`x86_log()` returns the exact program theorem and the three byte strings
(two inputs, one output) for each success, newest first. `x86_runs()`
expands all the byte strings as HOL numerals. Use the byte log on large
runs. Failed calls leave the list unchanged.

## Where is the code?

- [Contract](proof/contract.ml), [first return](proof/observe.ml) and
  [byte decoding and the inference argument](proof/bridge.ml)
- [Proofs](proof/a1.ml) for copy, byte sum, set-bit search, Euclid's
  algorithm and s2n-bignum's generic addition and multiplication
- [Kernel insertion](scripts/overlay.py), [pin](kernel/pin.ml.inc),
  [rule](kernel/run.ml.inc) and [monitor](src/monitor.c)
- [Derived conversions](proof/conversions.ml) and [integration tests](proof/test_run.ml)
- [Interpreter](src/vm.S), [machine theorem](proof/vm_machine.ml),
  [compiler](proof/vm_compile.ml) and [direct operand selection](proof/vm_direct.ml)
- [Nonlinear source link](proof/nl_statement.ml), [batching theorem](proof/nl_bundle.ml)
  and [concurrent calls](proof/vm_parallel.ml)
- [Graph coverage](proof/tame_walk.ml), [subtree joins](proof/tame_join.ml)
  and [archive identification](proof/tame_original.ml)

For incremental stock HOL development the optional `scripts/dmtcp.sh` builds
a local DMTCP. Run `scripts/checkpoint.py --save base` and then, for example,
`scripts/checkpoint.py --from base --save arithmetic proof/arithmetic.ml`.
Add `--repl` for a private session. The clean gates above never restore a
checkpoint. Use only your own trusted development images.
