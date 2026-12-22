# What does a successful native inference mean?

Read [nc_computes](proof/contract.ml) together with
[NC_OBSERVE_RUN](proof/bridge.ml). Given a proof of the former, a valid
entry state and a model path to the observed stop, the latter **proves**
the relation for the number decoded from the output bytes. The kernel
extension supplies the observation. It does not construct an x86 state
history in HOL. A user who needs a ten-rule proof should use stock HOL and
the derived conversions.

| Layer | What is checked or assumed |
| --- | --- |
| HOL Light | Trust the original kernel and OCaml execution. The ordinary program proofs and observation argument can be replayed with the unmodified kernel. |
| Bootstrap | The rule requires a SHA-256 pin computed from the actual declarations at the definition of `nc_computes`. It rechecks the list of axioms on every call. |
| Inference | Trust the small [extension](kernel/run.ml.inc). The head and all arguments are checked. The relation is closed, the theorem has no hypotheses and the returned term is built in the kernel. |
| Observation | Trust the [monitor](src/monitor.c), its build and installation, and `/usr/bin/sha256sum`, used for both the monitor and the bootstrap. The kernel hashes the monitor and then launches it by pathname. The OS and filesystem must keep that path and its contents stable between the two operations. |
| Platform | Trust the OS, processor and agreement with the s2n-bignum model for every instruction used. The feature gate covers the integer baseline of this project. Review any new instruction requirements before using a new program. |

## Why pin the bootstrap?

The same constant names can occur in two HOL sessions with different
definitions. The shadow kernel records each basic type definition's name,
representation and abstraction operators and defining predicate. It hashes
the tuple of format tag, type arities, constant types, definition theorems,
type definitions and axioms in kernel order. The encoding uses OCaml
`Marshal.No_sharing` over algebraic data, never printed HOL syntax.
The pin is intentionally sensitive to bootstrap order, generated names and
serialization. Check changes to the upstream revisions and sources before
changing [the expected digest](kernel/bootstrap.sha256). The bootstrap
mode omits the native primitive. There is no setter for the digest.

Post-bootstrap HOL definitions are allowed. A new axiom prevents further
native calls. Like ordinary HOL Light, this design assumes a trusted ML
environment without unsafe mutation, forged values or hostile runtime
changes. The audit is global. It retains the theorem and the exact checked input
and result bytes of every successful call. The same canonical numeral
constructor used for results can expand the log on request. The packed
format avoids keeping one HOL constructor per bit for all past inputs.
There is no per-theorem transitive dependency analysis.

## How do concurrent calls fit this boundary?

The [graph](proof/tame_workers.ml) and [nonlinear](proof/vm_parallel.ml)
drivers run multiple monitors from one HOL Light process. The tested
runtime is OCaml 4.14 with its runtime lock. Only the existing inference
runs in a worker thread. While one thread waits on its own pipes, another
can start a monitor. Keep the kernel and monitor configuration fixed
throughout. The parent matches each response to the program and inputs
of that job and combines the actual theorems, regardless of completion
order. It checks the audit count after draining the workers. A refused
call can be retried with another program, and only a successful proof
can be used in the join.

The [forked fleet](proof/nl_batch.ml) has a separate kernel
and audit in every child. Its reports account for individual theorems.
No driver turns a saved report, digest or log into a theorem.

## What goes into the Kepler audit?

The [exporter](proof/kepler_audit.ml) checks every successful call in
the kernel's log against the same closed VM contract, including the code,
relation, status, buffer lengths and empty output. It requires the earlier
nonlinear log to remain the tail of the kernel's reverse-ordered history.
It writes the actual input bytes in completion order. These data are for
inspection. The proof uses the theorems returned by the kernel directly.

The binary format starts with `NCA1`, then two unsigned 32-bit big-endian
counts for the nonlinear and graph groups. Each entry contains two byte
lengths in the same format, followed by the two input buffers. The
[summary](scripts/kepler_audit.py) hashes each length-prefixed pair, sorts
the raw 32-byte digests within each group, and hashes their concatenation.
This keeps repeated inputs and ignores thread scheduling. The
[joint session](results/kepler-audit.json) had 5,735 nonlinear inputs
(5,701 distinct) and 15,990 graph inputs (all distinct). The nonlinear
group matches the [second replay](results/kepler-replay-audit.json).
The earlier [standalone graph session](results/tame-vm-audit.json) used
a different mix of programs for the hexagon case.

## Why stop at a breakpoint?

The frame in `ensures` only describes the final state. The code need only
eventually reach a state satisfying its postcondition. A monitor stopping
earlier would need an extra argument. The immutable return address here
contains `0xcc`. [NC_TRAP_STUCK](proof/observe.ml) proves that a state
with this byte at RIP has no x86 successor. The postcondition requires RIP at
the return address. Along an observed path with no earlier such RIP, the
postcondition must therefore hold there. Linux delivers the breakpoint with
RIP one byte past it. The inferred observation uses the state immediately
before INT3. Agreement of this observation with the modeled path is trusted.

The parent places private mappings between inaccessible pages. The child
installs a deny-all system call filter before entry. The parent sets the
registers, checks the stop and stack, and reads only the agreed output.
No callback into OCaml executes in the guest. The process protocol echoes
the request and requires exactly `8*p` result bytes and a successful exit.
A fault, timeout or status error yields no theorem. Page padding remains
addressable and the frame gives no intermediate confinement guarantee.
Use reviewed programs and a trusted environment. This is no general sandbox
for hostile code.

## What if the monitor lies?

A pin detects substitution **before** the hash check. It cannot detect
a replacement in the window between reading the file and executing it.
The same trust extends to the loader and shared libraries. A faulty trusted
build could still send the expected echo and invent a plausible answer.
[The transport test](scripts/test_transport.py) exercises the actual reader
outside HOL, first with the real digest and then with a deliberately fake
digest. In the latter test only a separate copy oracle catches the lie. No
such value enters the theorem type. The same issue would apply to any
observation-based rule without an independent certificate of the answer.
