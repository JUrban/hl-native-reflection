# Verified native computation in HOL Light

Our first question is whether a HOL Light proof can use the result of a
machine-code call without interpreting the program instruction by instruction
in the kernel. We will measure the cost of the **whole inference** as well as
the cost of the native code. This is an experimental kernel extension. Keep
the upstream checkouts separate and the extension off by default.

## A0 · What would justify one inference?

Use the Linux x86-64 System V interface already used by s2n-bignum's generic
addition and multiplication. A call has two input strings and one output
string, each an array of little-endian 64-bit limbs. Arrays of length zero
are allowed. A size and a natural number specify the entire string including
high zero bytes. A one-input program uses an empty second array. The logical
relation is curried, `R : num -> num -> num -> bool`. It can describe a set
of answers, certify a witness or specify a function.

Here is the proposed HOL definition, with the lists of disjoint regions
spelled out by `layout`. Sizes `m,n,p` are limb counts and `k` is a byte count.
`status` selects a checked return code or a total routine with no status
register. The first implementation will freeze the exact definition in
[proof/contract.ml](proof/contract.ml).

```
nc_computes c m n p k status R <=>
  m < 2^64 /\ n < 2^64 /\ p < 2^64 /\
  !pc x y z sp ret a b.
    layout c m n p k pc x y z sp ==>
    ensures x86
      (\s. bytes_loaded s (word pc) c /\ read RIP s = word pc /\
           read RSP s = sp /\ read (memory :> bytes64 sp) s = ret /\
           C_ARGUMENTS [word p;z;word m;x;word n;y] s /\
           bignum_from_memory (x,m) s = a /\
           bignum_from_memory (y,n) s = b)
      (\s. read RIP s = ret /\ read RSP s = word_add sp (word 8) /\
           ((status ==> C_RETURN s = word 0) ==>
            R a b (bignum_from_memory (z,p) s)))
      (MAYCHANGE [RSP] ,, MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
       MAYCHANGE [memory :> bignum(z,p);
                  memory :> bytes(word_sub sp (word k),k+8)])
```

`layout` requires pairwise non-overlap of `(word pc,LENGTH c)`, `(x,8*m)`,
`(y,8*n)`, `(z,8*p)` and `(sp-k,k+8)`. The stack includes the return slot.
The registers in order are RDI, RSI, RDX, RCX, R8 and R9. The relation
has to hold on **every** return for total routines. In checked mode a
nonzero RAX fails the inference. The outside monitor also checks RSP.

The frame is a final-state property. It gives no protection against transient
writes or system calls. Also, `ensures` uses `eventually`. Observe the first
arrival at a separate, immutable breakpoint address. Justify using the
postcondition there by proving that the sentinel has no successor in the
model and that the observed path first reaches the return address there.
If the observer cannot establish the boundary, refuse the call.

## What changes in the kernel?

Keep a small patch and HOL library in this repository. In the abstract
`Hol` module, `X86_RUN th a b` requires an assumption-free theorem with the
exact closed conclusion above, fully applied to literal parameters and a
closed relation. The kernel decodes only canonical `NUMERAL` trees,
`T` or `F` and a proper list of canonical byte words. Check all dimensions
and input fits before allocation. Build the result numeral inside the kernel,
then issue exactly `|- R a b result`. Log each successful call, including
the program theorem, inputs and result. The public switch only enables the
checks. There is no operation for supplying a result or blessing a definition.

Pin a deterministic bootstrap up to and including `nc_computes`. Compare a
built-in SHA-256 digest of the actual kernel declarations, including type
operators, defining predicates and abstract/representation names, all
constant types and equations, and axioms. Recheck the axiom list at use.
This deliberately pins more than the dependency closure. A different load
order may require a new reviewed pin. Derive pins with admission disabled.
Later conservative definitions and program proofs are outside the prefix.

HOL numerals cost one constructor per significant bit. Use iterative
bit packing and sharing of constructor heads, no decimal conversion.
Measure marshalling and term formation separately. Prove the limb
interpretation, packing and application-specific decoding in ordinary HOL.

## What does the machine have to do?

Use an external monitor, initially one request per process. Bound the binary
protocol and time, isolate the guest in a child, provide separate guarded
mappings, read-only inputs, RX code, a private stack and a separate return
trap. Check CPU capabilities including BMI2 and ADX where used. Deny guest
system calls. The monitor observes the trap, reads the output and registers
and rejects all other stops. Exercise malformed replies, wrong image, faults,
timeouts, overflows and bad status. Use an independent oracle for a plausible
false result in the negative tests. A malicious trusted monitor that invents
a well-framed observation can lie to the rule. No protocol alone closes that gap.

In addition to HOL Light and OCaml we trust the patch, bootstrap pin,
monitor and their build, the OS and processor, and agreement of supported
instructions with the s2n-bignum model. Inventory exercised encodings and
report simulator coverage. This inference imports a machine observation.
It does not produce a derivation by the original ten rules. Candle's
[verified computation](https://cakeml.org/itp23.pdf) works through a
verified evaluator. [HOL4](https://github.com/HOL-Theorem-Prover/HOL/releases)
adapted that evaluator to its kernel. Here we pay for one program proof and
trust a different execution boundary for each application.

## What do we have to demonstrate?

Report proof, measurement and trust separately at each gate. Keep clean
replays independent of optional DMTCP checkpoints. Use one core, identical
data, separate startup from repeated calls and publish failures and limits.

1. **A1** — Copy, byte sum, s2n addition and multiplication, a data-dependent
   loop and a relational search, including ordinary derived conversions.
   Run the negative suite. Compare `NUM_ADD_CONV` and `NUM_MULT_CONV` from
   64 bits through about a million, with stated resource cutoffs.
2. **A2** — Connect a verified midpoint-radius subdivision program to a
   polynomial inequality. Compare with derived HOL and equivalent Candle
   computation here.
3. **A3** — Port the [pinned nonlinear checker and its theorem](https://github.com/JUrban/flyspeck-candle-project/tree/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4).
   Verify the native jet interpreter. Reconstruct one real statement, then
   a family, then account for all 23,242 records including legacy cases.
   Pair timings by record and name the host for each measurement.
4. **A4** — Port machine 7 and its completeness proof, start with tame
   case zero, measure both C baselines and distinguish the state counts.
   Proceed by case and report the scope of any recombination proof.
5. **A5** — Survey the open LP gate and design a separate native certificate
   interface around the available evidence.

Defer Part B until review of Part A. No change to HOLTrace, the earlier
checker or its machine theorem is part of this phase. The [original
proposal](native-compute-worker-note.md) records the longer-term questions.
