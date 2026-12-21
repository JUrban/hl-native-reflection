# Proposal: verified native computation in HOL Light (and later in traces)

For Astra, from Josef Urban (drafted with Claude). Please work on a new branch,
for example `native-compute`, and leave `main` and its machine theorem untouched.

**Priority.** Do **Part A** first and finish it: a HOL Light kernel rule that
runs verified x86 code, tested on small examples and then on real Flyspeck
computations. **Part B** extends HOLTrace and the checker to cover such steps.
It is here so that Part A's design leaves room for it. It comes later, only
after Part A works and has been reviewed. Do not start Part B in parallel.

Start Part A with a short design note (A0), and report after each stage before
scaling up.

## Why

The Flyspeck-in-Candle project
([README](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/README.md))
has just shown how much reflected computation pays off:

- **Nonlinear inequalities**
  ([report](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4/reports/REPORT.md)):
  all 23,242 records were proved in Candle. That took 68.4 h of kernel proving
  plus 13.0 h of certificate search, against 9,274.9 h of native HOL Light time
  in the Flyspeck archive.
  - The numerical part is one `Kernel.compute` run of a reflected checker per
    record, joined to the statement by `NL_CERT_SOUND_V4`
    ([v4d.ml](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4/src/v4d.ml)).
  - The certificates take only 87.9 MB in all, 6.2 MB compressed.
- **Tame graphs**
  ([report](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/tame-candle/REPORT.md)):
  - The four cases of the classification were proved in Candle, with 2.05
    billion enumeration steps run by `Kernel.compute`, using about 106
    session-hours.
  - Case p = 0 takes 67.7 s; p = 1 9.0 h; p = 3 34.3 h. Case p = 2 is so far
    proved only by parts.
  - The completeness proof (`proof/mono1.ml` to `mono4.ml`) has 3,757 lines.
    For comparison, the AFP entry has 15,298 lines.

Interpretation overhead is the remaining cost. The NL notes
([NOTES.md](https://github.com/JUrban/flyspeck-candle-project/blob/bce068ce33343cd408a4947df4e43364b41bab0e/nl-fleet-v4/NOTES.md),
"Facts measured") give these figures:

- `Kernel.compute` costs about 15–27 ns per term node and about 150 ns per
  function call, plus about 250 ns for a bignum multiply and divide.
- Raw CakeML does a 120-bit multiply in about 150 ns.

Verified x86 code running the same algorithms should be much faster. How much
faster is the first thing to measure.

**Long-term goal.** Run Flyspeck's computational parts as verified native code
in HOL Light: nonlinear inequalities first, then the tame classification, and
perhaps the linear programs. Candle is a clone of HOL Light, so its NL and tame
proofs should port largely as they are. That could also replace Flyspeck's
Isabelle tame premise with a HOL Light proof. Later (Part B), record all of it
as a trace that our checker can check in reasonable time.

## Part A: a HOL Light rule that runs verified x86 code

There is no restriction on the programs or on what they compute. Any program
works, provided we prove in HOL Light, with s2n-bignum's x86 model and tactics,
that it meets its specification. This is how we proved the checker.

### What is needed

1. **A definition of "code c computes R"** (an ordinary HOL definition, so
   not trusted, but read it carefully). It fixes one calling convention:
   - input and output pointers and lengths, a stack of stated size and a
     return address;
   - code, input, output and stack regions that are pairwise disjoint, at any
     load addresses;
   - in the result, the code returns, the output satisfies `R input output`,
     and only the output, the stack and the listed registers change.

   Make it **relational**, so that nothing is restricted. A function `f` is
   the case `R = (λa b. b = f a)`. The relational form also covers search
   programs whose answers are not unique, such as certificate search. An error
   return makes the rule fail.
2. **A proof for each program** (not trusted). This is an ordinary HOL Light
   proof with s2n-bignum's tactics. Existing s2n-bignum routines need a small
   wrapper to fit the convention.
3. **The kernel rule** (trusted, in `fusion.ml`), for example
   `X86_RUN : thm -> term -> thm`. It takes `⊢ computes c R`, which must be
   closed, have no hypotheses and have exactly that shape, plus a concrete
   input. It runs `c` and returns `⊢ R a b`. The kernel must:
   - **Pin the definitions.** HOL Light constants cannot be redefined, but
     someone could define `computes`, or one of the x86 model's constants,
     differently before the library is loaded. The kernel must therefore check
     the whole chain of definitions behind `computes` against built-in expected
     ones, or against their hashes. This is the subtle point.
   - **Read literals strictly.** Turn the code and input terms into bytes in
     one canonical form only, and build the output term itself.
   - **Fail closed** on a wrong shape, a timeout, oversized output or a crash.
   - **Keep an audit list** of the code theorems used, printable like
     `axioms()`, since HOL Light has no tags.
   - **Have a switch** that turns the rule off.
4. **The harness** (trusted). A small C loader sets up exactly the state the
   definition assumes (memory regions, stack, return address, registers). It
   checks the CPU supports the instructions the code uses (s2n-bignum code uses
   BMI2/ADX), runs the code with a timeout and returns the output. Start with a
   separate process: it is simplest and isolates crashes, and one process can
   serve many calls. Running in-process can come later, for speed.

**Not trusted, but needed for use:** encode and decode functions proved in HOL,
so that `R` can talk about numbers, intervals or certificates rather than bytes.
A derived conversion should wrap all of this into an ordinary tool.

**Trusted beyond today's HOL Light:**

- the rule's OCaml code and the harness;
- the operating system leaving user code's state alone;
- the x86 model matching the processor for the instructions used. s2n-bignum
  has a simulator harness (`x86/proofs/simulator.ml`) that compares the model
  with the real CPU instruction by instruction; say what it covers for our code.

Compare this in the design note with Candle, whose compute is verified inside
its kernel, and with HOL4, which copied that verified code into its SML kernel
with minor changes.

### Stages

**A0. Design note** of about two pages, for review before any code. Cover:

- the exact definition of `computes` and the calling convention;
- the rule's checks, including how the definitions are pinned;
- the harness;
- how inputs become terms (byte lists, word lists or numerals), and what that
  costs;
- the trusted base.

**A1. Toy examples.**

- **Harness sanity:** a copy and a byte sum.
- **Bignum arithmetic:** addition and multiplication through s2n-bignum's
  `bignum_add` and `bignum_mul`, compared with `NUM_ADD_CONV` and
  `NUM_MULT_CONV` from 64 bits up to about 10⁶ bits. Time both.
- **A loop over data:** for example GCD, or checking a Pratt primality
  certificate.
- **A relational example:** a search program whose output is checked by `R`
  rather than computed by a function.
- **Negative tests, all refused:**
  - a theorem of the wrong shape, or one with hypotheses;
  - a lookalike `computes` or model constant defined differently;
  - code bytes that differ from those in the theorem;
  - a harness faked to return a wrong output;
  - a timeout, oversized output and a crash.

**A2. Mini-NL.** Prove a polynomial inequality in one or two variables by
subdivision, with midpoint-radius fixed-point intervals:

- a specification and soundness theorem;
- verified native code, run through the rule;
- comparisons with HOL Light's derived route and, on the same machine, with
  Candle running the equivalent reflected checker.

**A3. First real Flyspeck records.**

- Port `NL_CERT_SOUND_V4` and the v4 checker definitions (`v4a`–`v4d`) to
  HOL Light.
- Write and verify native code for the v4 instruction-list interpreter on
  fixed-point jets.
- Prove one small record end to end from its stored certificate, then one
  source family, then all 23,242 records in parallel.
- Compare with Candle's `prove_seconds` for the same records. Rerun Candle on
  the same machine, or state clearly that its times were measured elsewhere.

**A4. Tame, starting with p = 0** (312,763 states; 67.7 s in Candle).

- Reuse the machine-7 definitions and the `mono` proofs.
- Time the C reference enumerator `ref/tame_enum.c` on the same machine. It
  has never been timed, and it is the natural speed bound for native code.
- This code is mostly data structures (graphs and face lists), so expect it to
  be harder to verify than the arithmetic of the NL checker.

**A5. Linear programs, later.** In Candle, Flyspeck's LP part runs Flyspeck's
own verifier from source, and that gate is still open. A native check of LP
certificates would be a design of its own.

## Part B (later): traces and the checker

Do not start this until Part A works and has been reviewed. It is described
here so that Part A's choices do not block it.

### The extension

- **Pinned definitions.** The task pins the definition chain behind
  `computes` (s2n-bignum's x86 model plus the calling convention), the way the
  Fermat task pins its 26 declarations.
- **Program proofs stay in the trace.** `⊢ computes c R` is recorded as
  ordinary claims, exactly as HOL Light proved it, once per program. Our
  checker's own proof, x86 model included, is 14 million claims; smaller
  programs should need fewer.
- **A RUN record.** It names that theorem, an input literal `a` and an output
  literal `b`, and yields the claim `⊢ R a b`.
  - Byte literals get a compact form that stands for the canonical list term.
  - A step budget per run comes from the task; exceeding it means rejection.
  - Add a version marker, so old traces stay valid.
- **Recording.** HOL Light's recorder writes a RUN record whenever the rule is
  used; nothing is translated. Extend the existing recorders (see
  [benchmark/PRODUCER.md](https://github.com/JUrban/verified-holtrace/blob/main/benchmark/PRODUCER.md)).
- **Checking.** The checker:
  - checks the program's proof like any other, and checks the pinned
    definitions;
  - copies `c` into a sandbox region of its own memory and calls it with the
    convention;
  - compares the output with `b`.

  The program runs at native speed, inside the checker's verified execution.

### The guarantee (needs Josef's decision)

Today the top theorem says that return 1 means the goal is derivable with the
ten rules. A RUN step is not a derivation, so something must bridge it.

- **Recommended: truth.** The checker's proof is about the same x86 model, so
  it shows that its run of `c` behaves as the model says. Since
  `⊢ computes c R` was derived, it is true. This follows from soundness in the
  model plus the fact that the pinned definitions mean the host's x86 model.
  The theorem for traces with RUN steps would read: the goal is derivable from
  the axioms plus the RUN facts, every RUN fact is true, and so the goal is
  true in HOL Light's semantics. This needs the universe assumption already
  used for the Fermat-in-host-arithmetic corollary
  ([EXTENSIONS.md](https://github.com/JUrban/verified-holtrace/blob/main/EXTENSIONS.md#reading-the-statement-in-host-arithmetic)).
  Traces without RUN steps keep today's statement word for word.
- **Alternative: derivability, for a restricted class.** Keep "derivable" for
  everything by restricting traced computations to code equations in a small
  first-order language, preferably Candle's compute language. A theorem proved
  once would show that its evaluation is always derivable. Native code could
  still run underneath, proved equal to the specification. This keeps the
  statement unchanged but restricts how specifications are written. Proving
  derivability for arbitrary x86 programs would require evaluating the whole
  instruction semantics by inference, which is far too large.

**Trust under the recommended option:** no new trusted code. You trust what you
trust now: that the model matches the CPU, and the launcher. The launcher would
additionally provide an executable scratch region and check CPU features. This
is less trust than Part A's kernel rule needs. Rechecking the trace is what makes
the HOL Light rule safe to rely on.

**Hard parts:**

- **Matching definitions to the host.** A general lemma that each pinned
  definition is interpreted as the host's constant. EXTENSIONS.md does this for
  Fermat's arithmetic constants; it has to scale to the whole x86 model.
- **Calling a program from the checker.** The machine-level proof that the
  checker can call a program it knows only through its specification, with the
  sandbox kept disjoint from its own data.
- **Term sizes** of large inputs.

**Order:**

1. The reference checker with RUN and its semantic proof.
2. Tiny traces from A1, plus mutated ones that must fail.
3. The machine checker, without regressing the Fermat path in theorem or
   timing.
4. NL records, checked in parallel, with a small theorem about combining
   tasks.

## Ground rules

- **Small steps:** every stage ends with what is proved, what is trusted and
  what is only measured.
- **Fair comparisons:** time on the same machine, one core, with the same
  inputs. Add caveats for our shared server, which is old and loaded.
- **Compare checking with checking:**
  - The 9,274.9 h archive figure is HOL Light verification through Solovyev's
    verifier.
  - Flyspeck's original search programs and Isabelle's generated ML
    enumeration are unverified, and searching is different work from checking.
  - Do not claim "faster than the original Flyspeck" without saying which of
    these is meant.
- **Keep the checker generic:** nothing Flyspeck-specific goes into it.

## Decisions for Josef

- **Harness:** an external loader or in-process (A0)?
- **Location:** should the HOL Light changes live in a HOL Light fork, or as a
  patch and library in this repository?
- **Order:** NL first, then tame, then LP?
- **Part B's guarantee:** truth with the universe assumption, or derivability
  for a restricted specification language? This can wait until Part A is done.
