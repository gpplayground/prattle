# Prattle v0.3.1 profiles: assurance boundary

The separately selected 0.4 rich profile is documented in [RICH_ASSURANCE.md](RICH_ASSURANCE.md).

**Status: unaudited research prototype.** This document specifies what a
successful check establishes, what is trusted, and what is expressly not
claimed. Guarantees depend on correct reviewed specifications, correct
trusted components, and adequate execution resources.

## Profiles

| Profile | Proof engine | Executed artifact | Remaining trust |
|---|---|---|---|
| Python SMT | Z3 verdicts; optional cvc5 agreement | Generated CPython source / bytecode | Source/VC encoding, solvers, artifact validator, CPython, OS/hardware |
| Python strict Lean | Lean proves actual encoded scalar UNSAT VCs; Z3 checks consistency | Generated CPython source / bytecode | Frontend, VC generator and SMT-to-Lean translation, artifact validator, CPython, Lean and host |
| **Certified VM** | Lean checks direct IR contracts, consistency witnesses, induction and compiler theorem | Regenerated Lean executable stack-machine program | Surface parser/lowering, Lean kernel & libraries, Lean evaluator/compiler/runtime and host; gateway and reviewed contracts |

Use the distinct certified commands rather than merely selecting
`--proof lean` on a Python build. The VM profile does not invoke the legacy
VC generator, SMT-to-Lean translator or Python compiler. Z3 may propose
concrete precondition witnesses but the Lean kernel must prove each witness.
A false witness cannot prove an inconsistent precondition.

## Formal theorem and actual execution

`prattle/CertifiedVM.lean` defines the actual executable IR, structured stack
instructions, source semantics `eval`, target semantics `execute`, and
compiler `compile`. The target contains halt, push, load, binary operations,
branch and loop instructions. Bad stack shapes yield `none`. The compiler
emits continuation-passing code; it does not treat the source evaluator as
an oracle. Both source and target use exact Lean integers. All definitions
are terminating Lean functions, not postulated axioms.

The kernel checks the general continuation simulation:

```lean
theorem compile_correct (env : Env) (e : Expr) (k : Code)
    (stack : List Int) :
  execute env (compile e k) stack =
  execute env k (eval env e :: stack)
```

It is universally quantified: for any environment, IR expression, target
continuation and initial stack, the emitted prefix has exactly the same
observable effect as evaluating the expression and pushing its value.
The loop case uses a proved Option-fold correspondence. The compiler
then has a corollary `run_correct`:

```lean
theorem run_correct (env : Env) (e : Expr) :
  run env e = some (eval env e)
```

Consequently the compiled IR cannot underflow its stack or yield the
machine's failure outcome, in the abstract machine, and returns precisely
one value. Structural recursion proves modeled termination; real-resource
exhaustion is not ruled out.

For each exported function, generated Lean declarations describe precondition,
postcondition and body as concrete IR values rather than arbitrary SMT terms.
The kernel checks:

1. A concrete witness satisfying the exact IR precondition (by kernel
   reduction, not native-decide or an externally trusted SAT verdict).
2. A universally quantified direct contract theorem: if the IR precondition
   is true, interpreting the IR body satisfies the postcondition.
3. Where a finite symbolic range loop occurs, the invariant at entry and
   each backedge plus induction from zero to the true iteration count.
4. A theorem connecting the **actual compiled VM result** to that
   postcondition, using the general compiler theorem:

```lean
theorem prattle_executionN (env : Env) (h : eval env preN ≠ 0) :
  ∃ v, run env bodyN = some v ∧
       eval (update env resultIndex v) postN ≠ 0
```

The executable Lean `main` checks external function name, integer argument
syntax, exact arity, and precondition; it invokes `run env bodyN`.
The body is compiled by the very Lean compiler proved above, and execution
calls the verified model's `execute`. This is not a standalone handwritten
interpreter which happens to resemble a separately formalized model.
The CLI prints the result only on success. The implementation does **not**
prove the host I/O wrapper or Lean's own native/interpreted execution engine
correct. The precise theorem applies at the modeled IR and VM levels.

The four generic theorems and every emitted per-function theorem must have
exact axiom-dependency reports from Lean 4.19.0. The checker allows only
standard foundations propext, Quot.sound and Classical.choice. No user
axioms, sorryAx, trust-me steps, native_decide, unchecked premises or
fallback to a weaker assurance profile are accepted. Tactics may fail;
that rejects the build rather than weakening a contract.

## Surface subset and semantics

- Independent exported functions with required positional `int` parameters
  and `int` returns. Locals are initialized int or bool. At least one
  postcondition is mandatory. `old(parameter)` and `result` are permitted
  in postconditions.
- Exact integer +, -, *, unary signs, equality/ordering; Boolean and/or/not
  and ternary and statement if; abs/min/max; assignment, augmented assignment,
  return and pass. Bool is distinct at source; encoded canonically as 0 or
  1 at IR. Pure arithmetic has no resource-independent exceptions.
- A literal range with constant bounds and stride and no invariant is
  unrolled by the trusted frontend, capped at 64 iterations. Its simple
  assignment/pass body is checked even for an empty range.
- One top-level invariant-bearing range per function, captured start and
  stop, signed unit stride (+1 or -1), exactly one initialized integer
  accumulator mutated by simple assignments/pass. Other variables are read
  only, including the lexical cursor. For stride 1 the iteration count is
  max(stop-start, 0); for -1 it is max(start-stop, 0). The translated IR
  fold consumes the actual dynamic count; the invariant proof is induction
  over that count, not unrolling. Invariant holds at the ghost next cursor,
  including exit and zero-iteration entry. No break/continue or early return
  inside certified loops. Conditional expressions can update the accumulator.
- No integer refinements, division/modulo, sequences/heap mutation, classes,
  imports/effects, recursion, while, user-function calls, arbitrary
  iterator protocols, standalone assert/prove or quantifiers in this profile.
  No unsupported construct is delegated to the legacy compiler. The richer
  Python profiles are explicit alternatives with weaker assurance.
- The frontend uses the existing Python parser/grammar and a distinct
  typed lowering into IR (including substitution of local definitions).
  The IR's variable indices address total environments; external input arity
  is checked. Correctness of the source-to-IR translation, including Bool
  coding and fixed unrolling, is assumed. The function theorem proves the
  lowered definitions, not the full Python grammar or compiler.

## Build and recheck

```sh
prattle certified-build examples/certified_vm.pr --out build-vm --lean /path/to/lean
prattle certified-check examples/certified_vm.pr --build build-vm --lean /path/to/lean
prattle certified-run examples/certified_vm.pr --build build-vm --function count --args 12 --lean /path/to/lean
```

`certified-build` publishes a new directory only after all Lean checks pass.
`Program.lean` embeds the exact packaged VM and generated functions/theorems,
and `assurance.json` binds source and program SHA-256, format/profile, target,
expected theorem names, version and witnesses. These are integrity records,
not cryptographically signed provenance or authentication.

Check/run require original source, reconstruct the entire Lean program with
untrusted witness hints, compare exact files and metadata, and recheck the
regenerated theorem set. Run separately performs proof-only checking before
invoking Lean's executable entry point on a fresh regenerated program.
Artifact-supplied code is never run. An unknown theorem, witness falsity,
unsupported syntax, wrong profile, source or file mismatch, nonzero process
exit, failed proof, missing Lean, or timeout rejects. Kernel proof checking
and actual execution have resource limits; proof validity is not a claim
of bounded memory, stack, time or host availability.

## Trusted computing base and threat model

Trusted: the exact reviewed source requirements and postconditions; Python
AST parser, grammar/type checks, IR lowering, witness serialization (checked
for truth), Lean text rendering, and trusted gateway/driver binding the
files, function name and arguments; Lean 4.19.0 kernel, elaborator, foundation
definitions, evaluator/compiler and runtime; correct installation of the
package, Lean executable and standard library; OS/process isolation,
filesystem, CPU and hardware. No dependence on Z3's proof correctness in the
VM theorem; it can reject by failing to find a witness but cannot make a false
witness pass a sound kernel. The compiler implementation from **IR to stack
VM** is checked, not a separate trusted Python bytecode emitter.

Not defended against: adversarial or compromised build/toolchain/host,
incorrect or vacuous intent in a reviewed contract, malicious package
modification, external code and FFI, malicious Lean scripts supplied to Lean
outside the gateway, resource exhaustion or denial of service, timing or
other side channels, numerical constant size/complexity limits, concurrency,
network or other environmental nondeterminism. There is no claim that this
language or CLI is a general-purpose sandbox. An intentionally weak
specification can be proved; review the specification. No audited assurance.

## Comparison with Rattle and remaining proof path

Rattle's [threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md)
describes proof checking over MIR and a verified backend to a modeled
x86/Linux execution environment. Its source frontend, bootstrap, proof
assistant and machine/environment assumptions are trusted. The analogous
Prattle boundary is now IR-to-**modeled stack VM**, with checked contracts
attached to executable output. Prattle does not yet prove VM-to-native
machine code, Lean's evaluator, source lowering or full Python semantics.

Next steps to approach that assurance level:

1. Formalize the typed surface AST and its lowering, including the parser
   contract, and prove the correctness of the actual source-to-IR function.
2. Extend the proved IR and target with heap/array ownership, numeric
   refinements and checked division; promote richer loops and recursive
   totality from the SMT profile to the actual certified execution path.
3. Prove lowering from the VM to a concrete bytecode or machine ISA,
   including decoder/loader, memory model, integer representations,
   calling convention and modeled system interactions. Only then consider
   an x86/Linux refinement claim of a comparable depth. An unverified
   native compiler or JIT is not a substitute.
4. Independent review, proof mutation testing, reproducible builds and
   benchmarking against Rattle/Nagini on comparable tasks.

The result is a meaningful narrower theorem on the actual executable
compiler and VM, not a declaration of overall parity.
