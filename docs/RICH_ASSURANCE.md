# Prattle 0.4 release candidate: rich certified execution

## Scope and assurance

Use `rich-build`, `rich-check`, and `rich-run`. The original
`certified-*` commands select the original scalar profile, and `build/check`
select the existing Python profile. No automatic proof-mode downgrade exists.

The Lean definitions in `prattle/RichVM.lean` are the executable compiler,
source IR semantics and stack-machine semantics. Values are exact integers
or finite lists of exact integers. The typed Python lowering distinguishes
Boolean from integer and owned local list from immutable tuple. The latter
two are represented by pure immutable list values; mutation computes a new
value and the closed grammar enforces no aliases or escaped mutable lists.
No claim is made about unrestricted Python heap semantics.

The kernel checks a universal continuation simulation:

```lean
theorem compile_correct (env : Env) (e : Expr) (k : Code) (s : List Value) :
  execute env (compile e k) s =
    (eval env e).bind (fun v => execute env k (v :: s))
```

and `run_correct : run env e = eval env e`. Thus a successful source-IR
evaluation agrees with actual target execution; a failed source evaluation
cannot turn into a successful target execution. Unlike a totalizing
interpreter, bounds, divide by zero, incorrect value shapes and failed
guards yield `none`. A certified function must prove that such a fault
does not occur for any correctly typed input satisfying its precondition.
Strict let-binding ensures that even otherwise-unused assignments execute.

Each exported function is checked by a concrete precondition witness
(suggested by Z3, checked by Lean reduction), a universally quantified
typed contract theorem and a corollary linking it to actual compiled
execution. The source-derived program is regenerated on check/run.
The driver checks exact artifact set, source/program hashes, expected
theorem identities, proof profile and allowed axioms. The runner never
executes user-supplied Lean text; it reconstructs and separately checks
the program before executing the regenerated entrypoint.

## Added surface capability

- Exact integer and Boolean parameters, results, local bindings; integer
  refinements i/u8/16/32/64 check entry, assignments, arguments and return.
- Integer arithmetic, Python floor division and modulo as quotient/remainder
  with nonzero divisors; exact values (big integers, not host machine overflow).
- Immutable tuple of integers as JSON arrays; fresh-owned local integer
  list literals/copies, append/pop, length and checked Python-style negative
  indexing. Bounds are checked by the IR and successful evaluation is
  proved. Indexed assignment, nested structures, aliasing and global
  mutable objects remain excluded.
- Conditional expressions/statements, acyclic pure calls with actual
  evaluation of arguments and checked callee preconditions, assertions
  and prove guards. Every function needs a postcondition; no unchecked
  assumptions are introduced.
- Bounded `forall` / `exists` over integer intervals, including empty
  intervals. Quantifiers evaluate all predicates and fail if any are
  undefined; classical quantifier simplification lemmas are kernel checked.
- Symbolic positive unit-stride range induction: currently one top-level
  accumulator declaration, one range with invariant(s), one return.
  Accumulator type is integer or integer collection. The count is captured
  from immutable input, and the actual VM fold executes the count. The
  typed induction theorem establishes entry, step and final invariants
  for arbitrary admissible lengths. This is not finite test unrolling.
  The `rich_transform.pr` example proves both result length and every
  element of an arbitrary-length integer increment transformation. Its
  deliberately incorrect +2 variant is rejected. Rich proof automation is
  incomplete; unsupported or unproved programs
  reject, even if mathematically correct.

## Trusted boundary and limitations

The original Python AST parser and new typed source-to-IR lowering are
trusted, as are the Lean kernel, elaborator, runtime, hardware/OS and
artifact/run gateway. Z3 is only a witness proposer; no SMT UNSAT verdict
is evidence for correctness. Proof checking permits only the standard
Lean foundations `propext`, `Quot.sound`, `Classical.choice`. User
`sorry`, custom axioms and unproved fallbacks are not accepted.
The Lean runtime/JSON wrapper itself is not verified. Proof obligations
cover semantic execution excluding resource limits. Candidate and witness
lengths, expression expansion and wall-clock duration have explicit limits;
there is no claim of memory/time bounds or sandboxing.

No native machine code theorem, full Python compatibility, general while
loops, recursive total functions, nested loops/heap aggregates, generics,
FFI, exceptions, OS effects or concurrency in this profile. The existing
Python/SMT mode still supports a wider range of loop forms. The central
remaining Rattle gap is a verified backend to a real modeled ISA/OS and
a richer verified ownership and library system.

## Community contribution

The optional mutation gate and five paired contract tasks originated in
[PR #4](https://github.com/gpplayground/prattle/pull/4) from
sunholo-voight-kampff, contributed under MIT. The release candidate adds
a structural comparison of the entire AST outside the target body and
of every proof annotation with its placement. This prevents line splices,
new annotations, removed annotations, new declarations or unrelated
function edits from becoming counted mutations. The original 12 strong and
12 weak mutant outcomes are regression-tested exactly. The gate rejects
invalid edits, timeouts and incomplete contracts in a passing manifest.
It is a diagnostic of test adequacy rather than a proof of specification
intent. The original community PR remains separate from this release.
