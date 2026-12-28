# Prattle 0.3.1 — verification evidence

## Post-merge SMT reliability fix (December 27, 2026)

The first weak-contract fix is merged: `at_or_zero` specifies both the
selected entry and zero fallback, and its two body-only mutations fail on
SAT counterexamples to `ensures`. PR #2 passed CI on both Python versions.
The subsequent main CI run and retry hit a 10-second Z3 timeout proving
`increment_all`'s quantified range invariant (Python 3.13: 91 passed, one
failed; Python 3.12 cancelled by matrix fail-fast). No invalid proof passed.

We captured the complete invariant-preservation VC from the existing source.
In eight local checks of that exact SMT-LIB text, a fresh Z3 context alone
still returned UNKNOWN (timeout) each time. With the same text, context
isolation and Z3 simplification, eight checks returned UNSAT in 0.332–0.557
seconds of solver time each. The recorded VC was byte-identical before and
after the change. This is a diagnostic sample, not a general speed guarantee.

The new regression repeats build, independent check, and Z3 replay three
times in the same process, interleaved with another quantified program;
checks that query digests remain identical; and requires an actual SAT
counterexample on the original invariant when the append increment changes
from `+1` to `+2`. Timeout and UNKNOWN still fail closed.

Local Linux x86-64, pinned Z3 4.16.0, cvc5 1.5.0, pytest 9.2.0,
Lean 4.19.0, Ruff 0.17.8: Python 3.12 passed all 93 tests with Lean
enabled in 108.58s; Python 3.13 passed all 92 previous tests in 109.48s
with Lean enabled, plus the new targeted regression separately. Ruff and format
checks passed. The original collection example built and rechecked through
the CLI (29 UNSAT, 3 SAT); strict scalar build/check passed 18 kernel
theorems and cvc5 replay. All six reference and four generic VM theorems
passed. Wheel and sdist built, include the new solver helper, and the
installed wheel verified the collection example outside the repository.

---

## Original v0.3.0 executable VM verification evidence

**Passed 90 automated tests on both CPython 3.12.16 and 3.13.5 (23 new
tests, 67 retained).** All Lean tests enabled using Lean 4.19.0. See
TEST_LOG.txt for executed results. No
GitHub Actions cloud-runner execution or independent audit is claimed.

## Machine-checked executable model (new)

Four generic theorems in prattle/CertifiedVM.lean were checked with stock
Lean 4.19.0: foldOption_correct, fold_invariant, compile_correct and
run_correct. The latter two quantify over every admitted IR expression,
environment, continuation and stack; their executable definitions are
used directly by the certified VM. The compiler proof includes the live
loop instruction via the fold correspondence lemma. No proof obligation
is an externally trusted solver verdict; concrete SAT witnesses also
receive Lean kernel proofs.

The five-function certified_vm.pr example generated **25 checked
theorems**: four generic theorems, three per exported function (witness,
contract and execution), plus three induction theorems per dynamic
loop (two). In particular, the certified run of double_count(17)
returned 37. The new suite also exercised signed dynamic range with
captured nonzero bounds, negative step, zero iterations, a statically
unrolled literal range, integer values wider than 64 bits and branching.

Adversarial tests rejected false contracts, contradictory requirements,
invalid initial/preserved invariants and false loop postconditions,
unsupported syntax/types, wrong arity, invalid preconditions, tampered
source, program, manifest or assurance profile, forged consistency
witnesses and user axioms. Build failures publish no artifact and checks
require original source. The proof-only check occurs before launching
the executable Lean entry point.

The wheel and source distribution built successfully; both contain
CertifiedVM.lean. The wheel was installed in an isolated target outside
the repository. Its CLI built and rechecked all 25 theorems, then executed
maximum(-24,-12) → -12 and count(12) → 12. Ruff checks/format passed.
CI YAML parsed and includes the actual VM build/recheck/run commands.
This is a model-level proof, not verification of the trusted source
translation, Lean runtime, operating system or native machine execution.

---

## Prior release v0.2.0 evidence (retained)

**Passed: 67 automated tests on both CPython 3.12.16 and CPython 3.13.5, Linux
x86-64, with no skipped Lean tests.** 38 v0.1 regression tests (updated where
v0.2 intentionally accepts signed division and negative indexing) and 29
additional test cases exercise new features, failure paths and proof integrity.
Z3 4.16.0, cvc5 1.5.0, pytest 9.2.0, Lean 4.19.0, Ruff 0.17.8.

## Proof examples

| Example | UNSAT VCs | SAT consistency |
|---|---:|---:|
| arithmetic | 18 | 3 |
| bank | 18 | 3 |
| search | 26 | 2 |
| strict_scalar | 18 | 4 |
| owned_list | 15 | 3 |
| loops_collections | 29 | 3 |
| Total | 124 | 18 |

All six passed verification. strict_scalar was built and checked through
the public CLI in strict Lean plus independent cvc5 mode: all 18 scalar
UNSAT VCs produced and passed Lean theorems, and 22 total queries
cross-checked with cvc5. The list/range transformation example built and
rechecked with 29 VCs; quantified sequence proofs use SMT mode. No claim
of complete second-solver coverage over all quantified theories.

Tests execute native generated Python **and** CPython bytecode: signed
division/modulo, negative indexing, range strides and captured stop,
break/continue, recursive termination for admissible small inputs, guarded
u32 entry/return, list copy/mutation, quantified list transformation. Small
signed integer cases are exhaustively compared with actual Python.

Adversarial tests reject overflow, incorrect types, mutable escapes/aliases,
empty pop and out-of-bounds mutation, zero/dynamic range step, loop index
scope violations, wrong continue/break invariants and nondecreasing recursive
calls, plus earlier unsafe and contradictory specifications. A forged UNSAT
query that is actually satisfiable is independently rejected by Lean. Tests
reject changed output, proof source, obligation lists, bytecode and attempted
strict-profile downgrade. Failures and simulated solver unknown publish no
new executable directory.

## Formal reference results

Stock Lean 4.19.0 checked all three files, six named reference theorems:
erasure_preserves, successful_run_preserved, loop_rule,
controlled_loop_rule, range_induction and range_measure. Standard Lean
foundations are listed in TEST_LOG.txt. No user-added axioms/admissions.
These are separately defined operational/control-flow models, not a proof
of the actual Python implementation or CPython.

## Engineering verification

Ruff check and format check passed. CI workflow YAML parsed. Python source
distribution and wheel built successfully with python -m build.
Installed the wheel into the test environment, invoked its installed
prattle CLI from outside the repository, and built and rechecked the
strict scalar example with Lean/cvc5; execution printed 70 7 7.
The GitHub Actions workflow is included and its constituent commands were
executed locally; no actual GitHub runner execution is claimed.

See TEST_LOG.txt for local 3.12 run/build/check output and Lean findings.
See BENCHMARK_LOG.txt for local single-run verification timing only;
no comparative Rattle/Nagini runtime/performance measurements were made.

## 0.4.0rc1 local validation (2026-12-27/28)

Pinned Z3 4.16.0.0, cvc5 1.5.0, pytest 9.2.0, Ruff 0.17.8 and
Lean 4.19.0 (release archive SHA-256 checked). Local Python 3.12.16 and
3.13.5. Both original compiled execution profiles are retained.

The candidate has **162 distinct pytest cases** (69 more than v0.3.1);
the verification was split across the initial suite and focused final
regressions. The initial 150-case run on both Python versions found 149
successes and one proof-automation false rejection in nested function
calls. The literal-true guard is now elided and nontrivial callee guards
are still enforced. The affected test was rerun after this fix, including
actual nested invocation, signed modulo, and list pop, and new positive
and negative guarded-caller regressions were added. The mutation module
was also hardened for manifest validation and all its tests rerun.

The two differential rich semantic tests check an additional 78 concrete
kernel propositions (64 Python quotient/remainder cases, 11 checked
positive/negative indices and 3 propagated faults). The quantified
transform theorem proves all elements for arbitrary admissible sequence
length, while actual compiled execution tests include negative integers
and integers larger than machine words. The +2 body mutant fails closed.

The mutation task results were independently reproduced: 8/12 mutants
survive weak contracts, 0/12 survive strong contracts, 10/12 are killed by a
strong postcondition and 2/12 by a different obligation. This measures
the supplied mutations only and is not a proof of specification intent.

Lint and format pass. All formal reference files and both executable VM
compiler theorem sets check in Lean. Source/wheel package builds and
installation of the wheel in a clean environment are checked including
an actual `rich-build`, `rich-check`, and `rich-run` of `pair(42)`
producing `[42,43]`. The package includes the rich and scalar Lean source
cores and the packaged mutation gate. At the time of these local tests, no GitHub workflow had yet run
against the candidate.
