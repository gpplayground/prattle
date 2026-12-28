# Prattle 0.4.0rc1 (release candidate)

**Proof-gated Python, not just Python with tests.**

Prattle is a Python-shaped, statically typed research language for building
correct software with AI assistance. It checks functional contracts and
runtime safety, refuses unproved builds, and emits ordinary Python,
CPython bytecode, or a Lean-checked executable scalar or rich VM program. Inspired by Anthropic's Rattle; this is an independently
developed prototype, not an Anthropic project or a port of Rattle.

## What changed in 0.4.0rc1

An additional **rich certified VM** profile is executable and kernel checked.
The original scalar VM and Python profiles remain explicit alternatives.
The rich IR and actual compiler now model exact integers, checked bounded
integer refinements, floor division/modulo (including negative divisors),
immutable integer sequences, fresh-owned local list copies/append/pop,
checked indexing, pure nonrecursive calls, assertions/prove guards and
bounded first-order quantifiers. Symbolic range loops support one typed
accumulator, with kernel-checked entry, step, and exit invariants.

The generic compiler theorem preserves both success and failure. Every
exported program theorem must establish a successful typed result and its
postcondition for all inputs satisfying its precondition. Invalid operations
are explicit faults, not default values; even a discarded local assignment
is evaluated and checked. See [rich assurance boundary](docs/RICH_ASSURANCE.md).

```sh
prattle rich-build examples/rich_vm.pr --out build-rich
prattle rich-check examples/rich_vm.pr --build build-rich
prattle rich-run examples/rich_vm.pr --build build-rich --function make_pair --args-json '[42]'
# [42,43]
prattle rich-build examples/rich_range.pr --out build-range
prattle rich-run examples/rich_range.pr --build build-range --function copy_length --args-json '[[1,2,3]]'
# [1,2,3]
prattle rich-build examples/rich_transform.pr --out build-transform --kernel-timeout-s 180
prattle rich-run examples/rich_transform.pr --build build-transform --function increment_all --args-json '[[-5,0,7]]' --kernel-timeout-s 180
# [-4,1,8]
```

The mutation gate proposed in community PR #4 is included in this candidate
with its original attribution, stronger AST protection of contracts and
proof annotations, and a packaged executable. It measures supplied mutants,
not whether a contract completely captures intended behavior.

```sh
prattle-mutation-gate tests/contracts/*.json
```

The credited community contribution is incorporated with fixes; the original PR #4 remains separate. General while
loops, recursive functions, nested mutable aggregates, full source-lowering
and machine-code refinement remain future research in the rich profile.

## What changed in 0.3.1

- The `at_or_zero` example specifies both the selected entry and zero fallback;
  two body-only mutation tests require real postcondition counterexamples.
- Z3 verification and replay use an isolated context and simplify the original
  queries before search. This improves quantified sequence proof reliability
  without changing the recorded obligations, contracts or fail-closed policy.

The latest **public stable** release remains [v0.3.1](https://github.com/gpplayground/prattle/releases/tag/v0.3.1). This release candidate is experimental; use the stable release for the previous profile.

## What changed in 0.3

**A verified compiler that is actually executed.** The optional certified VM
profile directly models scalar IR and a structured stack machine in Lean.
Lean proves for every IR expression, environment, continuation and stack that
compilation preserves the source IR semantics. Symbolic finite range loops
execute real VM loop instructions, with an induction proof over arbitrary
admissible counts. Each function has a direct kernel-checked contract theorem
about the actual VM result and a checked precondition consistency witness.
The VM profile uses neither SMT UNSAT verdicts nor the Python compiler as
proof evidence.

```sh
# Install dependencies and Prattle locally as below; install Lean 4.19.0.
prattle certified-build examples/certified_vm.pr --out build-vm
prattle certified-check examples/certified_vm.pr --build build-vm
prattle certified-run examples/certified_vm.pr --build build-vm --function double_count --args 17
# 37
```

The artifacts are Program.lean and assurance.json. The runner reconstructs
the Lean program from original source and validates it before executing;
it never directly executes a supplied Lean artifact. The trusted frontend,
Lean toolchain/runtime, operating system and hardware remain. This is an
IR-to-abstract-machine refinement theorem, **not an x86 machine-code
verification theorem**. See the [precise assurance boundary](docs/ASSURANCE_BOUNDARY.md).
The verified VM covers an intentionally smaller scalar subset; use the
existing Python backends for richer programs, with their distinct guarantees.

## What changed in 0.2 (retained)

| Area | New implementation |
|---|---|
| Proofs | Optional strict Lean kernel certification of source-derived scalar verification conditions; separate Z3/cvc5 replay; structured counterexamples |
| Safety | i/u8, 16, 32, 64 integer refinements; exact Python signed floor division/modulo and negative indexing; fresh-owned mutable local lists with bounds, pop and alias checks |
| Loops | Inductive while, finite native range-for with signed literal strides, break/continue and well-founded direct recursion |
| Engineering | GitHub Actions CI, source and wheel packaging, adversarial tests, independent translation validation and formal reference theorems |

Prattle does not yet match Rattle’s full language scope or modeled machine-code
backend. In the legacy Python profiles, CPython, front-end, VC generation and
SMT-to-Lean encoding remain trusted.
See [the specification](docs/SPEC.md), [gap assessment](docs/COMPETITIVE_GAP.md),
and [security boundary](SECURITY.md).

## Quick start

CPython 3.11+ (tested Linux versions are recorded in docs/TEST_RESULTS.md).
Install the release-candidate wheel with `python -m pip install prattle_lang-0.4.0rc1-py3-none-any.whl`
after downloading it from the prerelease, or clone the tagged version to run the examples and tests.

```sh
git clone --branch v0.4.0rc1 https://github.com/gpplayground/prattle.git
cd prattle
python -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements-tested.txt
python -m pip install -e .
prattle verify examples/loops_collections.pr
prattle build examples/loops_collections.pr --out build-lists
prattle check examples/loops_collections.pr --build build-lists
python -m pytest -q
```

For **strict proof-kernel assurance**, install Lean 4.19.0 from its official
release (or elan). Set PRATTLE_LEAN for the test suite and use --lean if
your executable is not on PATH:

```sh
prattle build examples/strict_scalar.pr --out build-strict --proof lean --crosscheck
prattle check examples/strict_scalar.pr --build build-strict --proof lean --crosscheck
```

Build creates module.py, module.pyc, certificate.json and, in strict mode,
proofs.lean. All generated UNSAT obligations must be accepted by Lean in
strict mode; unsupported theories, failed tactics, unknowns and timeouts
prevent publication. Select `--proof lean` explicitly when checking a
required strong artifact. The default mode is `--proof smt`, which trusts
Z3's verdict; cvc5 is optional independent solver replay. The proof mode is
recorded and cannot silently change during an explicitly strict check.

Example: verified account transfer primitive.

```python
@requires(amount <= balance)
@ensures(result + amount == old(balance))
def withdraw(balance: u32, amount: u32) -> u32:
    return balance - amount
```

Python integers still use arbitrary-precision arithmetic; u32 is a refinement
requiring 0 <= value <= 2**32-1 at input, assignment, calls and return. The
compiler proves return ranges and inserts external argument guards.

Example: verified bounded iteration and fresh-owned collection.

```python
@ensures(len(result) == len(xs))
@ensures(forall(k, 0, len(xs), result[k] == xs[k] + 1))
def increment_all(xs: tuple[int, ...]) -> tuple[int, ...]:
    out: list[int] = []
    for i in range(len(xs)):
        invariant(len(out) == i)
        invariant(forall(k, 0, i, out[k] == xs[k] + 1))
        out.append(xs[i] + 1)
    return tuple(out)
```

The verifier checks induction over arbitrary finite input length, not
bounded test cases. The collection example uses SMT mode because the strict
Lean translator currently covers scalar theories only.

Use the generated module normally:

```sh
PYTHONPATH=build-lists python -c 'from module import increment_all; print(increment_all((1, 2, 3)))'
# (2, 3, 4)
```

## Commands

| Command | Purpose |
|---|---|
| `prattle certified-build FILE.pr --out DIR` | Generate and check a verified scalar VM program |
| `prattle certified-check FILE.pr --build DIR` | Regenerate and kernel-check VM artifacts |
| `prattle certified-run FILE.pr --build DIR --function NAME --args 1 2` | Recheck then execute through Lean VM |
| `prattle verify FILE.pr` | Verify without producing executable artifacts |
| `prattle build FILE.pr --out DIR` | Verify, compile, validate, publish new directory |
| `prattle check FILE.pr --build DIR` | Re-derive VCs and validate source, artifact, and proof record |
| `prattle replay DIR/certificate.json --solver z3` | Recheck listed SMT queries only |
| `prattle replay DIR/certificate.json --solver cvc5` | Independent solver replay |

Use `--diagnostics-json` on verify/build/check for machine-readable errors
and failed obligation/counterexample data. `--timeout-ms` bounds each solver
query; `--kernel-timeout-s` bounds the whole Lean invocation.
`--emit python` skips bytecode. Bytecode is CPython-version specific.
Outputs must not already exist. No unchecked compile option is exposed.

## Repository layout

- prattle/ — grammar/type discipline, symbolic VC engine, Python/bytecode
  backends, independent translation validator, proof record checker, Lean
  theorem translator/checker, certified scalar lowering, executable verified
  VM in CertifiedVM.lean, and CLI.
- examples/ — positive and negative language examples.
- formal/ — separately kernel-checked reference theorems.
- tests/ — regression, negative, differential execution, artifact tamper and
  strict kernel tests.
- docs/ — specification, Rattle/Nagini gap assessment and evidence.
- .github/workflows/ci.yml — pinned CI actions, Lean release digest, tests,
  independent proof recheck, and distribution builds.

## License

This project is distributed under the MIT license. No secrets, environments,
build caches or third-party binaries are included.
