# Certified VM assurance (v0.3)

See [docs/ASSURANCE_BOUNDARY.md](docs/ASSURANCE_BOUNDARY.md) for the precise
trusted base, executable VM theorem, proof policy and exclusions. Never
treat the VM artifact as a sandbox or machine-code safety certificate. The
certified gateway regenerates its own Lean source, checks it, then passes
only integer arguments to its own executable entry point. Do not run
untrusted supplied Lean files; Lean code is not sandboxed.

# Security and assurance policy

Prattle is an unaudited research compiler; do not use it as a sandbox for
hostile Python, to certify safety-critical systems, or as a substitute for a
review of specifications. Use trusted source and build machines.

The supported language deliberately forbids foreign code, external effects,
mutable aliases and arbitrary reflection. Input guards reject incorrect
types, ranges and requires clauses. Mathematical total correctness excludes
resource exhaustion, RecursionError from a finite CPython stack, asynchronous
interference, monkey-patched builtins and runtime/compiler defects.

Default SMT mode trusts Z3 and the encoding. Optional cvc5 checks solver
results independently. Strict Lean mode independently kernel-checks all
source-derived scalar UNSAT obligations, but trusts the SMT-to-Lean translation
and the VC generator. It does not prove the complete Python compiler or
runtime. A certificate is not a signature. Use check on the original source
and explicitly require --proof lean when that assurance level is required.
Never execute a supplied proofs.lean file or pyc without regenerating,
validating and checking it from the known source. SMT replay alone is not a
source binding.

Report a reproducible soundness bug with the smallest .pr example, command,
Prattle/solver/Python versions and expected vs observed behavior. Until a
repository and security-contact policy are chosen, report it privately to
the repository owner.
