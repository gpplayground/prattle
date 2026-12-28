"""Command-line interface. Verification failure returns nonzero and emits no build."""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import asdict
from pathlib import Path

from . import __version__, rich
from .certificates import certificate, encode, load, replay
from .certified import certified_build, certified_check, certified_run
from .errors import PrattleError
from .kernel import certify
from .toolchain import build, check_build, verify_source
from .verifier import VerificationFailure


def summary(cert):
    obs = cert["obligations"]
    proved = sum(o["expected"] == "unsat" for o in obs)
    consistent = sum(o["expected"] == "sat" for o in obs)
    return (
        f"{proved} proof obligations discharged; {consistent} precondition consistency checks passed."
        + (
            f" {cert['proof']['theorems']} Lean-kernel theorems checked."
            if cert.get("proof", {}).get("mode") == "lean"
            else ""
        )
    )


def options(parser, check=False):
    parser.add_argument(
        "--diagnostics-json",
        action="store_true",
        help="emit structured failure diagnostics on stderr",
    )
    parser.add_argument(
        "--proof",
        choices=("smt", "lean"),
        default=None if check else "smt",
        help="strict Lean kernel checking (scalar obligations only) or SMT solver mode",
    )
    parser.add_argument("--lean", default="lean", help="path to Lean 4.19.0 executable")
    parser.add_argument(
        "--kernel-timeout-s", type=int, default=60, help="total Lean checker timeout"
    )
    parser.add_argument(
        "--timeout-ms",
        type=int,
        default=3000,
        help="per-query solver timeout; unknown fails",
    )
    parser.add_argument(
        "--max-paths",
        type=int,
        default=1024,
        help="maximum symbolic paths per statement",
    )


def main(argv=None):
    p = argparse.ArgumentParser(
        prog="prattle", description="Prattle: contract-verified Python subset"
    )
    p.add_argument("--version", action="version", version=__version__)
    subs = p.add_subparsers(dest="action", required=True)
    v = subs.add_parser("verify", help="verify source only")
    v.add_argument("source", type=Path)
    v.add_argument(
        "--certificate", type=Path, help="save a replayable verification record"
    )
    options(v)
    b = subs.add_parser(
        "build", help="verify and compile Python source and optional bytecode"
    )
    b.add_argument("source", type=Path)
    b.add_argument("--out", type=Path, required=True)
    b.add_argument("--emit", choices=("both", "python"), default="both")
    b.add_argument(
        "--crosscheck", action="store_true", help="require independent cvc5 replay"
    )
    options(b)
    c = subs.add_parser("check", help="regenerate VCs and validate compiled build")
    c.add_argument("source", type=Path)
    c.add_argument("--build", type=Path, required=True)
    c.add_argument("--crosscheck", action="store_true")
    options(c, check=True)
    r = subs.add_parser(
        "replay", help="recheck the listed SMT-LIB queries; does not bind to source"
    )
    r.add_argument("certificate", type=Path)
    r.add_argument("--solver", choices=("z3", "cvc5"), default="z3")
    r.add_argument("--timeout-ms", type=int, default=3000)
    for action, desc in [
        ("certified-build", "build kernel-checked executable scalar VM program"),
        ("certified-check", "regenerate and check the certified VM program"),
        ("certified-run", "regenerate, check and execute using Lean's VM"),
    ]:
        sub = subs.add_parser(action, help=desc)
        sub.add_argument("source", type=Path)
        sub.add_argument(
            "--out" if action == "certified-build" else "--build",
            type=Path,
            required=True,
        )
        sub.add_argument("--lean", default="lean")
        sub.add_argument("--kernel-timeout-s", type=int, default=60)
        sub.add_argument("--diagnostics-json", action="store_true")
        if action == "certified-run":
            sub.add_argument("--function", required=True)
            sub.add_argument("--args", nargs="*", type=int, default=[])
    for action, desc in [
        ("rich-build", "build the checked collection/arith/loop VM profile"),
        ("rich-check", "regenerate and kernel-check the rich VM"),
        ("rich-run", "check and execute through the rich VM"),
    ]:
        sub = subs.add_parser(action, help=desc)
        sub.add_argument("source", type=Path)
        sub.add_argument(
            "--out" if action == "rich-build" else "--build", type=Path, required=True
        )
        sub.add_argument("--lean", default="lean")
        sub.add_argument("--kernel-timeout-s", type=int, default=120)
        sub.add_argument("--diagnostics-json", action="store_true")
        if action == "rich-run":
            sub.add_argument("--function", required=True)
            sub.add_argument(
                "--args-json",
                required=True,
                help="JSON array of typed arguments; tuples are JSON arrays",
            )
    a = p.parse_args(argv)
    try:
        if a.action == "replay":
            n = replay(load(a.certificate), a.solver, a.timeout_ms)
            print(
                f"REPLAYED {n} queries with {a.solver}. Source and artifact binding not checked."
            )
            return 0
        source = a.source.read_bytes().decode("utf-8")
        if a.action == "rich-build":
            record = rich.build(source, a.out, a.lean, a.kernel_timeout_s)
            print(
                f"RICH VM BUILT. {len(record['theorems'])} kernel-checked theorems; artifacts: {a.out}"
            )
        elif a.action == "rich-check":
            record = rich.check(source, a.build, a.lean, a.kernel_timeout_s)
            print(
                f"RICH VM CHECKED. {len(record['theorems'])} kernel-checked theorems."
            )
        elif a.action == "rich-run":
            args = json.loads(a.args_json)
            if not isinstance(args, list):
                raise PrattleError("rich arguments must be a JSON array")
            value = rich.run(
                source, a.build, a.function, args, a.lean, a.kernel_timeout_s
            )
            print(json.dumps(value, separators=(",", ":")))
        elif a.action == "certified-build":
            record = certified_build(source, a.out, a.lean, a.kernel_timeout_s)
            print(
                f"CERTIFIED VM BUILT. {len(record['theorems'])} kernel-checked theorems; artifacts: {a.out}"
            )
        elif a.action == "certified-check":
            record = certified_check(source, a.build, a.lean, a.kernel_timeout_s)
            print(
                f"CERTIFIED VM CHECKED. {len(record['theorems'])} kernel-checked theorems."
            )
        elif a.action == "certified-run":
            value = certified_run(
                source, a.build, a.function, a.args, a.lean, a.kernel_timeout_s
            )
            print(value)
        elif a.action == "verify":
            _, obs = verify_source(source, a.timeout_ms, a.max_paths)
            cert = certificate(
                source, obs, timeout_ms=a.timeout_ms, max_paths=a.max_paths
            )
            if a.proof == "lean":
                _, info = certify(obs, a.lean, a.kernel_timeout_s)
                cert["proof"] = info
            else:
                cert["proof"] = {"mode": "smt", "theorems": 0}
            if a.certificate:
                with a.certificate.open("xb") as f:
                    f.write(encode(cert))
            print("VERIFIED. " + summary(cert))
        elif a.action == "build":
            cert = build(
                source,
                a.out,
                a.emit,
                a.timeout_ms,
                a.max_paths,
                a.crosscheck,
                a.proof,
                a.lean,
                a.kernel_timeout_s,
            )
            print("BUILT. " + summary(cert))
            print(f"Artifacts: {a.out}")
        elif a.action == "check":
            cert = check_build(
                source,
                a.build,
                a.timeout_ms,
                a.max_paths,
                a.crosscheck,
                a.proof,
                a.lean,
                a.kernel_timeout_s,
            )
            print("CHECKED. " + summary(cert))
        return 0
    except (
        PrattleError,
        OSError,
        UnicodeError,
        ValueError,
        KeyError,
        TypeError,
        RecursionError,
        OverflowError,
    ) as exc:
        if getattr(a, "diagnostics_json", False):
            data = {"status": "rejected", "error": str(exc)}
            if isinstance(exc, VerificationFailure):
                data["obligation"] = asdict(exc.obligation)
            print(json.dumps(data), file=sys.stderr)
        else:
            print(f"Prattle rejected: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
