"""Replayable verification records and an independent SMT solver option.

A record is *not* a cryptographic attestation or a proof-assistant proof term.
Replay alone checks its listed queries; check_build regenerates them from the
source and validates output. A record is never trusted merely because it says
that verification succeeded.
"""

from __future__ import annotations

import json
import platform
import re
from dataclasses import asdict
from pathlib import Path

import z3

from . import __version__
from .compiler import sha
from .errors import PrattleError, require

FORMAT = "prattle-vc-2"


def certificate(
    source: str, obligations, artifacts=None, timeout_ms=3000, max_paths=1024
):
    return {
        "format": FORMAT,
        "prattle_version": __version__,
        "python": platform.python_version(),
        "solver": f"z3 {z3.get_version_string()}",
        "source_sha256": sha(source.encode("utf-8")),
        "artifacts": artifacts or {},
        "timeout_ms": timeout_ms,
        "max_paths": max_paths,
        "assumptions": [
            "The restricted Prattle semantics and Python lowering are correctly implemented.",
            "Z3 is sound in SMT mode; in strict Lean mode scalar UNSAT obligations are independently kernel-checked. The SMT-to-Lean translator remains trusted.",
            "Optional cvc5 independently agrees only on replayed queries.",
            "CPython, its compiler, builtins and runtime are trusted and not modified.",
            "External callers satisfy exact input types and preconditions; boundary guards enforce them.",
            "Resources are sufficient; no stack, memory, time, or external interruption guarantee.",
            "No foreign code, concurrency, globals, runtime reflection, or dynamic effects.",
        ],
        "obligations": [asdict(ob) for ob in obligations],
    }


def encode(cert):
    return (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode("utf-8")


def load(path):
    cert = json.loads(Path(path).read_text(encoding="utf-8"))
    require(
        isinstance(cert, dict) and cert.get("format") == FORMAT,
        "unknown certificate format",
    )
    require(
        isinstance(cert.get("obligations"), list) and cert["obligations"],
        "empty or invalid verification record",
    )
    return cert


def restrict_query(query):
    """Only declarations/assertions plus final check-sat from our own format.
    Do not interpret arbitrary SMT-LIB scripting commands.
    """
    require(
        isinstance(query, str) and len(query) <= 8_000_000,
        "verification query too large or invalid",
    )
    # Generated symbols are ASCII; quoted strings/symbols aren't needed.
    require(
        '"' not in query and "|" not in query, "quoted SMT-LIB symbols are unsupported"
    )
    query = re.sub(r";[^\n]*", "", query)
    tokens = re.findall(r"\(|\)|[^\s()]+", query)
    depth = 0
    top = []
    for i, token in enumerate(tokens):
        if token == "(":
            if depth == 0:
                require(i + 1 < len(tokens), "incomplete SMT-LIB command")
                top.append(tokens[i + 1])
            depth += 1
        elif token == ")":
            depth -= 1
            require(depth >= 0, "unbalanced SMT-LIB")
        else:
            require(depth > 0, "unexpected SMT-LIB text outside command")
    require(
        depth == 0
        and top
        and top[-1] == "check-sat"
        and all(t in ("declare-fun", "assert") for t in top[:-1]),
        "SMT-LIB replay accepts only declarations, assertions and final check-sat",
    )
    return query


def replay_one(query, solver_name, timeout_ms):
    query = restrict_query(query)
    # Parse declarations and assertions, then explicitly check satisfiability.
    if solver_name == "z3":
        solver = z3.Solver()
        solver.set(timeout=timeout_ms, random_seed=0)
        solver.add(*z3.parse_smt2_string(query))
        return str(solver.check())
    if solver_name == "cvc5":
        try:
            import cvc5
        except ImportError as e:
            raise PrattleError(
                "install optional cvc5 dependency for cross-check"
            ) from e
        # The verification engine produces a restricted SMT-LIB query. cvc5
        # receives the query and computes a fresh satisfiability result.
        tm = cvc5.TermManager()
        solver = cvc5.Solver(tm)
        solver.setOption("tlimit-per", str(timeout_ms))
        parser = cvc5.InputParser(solver)
        parser.setStringInput(
            cvc5.InputLanguage.SMT_LIB_2_6,
            "(set-logic ALL)\n" + query,
            "prattle-obligation",
        )
        manager = parser.getSymbolManager()
        results = []
        while True:
            cmd = parser.nextCommand()
            if cmd.isNull():
                break
            name = cmd.getCommandName()
            require(
                name
                in {
                    "set-logic",
                    "set-info",
                    "declare-fun",
                    "declare-sort",
                    "define-fun",
                    "assert",
                    "check-sat",
                },
                f"unsupported command in replay query: {name}",
            )
            result = cmd.invoke(solver, manager)
            if name == "check-sat":
                results.append(result.strip())
        require(
            len(results) == 1, "query must contain exactly one satisfiability check"
        )
        return results[0]
    raise PrattleError(f"unsupported solver {solver_name!r}")


def replay(cert, solver_name="z3", timeout_ms=3000):
    require(timeout_ms > 0, "timeout must be positive")
    count = 0
    for ob in cert["obligations"]:
        q = ob["query"]
        require(
            sha(q.encode("utf-8")) == ob["query_sha256"],
            "verification query digest mismatch",
        )
        require(ob["expected"] in ("sat", "unsat"), "invalid expected solver status")
        actual = replay_one(q, solver_name, timeout_ms)
        require(
            actual == ob["expected"],
            f"replay ({solver_name}) {ob['function']}:{ob['line']} "
            f"{ob['kind']}: expected {ob['expected']}, got {actual}",
        )
        count += 1
    return count
