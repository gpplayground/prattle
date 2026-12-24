"""Proof-gated build API; atomic new-directory publication and artifact checking."""

from __future__ import annotations

import os
import tempfile
from pathlib import Path

from .certificates import certificate, encode, load, replay
from .compiler import emit_pyc, emit_python, sha
from .errors import require
from .frontend import parse
from .kernel import certify
from .translation import validate_pyc, validate_python
from .verifier import Verifier


def verify_source(source, timeout_ms=3000, max_paths=1024):
    program = parse(source)
    obligations = Verifier(program, timeout_ms, max_paths).verify()
    return program, obligations


def build(
    source,
    out,
    emit="both",
    timeout_ms=3000,
    max_paths=1024,
    crosscheck=False,
    proof="smt",
    lean="lean",
    kernel_timeout_s=60,
):
    require(proof in ("smt", "lean"), "unsupported proof mode")
    require(emit in ("both", "python"), "emit must be both or python")
    out = Path(out)
    require(not out.exists(), f"output already exists: {out}")
    require(out.parent.is_dir(), "output parent does not exist")
    program, obs = verify_source(source, timeout_ms, max_paths)
    py = emit_python(program)
    validate_python(program, py)
    outputs = {"module.py": py.encode("utf-8")}
    if emit == "both":
        outputs["module.pyc"] = emit_pyc(py)
        validate_pyc(py, outputs["module.pyc"])
    info = {"mode": "smt", "theorems": 0}
    if proof == "lean":
        lean_text, info = certify(obs, lean, kernel_timeout_s)
        outputs["proofs.lean"] = lean_text.encode("utf-8")
    cert = certificate(
        source, obs, {k: sha(v) for k, v in outputs.items()}, timeout_ms, max_paths
    )
    cert["proof"] = info
    if crosscheck:
        replay(cert, "cvc5", timeout_ms)
    outputs["certificate.json"] = encode(cert)
    # All validation succeeds before exposing any final file.
    with tempfile.TemporaryDirectory(prefix=".prattle-", dir=out.parent) as tmp:
        staged = Path(tmp) / "build"
        staged.mkdir()
        for name, data in outputs.items():
            (staged / name).write_bytes(data)
        require(
            not out.exists(), "output appeared while building; refusing to overwrite"
        )
        os.rename(staged, out)
    return cert


def check_build(
    source,
    out,
    timeout_ms=3000,
    max_paths=1024,
    crosscheck=False,
    proof=None,
    lean="lean",
    kernel_timeout_s=60,
):
    out = Path(out)
    cert = load(out / "certificate.json")
    require(
        cert["source_sha256"] == sha(source.encode("utf-8")), "source digest mismatch"
    )
    for ob in cert["obligations"]:
        require(
            sha(ob["query"].encode("utf-8")) == ob["query_sha256"],
            "recorded verification query digest mismatch",
        )
        require(
            ob["result"] == ob["expected"],
            "recorded verification result is not successful",
        )
    # Regenerate obligations from source instead of trusting recorded statuses.
    program, obs = verify_source(source, timeout_ms, max_paths)
    current = certificate(source, obs, timeout_ms=timeout_ms, max_paths=max_paths)
    keys = ("function", "kind", "line", "expected", "query_sha256")

    def signature(o):
        return tuple(o[k] for k in keys)

    require(
        [signature(o) for o in current["obligations"]]
        == [signature(o) for o in cert["obligations"]],
        "verification record differs from freshly generated obligations (check solver version)",
    )
    mode = cert.get("proof", {}).get("mode")
    require(mode in ("smt", "lean"), "missing/invalid recorded proof mode")
    require(
        proof is None or proof == mode,
        "requested proof assurance differs from certificate",
    )
    required = {"module.py"} | ({"proofs.lean"} if mode == "lean" else set())
    require(
        set(cert["artifacts"]) in (required, required | {"module.pyc"}),
        "unexpected/missing artifact files",
    )
    for name, digest in cert["artifacts"].items():
        require(
            sha((out / name).read_bytes()) == digest,
            f"artifact digest mismatch: {name}",
        )
    py = (out / "module.py").read_bytes().decode("utf-8")
    validate_python(program, py)
    if "module.pyc" in cert["artifacts"]:
        validate_pyc(py, (out / "module.pyc").read_bytes())
    if mode == "lean":
        lean_text, info = certify(obs, lean, kernel_timeout_s)
        require(
            (out / "proofs.lean").read_bytes() == lean_text.encode("utf-8"),
            "kernel proof file differs from regenerated obligations",
        )
        require(
            cert["proof"]["theorems"] == info["theorems"],
            "recorded kernel theorem count differs",
        )
        current["proof"] = info
    else:
        current["proof"] = {"mode": "smt", "theorems": 0}
    if crosscheck:
        replay(current, "cvc5", timeout_ms)
    return current
