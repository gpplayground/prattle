"""Measure local verification (not runtime or comparative Rattle performance)."""

from pathlib import Path
from time import perf_counter

from prattle.toolchain import verify_source

ROOT = Path(__file__).resolve().parents[1]
for name in (
    "arithmetic",
    "bank",
    "search",
    "strict_scalar",
    "owned_list",
    "loops_collections",
):
    source = (ROOT / "examples" / f"{name}.pr").read_text()
    start = perf_counter()
    _, obs = verify_source(source, timeout_ms=10000)
    elapsed = perf_counter() - start
    proven = sum(o.expected == "unsat" for o in obs)
    consistency = sum(o.expected == "sat" for o in obs)
    print(
        f"{name:20} {proven:3} obligations {consistency:2} consistency {elapsed:.3f} s"
    )
