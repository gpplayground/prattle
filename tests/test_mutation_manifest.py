"""Malformed manifests cannot masquerade as successful coverage."""

import json

import pytest

from prattle import mutation


@pytest.mark.parametrize(
    "spec",
    [
        [],
        {"source": "ok.pr", "expect": "typo", "mutants": []},
        {"source": "ok.pr", "mutants": []},
        {
            "source": "../outside.pr",
            "mutants": [
                {
                    "function": "f",
                    "find": "return 0",
                    "replace": "return 1",
                    "bug": "changed",
                }
            ],
        },
        {"source": "ok.pr", "mutants": [{}]},
        {
            "source": "ok.pr",
            "mutants": [
                {
                    "function": "f",
                    "find": "return 0",
                    "replace": "return 1",
                    "bug": "changed",
                }
            ]
            * 2,
        },
    ],
)
def test_invalid_manifest_is_rejected(tmp_path, spec):
    (tmp_path / "ok.pr").write_text(
        "@ensures(result == 0)\ndef f() -> int:\n    return 0\n"
    )
    p = tmp_path / "manifest.json"
    p.write_text(json.dumps(spec))
    with pytest.raises((ValueError, TypeError)):
        mutation.run(p, 10000)
