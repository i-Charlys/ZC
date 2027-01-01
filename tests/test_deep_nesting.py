#!/usr/bin/env python3
"""Deeply nested input compiles, or ends in E1010. It never ends in a Python traceback."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC = ROOT / "bin" / "zc"

ELIF = (
    "fn f(x: i64) -> i64 { if x == 0 { 0 } "
    + " ".join(f"else if x == {i} {{ {i} }}" for i in range(1, 400))
    + " else { 1 } }\nfn main() -> i64 { f(300) - 300 }\n"
)
LONG_SUM = "fn f(x: i64) -> i64 { " + " + ".join(["x"] * 600) + " }\nfn main() -> i64 { f(1) - 600 }\n"
TOO_DEEP = {
    "parentheses": "fn main() -> i64 { " + "(" * 20000 + "0" + ")" * 20000 + " }\n",
    "unclosed": "fn main() -> i64 { " + "(" * 100000,
    "blocks": "fn main() -> i64 { " + "{" * 20000 + "0" + "}" * 20000 + " }\n",
}


def _zc(src: str, *args: str) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as td:
        path = pathlib.Path(td) / "t.zc"
        path.write_text(src, encoding="utf-8")
        return subprocess.run(
            [sys.executable, "-B", str(ZC), str(path), *args],
            cwd=str(ROOT), capture_output=True, text=True, timeout=600,
        )


def test_long_chains_compile_and_run() -> None:
    for name, src in (("else-if chain", ELIF), ("long sum", LONG_SUM)):
        res = _zc(src, "--run")
        assert res.returncode == 0, (name, res.returncode, res.stderr[:2000])


def test_too_deep_is_a_diagnostic() -> None:
    for name, src in TOO_DEEP.items():
        res = _zc(src, "--check-only")
        assert res.returncode == 2 and "E1010" in res.stderr, (name, res.returncode, res.stderr[:2000])
        assert "Traceback" not in res.stderr, name
    res = _zc(TOO_DEEP["unclosed"], "--check-only", "--diag", "json")
    assert '"code": "E1010"' in res.stdout + res.stderr


if __name__ == "__main__":
    tests = [test_too_deep_is_a_diagnostic]
    if sys.version_info >= (3, 12):
        tests.insert(0, test_long_chains_compile_and_run)
    for fn in tests:
        fn()
        print(f"PASS {fn.__name__}")
    print(f"ALL {len(tests)}/{len(tests)} PASSED")
