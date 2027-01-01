#!/usr/bin/env python3
"""Tests for the `assert` builtin."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]


def run_zc(args: list[str], cwd: pathlib.Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(ZC_BIN + args, capture_output=True, text=True, cwd=str(cwd))


def _main(body: str) -> str:
    return "fn main() -> i32 {\n" + body + "\n    0\n}\n"


def test_assert() -> None:
    passing = """
struct C { v: i64 }
fn bump(c: &C) -> i64 { c.v += 1; c.v }
fn main() -> i32 {
    c := C { v: 0 }
    n: u32 := 7u32
    assert(true)
    assert(0u32 <= n < 10u32)
    assert(-1 < 1u32)
    assert(bump(&c) == 1)
    assert(c.v == 1, "left operand runs once")
    0
}
"""
    failing = [
        ("signed", "    x := -3\n    assert(x == 4)", ["left:  -3", "right: 4"]),
        ("unsigned", "    x := 18446744073709551615u64\n    assert(x < 1u64)", ["left:  18446744073709551615"]),
        ("float", "    f := 1.5\n    assert(f > 2.0)", ["left:  1.5", "right: 2"]),
        ("bool", "    b := false\n    assert(b)", ["zclang assertion failed at bool.zc:3:5"]),
        ("message", '    x := 1\n    assert(x != 1, "no \\"ones\\" here")', ['no "ones" here', "left:  1"]),
    ]
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        (d / "ok.zc").write_text(passing, encoding="utf-8")
        r = run_zc(["ok.zc", "--run"], d)
        assert r.returncode == 0, r.stdout + r.stderr

        for name, body, expected in failing:
            (d / f"{name}.zc").write_text(_main(body), encoding="utf-8")
            r = run_zc([f"{name}.zc", "--run"], d)
            assert r.returncode != 0, f"{name}: assert did not trap"
            for text in expected:
                assert text in r.stderr, f"{name}: missing {text!r} in:\n{r.stderr}"

        # A user-defined `assert` keeps priority over the builtin.
        (d / "own.zc").write_text(
            "fn assert(x: i64) -> i64 { x }\nfn main() -> i32 { if assert(3) == 3 { 0i32 } else { 1i32 } }\n",
            encoding="utf-8",
        )
        r = run_zc(["own.zc", "--run"], d)
        assert r.returncode == 0, r.stdout + r.stderr

        (d / "msg.zc").write_text(_main("    m := 1\n    assert(true, m)"), encoding="utf-8")
        r = run_zc(["msg.zc", "--check-only"], d)
        assert r.returncode != 0 and "string literal" in r.stderr, r.stdout + r.stderr
    print("[PASS] assert: operand values, source location, single evaluation, user override")


if __name__ == "__main__":
    test_assert()
