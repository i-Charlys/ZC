#!/usr/bin/env python3
"""Tests for `W2002` unused local variable warning and `zc explain W2002`."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]


def run_zc(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(ZC_BIN + args, capture_output=True, text=True, cwd=str(ROOT))


def test_w2002_unused_vars() -> None:
    cases = [
        ("uninit_unused", True, "unused uninitialized variable `val`", "fn main() -> i64 { val: i32; return 0 }"),
        ("init_unused", True, "unused variable `x`", "fn main() -> i64 { x := 42; return 0 }"),
        ("assigned_never_read", True, "unused variable `val`", "fn main() -> i64 { val: i32; val = 10; return 0 }"),
        ("shadowed_unused", True, "unused variable `x`", "fn main() -> i64 { x := 1; x := 2; return x - 2 }"),
        ("underscore_silenced", False, "", "fn main() -> i64 { _val: i32; _x := 42; return 0 }"),
        ("used_in_return", False, "", "fn main() -> i64 { x := 42; return x - 42 }"),
        (
            "used_by_ref",
            False,
            "",
            "struct S { a: i64 }\nfn inc(s: &S) { s.a += 1 }\nfn main() -> i64 { s := S { a: 0 }; inc(&s); return 0 }",
        ),
        ("for_loop_var_ok", False, "", "fn main() -> i64 { sum := 0; for t in 0..5 { sum += 1 }; return sum - 5 }"),
    ]
    with tempfile.TemporaryDirectory() as td:
        for name, expect_warn, expect_substr, src in cases:
            p = pathlib.Path(td) / f"{name}.zc"
            p.write_text(src, encoding="utf-8")
            r = run_zc([str(p), "--strict-syntax", "--check-only"])
            assert r.returncode == 0, f"{name} failed: {r.stderr}"
            combined = r.stdout + r.stderr
            has_w = "W2002" in combined
            assert has_w == expect_warn, f"{name}: expected W2002={expect_warn}, got:\n{combined}"
            if expect_substr:
                assert expect_substr in combined, f"{name}: missing `{expect_substr}` in:\n{combined}"

    exp = run_zc(["explain", "W2002"])
    assert exp.returncode == 0 and "W2002: Unused local variable" in exp.stdout, exp.stdout + exp.stderr
    print("[PASS] W2002 unused local variable warning (8/8 cases + zc explain W2002)")


if __name__ == "__main__":
    test_w2002_unused_vars()
