#!/usr/bin/env python3
"""A loop counter that cannot overflow is not checked; every other step still is."""
from __future__ import annotations

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC = ROOT / "bin" / "zc"

# name -> (body of `fn name(m: i32) -> i64`, checked `+` that must remain in its C).
# `m` is i32 so that the closed-form rewrite (i64/u64 parameters only) leaves the loops alone.
SHAPES = {
    "count_if": ("n := 0\n for i in 0..m { if i > 3 { n += 1 } }\n n", 0),
    "count_flag": ("n := 0\n for i in 5..m { n += i > 7 ? 1 : 0 }\n n", 0),
    "count_from_below": ("n := -4\n for i in 0..m { n += 1 }\n n", 0),
    "starts_above_range": ("n := 1\n for i in 0..m { n += 1 }\n n", 1),
    "step_of_two": ("n := 0\n for i in 0..m { n += 2 }\n n", 1),
    "two_steps": ("n := 0\n for i in 0..m { n += 1\n n += 1 }\n n", 2),
    "nested_for": ("n := 0\n for i in 0..m { for j in 0..m { n += 1 } }\n n", 1),
    "inclusive": ("n := 0\n for i in 0..=m { n += 1 }\n n", 1),
    "moved_before_loop": ("n := 0\n n = i64(m)\n for i in 0..m { n += 1 }\n n", 1),
    "reset_in_loop": ("n := 0\n for i in 0..m { n += 1\n if i == 2 { n = i64(m) } }\n n", 1),
    "sum_of_index": ("n := 0\n for i in 0..10 { n += i }\n n + i64(m)", 1),
    "sum_of_negative_index": ("n := 5\n for i in -9..10 { n += i }\n n", 0),
    "sum_over_open_range": ("n := 0\n for i in 0..i64(m) { n += i }\n n", 1),
    "sum_too_large": ("n := 0\n for i in 0..4294967296 { n += i }\n n", 1),
    "second_loop": ("n := 0\n for i in 0..m { n += 1 }\n for i in 0..m { n += 1 }\n n", 1),
}


def _zc(src: str, *args: str) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as td:
        path = pathlib.Path(td) / "t.zc"
        path.write_text(src, encoding="utf-8")
        out = pathlib.Path(td) / "t.c"
        res = subprocess.run(
            [sys.executable, "-B", str(ZC), str(path), *args, "--emit-c", str(out)],
            cwd=str(ROOT), capture_output=True, text=True, timeout=120,
        )
        res.stdout = out.read_text(encoding="utf-8") if out.exists() else ""
        return res


def test_only_the_proved_steps_lose_their_check() -> None:
    src = "".join(f"pub fn {name}(m: i32) -> i64 {{\n {body}\n}}\n" for name, (body, _) in SHAPES.items())
    src += "fn main() -> i64 { " + " +% ".join(f"{name}(9i32)" for name in SHAPES) + " }\n"
    res = _zc(src)
    assert res.stdout, res.stderr
    for name, (_, want) in SHAPES.items():
        body = re.search(rf"\bzc_fn_{name}\([^;{{]*\)\s*\{{\n(.*?)\n\}}", res.stdout, re.S)
        assert body, f"{name}: function not found in the C output"
        got = body.group(1).count("zc_rt_i64_add_chk(")
        assert got == want, f"{name}: {got} checked additions, expected {want}\n{body.group(1)}"


def test_a_counter_that_can_overflow_still_traps() -> None:
    src = """
fn main() -> i64 {
    n := 9223372036854775800
    for i in 0..100 { n += 1 }
    n
}
"""
    res = _zc(src, "--run")
    assert res.returncode != 0 and "overflow" in res.stderr, (res.returncode, res.stderr)


if __name__ == "__main__":
    for fn in [test_only_the_proved_steps_lose_their_check, test_a_counter_that_can_overflow_still_traps]:
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 2/2 PASSED")
