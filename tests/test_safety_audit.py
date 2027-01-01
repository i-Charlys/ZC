#!/usr/bin/env python3
"""Holes found by the audit of the old line (findings F-xx): each program here was
accepted, wrapped or ran into undefined behaviour before."""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC = REPO_ROOT / "bin" / "zc"


def zc(code: str, *args: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "t.zc"
        src.write_text(code, encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(ZC), str(src), *args], capture_output=True, text=True, timeout=120
        )


class SafetyAudit(unittest.TestCase):
    def runs(self, code: str, *args: str) -> None:
        res = zc(code, "--run", *args)
        self.assertEqual(res.returncode, 0, res.stderr)

    def traps(self, code: str, message: str) -> None:
        res = zc(code, "--run")
        self.assertNotEqual(res.returncode, 0)
        self.assertIn(message, res.stderr)

    def rejected(self, code: str, diag: str) -> None:
        res = zc(code, "--run")
        self.assertNotEqual(res.returncode, 0, "accepted")
        self.assertIn(diag, res.stderr)

    def test_overshift_traps(self) -> None:
        for ty, count in (("i32", "35i32"), ("u8", "8u8"), ("u64", "64u64"), ("i64", "-1i64")):
            one = f"1{ty}"
            self.traps(
                f"fn sh(a: {ty}, s: {ty}) -> {ty} {{ a >> s }}\n"
                f"fn main() -> i32 {{\n    _ := sh({one}, {count})\n    0i32\n}}\n",
                "shift count out of range",
            )

    def test_shift_in_range_unchanged(self) -> None:
        self.runs("""
fn sh(x: u32, n: u32) -> u32 { x << (n & 31u32) }
fn main() -> i32 {
    a := [1u8, 2u8]
    a[0] <<= 7u8
    if sh(1u32, 35u32) != 8u32 || a[0] != 128u8 { return 1i32 }
    if (-16i32 >> 2i32) != -4i32 { return 2i32 }
    0i32
}
""")

    def test_abs_of_signed_min_traps(self) -> None:
        for ty, low in (("i8", "-128i8"), ("i64", "-9223372036854775807i64 - 1i64")):
            self.traps(
                f"fn f(x: {ty}) -> {ty} {{ abs(x) }}\nfn main() -> i32 {{\n    _ := f({low})\n    0i32\n}}\n",
                "overflow in abs",
            )

    def test_signed_par_reduce_traps(self) -> None:
        for space in ("", "(all)"):
            self.traps(
                f"""
fn main() -> i32 {{
    arr := [9223372036854775807i64, 1i64]
    s := par{space} reduce(+) i in 0..2 {{ arr[i] }}
    i32(s % 2i64)
}}
""",
                "overflow",
            )
            self.traps(
                f"""
fn main() -> i32 {{
    arr := [100i8, 28i8]
    s := par{space} reduce(+) i in 0..2 {{ arr[i] }}
    i32(s)
}}
""",
                "overflow",
            )

    def test_wrapping_par_reduce(self) -> None:
        self.runs("""
fn main() -> i32 {
    arr := [9223372036854775807i64, 1i64]
    s := par reduce(+%) i in 0..2 { arr[i] }
    p := par(all) reduce(*%) i in 0..2 { arr[i] }
    n := [100i8, 27i8]
    t := par reduce(+) i in 0..2 { n[i] }
    if s != -9223372036854775807i64 - 1i64 || p != 9223372036854775807i64 || t != 127i8 { return 1i32 }
    0i32
}
""")

    def test_comptime_integer_semantics(self) -> None:
        self.runs("""
fn main() -> i32 {
    wraps := comptime { (4294967295u32 + 1u32) == 0u32 }
    low := comptime { -128i8 }
    if !wraps || low != -128i8 { return 1i32 }
    0i32
}
""")
        for expr in ("127i8 + 1i8", "1u32 << 32u32", "abs(-128i8)"):
            self.rejected(f"fn main() -> i32 {{\n    _ := comptime {{ {expr} }}\n    0i32\n}}\n", "E2010")

    def test_reentered_function_keeps_its_own_buffer(self) -> None:
        """A large array of a function a closure can call back is not shared static storage."""
        self.runs("""
fn use_big(val: i64, cb: fn(i64) -> i64, depth: i64) -> i64 {
    buf := [0i64; 1024]
    buf[0] = val
    if depth > 0i64 {
        _ := cb(depth - 1i64)
    }
    buf[0]
}
fn step(d: i64) -> i64 {
    use_big(44i64, |x: i64| -> i64 { x }, d)
}
fn main() -> i32 {
    r := use_big(55i64, |d: i64| -> i64 { step(d) }, 1i64)
    if r == 55i64 { 0i32 } else { 1i32 }
}
""")

    def test_large_array_in_a_closure(self) -> None:
        self.runs("""
fn apply(g: fn(i64) -> i64, x: i64) -> i64 { g(x) }
fn main() -> i32 {
    k := 1i64
    big := |d: i64| -> i64 {
        buf := [0i64; 1024]
        buf[0] = d + k
        buf[0]
    }
    if apply(big, 4i64) != 5i64 { return 1i32 }
    0i32
}
""")


if __name__ == "__main__":
    unittest.main()
