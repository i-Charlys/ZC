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

    def test_linear_value_and_conditional_code(self) -> None:
        head = """
linear struct Token { id: i64 }
fn consume(t: Token) -> i64 {
    v := t.id
    drop(t)
    v
}
"""
        main = "fn main() -> i32 { if f(true) == 7i64 && f(false) == 7i64 { 0i32 } else { 1i32 } }\n"
        self.runs(head + "fn f(c: bool) -> i64 { t := Token { id: 7i64 }\n c ? consume(t) : consume(t) }\n" + main)
        for body in ("c ? consume(t) : 0i64", "ok := c && consume(t) > 0i64\n 7i64"):
            self.rejected(head + "fn f(c: bool) -> i64 { t := Token { id: 7i64 }\n " + body + " }\n" + main, "E3005")

    def test_wrapping_stride_is_not_a_disjointness_proof(self) -> None:
        swap = "fn swap2(a: &i64, b: &i64) { t := a\n a = b\n b = t }\n"
        self.rejected(swap + """
fn main() -> i32 {
    arr := [0i64; 4]
    i: u64 := 12297829382473034411u64
    swap2(&arr[3u64 *% i], &arr[3u64 *% 0u64 + 1u64])
    0i32
}
""", "E2012")
        self.runs(swap + """
fn main() -> i32 {
    arr := [1i64, 2i64, 3i64, 4i64, 5i64, 6i64, 7i64, 8i64]
    i := 1i64
    j := 0i64
    swap2(&arr[3i64 * i], &arr[3i64 * j + 1i64])
    u: u64 := 1u64
    v: u64 := 2u64
    swap2(&arr[2u64 * u], &arr[2u64 * v + 1u64])
    if arr[3] != 2i64 || arr[5] != 3i64 { return 1i32 }
    0i32
}
""")

    def test_condition_assignment_is_not_proved_away(self) -> None:
        code = """
fn sneaky() -> i64
    ensures(result == 0i64)
{
    x := 0i64
    if (x = 99i64; true) {
    }
    x
}
fn main() -> i32 { i32(sneaky()) }
"""
        res = zc(code, "--contracts=strict", "--run")
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("E5205", res.stderr)
        self.traps(code, "ensures")

    def test_ram_budget_counts_nested_arrays(self) -> None:
        self.rejected("""
#[ram_budget(1024)]
fn leaky(c: bool) -> i64 {
    if c {
        big := [0u8; 65536]
        return i64(big[0])
    }
    0i64
}
fn main() -> i32 { i32(leaky(true)) }
""", "E5601")

    def test_misspelt_guarantee_is_rejected(self) -> None:
        self.rejected("#[ram_budgt(64)]\nfn f() -> i64 { 0i64 }\nfn main() -> i32 { i32(f()) }\n", "E5302")


if __name__ == "__main__":
    unittest.main()
