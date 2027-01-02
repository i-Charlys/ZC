#!/usr/bin/env python3
"""What lets a loop or a mutually recursive group be accepted: translated C needs
both, and each rule must refuse the programs it cannot bound."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_safety_audit import zc  # noqa: E402

PAIR = """
#[aara(n = fuel)]
fn is_even(fuel: u64, n: u32) -> bool {{
    {guard}
    if n == 0u32 {{ return true }}
    is_odd({next}, n - 1u32)
}}
#[aara(n = fuel)]
fn is_odd(fuel: u64, n: u32) -> bool {{
    if fuel == 0u64 {{ return false }}
    if n == 0u32 {{ return false }}
    is_even(fuel - 1u64, n - 1u32)
}}
fn main() -> i32 {{
    {main}
}}
"""


def pair(**part: str) -> str:
    parts = {
        "guard": "if fuel == 0u64 { return false }",
        "next": "fuel - 1u64",
        "main": "if is_even(64u64, 10u32) { 0i32 } else { 1i32 }",
    }
    parts.update(part)
    return PAIR.format(**parts)


class TerminationRules(unittest.TestCase):
    def accepted(self, code: str) -> None:
        res = zc(code, "--run")
        self.assertEqual(res.returncode, 0, res.stderr)

    def rejected(self, code: str) -> None:
        res = zc(code, "--run")
        self.assertNotEqual(res.returncode, 0, "accepted")
        self.assertIn("E5001", res.stderr)

    def test_fuel_bounds_mutual_recursion(self) -> None:
        self.accepted(pair())

    def test_recursion_the_fuel_does_not_bound(self) -> None:
        for name, part in {
            "no guard": {"guard": ""},
            "fuel passed on unchanged": {"next": "fuel"},
            "fuel goes up": {"next": "fuel + 1u64"},
            "fuel wraps": {"next": "fuel -% 1u64"},
            "entry fuel unknown": {"main": "f: u64 := u64(10u32)\n    if is_even(f, 10u32) { 0i32 } else { 1i32 }"},
            "more frames than a stack holds": {"main": "if is_even(100000000u64, 10u32) { 0i32 } else { 1i32 }"},
            "member taken as a value": {"main": "g := is_even\n    if g(64u64, 10u32) { 0i32 } else { 1i32 }"},
        }.items():
            with self.subTest(name):
                self.rejected(pair(**part))

    def test_signed_fuel_is_refused(self) -> None:
        self.rejected(pair().replace("fuel: u64", "fuel: i64").replace("u64", "i64"))

    def test_loop_up_to_a_local_bound(self) -> None:
        self.accepted("""
fn count(n: u32) -> u32 {
    end: u32 := n +% 10u32
    p: u32 := n
    k: u32 := 0u32
    while p < end {
        p += 1u32
        if k > 100u32 {
            while k > 100u32 { k -= 1u32 }
        }
        k += 1u32
    }
    k
}
fn main() -> i32 { i32(count(5u32)) - 10i32 }
""")

    def test_loop_whose_bound_moves(self) -> None:
        for name, body in {
            "assigned": "p += 1u32\n        end += 1u32",
            "lent to a callee": "p += 1u32\n        bump(&end)",
        }.items():
            with self.subTest(name):
                self.rejected(
                    "fn bump(x: &u32) { x += 1u32 }\n"
                    "fn f(n: u32) -> u32 {\n    end: u32 := n +% 10u32\n    p: u32 := n\n"
                    f"    while p < end {{\n        {body}\n    }}\n    p\n}}\n"
                    "fn main() -> i32 { i32(f(0u32)) }\n"
                )

    def test_branch_that_steps_back(self) -> None:
        self.rejected("""
fn f(n: u32) -> u32 {
    p: u32 := 0u32
    while p < n {
        p += 1u32
        if p > 3u32 {
            if n > 5u32 { p -= 2u32 }
        }
    }
    p
}
fn main() -> i32 { i32(f(10u32)) }
""")

    def test_large_zeroed_struct_is_held_once(self) -> None:
        self.accepted("""
struct Pool { data: u8[6000000], n: u32 }
fn main() -> i32 {
    pool := zeroed[Pool]()
    pool.data[5999999] = 1u8
    i32(pool.data[5999999]) - 1i32 + i32(pool.n)
}
""")


if __name__ == "__main__":
    unittest.main()
