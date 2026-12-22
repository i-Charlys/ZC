"""Tests for exact bitwise/Euclidean contract proving + Lean 4.36.0 contract certification."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = REPO_ROOT / "bin" / "zc"
LEAN_BIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"


def _run_zc(*args: str) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT)
    return subprocess.run(
        [sys.executable, str(ZC_BIN), *args],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class TestBitwiseAndLeanContracts(unittest.TestCase):
    def test_bitwise_and_euclidean_proved_with_lean4_kernel(self) -> None:
        src = """
fn midpoint(lo: i32, hi: i32) -> i32
    requires(lo >= 0 && hi >= lo && hi <= 1000000)
    ensures(result >= lo && result <= hi)
{
    return (lo + hi) >> 1;
}

fn low_byte(x: i32) -> i32
    requires(x >= 0)
    ensures(result >= 0 && result <= 255 && result <= x)
{
    return x & 255;
}

fn scale4(x: i32) -> i32
    requires(x >= 0 && x <= 1000)
    ensures(result == 4 * x)
{
    return x << 2;
}

fn align8_up(n: i32) -> i32
    requires(n >= 0 && n <= 1000000)
    ensures(result >= n && result <= n + 7)
{
    return ((n + 7) >> 3) << 3;
}

fn set_low_bits(x: i32) -> i32
    requires(x >= 0 && x <= 1000)
    ensures(result >= x && result >= 7 && result <= x + 7)
{
    return x | 7;
}

fn xor_mask_bounds(x: i32) -> i32
    requires(x >= 0 && x <= 1000)
    ensures(result >= 0 && result <= x + 7)
{
    return x ^ 7;
}

fn div_mod_identity(x: i32) -> i32
    requires(x >= 0 && x <= 1000)
    ensures(result == x)
{
    q := x / 4;
    r := x % 4;
    return 4 * q + r;
}

fn main() -> i32 {
    a := midpoint(10, 20);
    b := low_byte(300);
    c := scale4(5);
    d := align8_up(13);
    e := set_low_bits(8);
    f := xor_mask_bounds(8);
    g := div_mod_identity(37);
    return (a + b + c + d + e + f + g) - (a + b + c + d + e + f + g);
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bitwise_proved.zc"
            lean_out = Path(tmp) / "bitwise_cert.lean"
            p.write_text(src, encoding="utf-8")

            args = ["--check", "--strict-syntax", "--require-proofs", "--emit-lean-cert", str(lean_out), str(p)]
            if LEAN_BIN.is_file():
                args.insert(-1, "--verify-lean")
            proc = _run_zc(*args)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            lean_text = lean_out.read_text(encoding="utf-8")
            self.assertIn("farkas_infeas_sound", lean_text)
            self.assertIn("contract_ensures_sound", lean_text)

    def test_violated_bitwise_contract_rejected_with_e5202(self) -> None:
        src = """
fn bad_mask(x: i32) -> i32
    requires(x >= 0)
    ensures(result >= 256)
{
    return x & 255;
}

fn main() -> i32 {
    return bad_mask(500);
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad_mask.zc"
            p.write_text(src, encoding="utf-8")
            proc = _run_zc("--check", "--require-proofs", str(p))
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("E5202", proc.stderr)


if __name__ == "__main__":
    unittest.main()
