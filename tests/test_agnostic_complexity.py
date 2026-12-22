"""Tests for domain-agnostic automatic complexity reduction (`zclang/agnostic_complexity.py`)."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = REPO_ROOT / "bin" / "zc"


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


class TestAgnosticComplexity(unittest.TestCase):
    def test_agnostic_4var_affine_loop_lifted_to_log_n(self) -> None:
        zc_src = """
fn coupled4(n: u64) -> u64 {
    a: u64 := 1u64
    b: u64 := 2u64
    c: u64 := 3u64
    d: u64 := 4u64
    for _i in 0u64..n {
        t1 := a *% 3u64 +% b *% 5u64 +% 7u64
        t2 := b +% c *% 2u64
        t3 := c +% d
        t4 := d *% 11u64 +% a
        a = t1
        b = t2
        c = t3
        d = t4
    }
    return a
}

fn main() -> i32 {
    // Compare lifted coupled4(25) against inline Python-verified reference value
    r25 := coupled4(25u64)
    // Naive reference inside main
    a: u64 := 1u64
    b: u64 := 2u64
    c: u64 := 3u64
    d: u64 := 4u64
    for _i in 0..25 {
        t1 := a *% 3u64 +% b *% 5u64 +% 7u64
        t2 := b +% c *% 2u64
        t3 := c +% d
        t4 := d *% 11u64 +% a
        a = t1
        b = t2
        c = t3
        d = t4
    }
    if r25 != a { return 1 }
    // Must also compute 1,000,000,000 iterations instantaneously!
    r_big := coupled4(1000000000u64)
    if r_big == 0u64 { return 2 }
    return 0
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "ag_affine.zc"
            c_out = Path(tmp) / "ag_affine.c"
            exe = Path(tmp) / "ag_affine"
            p.write_text(zc_src, encoding="utf-8")

            pc = _run_zc("--strict-syntax", "--emit-c", str(c_out), str(p))
            self.assertEqual(pc.returncode, 0, pc.stderr)
            self.assertIn("agnostic_affine_matrix_log", c_out.read_text(encoding="utf-8"))

            pb = _run_zc("--strict-syntax", "--opt", "O3", "--sanitize", "ubsan", "-o", str(exe), str(p))
            self.assertEqual(pb.returncode, 0, pb.stderr)
            run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=5, check=False)
            self.assertEqual(run.returncode, 0, run.stderr)

    def test_agnostic_tropical_max_plus_dp_lifted_to_log_n(self) -> None:
        zc_src = """
fn max2(x: i64, y: i64) -> i64 {
    if x > y { return x }
    return y
}

fn dp_states(n: i64) -> i64 {
    hold: i64 := 0
    sold: i64 := 5
    for _i in 0..n {
        nh := hold > sold - 2 ? hold : sold - 2
        ns := sold > hold + 3 ? sold : hold + 3
        hold = nh
        sold = ns
    }
    return sold
}

fn main() -> i32 {
    got := dp_states(30)
    // Inline reference
    hold: i64 := 0
    sold: i64 := 5
    for _i in 0..30 {
        nh := hold > sold - 2 ? hold : sold - 2
        ns := sold > hold + 3 ? sold : hold + 3
        hold = nh
        sold = ns
    }
    if got != sold { return 1 }
    big := dp_states(1000000000)
    if big <= sold { return 2 }
    return 0
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "ag_trop.zc"
            c_out = Path(tmp) / "ag_trop.c"
            exe = Path(tmp) / "ag_trop"
            p.write_text(zc_src, encoding="utf-8")

            pc = _run_zc("--strict-syntax", "--emit-c", str(c_out), str(p))
            self.assertEqual(pc.returncode, 0, pc.stderr)
            self.assertIn("agnostic_tropical_matrix_log", c_out.read_text(encoding="utf-8"))

            pb = _run_zc("--strict-syntax", "--opt", "O3", "--sanitize", "ubsan", "-o", str(exe), str(p))
            self.assertEqual(pb.returncode, 0, pb.stderr)
            run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=5, check=False)
            self.assertEqual(run.returncode, 0, run.stderr)

    def test_agnostic_2d_auto_memo_choose_and_paths(self) -> None:
        zc_src = """
fn choose(n: i64, k: i64) -> i64 {
    if k <= 0 || k >= n {
        return 1
    }
    return choose(n - 1, k - 1) + choose(n - 1, k)
}

fn ways3(n: i64) -> i64 {
    if n <= 0 { return 1 }
    if n == 1 { return 1 }
    if n == 2 { return 2 }
    return ways3(n - 1) + ways3(n - 2) + ways3(n - 3)
}

fn main() -> i32 {
    // O(2^40) naively (hours!) -> instant O(N*K) with zero annotations!
    if choose(40, 20) != 137846528820 { return 1 }
    // O(1.84^45) naively -> instant O(N) with zero annotations!
    if ways3(35) != 1132436852 { return 2 }
    return 0
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "ag_memo2d.zc"
            c_out = Path(tmp) / "ag_memo2d.c"
            exe = Path(tmp) / "ag_memo2d"
            p.write_text(zc_src, encoding="utf-8")

            pc = _run_zc("--strict-syntax", "--emit-c", str(c_out), str(p))
            self.assertEqual(pc.returncode, 0, pc.stderr)
            emitted = c_out.read_text(encoding="utf-8")
            self.assertIn("[ZC Agnostic Auto-Memo 2D] choose", emitted)
            self.assertTrue(
                "[ZC Agnostic Auto-Memo 1D] ways3" in emitted or "linear_matrix_log" in emitted,
                "Expected ways3 to be complexity-lifted!",
            )

            pb = _run_zc("--strict-syntax", "--opt", "O3", "--sanitize", "ubsan", "-o", str(exe), str(p))
            self.assertEqual(pb.returncode, 0, pb.stderr)
            run = subprocess.run([str(exe)], capture_output=True, text=True, timeout=5, check=False)
            self.assertEqual(run.returncode, 0, run.stderr)

    def test_soundness_checked_signed_overflow_not_unsoundly_lifted(self) -> None:
        zc_src = """
fn checked_coupled(n: i64) -> i64 {
    a: i64 := 1000000000
    b: i64 := 2000000000
    for _i in 0..n {
        t := a * 1000000000 + b
        b = a
        a = t
    }
    return a
}

fn main() -> i32 {
    v := checked_coupled(2)
    return (v == 0) ? 1 : 0
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "ag_ovf.zc"
            c_out = Path(tmp) / "ag_ovf.c"
            p.write_text(zc_src, encoding="utf-8")

            pc = _run_zc("--strict-syntax", "--emit-c", str(c_out), str(p))
            self.assertEqual(pc.returncode, 0, pc.stderr)
            self.assertNotIn("agnostic_affine_matrix_log", c_out.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
