"""End-to-end compiler integration test for ZC Wave 6 APA Class 1g:
Statically-Certified Holonomic Order-1 Product Lift (`STATIC_AST_PROVED`)
backed by Lean 4-generated `zcvid_blackbox_core_gen.h` and arbitrary-prime
3-Prime NTT Bostan-Gaudry-Schost BSGS (`zc_blackbox_accel.h`).
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = REPO_ROOT / "bin" / "zc"
CSRC_DIR = REPO_ROOT / "csrc"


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


def _exact_prod_mod(alpha: int, beta: int, lo: int, n: int, init_val: int, mod_p: int) -> int:
    acc = init_val % mod_p
    for i in range(lo, n):
        acc = (acc * ((alpha * i + beta) % mod_p)) % mod_p
    return acc


class TestApaHolonomicCompiler(unittest.TestCase):
    def test_zclang_emits_static_ast_proved_bsgs_for_arbitrary_primes(self) -> None:
        zc_source = """
fn fact_mod_1e9_7(n: u64) -> u64 {
    acc: u64 := 1u64
    for i in 0..n {
        acc = (acc *% (i +% 1u64)) % 1000000007u64
    }
    return acc
}

fn rising_mod_998(n: u64) -> u64 {
    acc: u64 := 3u64
    for i in 0..n {
        acc = (acc *% (4u64 *% i +% 2u64)) % 998244353u64
    }
    return acc
}

fn shifted_mod_1e9_7(n: u64) -> u64 {
    acc: u64 := 5u64
    for i in 2..n {
        acc = (acc *% (3u64 *% i +% 7u64)) % 1000000007u64
    }
    return acc
}

fn main() -> i32 {
    a := fact_mod_1e9_7(100000u64)
    b := rising_mod_998(100000u64)
    c := shifted_mod_1e9_7(100000u64)
    d := fact_mod_1e9_7(0u64)
    e := shifted_mod_1e9_7(2u64)
    f := fact_mod_1e9_7(5u64)
    if a != 457992974u64 { return 1 }
    if b != 574295663u64 { return 2 }
    if c != 862742396u64 { return 3 }
    if d != 1u64 { return 4 }
    if e != 5u64 { return 5 }
    if f != 120u64 { return 6 }
    return 0
}
"""
        want_a = _exact_prod_mod(1, 1, 0, 100_000, 1, 1_000_000_007)
        want_b = _exact_prod_mod(4, 2, 0, 100_000, 3, 998_244_353)
        want_c = _exact_prod_mod(3, 7, 2, 100_000, 5, 1_000_000_007)
        zc_source = (
            zc_source.replace("457992974u64", f"{want_a}u64")
            .replace("574295663u64", f"{want_b}u64")
            .replace("862742396u64", f"{want_c}u64")
        )
        with tempfile.TemporaryDirectory(prefix="zc_apa_1g_") as tmp:
            zc_path = Path(tmp) / "holonomic_test.zc"
            c_path = Path(tmp) / "holonomic_test.c"
            exe_path = Path(tmp) / "holonomic_test"
            zc_path.write_text(zc_source, encoding="utf-8")

            # 1. Emit C11 through the real zclang compiler with --strict-syntax
            emit_res = _run_zc("--strict-syntax", "--emit-c", str(c_path), str(zc_path))
            self.assertEqual(emit_res.returncode, 0, msg=emit_res.stdout + emit_res.stderr)

            emitted = c_path.read_text(encoding="utf-8")
            self.assertIn("STATIC_AST_PROVED", emitted)
            self.assertIn("zc_bb_linear_prod_bsgs_mod", emitted)
            self.assertIn("zcvid_bb_gen_mul_mod", emitted)
            self.assertIn("zc_blackbox_accel.h", emitted)

            # 2. Build native executable with --opt O3 --sanitize ubsan through zclang
            build_res = _run_zc(
                "--strict-syntax",
                "--opt", "O3",
                "--sanitize", "ubsan",
                "-o", str(exe_path),
                str(zc_path),
            )
            self.assertEqual(build_res.returncode, 0, msg=build_res.stdout + build_res.stderr)

            # 3. Execute and verify return code 0 (all 6 exact checks passed under UBSan)
            run_res = subprocess.run([str(exe_path)], capture_output=True, text=True, timeout=15, check=False)
            self.assertEqual(run_res.returncode, 0, msg=run_res.stdout + run_res.stderr)

    def test_zero_float_invariant_on_apa_recursion(self) -> None:
        import ast

        tree = ast.parse((REPO_ROOT / "zclang" / "apa_recursion.py").read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"Float literal found in apa_recursion.py: {node.value}")
            if isinstance(node, ast.Div):
                self.fail("Float division `/` found in apa_recursion.py")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                self.fail("float() call found in apa_recursion.py")


if __name__ == "__main__":
    unittest.main()
