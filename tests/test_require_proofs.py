"""Tests for `--require-proofs` / `--ai-proofs` mandatory mathematical contracts (E5206)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from zclang.driver import compile_source, main as zc_main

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


class TestRequireProofs(unittest.TestCase):
    def test_missing_contract_rejected_with_e5206(self) -> None:
        src = """
fn add_one(x: i32) -> i32 {
    return x + 1;
}

fn main() -> i32 {
    return add_one(41);
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "missing_contract.zc"
            p.write_text(src, encoding="utf-8")

            # Normal mode passes without --require-proofs.
            proc_ok = _run_zc("--check", str(p))
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)

            # --require-proofs rejects add_one with E5206.
            proc_req = _run_zc("--check", "--require-proofs", str(p))
            self.assertNotEqual(proc_req.returncode, 0)
            self.assertIn("E5206", proc_req.stderr)
            self.assertIn("add_one", proc_req.stderr)

            # --ai-proofs alias + --diag=ai emits machine-readable E5206 JSON.
            proc_ai = _run_zc("--check", "--ai-proofs", "--diag=ai", str(p))
            self.assertNotEqual(proc_ai.returncode, 0)
            self.assertIn("E5206", proc_ai.stderr)
            # Parse JSON payload from stderr (`{"exit_code": ..., "diagnostics": [...]}`).
            parsed = [
                json.loads(line)
                for line in proc_ai.stderr.splitlines()
                if line.strip().startswith("{")
            ]
            all_diags = []
            for item in parsed:
                if "diagnostics" in item and isinstance(item["diagnostics"], list):
                    all_diags.extend(item["diagnostics"])
                elif "code" in item:
                    all_diags.append(item)
            self.assertTrue(
                any(d.get("code") == "E5206" for d in all_diags),
                f"Expected E5206 JSON diagnostic, got: {proc_ai.stderr}",
            )

    def test_unproved_nonlinear_contract_rejected_with_e5205(self) -> None:
        src = """
fn mystery(x: i32, y: i32) -> i32
    requires(x >= 0 && y >= 0)
    ensures(result >= x * y)
{
    return x + y;
}

fn main() -> i32 {
    return mystery(2, 3);
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "unproved_contract.zc"
            p.write_text(src, encoding="utf-8")
            proc = _run_zc("--check", "--require-proofs", str(p))
            self.assertNotEqual(proc.returncode, 0)
            # Either E5202 (violated) or E5205 (unproved runtime fallback) — never accepted.
            self.assertTrue(
                "E5202" in proc.stderr or "E5205" in proc.stderr,
                f"Expected E5202 or E5205, got: {proc.stderr}",
            )

    def test_violated_contract_rejected_with_e5202(self) -> None:
        src = """
fn bad_inc(x: i32) -> i32
    requires(x >= 0)
    ensures(result > x)
{
    return x - 1;
}

fn main() -> i32 {
    return bad_inc(5);
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "violated_contract.zc"
            p.write_text(src, encoding="utf-8")
            proc = _run_zc("--check", "--require-proofs", str(p))
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("E5202", proc.stderr)

    def test_proved_contracts_with_stdlib_import_pass_everywhere(self) -> None:
        src = """
import "std/io";

fn clamp_nonneg(x: i32) -> i32
    requires(x >= 0)
    ensures(result >= x)
{
    return x + 1;
}

fn main() -> i32 {
    v := clamp_nonneg(41);
    return v - 42;
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "proved_ok.zc"
            p.write_text(src, encoding="utf-8")

            # 1. Main compiler --check --require-proofs --strict-syntax
            proc_check = _run_zc("--check", "--strict-syntax", "--require-proofs", str(p))
            self.assertEqual(proc_check.returncode, 0, proc_check.stderr)

            # 2. `zc verify --require-proofs`
            proc_verify = _run_zc("verify", "--require-proofs", str(p))
            self.assertEqual(proc_verify.returncode, 0, proc_verify.stderr)

            # 3. `zc audit --require-proofs`
            proc_audit = _run_zc("audit", "--require-proofs", str(p))
            self.assertEqual(proc_audit.returncode, 0, proc_audit.stderr)

            # 4. Combined with `--verify-lean` (if Lean 4 is installed)
            lean_bin = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
            if lean_bin.exists():
                proc_lean = _run_zc("--check", "--require-proofs", "--verify-lean", str(p))
                self.assertEqual(proc_lean.returncode, 0, proc_lean.stderr)

    def test_explain_e5206(self) -> None:
        proc = _run_zc("explain", "E5206")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("E5206", proc.stdout)
        self.assertIn("--require-proofs", proc.stdout)


if __name__ == "__main__":
    unittest.main()
