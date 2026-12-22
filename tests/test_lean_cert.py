"""End-to-end tests for ZC -> Pure Lean 4.36.0 Core Farkas proof certificates (`--emit-lean-cert`, `--verify-lean`)."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


class TestLeanCert(unittest.TestCase):
    def test_emit_and_verify_lean_cert_c49a_solver(self) -> None:
        from zclang.lean_cert import find_lean_binary, verify_lean_cert_file

        with tempfile.TemporaryDirectory(prefix="zc_test_leancert_") as td:
            out_lean = Path(td) / "C49aCert.lean"
            cmd = [
                str(ZC_BIN),
                str(ROOT / "examples" / "c49a_sunflower_expander.zc"),
                "--strict-syntax",
                "--check-only",
                "--emit-lean-cert",
                str(out_lean),
            ]
            if find_lean_binary():
                cmd.append("--verify-lean")
            proc = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, f"stderr:\n{proc.stderr}\nstdout:\n{proc.stdout}")
            src = out_lean.read_text(encoding="utf-8")
            self.assertIn("theorem farkas_upper_sound", src)
            self.assertIn("theorem cert_0_upper_sound", src)
            self.assertNotIn("sorry", src)
            self.assertNotIn("native_decide", src)

            if find_lean_binary():
                self.assertIn("PASS:", proc.stdout)
                # Negative control: tamper with bound `≤ 0` -> `≤ (-1 : Int)` and confirm Lean 4 rejects!
                tampered = Path(td) / "Tampered.lean"
                bad_src = src.replace("dot [] x + 0 ≤ 0", "dot [] x + 0 ≤ (-1 : Int)", 1)
                self.assertNotEqual(bad_src, src)
                tampered.write_text(bad_src, encoding="utf-8")
                ok, _ = verify_lean_cert_file(tampered)
                self.assertFalse(ok, "Lean 4 kernel must reject tampered Farkas certificate!")


if __name__ == "__main__":
    unittest.main()
