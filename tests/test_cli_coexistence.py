#!/usr/bin/env python3
"""Verify CLI coexistence via bin/zclang even when a competing `zc` precedes PATH."""
from __future__ import annotations

import os
import pathlib
import stat
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZCLANG_BIN = ROOT / "bin" / "zclang"


def test_zclang_alias_unaffected_by_competing_zc_in_path() -> None:
    with tempfile.TemporaryDirectory() as td:
        env = os.environ.copy()
        env["PATH"] = f"{td}{os.pathsep}{env.get('PATH', '')}"

        if sys.platform == "win32":
            fake_zc = pathlib.Path(td) / "zc.bat"
            fake_zc.write_text("@echo COMPETING_ZC\r\n@exit /b 99\r\n", encoding="utf-8")
            fake_cmd = ["cmd", "/c", "zc", "--version"]
        else:
            fake_zc = pathlib.Path(td) / "zc"
            fake_zc.write_text("#!/bin/sh\necho COMPETING_ZC\nexit 99\n", encoding="utf-8")
            fake_zc.chmod(fake_zc.stat().st_mode | stat.S_IXUSR)
            fake_cmd = ["zc", "--version"]

        r_fake = subprocess.run(fake_cmd, env=env, capture_output=True, text=True, timeout=10)
        assert r_fake.returncode == 99 and "COMPETING_ZC" in r_fake.stdout

        r_ours = subprocess.run(
            [sys.executable, "-B", str(ZCLANG_BIN), "--version"],
            env=env,
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=10,
        )
        assert r_ours.returncode == 0, f"bin/zclang failed: {r_ours.stderr}"
        assert "COMPETING_ZC" not in r_ours.stdout


if __name__ == "__main__":
    test_zclang_alias_unaffected_by_competing_zc_in_path()
    print("PASS test_zclang_alias_unaffected_by_competing_zc_in_path")
    print("ALL 1/1 PASSED")
