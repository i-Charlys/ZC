#!/usr/bin/env python3
"""Verify examples/01..07 execute cleanly with a reduced 256 KiB main stack (P2.3)."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

if sys.platform != "win32":
    import resource

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"
LOW_STACK_BYTES = 256 * 1024  # 256 KiB


def _limit_stack() -> None:
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    target_hard = hard if hard != resource.RLIM_INFINITY and hard < LOW_STACK_BYTES else hard
    resource.setrlimit(resource.RLIMIT_STACK, (LOW_STACK_BYTES, target_hard))


def test_examples_run_under_256kib_stack() -> None:
    if sys.platform == "win32":
        print("  [SKIP] test_low_stack.py (POSIX RLIMIT_STACK only)")
        return
    examples = sorted((ROOT / "examples").glob("0[1-7]_*.zc"))
    assert len(examples) == 7
    with tempfile.TemporaryDirectory(prefix="zc_lowstk_") as td:
        tdp = pathlib.Path(td)
        for ex in examples:
            exe = tdp / ex.stem
            b = subprocess.run(
                [sys.executable, "-B", str(ZC_BIN), str(ex), "-o", str(exe), "--opt", "O2"],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=60,
            )
            assert b.returncode == 0, f"build failed for {ex.name}: {b.stderr}"
            r = subprocess.run(
                [str(exe)],
                preexec_fn=_limit_stack,
                capture_output=True,
                text=True,
                timeout=30,
            )
            assert r.returncode == 0, (
                f"{ex.name} failed under 256 KiB RLIMIT_STACK (rc={r.returncode}): {r.stderr}"
            )
            print(f"  [OK] {ex.name} (256 KiB stack)")


if __name__ == "__main__":
    test_examples_run_under_256kib_stack()
    print("PASS test_examples_run_under_256kib_stack")
    print("ALL 1/1 PASSED")
