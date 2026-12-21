#!/usr/bin/env python3
"""Tests that ZC_ASSUME traps in debug/O0/sanitizer modes and preserves release assume."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


def _emit_c(src: pathlib.Path, out_c: pathlib.Path, *extra_flags: str) -> str:
    res = subprocess.run(
        [sys.executable, "-B", str(ZC_BIN), str(src), "--emit-c", str(out_c), *extra_flags],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert res.returncode == 0, f"emit-c failed: {res.stdout}\n{res.stderr}"
    return out_c.read_text(encoding="utf-8")


def test_assume_trap_flag_emission() -> None:
    code = """
fn pos_only(x: i64) -> i64
    requires(x > 0)
{
    x + 1
}

fn main() -> i64 {
    pos_only(5)
}
"""
    with tempfile.TemporaryDirectory() as td:
        src = pathlib.Path(td) / "t.zc"
        src.write_text(code, encoding="utf-8")

        c_dbg = _emit_c(src, pathlib.Path(td) / "dbg.c", "--contracts=debug")
        assert "#define ZC_TRAP_ASSUMES 1" in c_dbg
        assert "__builtin_trap()" in c_dbg

        c_o0 = _emit_c(src, pathlib.Path(td) / "o0.c", "--opt=O0")
        assert "#define ZC_TRAP_ASSUMES 1" in c_o0

        c_rel = _emit_c(src, pathlib.Path(td) / "rel.c", "--contracts=assume", "--opt=O3")
        assert "#define ZC_TRAP_ASSUMES 1" not in c_rel
        assert "defined(ZC_TRAP_ASSUMES)" in c_rel


def test_false_precondition_traps_in_debug_and_o0() -> None:
    code = """
fn pos_only(x: i64) -> i64
    requires(x > 0)
{
    x + 1
}

fn main() -> i64 {
    pos_only(-1)
}
"""
    with tempfile.TemporaryDirectory() as td:
        src = pathlib.Path(td) / "bad.zc"
        src.write_text(code, encoding="utf-8")

        for flags in [("--contracts=debug",), ("--opt=O0",)]:
            res = subprocess.run(
                [sys.executable, "-B", str(ZC_BIN), str(src), "--run", *flags],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=60,
            )
            assert res.returncode != 0, (
                f"expected trap/abort for false precondition under {flags}, got rc=0"
            )


if __name__ == "__main__":
    for fn in [test_assume_trap_flag_emission, test_false_precondition_traps_in_debug_and_o0]:
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 2/2 PASSED")
