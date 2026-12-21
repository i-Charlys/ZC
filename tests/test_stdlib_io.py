#!/usr/bin/env python3
"""End-to-end test for heapless stdin_read / stderr_write / stderr_writeln in std/io.zc."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


def test_stdlib_io_stdin_and_stderr() -> None:
    code = """
import "std/io"

fn run_io() -> u32 ! i32 {
    buf := [0u8; 32]
    n := stdin_read(mut buf[0..32])?
    if n == 0u32 { return Err(-1i32) }
    _ := stderr_writeln(buf[0..i64(n)])?
    _ := stdout_write(buf[0..i64(n)])?
    Ok(n)
}

fn main() -> i64 {
    switch run_io() {
        Ok(n) => if n > 0u32 { 0 } else { 1 }
        Err(_) => 2
    }
}
"""
    with tempfile.TemporaryDirectory() as td:
        src = pathlib.Path(td) / "io_test.zc"
        exe = pathlib.Path(td) / ("io_test.exe" if sys.platform == "win32" else "io_test")
        src.write_text(code, encoding="utf-8")
        b = subprocess.run(
            [sys.executable, "-B", str(ZC_BIN), str(src), "-o", str(exe)],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert b.returncode == 0, f"build failed:\n{b.stdout}\n{b.stderr}"
        r = subprocess.run(
            [str(exe)],
            input="hello-zc",
            capture_output=True,
            text=True,
            timeout=10,
        )
        assert r.returncode == 0, f"run failed rc={r.returncode}: {r.stderr}"
        assert r.stdout == "hello-zc", f"unexpected stdout: {r.stdout!r}"
        assert r.stderr.replace("\r\n", "\n") == "hello-zc\n", f"unexpected stderr: {r.stderr!r}"


if __name__ == "__main__":
    test_stdlib_io_stdin_and_stderr()
    print("PASS test_stdlib_io_stdin_and_stderr")
    print("ALL 1/1 PASSED")
