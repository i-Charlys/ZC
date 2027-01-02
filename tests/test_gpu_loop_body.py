#!/usr/bin/env python3
"""The CPU side of `par(gpu) for` runs the whole body, including a trailing `if`.

It used to emit the statements and silently drop the block's last expression.

    python3 tests/test_gpu_loop_body.py
"""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

SOURCE = """import "std/io"

fn fill(out: u32[], n: u32) {
    par(gpu) for i in 0..n {
        v := i +% 1u32
        if v > 1u32 {
            out[i] = v
        }
    }
}

fn main() -> i32 {
    out: u32[8] := [..0]
    fill(out[0..8], 8u32)
    print_i64("out3", i64(out[3]))
    0
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_gpu_body_") as tmp:
        src = pathlib.Path(tmp) / "t.zc"
        src.write_text(SOURCE, encoding="utf-8")
        exe = pathlib.Path(tmp) / "t.bin"
        subprocess.run([sys.executable, str(ROOT / "bin" / "zc"), str(src), "-o", str(exe)], check=True)
        out = subprocess.run([str(exe)], capture_output=True, text=True, check=True).stdout
    assert out.strip() == "out3: 4", out
    print("[PASS] a trailing `if` in a par(gpu) body runs on the CPU")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
