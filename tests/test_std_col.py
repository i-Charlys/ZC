#!/usr/bin/env python3
"""`std/col` from a ZC program: same answers as the arithmetic, and fewer bytes than u64."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# 100000 rows of 1000000 + i % 200, then one large row, then +5 everywhere.
PROGRAM = """
import "std/col"

fn run() -> i64 ! i32 {
    c := col_open(100000u64)?
    defer col_close(c)
    i := 0
    while i < 100000 {
        _p := col_push(c, 1000000 + i % 200)?
        i += 1
    }
    small := col_bytes(c)
    if small > 200000u64 { return Ok(1) }
    if col_sum(c)? != 100009950000 { return Ok(2) }
    if col_count_gt(c, 1000099) != 50000u64 { return Ok(3) }
    _s := col_set(c, 70000u64, 9000000000000)?
    if col_get(c, 70000u64)? != 9000000000000 { return Ok(4) }
    if col_get(c, 70001u64)? != 1000001 { return Ok(5) }
    if col_bytes(c) <= small { return Ok(6) }
    _a := col_add_all(c, 5)?
    if col_sum(c)? != 9100009450000 { return Ok(7) }
    switch col_add_all(c, 9223372036854775807) {
        Ok(_) => { return Ok(8) }
        Err(_) => {}
    }
    if col_get(c, 0u64)? != 1000005 { return Ok(9) }
    switch col_get(c, 100000u64) {
        Ok(_) => { return Ok(10) }
        Err(_) => {}
    }
    switch col_push(c, 1) {
        Ok(_) => { return Ok(11) }
        Err(_) => {}
    }
    Ok(0)
}

fn main() -> i64 {
    switch run() {
        Ok(code) => { code }
        Err(_) => { 99 }
    }
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_std_col_") as td:
        d = Path(td)
        exe = d / ("p.exe" if sys.platform == "win32" else "p")
        (d / "p.zc").write_text(PROGRAM, encoding="utf-8")
        cc = subprocess.run(
            [sys.executable, "-B", str(ROOT / "bin" / "zc"), str(d / "p.zc"), "-o", str(exe)],
            capture_output=True, text=True, timeout=300,
        )
        if cc.returncode != 0:
            print("[FAIL] std/col does not build:", cc.stderr[-2000:])
            return 1
        got = subprocess.run([str(exe)], capture_output=True, text=True, timeout=60)
        if got.returncode != 0:
            print(f"[FAIL] std/col check {got.returncode}: {got.stderr.strip()[-400:]}")
            return 1
    print("[PASS] std/col from ZC: push, set, get, sum, count_gt, add_all, bounds")
    return 0


if __name__ == "__main__":
    sys.exit(main())
