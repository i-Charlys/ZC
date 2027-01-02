#!/usr/bin/env python3
"""`std/ordered` from a ZC program, and `csrc/zc_ordered.h` against a sorted array."""

from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

PROGRAM = """
import "std/ordered"

fn run() -> i64 ! i32 {
    s := ordset_open(100u64)?
    defer ordset_close(s)
    for i in 0..100 {
        if !(ordset_insert(s, i * 10)?) { return Ok(1) }
    }
    if ordset_insert(s, 50)? { return Ok(2) }
    switch ordset_insert(s, 55) {
        Ok(_) => { return Ok(3) }
        Err(_) => {}
    }
    if !ordset_contains(s, 990) || ordset_contains(s, 991) { return Ok(4) }
    if ordset_len(s) != 100u64 { return Ok(5) }
    if (ordset_ceil(s, 51) ?? 0) != 60 || (ordset_floor(s, 59) ?? 0) != 50 { return Ok(6) }
    switch ordset_ceil(s, 991) {
        Some(_) => { return Ok(7) }
        none => {}
    }
    switch ordset_floor(s, -1) {
        Some(_) => { return Ok(8) }
        none => {}
    }
    buf := [0i64; 8]
    n := ordset_range(s, 25, 1000000, buf)
    if n != 8u64 || buf[0] != 30 || buf[7] != 100 { return Ok(9) }
    if ordset_range(s, 25, 49, buf) != 2u64 || buf[1] != 40 { return Ok(10) }
    if !ordset_remove(s, 30) || ordset_remove(s, 30) { return Ok(11) }
    if ordset_len(s) != 99u64 || ordset_bytes(s) == 0u64 { return Ok(12) }

    m := ordmap_open(1000u64)?
    defer ordmap_close(m)
    for i in 0..1000 {
        _n := ordmap_insert(m, 999 - i, i)?
    }
    if ordmap_insert(m, 7, -7)? { return Ok(13) }
    if (ordmap_get(m, 7) ?? 0) != -7 || (ordmap_get(m, 8) ?? 0) != 991 { return Ok(14) }
    switch ordmap_get(m, 1000) {
        Some(_) => { return Ok(15) }
        none => {}
    }
    keys := [0i64; 16]
    vals := [0i64; 4]
    if ordmap_range(m, 7, 900, keys, vals) != 4u64 { return Ok(16) }
    if keys[0] != 7 || vals[0] != -7 || keys[3] != 10 || vals[3] != 989 { return Ok(17) }
    if (ordmap_ceil(m, -5) ?? 1) != 0 || (ordmap_floor(m, 5000) ?? 0) != 999 { return Ok(18) }
    if !ordmap_remove(m, 0) || ordmap_len(m) != 999u64 { return Ok(19) }
    if ordmap_add(m, 7, 10)? != 3 || ordmap_add(m, 2000, -4)? != -4 { return Ok(22) }
    if ordmap_add(m, 2000, 9223372036854775807)? != 9223372036854775803 { return Ok(23) }
    switch ordmap_add(m, 2000, 5) {
        Ok(_) => { return Ok(24) }
        Err(_) => {}
    }
    if (ordmap_get(m, 2000) ?? 0) != 9223372036854775803 { return Ok(25) }

    closed := ordset_open(4u64)?
    ordset_close(closed)
    if ordset_contains(closed, 0) || ordset_len(closed) != 0u64 { return Ok(20) }
    switch ordset_insert(closed, 1) {
        Ok(_) => { return Ok(21) }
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
    with tempfile.TemporaryDirectory(prefix="zc_std_ordered_") as td:
        d = Path(td)
        exe = d / ("p.exe" if sys.platform == "win32" else "p")
        (d / "p.zc").write_text(PROGRAM, encoding="utf-8")
        cc = subprocess.run(
            [sys.executable, "-B", str(ROOT / "bin" / "zc"), str(d / "p.zc"), "-o", str(exe)],
            capture_output=True, text=True, timeout=300,
        )
        if cc.returncode != 0:
            print("[FAIL] std/ordered does not build:", cc.stderr[-2000:])
            return 1
        got = subprocess.run([str(exe)], capture_output=True, text=True, timeout=60)
        if got.returncode != 0:
            print(f"[FAIL] std/ordered check {got.returncode}: {got.stderr.strip()[-400:]}")
            return 1
        compiler = shutil.which("gcc") or shutil.which("clang")
        if compiler is None:
            print("[SKIP] no C compiler for csrc/test_ordered.c")
        else:
            # The smallest nodes give deep trees on few keys.
            for node in ("512u", "144u"):
                subprocess.run(
                    [compiler, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                     f"-DZC_ORD_NODE={node}", str(ROOT / "csrc" / "test_ordered.c"),
                     "-o", str(exe)],
                    check=True, timeout=300,
                )
                got = subprocess.run([str(exe)], capture_output=True, text=True, timeout=600)
                if got.returncode != 0:
                    print(f"[FAIL] zc_ordered.h, node {node}: {got.stdout[-600:]}")
                    return 1
    print("[PASS] std/ordered from ZC, and zc_ordered.h against a sorted array")
    return 0


if __name__ == "__main__":
    sys.exit(main())
