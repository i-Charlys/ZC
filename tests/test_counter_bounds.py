#!/usr/bin/env python3
"""Checks removed because a counter's bounds are proved, and checks that stay."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name

# The guard gives the upper bound; `s` and `d` start at 0 and only grow.
NO_BOUNDS_CHECK = """
pub extern "C" fn step(src: const u8[], dst: u8[]) -> i64 {
    sn := i64(src.len)
    dn := i64(dst.len)
    s := 0
    d := 0
    for _x in 0..sn {
        if s >= sn { break }
        lit := i64(src[s])
        s += 1
        if lit < 15 and s + 16 <= sn and d + 16 <= dn {
            u8x16_store(dst, d, u8x16_load(src, s))
        }
        s += lit
        d += lit
    }
    d
}
"""

# `pos < sn` was just tested, so `pos + 1` fits.
NO_OVERFLOW_CHECK = """
pub extern "C" fn count(src: const u8[]) -> i64 {
    sn := i64(src.len)
    pos := 0
    last := 0
    for _x in 0..sn {
        if pos >= sn { break }
        last = i64(src[pos])
        pos += 1
    }
    while pos < sn {
        pos += 1
    }
    pos + last
}
"""

HEAD = """fn bump(x: &i64) { x = 9223372036854775807 }

fn run(q: i64) -> i64 {
    a := [1u8; 32]
    s := 0
    total := 0
    big := 9223372036854775807
"""
TAIL = """
    total + s + big - big
}

fn main() -> i32 {
    if run(9223372036854775807) == 12345 { return 1 }
    0
}
"""

# Each body must still be stopped by a run-time check.
STOPPED = {
    "step of two": "s = q - 1\n if s < q { s += 2 }",
    "written after the guard": "if s < q {\n s = big\n s += 1\n }",
    "borrowed after the guard": "if s < q {\n bump(&s)\n s += 1\n }",
    "deferred past a write": "if s < q {\n defer { s += 1 }\n s = big\n }",
    "second step": "s = q - 1\n if s < q {\n s += 1\n s += 1\n }",
    "negative after a vector load": "b := [0u8; 32]\n u8x16_store(b, s, u8x16_load(a, s))\n s -= 1\n total += i64(a[s]) + i64(b[0])",
    "index past the end": "b := [0u8; 32]\n u8x16_store(b, s, u8x16_load(a, s))\n s += 32\n total += i64(a[s]) + i64(b[0])",
}


# An index or a buffer written where a loop does not see it as an assignment.
# The loop tested all its indices on entry, so each of these wrote past the end.
HIDDEN = {
    "by-reference argument": ("", "if q > 1 { bump(&d) }\n dst[d] = 1u8"),
    "method receiver": ("", "if q > 1 { d.bump() }\n dst[d] = 1u8"),
    "deferred assignment": ("", "defer { d = 66 }\n dst[d] = 1u8"),
    "buffer rebound by a callee": ("out := dst", "if q > 1 { shrink(&out) }\n out[i] = 1u8"),
}

HIDDEN_PROGRAM = """fn bump(x: &i64) { x = 66 }
fn shrink(x: &u8[]) { x = x[0..4] }

fn run(dst: u8[], q: i64) {
    d := 0
    %s
    %s {
        %s
    }
}

fn main() -> i32 {
    a := [0u8; 64]
    run(a, 5)
    0
}
"""

def zc(*args: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-B", str(ZC), *args], capture_output=True, text=True, timeout=300)


def emitted(source: str, d: Path) -> str:
    (d / "p.zc").write_text(source, encoding="utf-8")
    got = zc(str(d / "p.zc"), "--emit-lib", "--emit-c", str(d / "p.c"))
    assert got.returncode == 0, got.stderr
    return (d / "p.c").read_text(encoding="utf-8")


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_bounds_") as td:
        d = Path(td)
        c = emitted(NO_BOUNDS_CHECK, d)
        assert "zc_rt_check_slice((" not in c and "zc_rt_check_idx((" not in c
        print("ok: no bounds check after the guard")
        c = emitted(NO_OVERFLOW_CHECK, d)
        assert "zc_rt_i64_add_chk((int64_t)zv_pos, (int64_t)(INT64_C(1)))" not in c
        print("ok: no overflow check on `pos += 1` below a bound")
        for name, body in STOPPED.items():
            (d / "p.zc").write_text(HEAD + " " + body + TAIL, encoding="utf-8")
            got = zc(str(d / "p.zc"), "-o", str(d / EXE))
            assert got.returncode == 0, f"{name}: {got.stderr}"
            run = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=30)
            assert run.returncode != 0 and ("overflow" in run.stderr or "OOB" in run.stderr), f"{name}: {run}"
            print(f"ok: still stopped, {name}")
        for name, (setup, body) in HIDDEN.items():
            for loop in ("for i in 0..32", "n := 0\n    while n < 4"):
                if name == "buffer rebound by a callee" and loop != "for i in 0..32":
                    continue
                text = body if loop == "for i in 0..32" else body + "\n n += 1"
                (d / "p.zc").write_text(HIDDEN_PROGRAM % (setup, loop, text), encoding="utf-8")
                got = zc(str(d / "p.zc"), "-o", str(d / EXE))
                assert got.returncode == 0, f"{name}: {got.stderr}"
                run = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=30)
                assert run.returncode != 0 and "OOB" in run.stderr, f"{name}, {loop}: {run}"
            print(f"ok: checked again, {name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
