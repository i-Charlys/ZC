#!/usr/bin/env python3
"""Tests for unified ZC string literals:
  - `"..."` defaults to `const u8[]` (zero-copy binary-safe byte slice)
  - `c"..."` produces NUL-terminated `cstr` (`const char *`) for C FFI
  - No implicit decay from `const u8[]` variable -> `cstr` (`E2001`)
  - No implicit coercion of `"a\\0b"` (embedded NUL) -> `cstr` (`E2001`)
  - `comptime if target.os == "..."` and `zc fmt` preservation of `c"..."`
"""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]


def run_zc(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(ZC_BIN + args, capture_output=True, text=True, cwd=str(ROOT))


def test_unified_strings_e2e() -> None:
    exe_suf = ".exe" if sys.platform == "win32" else ".bin"
    src = """
extern "C" {
    fn strcmp(a: cstr, b: cstr) -> i32
}

fn first_byte(s: const u8[]) -> u8 {
    if s.len == 0 => return 0
    return s[0]
}

fn c_eq(p: cstr, q: cstr) -> bool {
    return strcmp(p, q) == 0i32
}

fn main() -> i64 {
    // 1. Plain "..." defaults to `const u8[]` (slice with .len, indexing, sub-slicing)
    s := "GPU"
    if s.len != 3 => return 1
    if s[0] != 'G' or s[2] != 'U' => return 2
    if first_byte("hello") != 'h' => return 3

    sub := "hello"[1..4]
    if sub.len != 3 or sub[0] != 'e' or sub[2] != 'l' => return 4

    // 2. Fixed array initialization from "..."
    tag: u8[3] := "GPU"
    if tag[0] != 'G' or tag[1] != 'P' or tag[2] != 'U' => return 5

    // 3. Binary-safe raw bytes in "..." (embedded NUL + 0xFF)
    bin := "A\\0\\xFF"
    if bin.len != 3 or bin[0] != 0x41 or bin[1] != 0x00 or bin[2] != 0xFF => return 6

    // 4. Explicit c"..." produces `cstr` for C FFI
    cs := c"hello"
    if not c_eq(cs, c"hello") => return 7
    if strcmp(c"world!", c"world!") != 0i32 => return 8

    // 5. Bidirectional literal coercion to cstr when NUL-free
    if not c_eq("abc", c"abc") => return 9

    // 6. comptime string equality
    ok_os := 0
    comptime if target.os == "linux" or target.os == "macos" or target.os == "windows" {
        ok_os = 1
    }
    if ok_os != 1 => return 10

    return 0
}
"""
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "unified_str.zc"
        out_bin = pathlib.Path(td) / f"unified_str{exe_suf}"
        out_ub = pathlib.Path(td) / f"unified_str_ub{exe_suf}"
        p.write_text(src, encoding="utf-8")

        # Format check / idempotence on c"..."
        r_fmt = run_zc(["fmt", "--stdout", str(p)])
        assert r_fmt.returncode == 0, r_fmt.stderr
        assert 'c"hello"' in r_fmt.stdout and 'c"world!"' in r_fmt.stdout, (
            f"formatter mangled c\"...\":\n{r_fmt.stdout}"
        )

        # Compile & run at -O3
        r = run_zc([str(p), "--strict-syntax", "--opt", "O3", "-o", str(out_bin)])
        assert r.returncode == 0, r.stderr
        ex = subprocess.run([str(out_bin)], capture_output=True, text=True)
        assert ex.returncode == 0, f"unified_str failed with exit {ex.returncode}"

        # Compile & run under UBSan when supported
        r_ub = run_zc([str(p), "--strict-syntax", "--opt", "O2", "--sanitize", "ubsan", "-o", str(out_ub)])
        if r_ub.returncode == 0:
            ex_ub = subprocess.run([str(out_ub)], capture_output=True, text=True)
            assert ex_ub.returncode == 0, f"UBSan run failed with exit {ex_ub.returncode}: {ex_ub.stderr}"
    print("[PASS] 1. Unified string literals (`\"...\"` -> `const u8[]`, `c\"...\"` -> `cstr`, binary-safe, comptime, fmt, -O3+UBSan)")


def test_unified_strings_negatives() -> None:
    negatives = [
        (
            "slice_var_to_cstr_rejected",
            "E2001",
            'extern "C" { fn strcmp(a: cstr, b: cstr) -> i32 }\nfn main() -> i64 { s := "hi"; _ := strcmp(s, c"hi"); return 0 }\n',
        ),
        (
            "embedded_nul_lit_to_cstr_rejected",
            "E2001",
            'extern "C" { fn strcmp(a: cstr, b: cstr) -> i32 }\nfn main() -> i64 { _ := strcmp("a\\0b", c"a"); return 0 }\n',
        ),
    ]
    with tempfile.TemporaryDirectory() as td:
        for name, code, src in negatives:
            p = pathlib.Path(td) / f"{name}.zc"
            p.write_text(src, encoding="utf-8")
            r = run_zc([str(p), "--strict-syntax", "--check-only"])
            combined = r.stdout + r.stderr
            assert r.returncode != 0 and code in combined, (
                f"{name}: expected {code}, got rc={r.returncode}:\n{combined}"
            )
    print("[PASS] 2. Negative safety guards (const u8[] var -> cstr rejected, embedded-NUL -> cstr rejected)")


if __name__ == "__main__":
    test_unified_strings_e2e()
    test_unified_strings_negatives()
    print("\nALL UNIFIED STRING LITERAL TESTS PASSED (2/2)!")
