#!/usr/bin/env python3
"""Comprehensive E2E test suite for ZC v1 Language Ergonomics:

1. Byte / char literals (`'G'`, `'\\n'`, `'\\0'`, `'\\x41'`, `switch` char/range patterns, `comptime`).
2. Byte string literals (`b"GPU"`, `b""`, indexing, `.len`, slicing, fixed-array init, `const` immutability).
3. Zero-`mut` canonical model (`const` + single-level `&T` references + auto-deref + UFCS + `E2012` + `ZC_RESTRICT`).
4. Mutable-by-default `T[]` slices & sub-slices (`pkt[0..plen]` without `mut`, `const` rejection).
5. Canonical VarArray literals (`a: i64[..] := [1, 2, 3]`, `a: i64[..] := []`, `i64[..][1, 2, 3]`).
6. Strict syntax (`E4002`) quick-fixes + formatter idempotence + GCC `-O3 -Wall -Wextra -Werror` + UBSan `-Wpedantic`.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.ast import PrimType, RefType
from zclang.driver import compile_source, detect_c_compiler
from zclang.errors import SourceSpan, ZcError
from zclang.formatter import format_source
from zclang.parser import parse_source
from zclang.strict_syntax import find_legacy_syntax
from zclang.typesys import resolve_type_expr


def _compile_and_run(
    src: str,
    name: str,
    *,
    strict_syntax: bool = True,
    check_fmt: bool = True,
) -> Tuple[str, str]:
    """Compile `src` under `-O3` AND UBSan (`-Wpedantic`), run both binaries, return `(c_code, stdout)`."""
    if strict_syntax:
        fixes = find_legacy_syntax(src, f"{name}.zc")
        assert fixes == [], f"[{name}] unexpected E4002 legacy syntax findings: {fixes}"
    if check_fmt:
        fmt1 = format_source(src, f"{name}.zc")
        fmt2 = format_source(fmt1, f"{name}.zc")
        assert fmt1 == fmt2, f"[{name}] formatter not idempotent"

    with tempfile.TemporaryDirectory(prefix=f"zc_ergo_{name}_") as td:
        tmp = Path(td)
        c_path = tmp / f"{name}.c"
        bin_o3 = tmp / f"{name}_o3"
        rc, c_code, _, _ = compile_source(
            src,
            filename=str(tmp / f"{name}.zc"),
            emit_c_path=str(c_path),
            out_bin=str(bin_o3),
            opt="O3",
            strict_syntax=strict_syntax,
            sanitize="none",
        )
        assert rc == 0 and c_code is not None, f"[{name}] -O3 compile failed"

        # Strict GCC/Clang `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` check on emitted C
        cc = detect_c_compiler()
        cc_stem = Path(cc).stem.lower()
        is_gnu_or_clang = "gcc" in cc_stem or "clang" in cc_stem
        if sys.platform != "win32":
            assert is_gnu_or_clang, f"[{name}] expected gcc/clang on POSIX, got {cc!r}"
            obj_chk = tmp / f"{name}_strict.o"
            p_strict = subprocess.run(
                [
                    cc,
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                    "-UNDEBUG",
                    f"-I{REPO_ROOT / 'csrc'}",
                    "-c",
                    str(c_path),
                    "-o",
                    str(obj_chk),
                ],
                capture_output=True,
                text=True,
                timeout=30,
            )
            assert p_strict.returncode == 0, (
                f"[{name}] strict C11 -O3 -Werror -Wpedantic check failed:\n{p_strict.stderr}"
            )

        exe_o3 = bin_o3 if bin_o3.exists() else tmp / f"{name}_o3.exe"
        r_o3 = subprocess.run([str(exe_o3)], capture_output=True, text=True, timeout=30)
        assert r_o3.returncode == 0, f"[{name}] -O3 binary exited {r_o3.returncode}: {r_o3.stderr}"

        # UBSan (`-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`) on non-Windows
        if sys.platform != "win32":
            bin_ub = tmp / f"{name}_ub"
            rc_ub, _, _, _ = compile_source(
                src,
                filename=str(tmp / f"{name}_ub.zc"),
                out_bin=str(bin_ub),
                opt="O1",
                strict_syntax=strict_syntax,
                sanitize="ubsan",
            )
            assert rc_ub == 0, f"[{name}] UBSan compile failed"
            r_ub = subprocess.run([str(bin_ub)], capture_output=True, text=True, timeout=30)
            assert r_ub.returncode == 0, f"[{name}] UBSan run failed rc={r_ub.returncode}: {r_ub.stderr}"

        return c_code, r_o3.stdout


def _expect_compile_error(src: str, name: str, expected_code: str, expected_substr: str = "") -> None:
    with tempfile.TemporaryDirectory(prefix=f"zc_ergo_neg_{name}_") as td:
        tmp = Path(td)
        try:
            compile_source(
                src,
                filename=str(tmp / f"{name}.zc"),
                emit_c_path=str(tmp / f"{name}.c"),
                strict_syntax=False,
            )
        except ZcError as err:
            codes = [d.code for d in err.diagnostics]
            msgs = "\n".join(d.message for d in err.diagnostics)
            assert expected_code in codes, f"[{name}] expected {expected_code}, got {codes}: {msgs}"
            if expected_substr:
                assert expected_substr.lower() in msgs.lower(), (
                    f"[{name}] expected {expected_substr!r} in error message:\n{msgs}"
                )
            return
        raise AssertionError(f"[{name}] expected ZcError({expected_code}), but compilation succeeded!")


def test_1_char_and_byte_literals() -> None:
    src = """\
const CR: u8 = '\\r'
const LF: u8 = '\\n'
const NUL: u8 = '\\0'
const ESC: u8 = '\\x1b'
const HEX_A: u8 = '\\x41'
const MAGIC_CHARS: u8[3] = ['G', 'P', 'U']
const CT_B: u8 = comptime { 'A' + 1u8 }
const CT_MATCH: bool = comptime { 'G' == '\\x47' && ('z' - 'a') == 25u8 }

fn classify_byte(ch: u8) -> i32 {
    switch ch {
        'G' => 1i32
        'a'..='z' => 2i32
        '0'..='9' => 3i32
        '\\n' => 4i32
        '\\x1b' => 5i32
        _ => 0i32
    }
}

fn main() -> i32 {
    cold if CR != 13u8 || LF != 10u8 || NUL != 0u8 => return 1i32
    cold if ESC != 27u8 || HEX_A != 'A' => return 2i32
    cold if CT_B != 'B' || !CT_MATCH => return 3i32
    cold if MAGIC_CHARS[0] != 'G' || MAGIC_CHARS[1] != 'P' || MAGIC_CHARS[2] != 'U' => return 4i32
    cold if classify_byte('G') != 1i32 => return 5i32
    cold if classify_byte('m') != 2i32 => return 6i32
    cold if classify_byte('7') != 3i32 => return 7i32
    cold if classify_byte('\\n') != 4i32 => return 8i32
    cold if classify_byte('\\x1b') != 5i32 => return 9i32
    cold if classify_byte('\\'') != 0i32 || classify_byte('\\\\') != 0i32 || classify_byte('\\"') != 0i32 => return 10i32
    // Byte arithmetic & comparison
    line := ['G', 'P', 'U', '\\t', '\\xff']
    cold if line[0] != 'G' || line[3] != 9u8 || line[4] != 255u8 => return 11i32
    cold if ('z' - 'a') != 25u8 => return 12i32
    0i32
}
"""
    _compile_and_run(src, "char_lits")

    # Negative lexer & type checks
    _expect_compile_error("fn main() -> i32 { _ := ''\n 0i32 }\n", "empty_char", "E1001")
    _expect_compile_error("fn main() -> i32 { _ := 'ab'\n 0i32 }\n", "multi_char", "E1001")
    _expect_compile_error("fn main() -> i32 { _ := 'é'\n 0i32 }\n", "non_ascii_char", "E1001")
    _expect_compile_error("fn main() -> i32 { x: i64 := 'G'\n i32(x) }\n", "char_type_mismatch", "E2001")
    print("  PASS  test_1_char_and_byte_literals")


def test_2_byte_string_literals() -> None:
    src = """\
const TOP_TAG := b"GPU"
const TOP_MAGIC: u8[3] = b"GPU"
const CT_BLEN: i64 = comptime { b"GPU".len }
const CT_B0: u8 = comptime { b"GPU"[0] }

fn has_prefix(hay: const u8[], pre: const u8[]) -> bool {
    cold if hay.len < pre.len => return false
    for i in 0..pre.len {
        if hay[i] != pre[i] {
            return false
        }
    }
    true
}

fn sum_bytes(s: const u8[]) -> i64 {
    acc := 0
    for i in 0..s.len {
        acc += i64(s[i])
    }
    acc
}

fn main() -> i32 {
    cold if CT_BLEN != 3 || CT_B0 != 'G' => return 1i32
    cold if b"GPU".len != 3 => return 2i32
    cold if b"GPU"[0] != 'G' || b"GPU"[1] != 'P' || b"GPU"[2] != 'U' => return 3i32
    cold if TOP_TAG.len != 3 || TOP_TAG[2] != 'U' => return 4i32
    cold if TOP_MAGIC[0] != 'G' || TOP_MAGIC[1] != 'P' || TOP_MAGIC[2] != 'U' => return 5i32

    // Fixed-array local initialization from byte string literal
    local_magic: u8[4] := b"ZCV1"
    cold if local_magic[0] != 'Z' || local_magic[3] != '1' => return 6i32

    // Passing b"..." to `const u8[]` and sub-slicing b"hello"[1..4]
    svc := b"_zcstream._udp.local"
    cold if !has_prefix(svc, b"_zcstream") => return 7i32
    sub := b"hello"[1..4]
    cold if sub.len != 3 || sub[0] != 'e' || sub[1] != 'l' || sub[2] != 'l' => return 8i32

    // Empty byte string literal `b""` (must be -Wpedantic clean!)
    empty := b""
    cold if empty.len != 0 || sum_bytes(b"") != 0 => return 9i32

    // Escapes in byte string literals
    esc := b"A\\n\\0\\x1b\\xff"
    cold if esc.len != 5 || esc[0] != 'A' || esc[1] != '\\n' || esc[2] != '\\0' || esc[3] != 27u8 || esc[4] != 255u8 => return 10i32

    // Plain identifier `b` must remain completely untouched
    b := [10u8, 20u8, 30u8]
    cold if b[0] != 10u8 || b[2] != 30u8 => return 11i32
    0i32
}
"""
    c_code, _ = _compile_and_run(src, "bytes_lits")
    assert "static const uint8_t __zc_bytes_" in c_code, "expected static const uint8_t __zc_bytes_ emission"
    assert "{ 0u };" in c_code, "expected -Wpedantic-safe empty b\"\" backing array `{ 0u }`"

    # Negative checks: b"GPU" is `const u8[]`, cannot pass to mutable `u8[]`, cannot mismatch length
    _expect_compile_error(
        'fn mutate(dst: u8[]) { dst[0] = \'X\' }\nfn main() -> i32 { mutate(b"GPU")\n 0i32 }\n',
        "bytes_to_mut_slice",
        "E2001",
    )
    _expect_compile_error(
        'fn main() -> i32 { a: u8[4] := b"GPU"\n i32(a[0]) }\n',
        "bytes_fixed_len_mismatch",
        "E2001",
    )
    _expect_compile_error(
        'fn mutate(dst: u8[]) { dst[0] = \'X\' }\nfn main() -> i32 { mutate(b"hello"[1..4])\n 0i32 }\n',
        "bytes_subslice_to_mut",
        "E2001",
    )
    print("  PASS  test_2_byte_string_literals")


def test_3_ref_types_and_zero_mut_model() -> None:
    src = """\
struct RingArq {
    head: u32
    slots: u32[4]
}

struct Counter {
    val: i64
}

impl Counter {
    fn add(&self, delta: i64) {
        self.val += delta
    }
}

contract Accum[T] {
    fn accum(acc: &T, v: u32)
}

fn push_slot(r: &RingArq, seq: u32) {
    idx := i64(r.head & 3u32)
    r.slots[idx] = seq
    r.head += 1u32
}

fn forward_push(r: &RingArq, seq: u32) {
    // Forwarding &T to another &T via BOTH explicit `&r` and bare `r` must stay single-level T*!
    push_slot(&r, seq)
    push_slot(r, seq + 1u32)
}

fn accum(acc: &RingArq, v: u32) {
    push_slot(&acc, v)
}

fn run_accum[T: Accum](target: &T, v: u32) {
    target.accum(v)
}

fn inc_scalar(x: &i64, delta: i64) {
    x += delta
}

fn swap_i64(a: &i64, b: &i64) {
    t := a
    a = b
    b = t
}

fn fill_fixed(dst: &u8[4], base: u8) {
    for i in 0..4 {
        dst[i] = base + u8(i)
    }
}

fn append_val(v: &i64[..], x: i64) {
    v.push(x)
}

fn advance_slice(s: &u8[]) {
    if s.len > 0 {
        s = s[1..s.len]
    }
}

fn main() -> i32 {
    ring := RingArq { head: 0u32, slots: [0u32; 4] }
    // Explicit &ring, bare ring, UFCS ring.push_slot(...)
    push_slot(&ring, 10u32)
    ring.push_slot(20u32)
    forward_push(&ring, 30u32)
    cold if ring.head != 4u32 => return 1i32
    cold if ring.slots[0] != 10u32 || ring.slots[1] != 20u32 || ring.slots[2] != 30u32 || ring.slots[3] != 31u32 => return 2i32

    // Contract with &T
    run_accum(&ring, 99u32)
    cold if ring.head != 5u32 || ring.slots[0] != 99u32 => return 3i32

    // &self in impl
    c := Counter { val: 5 }
    c.add(7)
    cold if c.val != 12 => return 4i32

    // Scalar &i64 + disjoint swap (ZC_RESTRICT)
    a := 10
    b := 25
    inc_scalar(&a, 5)
    swap_i64(&a, &b)
    cold if a != 25 || b != 15 => return 5i32

    // Fixed array &u8[4]
    buf := [0u8; 4]
    fill_fixed(&buf, 'A')
    cold if buf[0] != 'A' || buf[3] != 'D' => return 6i32

    // VarArray &i64[..]
    arr := i64[..8]
    arr.push(1)
    arr.push(2)
    append_val(&arr, 3)
    cold if arr.len != 3 || arr[2] != 3 => return 7i32

    // Slice descriptor &u8[]
    sl := buf[0..4]
    advance_slice(&sl)
    cold if sl.len != 3 || sl[0] != 'B' => return 8i32
    0i32
}
"""
    c_code, _ = _compile_and_run(src, "ref_zero_mut")
    # Verify single-level pointers + ZC_RESTRICT on disjoint &T params
    assert "RingArq * ZC_RESTRICT" in c_code or "RingArq *" in c_code
    assert "RingArq **" not in c_code, "nested pointer ** emitted for forwarded &T!"
    assert "int64_t * ZC_RESTRICT" in c_code, "expected ZC_RESTRICT on disjoint swap_i64(&a, &b)"

    # Reject nested &&T in parser (E1005) AND directly in typesys.resolve_type_expr (E2001)
    _expect_compile_error("fn bad(x: &&i64) { _ := x }\nfn main() -> i32 { 0i32 }\n", "nested_ref_parse", "E1005")
    try:
        sp = SourceSpan("<test>", 1, 1, 1, 6, 0, 5)
        resolve_type_expr(RefType(RefType(PrimType("i64", sp), sp), sp), {}, {}, allow_ref=True)
        raise AssertionError("expected E2001 for nested RefType in typesys")
    except ZcError as err:
        assert err.diagnostics[0].code == "E2001"

    # Reject const passed to &T (both &c and bare c)
    _expect_compile_error(
        "fn inc(x: &i64) { x += 1 }\nfn main() -> i32 { const c := 10\n inc(&c)\n 0i32 }\n",
        "const_explicit_ref",
        "E2001",
    )
    _expect_compile_error(
        "fn inc(x: &i64) { x += 1 }\nfn main() -> i32 { const c := 10\n inc(c)\n 0i32 }\n",
        "const_bare_ref",
        "E2001",
    )

    # Reject rvalue temporaries passed to &T
    _expect_compile_error(
        "struct Res { v: i64 }\nfn make_res() -> Res { Res { v: 1 } }\n"
        "fn parse(r: &Res) { r.v = 2 }\nfn main() -> i32 { parse(make_res())\n 0i32 }\n",
        "rvalue_bare_ref",
        "E2001",
    )
    _expect_compile_error(
        "struct Res { v: i64 }\nfn make_res() -> Res { Res { v: 1 } }\n"
        "fn parse(r: &Res) { r.v = 2 }\nfn main() -> i32 { parse(&make_res())\n 0i32 }\n",
        "rvalue_explicit_ref",
        "E2001",
    )

    # Reject &x passed to value param or standalone
    _expect_compile_error(
        "fn take_val(x: i64) -> i64 { x }\nfn main() -> i32 { a := 1\n _ := take_val(&a)\n 0i32 }\n",
        "ref_to_val_param",
        "E2001",
    )
    _expect_compile_error(
        "fn main() -> i32 { a := 1\n b := &a\n _ := b\n 0i32 }\n",
        "standalone_ref",
        "E2001",
    )

    # Enforce Law of Exclusivity E2012 on &T aliasing
    _expect_compile_error(
        "fn swap(a: &i64, b: &i64) { t := a\n a = b\n b = t }\n"
        "fn main() -> i32 { x := 1\n swap(&x, &x)\n 0i32 }\n",
        "e2012_ref_alias_both",
        "E2012",
    )
    _expect_compile_error(
        "fn swap(a: &i64, b: &i64) { t := a\n a = b\n b = t }\n"
        "fn main() -> i32 { x := 1\n swap(&x, x)\n 0i32 }\n",
        "e2012_ref_alias_mixed",
        "E2012",
    )
    print("  PASS  test_3_ref_types_and_zero_mut_model")


def test_4_mutable_slices_and_subslice_ergonomics() -> None:
    src = """\
const RO_DATA: u8[4] = b"TEST"

fn put_u16_be(dst: u8[], val: u16) {
    if dst.len >= 2 {
        dst[0] = u8((val >> 8u16) & 0xFFu16)
        dst[1] = u8(val & 0xFFu16)
    }
}

fn read_first(src: const u8[]) -> u8 {
    if src.len > 0 { src[0] } else { 0u8 }
}

fn main() -> i32 {
    pkt := [0u8; 16]
    plen := 8
    // Zero `mut` at call sites!
    put_u16_be(pkt[0..plen], 0x1234u16)
    write_u16_be(pkt[2..plen], 0, 0xABCDu16)
    cold if pkt[0] != 0x12u8 || pkt[1] != 0x34u8 => return 1i32
    cold if pkt[2] != 0xABu8 || pkt[3] != 0xCDu8 => return 2i32

    // Mutable local sub-slice without `mut`
    tail := pkt[4..8]
    tail[0] = 'O'
    tail[1] = 'K'
    cold if pkt[4] != 'O' || pkt[5] != 'K' => return 3i32

    // VarArray sub-slice without `mut`
    va: u8[..] := [0u8, 0u8, 0u8, 0u8]
    put_u16_be(va[0..4], 0xBEEFu16)
    cold if va[0] != 0xBEu8 || va[1] != 0xEFu8 => return 4i32

    // Coercing mutable sub-slice to `const u8[]`
    cold if read_first(pkt[4..8]) != 'O' => return 5i32
    // Reading from `const` fixed array sub-slice
    cold if read_first(RO_DATA[1..4]) != 'E' => return 6i32
    0i32
}
"""
    _compile_and_run(src, "slices_zero_mut")

    # Reject mutable use of sub-slice of `const` local fixed array
    _expect_compile_error(
        "fn put_u16_be(dst: u8[], val: u16) { dst[0] = u8(val & 0xFFu16) }\n"
        "fn main() -> i32 { const c_pkt: u8[16] := [0u8; 16]\n put_u16_be(c_pkt[0..8], 1u16)\n 0i32 }\n",
        "const_local_subslice_mut",
        "E2001",
    )
    # Reject mutable use of sub-slice of `const u8[]` parameter
    _expect_compile_error(
        "fn put_u16_be(dst: u8[], val: u16) { dst[0] = u8(val & 0xFFu16) }\n"
        "fn bad(ro: const u8[]) { put_u16_be(ro[0..4], 1u16) }\n"
        "fn main() -> i32 { 0i32 }\n",
        "const_slice_subslice_mut",
        "E2001",
    )
    # Reject mutable use of sub-slice of top-level `const` fixed array
    _expect_compile_error(
        'const RO: u8[4] = b"TEST"\n'
        "fn put_u16_be(dst: u8[], val: u16) { dst[0] = u8(val & 0xFFu16) }\n"
        "fn main() -> i32 { put_u16_be(RO[0..4], 1u16)\n 0i32 }\n",
        "top_const_subslice_mut",
        "E2001",
    )
    print("  PASS  test_4_mutable_slices_and_subslice_ergonomics")


def test_5_canonical_vararray_literals() -> None:
    src = """\
fn sum_slice(s: const i64[]) -> i64 {
    acc := 0
    for i in 0..s.len {
        acc += s[i]
    }
    acc
}

fn make_seq() -> i64[..] {
    i64[..][100, 200, 300]
}

fn main() -> i32 {
    // 1. Expected-type VarArray literal `a: i64[..] := [1, 2, 3]`
    a: i64[..] := [1, 2, 3]
    a[0] = 10
    cold if a.len != 3 || a[0] != 10 || a[2] != 3 => return 1i32
    cold if sum_slice(a[0..a.len]) != 15 => return 2i32

    // 1b. FIFO pop+push on a separate expected-type VarArray literal
    q: i64[..] := [10, 20, 30]
    _ := q.pop()
    q.push(99)
    cold if q.len != 3 || q[2] != 99 => return 3i32

    // 2. Explicit canonical `T[..][e0, e1, ...]` and empty `T[..][]`
    b := i64[..][10, 20, 30]
    cold if b.len != 3 || sum_slice(b[0..3]) != 60 => return 4i32
    empty_i64 := i64[..][]
    cold if empty_i64.len != 0 => return 5i32
    eb := u8[..][]
    cold if eb.len != 0 => return 6i32

    // 4. Returning canonical `i64[..][...]` from a function
    seq := make_seq()
    cold if seq.len != 3 || seq[0] + seq[1] + seq[2] != 600 => return 7i32
    0i32
}
"""
    _compile_and_run(src, "vararray_lits")
    print("  PASS  test_5_canonical_vararray_literals")


def test_6_strict_syntax_quickfixes_roundtrip() -> None:
    legacy = """\
struct Box {
    v: i64
}

impl Box {
    fn bump(mut self, d: i64) {
        self.v += d
    }
}

fn touch(mut b: Box, mut dst: u8[], extra: MutSlice<u8>) {
    b.bump(1)
    if dst.len > 0 && extra.len > 0 {
        dst[0] = extra[0]
    }
}

fn main() -> i32 {
    bx := Box { v: 10 }
    buf := [0u8; 8]
    src := [7u8; 8]
    touch(bx, mut buf[0..4], mut src[0..4])
    xs: VarArray<i64> := vararray<i64>[1, 2, 3]
    ys := vararray<i64>(4)
    ys.push(xs[0] + xs[1] + xs[2])
    cold if bx.v != 11 || buf[0] != 7u8 || ys[0] != 6 => return 1i32
    0i32
}
"""
    fixes = find_legacy_syntax(legacy, "legacy_roundtrip.zc")
    repls = [fx.replacement for fx in fixes]
    for exp in ("&self", "b: &Box", "dst: u8[]", "u8[]", "buf[0..4]", "src[0..4]", "i64[..]", "i64[..][1, 2, 3]", "i64[..4]"):
        assert exp in repls, f"expected E4002 quick-fix replacement {exp!r} in {repls}"

    def _lc_to_off(text: str, line: int, col: int) -> int:
        lines = text.splitlines(keepends=True)
        return sum(len(ln) for ln in lines[: line - 1]) + (col - 1)

    migrated = legacy
    for _ in range(5):
        cur_fixes = find_legacy_syntax(migrated, "legacy_roundtrip.zc")
        if not cur_fixes:
            break
        spans = [
            (_lc_to_off(migrated, fx.line, fx.col), _lc_to_off(migrated, fx.end_line, fx.end_col), fx.replacement)
            for fx in cur_fixes
        ]
        for s_off, e_off, rep in sorted(spans, key=lambda x: x[0], reverse=True):
            migrated = migrated[:s_off] + rep + migrated[e_off:]

    assert find_legacy_syntax(migrated, "legacy_roundtrip.zc") == [], (
        f"legacy syntax remained after quick-fix roundtrip:\n{migrated}"
    )
    migrated_fmt = format_source(migrated, "legacy_roundtrip.zc")
    parse_source(migrated_fmt, "legacy_roundtrip.zc")
    _compile_and_run(migrated_fmt, "quickfix_roundtrip", strict_syntax=True)
    print("  PASS  test_6_strict_syntax_quickfixes_roundtrip")


def main() -> int:
    print("Running ZC v1 Language Ergonomics E2E Suite...")
    test_1_char_and_byte_literals()
    test_2_byte_string_literals()
    test_3_ref_types_and_zero_mut_model()
    test_4_mutable_slices_and_subslice_ergonomics()
    test_5_canonical_vararray_literals()
    test_6_strict_syntax_quickfixes_roundtrip()
    print("ALL 6 ZC V1 ERGONOMICS E2E TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
