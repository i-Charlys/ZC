#!/usr/bin/env python3
"""End-to-end C11 codegen, execution, UBSan, and negative test suite for ZC v1 syntax (Chantier B).

Tests all 6 Chantier B features under both:
  1. GCC/Clang `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG`
  2. UBSan `-std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -fsanitize=undefined -fno-sanitize-recover=all`

Pure Python 3 standard library only.
"""

from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import (  # noqa: E402
    compile_source,
    detect_c_compiler,
    link_libs_for_compiler,
    probe_ubasan_supported,
)
from zclang.errors import Diagnostic, ZcError  # noqa: E402

CSRC_DIR = REPO_ROOT / "csrc"
CC = detect_c_compiler("auto")
LINK_LIBS = link_libs_for_compiler(CC)
HAS_UBSAN = probe_ubasan_supported(CC)


_ASSERT_PRELUDE = """
extern "C" {
    fn abort() -> void
}

fn assert(cond: bool) {
    if !cond {
        abort()
    }
}
"""


def _compile_and_run(
    zc_source: str,
    name: str,
    *,
    strict_syntax: bool = True,
    with_assert: bool = True,
) -> Tuple[int, str, str]:
    """Compile `.zc` -> C11, build & run under `-O3 -Wall -Wextra -Werror` AND UBSan `-Wpedantic`.

    Returns `(exit_code, stdout, generated_c)`.
    """
    full_src = (_ASSERT_PRELUDE + "\n" + zc_source) if with_assert else zc_source
    with tempfile.TemporaryDirectory(prefix=f"zc_v1_{name}_") as td:
        td_path = Path(td)
        c_path = td_path / f"{name}.c"
        rc, c_code, _, diags = compile_source(
            full_src,
            filename=f"{name}.zc",
            emit_c_path=str(c_path),
            strict_syntax=strict_syntax,
        )
        if rc != 0 or c_code is None:
            diag_str = "\n".join(f"{d.code}: {d.message}" for d in diags)
            raise AssertionError(
                f"[{name}] zclang frontend/codegen failed (rc={rc}):\n{diag_str}"
            )

        # 1. Release build: -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG
        bin_o3 = td_path / f"{name}_o3"
        cmd_o3 = [
            CC,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
            "-I",
            str(CSRC_DIR),
            str(c_path),
            "-o",
            str(bin_o3),
            *LINK_LIBS,
        ]
        res_o3 = subprocess.run(cmd_o3, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if res_o3.returncode != 0:
            raise AssertionError(
                f"[{name}] C11 -O3 compile failed:\nCMD: {' '.join(cmd_o3)}\n"
                f"STDERR:\n{res_o3.stderr}\n--- C CODE ---\n{c_code}"
            )
        if res_o3.stderr.strip():
            raise AssertionError(f"[{name}] C11 -O3 emitted warnings:\n{res_o3.stderr}")

        run_o3 = subprocess.run(
            [str(bin_o3)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=15,
        )
        if run_o3.returncode != 0:
            raise AssertionError(
                f"[{name}] -O3 binary exited with {run_o3.returncode}:\n"
                f"STDOUT:\n{run_o3.stdout}\nSTDERR:\n{run_o3.stderr}"
            )

        # 2. UBSan + -Wpedantic build
        if HAS_UBSAN:
            bin_ub = td_path / f"{name}_ubsan"
            cmd_ub = [
                CC,
                "-std=c11",
                "-O1",
                "-g",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                "-I",
                str(CSRC_DIR),
                str(c_path),
                "-o",
                str(bin_ub),
                *LINK_LIBS,
            ]
            res_ub = subprocess.run(cmd_ub, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if res_ub.returncode != 0:
                raise AssertionError(
                    f"[{name}] UBSan -Wpedantic compile failed:\nCMD: {' '.join(cmd_ub)}\n"
                    f"STDERR:\n{res_ub.stderr}\n--- C CODE ---\n{c_code}"
                )
            run_ub = subprocess.run(
                [str(bin_ub)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                timeout=15,
            )
            if run_ub.returncode != 0:
                raise AssertionError(
                    f"[{name}] UBSan binary exited with {run_ub.returncode}:\n"
                    f"STDOUT:\n{run_ub.stdout}\nSTDERR:\n{run_ub.stderr}"
                )
            if run_ub.stdout != run_o3.stdout:
                raise AssertionError(
                    f"[{name}] UBSan output mismatch: O3={run_o3.stdout!r} vs UBSan={run_ub.stdout!r}"
                )

    return run_o3.returncode, run_o3.stdout, c_code


def _assert_compile_fails(
    zc_source: str,
    name: str,
    *,
    expected_code: Optional[str] = None,
    expected_substr: Optional[str] = None,
) -> list[Diagnostic]:
    try:
        rc, _, _, diags = compile_source(
            zc_source,
            filename=f"{name}.zc",
            check_only=True,
            strict_syntax=True,
        )
    except ZcError as err:
        rc = 1
        diags = list(err.diagnostics)
    if rc == 0:
        raise AssertionError(f"[{name}] expected compile failure, but succeeded!")
    codes = [d.code for d in diags]
    full_msg = "\n".join(f"{d.code}: {d.message}" for d in diags)
    if expected_code is not None and expected_code not in codes:
        raise AssertionError(
            f"[{name}] expected error code {expected_code}, got {codes}:\n{full_msg}"
        )
    if expected_substr is not None and expected_substr.lower() not in full_msg.lower():
        raise AssertionError(
            f"[{name}] expected substring {expected_substr!r} in diagnostics:\n{full_msg}"
        )
    return diags


# ---------------------------------------------------------------------------
# 1. `flags Name: uN`
# ---------------------------------------------------------------------------


def test_flags_e2e() -> None:
    src = """
flags Perms: u8 {
    Read
    Write
    Exec
    None = 0
    RW = Read | Write
    All = 0x07
}

flags BigFlags: u64 {
    Low
    High = 0x8000000000000000
    Both = Low | High
}

flags DefaultMask {
    A
    B
    C = A | B
}

struct FileMeta {
    perms: Perms,
    size: u32,
}

fn check_perms(p: Perms) -> bool {
    p.has(Perms.RW) && !p.has(Perms.Exec)
}

fn main() -> i32 {
    // Also verify `flags` remains usable as a normal local variable name
    flags: u8 := 42
    assert(flags == 42)

    assert(sizeof(Perms) == 1)
    assert(sizeof(BigFlags) == 8)
    assert(sizeof(DefaultMask) == 4)

    assert(Perms.Read.bits() == 1)
    assert(Perms.Write.bits() == 2)
    assert(Perms.Exec.bits() == 4)
    assert(Perms.None.bits() == 0)
    assert(Perms.RW.bits() == 3)
    assert(Perms.All.bits() == 7)

    p: Perms := Perms.Read | Perms.Write
    assert(p == Perms.RW)
    assert(p != Perms.All)
    assert(p.has(Perms.Read))
    assert(p.has(Perms.RW))
    assert(!p.has(Perms.Exec))
    assert(p.any(Perms.Write | Perms.Exec))
    assert(!p.any(Perms.Exec))
    assert(check_perms(p))

    p |= Perms.Exec
    assert(p == Perms.All)
    p &= ~Perms.Write
    assert(p == (Perms.Read | Perms.Exec))
    assert(p.bits() == 5)
    p ^= Perms.Read
    assert(p == Perms.Exec)

    // Bitwise NOT masked cleanly to u8 (0xFF ^ 0x07 == 0xF8)
    inv: Perms := ~Perms.All
    assert(inv.bits() == 0xF8)
    assert(u8(inv) == 0xF8)

    // from_bits round-trip
    restored: Perms := Perms.from_bits(0x03)
    assert(restored == Perms.RW)

    // 64-bit flags with bit 63
    b: BigFlags := BigFlags.Low | BigFlags.High
    assert(b == BigFlags.Both)
    assert(b.has(BigFlags.High))
    assert(b.any(BigFlags.High))
    assert(b.bits() == 0x8000000000000001)

    // Struct field with flags
    m: FileMeta := FileMeta { perms: Perms.RW, size: 128 }
    assert(m.perms.has(Perms.Write))

    // Default u32 flags
    dm: DefaultMask := DefaultMask.A | DefaultMask.B
    assert(dm == DefaultMask.C)
    assert(dm.bits() == 3)

    0
}
"""
    _, _, c_code = _compile_and_run(src, "flags_e2e")
    assert "typedef uint8_t ZcFlags_Perms;" in c_code
    assert "typedef uint64_t ZcFlags_BigFlags;" in c_code
    assert "typedef uint32_t ZcFlags_DefaultMask;" in c_code


def test_flags_overflow_rejected() -> None:
    # Auto-bit 8 overflows u8 (bits 0..7 only)
    src_auto = """
flags TooMany: u8 {
    B0
    B1
    B2
    B3
    B4
    B5
    B6
    B7
    B8
}
fn main() -> i32 { 0 }
"""
    _assert_compile_fails(src_auto, "flags_overflow_auto")

    # Explicit mask 0x100 overflows u8
    src_explicit = """
flags BadMask: u8 {
    Ok = 0x01
    Bad = 0x100
}
fn main() -> i32 { 0 }
"""
    _assert_compile_fails(src_explicit, "flags_overflow_explicit")


# ---------------------------------------------------------------------------
# 2. `enum Name: uN / iN`
# ---------------------------------------------------------------------------


def test_enum_underlying_e2e() -> None:
    src = """
enum Status: u8 {
    Ok = 0
    Pending
    NotFound = 44
    Fatal = 255
}

enum ErrCode: i16 {
    NoErr = 0
    IoFail = -1
    Timeout = -100
    Overflow = 30000
}

struct Packet {
    status: Status,
    err: ErrCode,
}

fn status_score(s: Status) -> i64 {
    switch s {
        Status.Ok => 10,
        Status.Pending => 20,
        Status.NotFound => 30,
        Status.Fatal => 40,
    }
}

fn err_is_neg(e: ErrCode) -> bool {
    switch e {
        ErrCode.NoErr => false,
        ErrCode.IoFail => true,
        ErrCode.Timeout => true,
        ErrCode.Overflow => false,
    }
}

fn main() -> i32 {
    assert(sizeof(Status) == 1)
    assert(sizeof(ErrCode) == 2)

    assert(u8(Status.Ok) == 0)
    assert(u8(Status.Pending) == 1)
    assert(u8(Status.NotFound) == 44)
    assert(u8(Status.Fatal) == 255)

    assert(i16(ErrCode.NoErr) == 0)
    assert(i16(ErrCode.IoFail) == -1)
    assert(i16(ErrCode.Timeout) == -100)
    assert(i16(ErrCode.Overflow) == 30000)

    assert(status_score(Status.Ok) == 10)
    assert(status_score(Status.Pending) == 20)
    assert(status_score(Status.NotFound) == 30)
    assert(status_score(Status.Fatal) == 40)

    assert(!err_is_neg(ErrCode.NoErr))
    assert(err_is_neg(ErrCode.IoFail))
    assert(err_is_neg(ErrCode.Timeout))
    assert(!err_is_neg(ErrCode.Overflow))

    pkt: Packet := Packet { status: Status.Fatal, err: ErrCode.Timeout }
    assert(pkt.status == Status.Fatal)
    assert(pkt.err == ErrCode.Timeout)
    assert(status_score(pkt.status) == 40)

    0
}
"""
    _, _, c_code = _compile_and_run(src, "enum_underlying_e2e")
    assert "typedef uint8_t ZcEnum_Status;" in c_code
    assert "typedef int16_t ZcEnum_ErrCode;" in c_code
    assert "switch (" in c_code


def test_enum_underlying_out_of_range_rejected() -> None:
    src_hi = """
enum BadU8: u8 {
    A = 0
    B = 256
}
fn main() -> i32 { 0 }
"""
    _assert_compile_fails(src_hi, "enum_u8_too_big")

    src_neg = """
enum BadU8Neg: u8 {
    A = -1
}
fn main() -> i32 { 0 }
"""
    _assert_compile_fails(src_neg, "enum_u8_negative")


# ---------------------------------------------------------------------------
# 3. Ergonomic Fixed Array Initializers
# ---------------------------------------------------------------------------


def test_fixed_array_initializers_e2e() -> None:
    src = """
const LUT: u8[8] := [1, 2, 3, ..0]

fn sum8(a: u8[8]) -> i64 {
    acc: i64 := 0
    for i in 0..8 {
        acc += i64(a[i])
    }
    acc
}

fn main() -> i32 {
    // [..0] inferred length
    a: u8[16] := [..0]
    for i in 0..16 {
        assert(a[i] == 0)
    }

    // [0; ..] inferred length
    b: i32[8] := [0; ..]
    for i in 0..8 {
        assert(b[i] == 0)
    }

    // [val; ..] non-zero byte fill & non-byte fill
    c: u8[12] := [0x5A; ..]
    for i in 0..12 {
        assert(c[i] == 0x5A)
    }
    d: i32[6] := [..42]
    for i in 0..6 {
        assert(d[i] == 42)
    }

    // [1, 2, 3, ..0] prefix + fill
    p: i32[8] := [1, 2, 3, ..0]
    assert(p[0] == 1 && p[1] == 2 && p[2] == 3)
    for i in 3..8 {
        assert(p[i] == 0)
    }

    // [0..4 = 0xFF, ..0] exclusive range + fill
    r1: u8[10] := [0..4 = 0xFF, ..0]
    for i in 0..4 {
        assert(r1[i] == 0xFF)
    }
    for i in 4..10 {
        assert(r1[i] == 0)
    }

    // [0..=3 = 7, ..1] inclusive range + non-zero fill
    r2: i32[8] := [0..=3 = 7, ..1]
    for i in 0..4 {
        assert(r2[i] == 7)
    }
    for i in 4..8 {
        assert(r2[i] == 1)
    }

    // Mixed ranges + single index + fill
    r3: u8[8] := [0..2 = 10, 2..=4 = 20, 6 = 99, ..5]
    assert(r3[0] == 10 && r3[1] == 10)
    assert(r3[2] == 20 && r3[3] == 20 && r3[4] == 20)
    assert(r3[5] == 5 && r3[6] == 99 && r3[7] == 5)

    // Const LUT and argument position ArrayFillExpr
    assert(sum8(LUT) == 6)
    assert(sum8([0..=2 = 5, ..1]) == 20)

    0
}
"""
    _compile_and_run(src, "fixed_array_initializers_e2e")


def test_fixed_array_initializer_oob_rejected() -> None:
    src = """
fn main() -> i32 {
    bad: u8[4] := [0..=4 = 1, ..0]
    i32(bad[0])
}
"""
    _assert_compile_fails(src, "array_fill_oob")


# ---------------------------------------------------------------------------
# 4. Inclusive Range `0..=N` (including u8 0..=255 overflow safety!)
# ---------------------------------------------------------------------------


def test_inclusive_range_e2e() -> None:
    src = """
fn main() -> i32 {
    // Basic inclusive range
    s: i64 := 0
    for i in 0..=10 {
        s += i
    }
    assert(s == 55)

    // Empty inclusive range (lo > hi)
    empty_cnt: i64 := 0
    for i in 5..=3 {
        empty_cnt += 1 + i
    }
    assert(empty_cnt == 0)

    // Single-element inclusive range
    single_val: i64 := 0
    for i in 7..=7 {
        single_val += i
    }
    assert(single_val == 7)

    // CRITICAL: u8 0..=255 full domain without infinite loop or overflow!
    u8_cnt: i64 := 0
    u8_sum: i64 := 0
    lo8: u8 := 0
    hi8: u8 := 255
    for b in lo8..=hi8 {
        u8_cnt += 1
        u8_sum += i64(b)
    }
    assert(u8_cnt == 256)
    assert(u8_sum == 32640)

    // u8 0..=255 with `next` including on the max boundary b == 255!
    odd_cnt: i64 := 0
    odd_sum: i64 := 0
    for b in lo8..=hi8 {
        if (b & 1) == 0 {
            next
        }
        if b == 255 {
            odd_cnt += 1
            odd_sum += i64(b)
            next
        }
        odd_cnt += 1
        odd_sum += i64(b)
    }
    assert(odd_cnt == 128)
    assert(odd_sum == 16384)

    // u8 0..=255 with `stop`
    stop_cnt: i64 := 0
    for b in lo8..=hi8 {
        stop_cnt += 1
        if b == 200 {
            stop
        }
    }
    assert(stop_cnt == 201)

    // i8 -128..=127 full signed domain without signed overflow UB!
    i8_cnt: i64 := 0
    i8_sum: i64 := 0
    s_lo: i8 := -128
    s_hi: i8 := 127
    for v in s_lo..=s_hi {
        i8_cnt += 1
        i8_sum += i64(v)
    }
    assert(i8_cnt == 256)
    assert(i8_sum == -128)

    // Labeled nested inclusive loops with `next :outer` and `stop :outer`
    pairs: i64 := 0
    outer: for x in lo8..=hi8 {
        for y in lo8..=hi8 {
            if y == 2 {
                next outer
            }
            if x == 10 && y == 1 {
                stop outer
            }
            pairs += 1
        }
    }
    // x = 0..9 -> 2 pairs each (y=0,1) = 20; x = 10 -> y=0 (1 pair), stops at y=1 -> total 21
    assert(pairs == 21)

    // u64 max-boundary inclusive range (no wraparound / infinite loop!)
    u64_lo: u64 := 0xFFFFFFFFFFFFFFFD
    u64_hi: u64 := 0xFFFFFFFFFFFFFFFF
    u64_cnt: i64 := 0
    for u in u64_lo..=u64_hi {
        u64_cnt += 1
        if u == u64_hi {
            next
        }
    }
    assert(u64_cnt == 3)

    // i64 max-boundary inclusive range (no signed overflow UBSan!)
    i64_lo: i64 := 9223372036854775805
    i64_hi: i64 := 9223372036854775807
    i64_cnt: i64 := 0
    for x in i64_lo..=i64_hi {
        i64_cnt += 1
    }
    assert(i64_cnt == 3)

    // Inclusive subslice arr[1..=3]
    arr: i32[5] := [10, 20, 30, 40, 50]
    sl: const i32[] := arr[1..=3]
    assert(sl.len == 3)
    assert(sl[0] == 20 && sl[1] == 30 && sl[2] == 40)

    0
}
"""
    _compile_and_run(src, "inclusive_range_e2e")


# ---------------------------------------------------------------------------
# 5. Block Return `=> val` & Labeled Block Early Return `=> :lbl val`
# ---------------------------------------------------------------------------


def test_block_yield_and_labeled_blocks_e2e() -> None:
    src = """
fn classify(x: i64) -> i64 {
    res: i64 := blk: {
        if x < 0 {
            => :blk -1
        }
        if x == 0 {
            => :blk 0
        }
        nested: i64 := inner: {
            if x > 100 {
                => :blk 999
            }
            if x > 50 {
                => :inner 50
            }
            => x * 2
        }
        => nested + 1
    }
    res
}

fn find_in_grid(target: i64) -> i64 {
    ans: i64 := search: {
        for r in 0..=5 {
            for c in 0..=5 {
                if r * 10 + c == target {
                    => :search r * 100 + c
                }
            }
        }
        => -1
    }
    ans
}

fn region_early_yield(n: i64) -> i64 {
    out: i64 := top: {
        region {
            buf := i64[..16]
            buf.push(n)
            buf.push(n + 7)
            if n > 10 {
                => :top buf[0] + buf[1]
            }
            => :top buf[0]
        }
    }
    out
}

fn main() -> i32 {
    // Simple explicit block return
    a: i64 := {
        t: i64 := 20
        => t + 22
    }
    assert(a == 42)

    // Labeled block + nested labeled block + early return
    assert(classify(-5) == -1)
    assert(classify(0) == 0)
    assert(classify(10) == 21)
    assert(classify(60) == 51)
    assert(classify(200) == 999)

    // Labeled block early return from inside nested loops
    assert(find_in_grid(34) == 304)
    assert(find_in_grid(99) == -1)

    // Labeled block early return exiting a `region` 1000 times:
    // proves region stack cleanup executes on every early yield (depth limit is 32)!
    total: i64 := 0
    for k in 0..1000 {
        total += region_early_yield(k)
    }
    // k=0..10 -> sum(0..10) = 55; k=11..999 -> sum(2*k + 7)
    expected: i64 := 0
    for k in 0..1000 {
        if k > 10 {
            expected += 2 * k + 7
        } else {
            expected += k
        }
    }
    assert(total == expected)

    // Unit labeled block early exit
    flag: i64 := 0
    done: {
        flag = 1
        if flag == 1 {
            => :done
        }
        flag = 999
    }
    assert(flag == 1)

    // Unlabeled `=>` inside `if`/`else` value blocks and `switch` arms + `=> :outer` from `switch`
    v1: i64 := if a == 42 { => 111 } else { => 222 }
    assert(v1 == 111)

    v2: i64 := sw_outer: {
        switch a {
            42 => { => :sw_outer 777 },
            _ => { => 888 },
        }
        => 0
    }
    assert(v2 == 777)

    // Direct `=>` inside `region`
    rval: i64 := region {
        tmp := i64[..4]
        tmp.push(33)
        tmp.push(9)
        => tmp[0] + tmp[1]
    }
    assert(rval == 42)

    0
}
"""
    _compile_and_run(src, "block_yield_e2e")


# ---------------------------------------------------------------------------
# 6. Definite Assignment (`x: T`) & `uninit` (`buf: u8[4096] := uninit`)
# ---------------------------------------------------------------------------


def test_definite_assignment_and_uninit_e2e() -> None:
    src = """
fn pick(cond: bool, k: i32) -> i64 {
    x: i64
    if cond {
        x = 100
    } else {
        x = 200
    }

    y: i64
    switch k {
        0 => { y = 1 },
        1 => { y = 2 },
        _ => { return x + 9 },
    }

    x + y
}

fn fill_uninit_buffers(seed: u8) -> u64 {
    buf: u8[4096] := uninit
    small: u8[256] := uninit

    for i in 0..4096 {
        buf[i] = u8((i + i64(seed)) & 0xFF)
    }
    for i in 0..256 {
        small[i] = u8((i * 3 + i64(seed)) & 0xFF)
    }

    acc: u64 := 0
    for i in 0..4096 {
        acc += u64(buf[i])
    }
    for i in 0..256 {
        acc += u64(small[i])
    }
    acc
}

struct Pair {
    a: i64,
    b: i64,
}

fn def_assign_aggregates(flag: bool) -> i64 {
    p: Pair
    arr: u8[16]
    if flag {
        p = Pair { a: 10, b: 20 }
        arr = [0..=3 = 5, ..1]
    } else {
        p = Pair { a: 30, b: 40 }
        arr = [..2]
    }
    p.a + p.b + i64(arr[0]) + i64(arr[15])
}

fn main() -> i32 {
    assert(pick(true, 0) == 101)
    assert(pick(false, 1) == 202)
    assert(pick(true, 99) == 109)

    assert(def_assign_aggregates(true) == 36)
    assert(def_assign_aggregates(false) == 74)

    got: u64 := fill_uninit_buffers(5)
    assert(got > 0)

    0
}
"""
    _, _, c_code = _compile_and_run(src, "definite_assign_uninit_e2e")

    # Verify generated C11 emits ZERO memset and ZERO `= {0}` on `zv_buf` and `zv_small`!
    for line in c_code.splitlines():
        if "zv_buf" in line or "zv_small" in line:
            assert "memset" not in line, f"Unexpected memset on uninit buffer: {line}"
            assert "{0}" not in line and "{ 0 }" not in line, f"Unexpected zero-init on uninit buffer: {line}"
    # Also verify `zv_x` and `zv_y` are bare declarations without `= 0`
    decl_x = [ln for ln in c_code.splitlines() if re.search(r"\bint64_t\s+zv_x\b", ln)]
    assert decl_x and "=" not in decl_x[0], f"Expected bare declaration for zv_x, got: {decl_x}"


def test_definite_assignment_missing_branch_rejected() -> None:
    src_branch = """
fn bad(cond: bool) -> i64 {
    x: i64
    if cond {
        x = 10
    }
    x
}
fn main() -> i32 {
    i32(bad(true))
}
"""
    _assert_compile_fails(src_branch, "def_assign_missing_branch", expected_code="E2015")

    src_direct = """
fn bad2() -> i64 {
    x: i64
    x + 1
}
fn main() -> i32 {
    i32(bad2())
}
"""
    _assert_compile_fails(src_direct, "def_assign_direct_read", expected_code="E2015")


def main() -> int:
    tests = [
        test_flags_e2e,
        test_flags_overflow_rejected,
        test_enum_underlying_e2e,
        test_enum_underlying_out_of_range_rejected,
        test_fixed_array_initializers_e2e,
        test_fixed_array_initializer_oob_rejected,
        test_inclusive_range_e2e,
        test_block_yield_and_labeled_blocks_e2e,
        test_definite_assignment_and_uninit_e2e,
        test_definite_assignment_missing_branch_rejected,
    ]
    print(f"Running {len(tests)} Chantier B v1 syntax tests (CC={CC}, UBSan={HAS_UBSAN})...")
    for fn in tests:
        fn()
        print(f"  PASS  {fn.__name__}")
    print(f"ALL {len(tests)} CHANTIER B V1 SYNTAX TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
