#!/usr/bin/env python3
"""Wave 2 Compiler, Codegen & Static Analysis Verification Suite (#15-#28).

Verifies all Wave 2 compiler optimizations under strict ISO C11
(`-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG`) and UBSan
(`-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`):
  1. #15 TBAA Dual-Representation Typed Views (`Slice<T>` & `[T; N] >= 16 KiB`)
  2. #16 Multi-level Loop-Nest Hoisting & Monotonic `while` Induction BCE
  3. #17 Fine-Grained `ZC_RESTRICT` Disjointness (struct fields, sub-slices, `par for`)
  4. #19 Guard-Sensitive Exclusivity `E2012` (`if i != j`, `i < mid <= j`, `while i < j`, early exit)
  5. #20 Bilinear/Tiled Farkas `par for` + Bit-Exact Canonical Float `par reduce(+)` (1T == 4T)
  6. #22 Generalized `soa struct` Field-Pointer Hoisting (`f64`, `i32`, `u32`, `min/max`, `select`, reductions)
  7. #27a/b FBIP Nullary Sentinel Codegen (0 slab allocs) + Parametric `storage_coloring.py`
  8. #28 `comptime` IEEE-754 `f32`/`f64` Folding + `cimport` `restrict`/`volatile`/`static inline`
"""

from __future__ import annotations

import math
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zclang.cimport import parse_c_header
from zclang.driver import compile_source
from zclang.errors import SourceSpan, ZcError
from zclang.parser import parse_source
from zclang.qtt_regions import analyze_qtt_regions
from zclang.storage_coloring import StorageClass, analyze_storage_coloring
from zclang.typecheck import check_program

CSRC = ROOT / "csrc"
CC = shutil.which("gcc") or shutil.which("clang") or shutil.which("cc")


def _compile_and_run(
    src: str,
    name: str,
    *,
    extra_cflags: tuple[str, ...] = (),
    extra_includes: tuple[Path, ...] = (),
    run_ubsan: bool = True,
    use_pthread: bool = False,
) -> tuple[str, str]:
    assert CC is not None, "C compiler (gcc/clang/cc) required"
    with tempfile.TemporaryDirectory(prefix=f"zc_w2_{name}_") as td:
        td_p = Path(td)
        zc_path = td_p / f"{name}.zc"
        zc_path.write_text(src, encoding="utf-8")
        inc_dirs = [str(p) for p in extra_includes]
        rc, c_code, _h, diags = compile_source(
            src,
            filename=str(zc_path),
            strict_syntax=True,
            include_dirs=inc_dirs,
        )
        assert rc == 0 and c_code is not None, f"[{name}] compile_source failed (rc={rc}): {diags}"
        c_path = td_p / f"{name}.c"
        c_path.write_text(c_code, encoding="utf-8")

        inc_flags = [f"-I{CSRC}"] + [f"-I{p}" for p in extra_includes]
        link_flags = ["-pthread"] if use_pthread else []

        # 1. Strict ISO C11 -O3 -Wall -Wextra -Werror -UNDEBUG
        bin_o3 = td_p / f"{name}_o3"
        cmd_o3 = [
            CC,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
            *inc_flags,
            *extra_cflags,
            str(c_path),
            *link_flags,
            "-lm",
            "-o",
            str(bin_o3),
        ]
        p_o3 = subprocess.run(cmd_o3, capture_output=True, text=True)
        assert p_o3.returncode == 0, f"[{name}] -O3 build failed:\n{p_o3.stderr}\n--- C ---\n{c_code[:2000]}"
        r_o3 = subprocess.run([str(bin_o3)], capture_output=True, text=True)
        assert r_o3.returncode == 0, f"[{name}] -O3 run failed (rc={r_o3.returncode}):\n{r_o3.stdout}\n{r_o3.stderr}"

        # 2. UBSan + -Wpedantic
        if run_ubsan:
            bin_ub = td_p / f"{name}_ubsan"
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
                *inc_flags,
                *extra_cflags,
                str(c_path),
                *link_flags,
                "-lm",
                "-o",
                str(bin_ub),
            ]
            p_ub = subprocess.run(cmd_ub, capture_output=True, text=True)
            assert p_ub.returncode == 0, f"[{name}] UBSan build failed:\n{p_ub.stderr}"
            r_ub = subprocess.run([str(bin_ub)], capture_output=True, text=True)
            assert r_ub.returncode == 0, f"[{name}] UBSan run failed (rc={r_ub.returncode}):\n{r_ub.stdout}\n{r_ub.stderr}"
            assert r_ub.stdout == r_o3.stdout, f"[{name}] O3 vs UBSan stdout mismatch: {r_o3.stdout!r} vs {r_ub.stdout!r}"

        return c_code, r_o3.stdout


def _expect_error(src: str, code: str, *, substr: str = "") -> list:
    try:
        rc, _c, _h, diags = compile_source(src, filename="<neg_test.zc>", strict_syntax=True)
    except ZcError as exc:
        rc = exc.exit_code or 1
        diags = list(exc.diagnostics)
    assert rc != 0, f"expected error {code}, but compilation succeeded"
    matching = [d for d in diags if d.code == code]
    assert matching, f"expected {code}, got {[d.code for d in diags]}: {diags}"
    if substr:
        combined = " ".join(f"{d.message} {d.hint or ''}" for d in matching)
        assert substr in combined, f"expected {substr!r} in {code} diagnostic, got: {combined!r}"
    return matching


def _extract_c_fn(c_code: str, fn_name: str) -> str:
    m = re.search(
        rf"^[^\n]*\b{re.escape(fn_name)}\([^;\n]*\)\s*\{{.*?^\}}",
        c_code,
        flags=re.MULTILINE | re.DOTALL,
    )
    assert m is not None, f"function definition {fn_name} not found in generated C"
    return m.group(0)


# ---------------------------------------------------------------------------
# 1. #15 TBAA Dual-Representation Typed Views
# ---------------------------------------------------------------------------


def test_15_tbaa_typed_views() -> None:
    src = """
fn saxpy_slice(y: f64[], x: const f64[], a: f64, n: i64) {
    if n <= y.len && n <= x.len {
        for i in 0..n {
            y[i] = y[i] + a * x[i]
        }
    }
}

fn sum_big_fixed(arr: const f64[4096]) -> f64 {
    acc := 0.0f64
    for i in 0..4096 {
        acc += arr[i]
    }
    acc
}

fn main() -> i32 {
    big_x := [1.5f64; 4096]
    big_y := [2.0f64; 4096]
    saxpy_slice(big_y, big_x, 2.0f64, 4096)
    s := sum_big_fixed(big_y)
    // Expected: 4096 * (2.0 + 2.0 * 1.5) = 4096 * 5.0 = 20480.0
    if s < 20479.9f64 || s > 20480.1f64 {
        return 1
    }
    0
}
"""
    c_code, _ = _compile_and_run(src, "tbaa_typed_views")
    # Verify dual-representation typed `double * ZC_RESTRICT` hot path (0 memcpy, 0 raw casts!)
    sax_body = _extract_c_fn(c_code, "zc_fn_saxpy_slice")
    assert "double * ZC_RESTRICT" in sax_body, f"expected typed double * ZC_RESTRICT in saxpy_slice:\n{sax_body}"
    assert "const double * ZC_RESTRICT" in sax_body, f"expected const double * ZC_RESTRICT in saxpy_slice:\n{sax_body}"
    assert "(double *)" not in sax_body and "(const double *)" not in sax_body, (
        f"strict-aliasing violation: raw pointer cast in saxpy_slice:\n{sax_body}"
    )
    fast_part = sax_body.split("} else {")[0]
    assert "memcpy" not in fast_part, f"unexpected memcpy in typed TBAA fast path:\n{fast_part}"

    # Verify large `[f64; 4096]` (32 KiB >= 16 KiB) uses typed `const double *` instead of `uint8_t *`
    big_body = _extract_c_fn(c_code, "zc_fn_sum_big_fixed")
    assert "const double *" in big_body and "memcpy" not in big_body, (
        f"expected typed const double* without memcpy for 32KiB [f64; 4096]:\n{big_body}"
    )
    print("  PASS  #15 TBAA dual-representation typed views (Slice<f64> & 32KiB [f64; 4096])")


# ---------------------------------------------------------------------------
# 2. #16 Loop-Nest Hoisting & Monotonic `while` Induction BCE
# ---------------------------------------------------------------------------


def test_16_loop_nest_and_while_hoisting() -> None:
    src = """
fn while_add(out: i64[], a: const i64[], b: const i64[], n: i64) {
    i := 0
    while i < n {
        out[i] = a[i] + b[i]
        i += 1
    }
}

fn mat_add_2d(dst: i64[], src: const i64[], rows: i64, cols: i64) {
    for r in 0..rows {
        for c in 0..cols {
            idx := r * cols + c
            dst[idx] = dst[idx] + src[idx]
        }
    }
}

fn while_pre_inc(a: i64[], n: i64) {
    i := 0
    while i < n - 1 {
        i += 1
        a[i] = i * 3
    }
}

fn main() -> i32 {
    a := [0i64; 128]
    b := [0i64; 128]
    out := [0i64; 128]
    for i in 0..128 {
        a[i] = i
        b[i] = i * 2
    }
    while_add(out, a, b, 128)
    for i in 0..128 {
        if out[i] != i * 3 {
            return 1
        }
    }
    mat_add_2d(out, a, 16, 8)
    for i in 0..128 {
        if out[i] != i * 4 {
            return 2
        }
    }
    while_pre_inc(out, 16)
    if out[15] != 45 || out[1] != 3 {
        return 3
    }
    0
}
"""
    c_code, _ = _compile_and_run(src, "loop_nest_while")
    wh_body = _extract_c_fn(c_code, "zc_fn_while_add")
    assert "int64_t * ZC_RESTRICT" in wh_body and "zc_rt_irange_in_bounds" in wh_body, (
        f"expected hoisted typed ZC_RESTRICT pointer + BCE in while_add:\n{wh_body}"
    )
    d2_body = _extract_c_fn(c_code, "zc_fn_mat_add_2d")
    assert "int64_t * ZC_RESTRICT" in d2_body, f"expected hoisted typed ZC_RESTRICT pointer in 2D loop:\n{d2_body}"
    print("  PASS  #16 Loop-nest multi-level hoisting & monotonic `while` induction BCE")


# ---------------------------------------------------------------------------
# 3. #17 Fine-Grained `ZC_RESTRICT` Disjointness
# ---------------------------------------------------------------------------


def test_17_fine_grained_restrict() -> None:
    src = """
struct PairBuf {
    a: f64[64]
    b: f64[64]
}

fn add_into(dst: f64[], src: const f64[], n: i64) {
    if n <= dst.len && n <= src.len {
        for i in 0..n {
            dst[i] = dst[i] + src[i]
        }
    }
}

fn add_sub_into(dst: f64[], src: const f64[], n: i64) {
    if n <= dst.len && n <= src.len {
        for i in 0..n {
            dst[i] = dst[i] + src[i]
        }
    }
}

fn par_scale(dst: f64[], src: const f64[], n: i64) {
    par for i in 0..n {
        dst[i] = src[i] * 2.0f64
    }
}

fn alias_caller(dst: f64[], src: const f64[], n: i64) {
    if n <= dst.len && n <= src.len {
        for i in 0..n {
            dst[i] = dst[i] + src[i]
        }
    }
}

fn main() -> i32 {
    p := PairBuf { a: [1.0f64; 64], b: [2.0f64; 64] }
    add_into(p.a, p.b, 64)

    buf := [3.0f64; 128]
    m := 64
    add_sub_into(buf[0..m], buf[m..128], 64)

    out := [0.0f64; 256]
    inp := [4.0f64; 256]
    par_scale(out, inp, 256)

    if p.a[0] != 3.0f64 || buf[0] != 6.0f64 || out[255] != 8.0f64 {
        return 1
    }
    0
}
"""
    c_code, _ = _compile_and_run(src, "fine_grained_restrict", use_pthread=True)

    # Distinct struct fields p.a vs p.b -> ZC_RESTRICT preserved on add_into signature
    m_ai = re.search(r"static .*?zc_fn_add_into\(([^)]*)\)", c_code)
    assert m_ai is not None and "_R_" in m_ai.group(1), (
        f"expected restrict slice params on add_into (p.a vs p.b), got: {m_ai.group(0) if m_ai else None}"
    )

    # Disjoint sub-slices buf[0..m] vs buf[m..128] -> ZC_RESTRICT preserved on add_sub_into
    m_as = re.search(r"static .*?zc_fn_add_sub_into\(([^)]*)\)", c_code)
    assert m_as is not None and "_R_" in m_as.group(1), (
        f"expected restrict slice params on add_sub_into (buf[0..m] vs buf[m..128]), got: {m_as.group(0) if m_as else None}"
    )

    # Overlapping sub-slices buf[0..64] vs buf[0..64] -> statically rejected with E2012 (Law of Exclusivity)
    alias_bad_src = """
fn alias_caller(dst: f64[], src: const f64[], n: i64) {
    if n <= dst.len && n <= src.len {
        for i in 0..n {
            dst[i] = dst[i] + src[i]
        }
    }
}
fn main() -> i32 {
    buf := [3.0f64; 128]
    alias_caller(buf[0..64], buf[0..64], 64)
    0
}
"""
    try:
        _compile_and_run(alias_bad_src, "fine_grained_restrict_alias_reject", use_pthread=False)
    except Exception as exc:
        assert "E2012" in str(exc), f"expected E2012 on overlapping alias_caller, got: {exc}"
    else:
        raise AssertionError("expected E2012 rejection for overlapping alias_caller(buf[0..64], buf[0..64], 64)")

    # `par for` worker inherits proven disjointness -> ZERO `zc_rt_disjoint_ranges` inside worker!
    m_pf = re.search(r"static ZC_RT_UNUSED void zc_par_for_fn_\d+\b.*?^\}", c_code, flags=re.MULTILINE | re.DOTALL)
    assert m_pf is not None
    pf_body = m_pf.group(0)
    assert "zc_rt_disjoint_ranges" not in pf_body, f"unexpected runtime disjoint check in par for worker:\n{pf_body}"
    assert "ZC_RESTRICT" in pf_body, f"expected ZC_RESTRICT in par for worker:\n{pf_body}"
    print("  PASS  #17 Fine-grained `ZC_RESTRICT` (struct fields, disjoint sub-slices, `par for` propagation)")


# ---------------------------------------------------------------------------
# 4. #19 Guard-Sensitive Exclusivity `E2012`
# ---------------------------------------------------------------------------


def test_19_guard_sensitive_exclusivity() -> None:
    src = """
struct Item {
    v: i64
}

fn swap_item(x: &Item, y: &Item) {
    tmp := x.v
    x.v = y.v
    y.v = tmp
}

fn swap_guarded(a: &Item[8], i: i64, j: i64) {
    if i != j {
        swap_item(a[i], a[j])
    }
}

fn swap_early_exit(a: &Item[8], i: i64, j: i64) {
    if i == j {
        return
    }
    swap_item(a[i], a[j])
}

fn swap_chained_mid(a: &Item[8], i: i64, mid: i64, j: i64) {
    if i < mid <= j {
        swap_item(a[i], a[j])
    }
}

fn reverse_arr(a: &Item[8]) {
    lo := 0
    hi := 7
    while lo < hi {
        swap_item(a[lo], a[hi])
        lo += 1
        hi -= 1
    }
}

fn main() -> i32 {
    a := [
        Item { v: 0 }, Item { v: 1 }, Item { v: 2 }, Item { v: 3 },
        Item { v: 4 }, Item { v: 5 }, Item { v: 6 }, Item { v: 7 },
    ]
    swap_guarded(a, 1, 5)
    if a[1].v != 5 || a[5].v != 1 {
        return 1
    }
    swap_early_exit(a, 1, 5)
    if a[1].v != 1 || a[5].v != 5 {
        return 2
    }
    swap_chained_mid(a, 2, 4, 6)
    if a[2].v != 6 || a[6].v != 2 {
        return 3
    }
    swap_chained_mid(a, 2, 4, 6)
    // Constant distinct and offset distinct
    swap_item(a[0], a[1])
    swap_item(a[0], a[1])
    idx := 3
    swap_item(a[idx], a[idx + 1])
    swap_item(a[idx], a[idx + 1])

    reverse_arr(a)
    for k in 0..8 {
        if a[k].v != 7 - k {
            return 4
        }
    }
    0
}
"""
    _compile_and_run(src, "guard_e2012")

    # Negative 1: unguarded swap(a[i], a[j]) MUST fail with E2012 + helpful `if i != j` hint
    bad_unguarded = """
struct Item {
    v: i64
}
fn swap_item(x: &Item, y: &Item) {
    tmp := x.v
    x.v = y.v
    y.v = tmp
}
fn bad(a: &Item[8], i: i64, j: i64) {
    swap_item(a[i], a[j])
}
"""
    _expect_error(bad_unguarded, "E2012", substr="if i != j")

    # Negative 2: mutating index after guard invalidates the guard -> MUST fail with E2012!
    bad_mutated_guard = """
struct Item {
    v: i64
}
fn swap_item(x: &Item, y: &Item) {
    tmp := x.v
    x.v = y.v
    y.v = tmp
}
fn bad(a: &Item[8], i: &i64, j: i64) {
    if i != j {
        i = j
        swap_item(a[i], a[j])
    }
}
"""
    _expect_error(bad_mutated_guard, "E2012")
    print("  PASS  #19 Guard-sensitive exclusivity `E2012` (guarded pass + unguarded/mutated reject)")


# ---------------------------------------------------------------------------
# 5. #20 Bilinear/Tiled Farkas `par for` + Bit-Exact Float `par reduce(+)`
# ---------------------------------------------------------------------------


def test_20_bilinear_farkas_and_float_par_reduce() -> None:
    src = """
fn fill_matrix(mat: i64[], rows: i64, stride: i64) {
    par for i in 0..rows {
        for j in 0..stride {
            mat[i * stride + j] = i * 100 + j
        }
    }
}

fn fill_tiled(dst: i64[], n: i64) {
    par for i in 0..n {
        dst[(i / 8) * 16 + (i % 8)] = i + 1
    }
}

fn main() -> i32 {
    mat := [0i64; 512]
    fill_matrix(mat, 32, 16)
    for i in 0..32 {
        for j in 0..16 {
            if mat[i * 16 + j] != i * 100 + j {
                return 1
            }
        }
    }
    tiled := [0i64; 512]
    fill_tiled(tiled, 256)
    for i in 0..256 {
        if tiled[(i / 8) * 16 + (i % 8)] != i + 1 {
            return 2
        }
    }
    0
}
"""
    _compile_and_run(src, "bilinear_tiled_par_for", use_pthread=True)

    # Negative: unbounded j in `i * stride + j` -> E5101
    bad_unbounded = """
fn bad_mat(mat: i64[], rows: i64, stride: i64, j: i64) {
    par for i in 0..rows {
        mat[i * stride + j] = i
    }
}
"""
    _expect_error(bad_unbounded, "E5101")

    # Negative: invalid tiling S=4 < B=8 -> E5101 (collides!)
    bad_tile = """
fn bad_tile(dst: i64[], n: i64) {
    par for i in 0..n {
        dst[(i / 8) * 4 + (i % 8)] = i
    }
}
"""
    _expect_error(bad_tile, "E5101")

    # Negative: non-canonical float `par reduce(*)` -> E5102
    bad_float_mul = """
fn bad_mul() -> f64 {
    a := [1.5f64; 64]
    par reduce(*) i in 0..64 {
        a[i]
    }
}
"""
    _expect_error(bad_float_mul, "E5102", substr="non-associative")

    # Bit-exact float `par reduce(+)` on BOTH f32 & f64: 1 thread vs 4 threads!
    # Print raw IEEE-754 hex bits via extern C helper so we verify exact bit-level identity.
    float_red_src = """
extern "C" {
    fn printf(fmt: cstr, a: u64, b: u64) -> i32
}

fn sum_f64_par(a: const f64[], n: i64) -> f64 {
    par reduce(+) i in 0..n {
        a[i]
    }
}

fn sum_f32_par(a: const f32[], n: i64) -> f32 {
    par reduce(+) i in 0..n {
        a[i]
    }
}

fn main() -> i32 {
    // Non-power-of-2 length (8197) with cancellation & mixed magnitudes
    a64 := [0.0f64; 8197]
    a32 := [0.0f32; 8197]
    for i in 0..8197 {
        sign := if (i % 3) == 0 { -1.0f64 } else { 1.0f64 }
        mag := (f64(i) + 1.0f64) / (f64((i % 97) + 1) * 13.7f64)
        a64[i] = sign * mag
        a32[i] = f32(sign * mag)
    }
    s64 := sum_f64_par(a64, 8197)
    s32 := sum_f32_par(a32, 8197)
    // Print exact IEEE-754 bit patterns using exact integer encoding
    b64 := f64_to_bits(s64)
    b32 := u64(f32_to_bits(s32))
    _ := printf("%016llx %08llx\\n", b64, b32)
    0
}
"""
    # Check if f64_to_bits / f32_to_bits exist; if not, use a tiny cimport helper!
    with tempfile.TemporaryDirectory(prefix="zc_w2_fpar_") as td:
        td_p = Path(td)
        hdr = td_p / "bit_inspect.h"
        hdr.write_text(
            "#pragma once\n"
            "#include <stdint.h>\n"
            "#include <string.h>\n"
            "#include <stdio.h>\n"
            "static inline uint64_t zc_test_f64_bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }\n"
            "static inline uint32_t zc_test_f32_bits(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }\n"
            "static inline void zc_test_print_bits(uint64_t b64, uint32_t b32) {\n"
            "    printf(\"%016llx %08x\\n\", (unsigned long long)b64, (unsigned)b32);\n"
            "}\n",
            encoding="utf-8",
        )
        src_bits = """
cimport "bit_inspect.h"

fn sum_f64_par(a: const f64[], n: i64) -> f64 {
    par reduce(+) i in 0..n {
        a[i]
    }
}

fn sum_f32_par(a: const f32[], n: i64) -> f32 {
    par reduce(+) i in 0..n {
        a[i]
    }
}

fn main() -> i32 {
    a64 := [0.0f64; 8197]
    a32 := [0.0f32; 8197]
    for i in 0..8197 {
        sign := if (i % 3) == 0 { -1.0f64 } else { 1.0f64 }
        mag := (f64(i) + 1.0f64) / (f64((i % 97) + 1) * 13.7f64)
        a64[i] = sign * mag
        a32[i] = f32(sign * mag)
    }
    s64 := sum_f64_par(a64, 8197)
    s32 := sum_f32_par(a32, 8197)
    b64 := zc_test_f64_bits(s64)
    b32 := zc_test_f32_bits(s32)
    zc_test_print_bits(b64, b32)
    0
}
"""
        _, out_1t = _compile_and_run(
            src_bits,
            "float_par_reduce_1t",
            extra_cflags=("-DZC_PAR_FORCE_THREADS=1",),
            extra_includes=(td_p,),
            use_pthread=True,
        )
        _, out_4t = _compile_and_run(
            src_bits,
            "float_par_reduce_4t",
            extra_cflags=("-DZC_PAR_FORCE_THREADS=4",),
            extra_includes=(td_p,),
            use_pthread=True,
        )
        _, out_3t = _compile_and_run(
            src_bits,
            "float_par_reduce_3t",
            extra_cflags=("-DZC_PAR_FORCE_THREADS=3",),
            extra_includes=(td_p,),
            use_pthread=True,
        )
        assert out_1t.strip() != "", "missing bit output"
        assert out_1t == out_4t == out_3t, (
            f"Float par reduce(+) NOT bit-exact across thread counts: 1T={out_1t!r}, 3T={out_3t!r}, 4T={out_4t!r}"
        )
        print(f"  PASS  #20 Bilinear/Tiled `par for` + Bit-Exact Float `par reduce(+)` (1T==3T==4T: {out_1t.strip()})")


# ---------------------------------------------------------------------------
# 6. #22 Generalized `soa struct` Field-Pointer Hoisting
# ---------------------------------------------------------------------------


def test_22_generalized_soa_hoisting() -> None:
    src = """
soa struct Particle64 {
    x: f64
    y: f64
    id: i32
    flags: u32
}

fn step_and_reduce(p: &Particle64[512], dt: f64) -> f64 {
    acc := 0.0f64
    for i in 0..512 {
        p[i].x = p[i].x + p[i].y * dt
        p[i].id = if p[i].id > 100i32 { 100i32 } else { p[i].id + 1i32 }
        p[i].flags = p[i].flags | 1u32
        acc += p[i].x
    }
    acc
}

fn main() -> i32 {
    pts := [Particle64 { x: 1.0f64, y: 2.0f64, id: 10i32, flags: 0u32 }; 512]
    total := step_and_reduce(pts, 0.5f64)
    // Each x becomes 1.0 + 2.0 * 0.5 = 2.0 -> sum = 1024.0
    if total < 1023.9f64 || total > 1024.1f64 {
        return 1
    }
    if pts[0].id != 11i32 || pts[511].flags != 1u32 {
        return 2
    }
    0
}
"""
    c_code, _ = _compile_and_run(src, "generalized_soa")
    body = _extract_c_fn(c_code, "zc_fn_step_and_reduce")
    assert "double * ZC_RESTRICT" in body, f"expected hoisted double* ZC_RESTRICT SoA field ptr:\n{body}"
    assert "const double * ZC_RESTRICT" in body, f"expected hoisted const double* ZC_RESTRICT SoA field ptr:\n{body}"
    assert "int32_t * ZC_RESTRICT" in body, f"expected hoisted int32_t* ZC_RESTRICT SoA field ptr:\n{body}"
    assert "uint32_t * ZC_RESTRICT" in body, f"expected hoisted uint32_t* ZC_RESTRICT SoA field ptr:\n{body}"
    assert "zc_rt_check_idx" not in body, f"expected 0 per-iteration bounds checks in SoA loop:\n{body}"
    print("  PASS  #22 Generalized `soa struct` hoisting (`f64`, `i32`, `u32`, select, reduction, 0 BCE)")


# ---------------------------------------------------------------------------
# 7. #27a/b FBIP Sentinel Codegen & Parametric `storage_coloring.py`
# ---------------------------------------------------------------------------


def test_27_fbip_sentinel_and_storage_coloring() -> None:
    src = """
enum IntList {
    Nil
    Cons(i64, IntList)
}

fn map_inc(own xs: IntList) -> IntList {
    switch xs {
        IntList.Nil => IntList.Nil
        IntList.Cons(h, t) => IntList.Cons(h + 1, map_inc(t))
    }
}

fn sum_list(xs: IntList) -> i64 {
    switch xs {
        IntList.Nil => 0
        IntList.Cons(h, t) => h + sum_list(t)
    }
}

fn main() -> i32 {
    empty := IntList.Nil
    if sum_list(empty) != 0 {
        return 1
    }
    own xs := IntList.Cons(10, IntList.Cons(20, IntList.Cons(30, IntList.Nil)))
    ys := map_inc(xs)
    if sum_list(ys) != 63 {
        return 2
    }
    0
}
"""
    c_code, _ = _compile_and_run(src, "fbip_sentinel")
    assert "zc_rt_fbip_sentinel(ZC_TAG_IntList_Nil)" in c_code, (
        "expected nullary FBIP constructor `IntList.Nil` to emit `zc_rt_fbip_sentinel(...)`"
    )
    assert "zc_rt_fbip_tag(zc_env->fbip_slab," in c_code, (
        "expected FBIP pattern match to use sentinel-aware `zc_rt_fbip_tag(...)`"
    )
    # Nullary Nil must NEVER allocate a slab cell
    assert "zc_rt_fbip_alloc(zc_env->fbip_slab, ZC_TAG_IntList_Nil" not in c_code, (
        "nullary FBIP constructor must allocate 0 slab cells!"
    )

    # #27b: Parametric `max_bipolar_lanes` & relocation-free `spill_to_vm_lane` in storage_coloring.py
    k17_decls = "\n".join(f"    v{i} := u64[..8]" for i in range(17))
    k17_pushes = "\n".join(f"    push(v{i}, {i}u64)" for i in range(17))
    k17_uses = "\n".join(f"    s += v{i}[0]" for i in range(17))
    k17_src = f"fn main() -> i32 {{\n{k17_decls}\n{k17_pushes}\n    s := 0u64\n{k17_uses}\n    if s == 0u64 {{ return 1 }}\n    0\n}}\n"
    prog = parse_source(k17_src, filename="<k17.zc>")
    tc = check_program(prog)
    qr = analyze_qtt_regions(prog, tc)

    # Default (8 lanes = 16 colors): backward-compatible PACKED_COMPACT + 17 W4001
    sc_def = analyze_storage_coloring(prog, tc, qr)
    assert sc_def.functions["main"].decisions["v0"].storage_class == StorageClass.PACKED_COMPACT
    assert len(sc_def.warnings) == 17

    # Lifted parametric ceiling (12 lanes = 24 colors): ALL 17 stay zero-relocation BIPOLAR_LANE, 0 W4001!
    sc_lifted = analyze_storage_coloring(prog, tc, qr, max_bipolar_lanes=12)
    for i in range(17):
        assert sc_lifted.functions["main"].decisions[f"v{i}"].storage_class == StorageClass.BIPOLAR_LANE
    assert len(sc_lifted.warnings) == 0
    assert sc_lifted.functions["main"].max_bipolar_lanes == 9

    # Relocation-free VM_LANE spill mode (8 lanes): 16 in BIPOLAR_LANE, 17th in VM_LANE, 0 PACKED_COMPACT, 0 W4001!
    sc_vm = analyze_storage_coloring(prog, tc, qr, spill_to_vm_lane=True)
    classes = [sc_vm.functions["main"].decisions[f"v{i}"].storage_class for i in range(17)]
    assert classes.count(StorageClass.BIPOLAR_LANE) == 16
    assert classes.count(StorageClass.VM_LANE) == 1
    assert classes.count(StorageClass.PACKED_COMPACT) == 0
    assert len(sc_vm.warnings) == 0
    print("  PASS  #27a/b FBIP nullary sentinels (0 slab allocs) + parametric `storage_coloring.py`")


# ---------------------------------------------------------------------------
# 8. #28 `comptime` IEEE-754 Floats & `cimport` Qualifier Preservation
# ---------------------------------------------------------------------------


def test_28_comptime_floats_and_cimport_qualifiers() -> None:
    # 8a. Exact IEEE-754 f32 & f64 folding in comptime
    expected_f64 = struct.unpack("<d", struct.pack("<d", math.sqrt(2.0) + (1.0 / 3.0) * -2.5))[0]
    f32_one = struct.unpack("<f", struct.pack("<f", 1.0))[0]
    f32_three = struct.unpack("<f", struct.pack("<f", 3.0))[0]
    expected_f32 = struct.unpack("<f", struct.pack("<f", f32_one / f32_three))[0]
    exp_b64 = struct.unpack("<Q", struct.pack("<d", expected_f64))[0]
    exp_b32 = struct.unpack("<I", struct.pack("<f", expected_f32))[0]

    with tempfile.TemporaryDirectory(prefix="zc_w2_ct_ci_") as td:
        td_p = Path(td)
        hdr = td_p / "fast_mmio.h"
        hdr.write_text(
            "#pragma once\n"
            "#include <stdint.h>\n"
            "#include <stddef.h>\n"
            "#include <string.h>\n"
            "typedef struct {\n"
            "    volatile uint32_t status;\n"
            "    uint32_t data;\n"
            "} MmioDev;\n"
            "static inline uint32_t mmio_read_status(volatile uint32_t *reg) {\n"
            "    return *reg;\n"
            "}\n"
            "static inline void fast_add_restrict(double * restrict dst, const double * restrict src, size_t n) {\n"
            "    for (size_t i = 0; i < n; ++i) { dst[i] += src[i]; }\n"
            "}\n"
            "static inline uint64_t f64_bits_c(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }\n"
            "static inline uint32_t f32_bits_c(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }\n",
            encoding="utf-8",
        )

        # Verify cimport qualifier & static inline extraction directly
        ci_res = parse_c_header(hdr, include_name="fast_mmio.h", span=SourceSpan("test.zc", 1, 1, 1, 1))
        assert "mmio_read_status" in ci_res.inline_fns
        assert "fast_add_restrict" in ci_res.inline_fns
        assert "volatile" in ci_res.param_qualifiers["mmio_read_status"][0]
        assert "restrict" in ci_res.param_qualifiers["fast_add_restrict"][0]
        assert "restrict" in ci_res.param_qualifiers["fast_add_restrict"][1]
        assert "const" in ci_res.param_qualifiers["fast_add_restrict"][1]
        assert "volatile" in ci_res.field_qualifiers[("MmioDev", "status")]

        src = f"""
cimport "fast_mmio.h"

comptime fn compute_f64() -> f64 {{
    a := sqrt(2.0f64)
    b := (1.0f64 / 3.0f64) * -2.5f64
    a + b
}}

comptime fn compute_f32() -> f32 {{
    1.0f32 / 3.0f32
}}

const CT_F64: f64 = compute_f64()
const CT_F32: f32 = compute_f32()
const CT_NEG: f64 = comptime {{ -abs(-3.5f64) + min(1.0f64, 2.0f64) }}

fn main() -> i32 {{
    if f64_bits_c(CT_F64) != {exp_b64}u64 {{
        return 1
    }}
    if f32_bits_c(CT_F32) != {exp_b32}u32 {{
        return 2
    }}
    if CT_NEG != -2.5f64 {{
        return 3
    }}
    dst := [1.0f64, 2.0f64, 3.0f64, 4.0f64]
    src := [10.0f64, 20.0f64, 30.0f64, 40.0f64]
    reg := [42u32]
    raw {{
        fast_add_restrict(as_ptr(dst), as_ptr(src), 4u64)
        v := mmio_read_status(as_ptr(reg))
        if v != 42u32 {{
            return 4
        }}
    }}
    if dst[3] != 44.0f64 {{
        return 5
    }}
    0
}}
"""
        c_code, _ = _compile_and_run(src, "comptime_float_cimport", extra_includes=(td_p,))
        assert '#include "fast_mmio.h"' in c_code, "expected direct #include for static inline cimport header"
        assert "sqrt(" not in c_code, "comptime sqrt(2.0) should be folded to a literal at compile time!"
    print("  PASS  #28 `comptime` IEEE-754 `f32`/`f64` bit-exact folding + `cimport` `restrict`/`volatile`/`static inline`")


# ---------------------------------------------------------------------------
# 9. Quick Micro-Benchmark (TBAA Slice + SoA f64 + Canonical Float Par Reduce)
# ---------------------------------------------------------------------------


def run_wave2_benchmarks() -> None:
    bench_src = """
soa struct Vec3F64 {
    x: f64
    y: f64
    z: f64
}

fn bench_slice_saxpy(y: f64[], x: const f64[], a: f64, n: i64) -> f64 {
    if n <= y.len && n <= x.len {
        for rep in 0..200 {
            for i in 0..n {
                y[i] = y[i] + a * x[i]
            }
        }
    }
    y[n - 1]
}

fn bench_soa_dot(s: const Vec3F64[4096]) -> f64 {
    acc := 0.0f64
    for rep in 0..200 {
        for i in 0..4096 {
            acc += s[i].x * s[i].y + s[i].z
        }
    }
    acc
}

fn bench_f64_par_sum(a: const f64[], n: i64) -> f64 {
    acc := 0.0f64
    for rep in 0..20 {
        acc += par reduce(+) i in 0..n {
            a[i]
        }
    }
    acc
}

fn main() -> i32 {
    x := [1.0001f64; 4096]
    y := [0.5f64; 4096]
    r1 := bench_slice_saxpy(y, x, 0.001f64, 4096)
    s := [Vec3F64 { x: 1.25f64, y: 2.5f64, z: 0.75f64 }; 4096]
    r2 := bench_soa_dot(s)
    r3 := bench_f64_par_sum(x, 4096)
    if r1 <= 0.0f64 || r2 <= 0.0f64 || r3 <= 0.0f64 {
        return 1
    }
    0
}
"""
    t0 = time.perf_counter()
    c_code, _ = _compile_and_run(bench_src, "wave2_bench", run_ubsan=False, use_pthread=True)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    assert "double * ZC_RESTRICT" in c_code
    print(f"  BENCH Wave 2 combined TBAA+SoA+FloatParReduce compile+run (-O3): {dt_ms:.1f} ms")


def test_29_lifo_push_hoist_accum_ovf_and_push_fusion() -> None:
    # 1. Hoisted LIFO push + overflow-free positive-const rem + multi-stmt & conditional accumulators
    src_hoist = """
fn val_fn(i: i64) -> i64 {
    return (i * 17 + 31) & 1023;
}

fn main() -> i32 {
    ids := i32[..2000];
    vals := u16[..2000];
    expected_sum: i64 := 0;
    for i in 0..2000 {
        v := val_fn(i);
        expected_sum = expected_sum + v;
        ids.push(i as i32);
        vals.push(v as u16);
    }
    lookup_sum: i64 := 0;
    for i in 0..500 {
        key := (i * 7) % 2000;
        lookup_sum = lookup_sum + (vals[key] as i64);
    }
    write_pos: i64 := 0;
    for i in 0..2000 {
        if (ids[i] & 1) == 0 {
            ids[write_pos] = ids[i];
            write_pos = write_pos + 1;
        }
    }
    if write_pos != 1000 || expected_sum <= 0 || lookup_sum <= 0 {
        return 1;
    }
    return 0;
}
"""
    c_hoist, _ = _compile_and_run(src_hoist, "lifo_push_hoist_accum", run_ubsan=True)
    main_h = _extract_c_fn(c_hoist, "zc_fn_main")
    assert "zc_rt_lifo_push_begin" in main_h and "zc_rt_lifo_push_commit" in main_h, (
        f"expected hoisted LIFO push view in main:\n{main_h}"
    )
    assert "zc_rt_i64_rem_chk" not in main_h, f"expected overflow-free positive-const rem:\n{main_h}"
    assert "zc_rt_i64_add_chk" not in main_h and "zc_rt_add_i64" not in main_h, f"expected overflow-free accumulators in main:\n{main_h}"

    # 2. Producer-consumer VarArray.push + buf[j] Wall 1A contraction + zero add_chk
    src_fuse = """
fn step_v(r: i64, j: i64) -> i64 {
    return (r + j) & 255;
}

fn main() -> i32 {
    total: i64 := 0;
    for r in 0..1000 {
        region {
            buf := i64[..64];
            for j in 0..64 {
                buf.push(step_v(r, j));
            }
            acc: i64 := 0;
            for j in 0..64 {
                acc = acc + buf[j];
            }
            total = total + acc;
        }
    }
    if total <= 0 {
        return 1;
    }
    return 0;
}
"""
    c_fuse, _ = _compile_and_run(src_fuse, "push_fusion_contract", run_ubsan=True)
    main_f = _extract_c_fn(c_fuse, "zc_fn_main")
    assert "contracted dead temp `buf`" in main_f, f"expected Wall 1A contraction of buf:\n{main_f}"
    assert "zc_rt_i64_add_chk" not in main_f and "zc_rt_add_i64" not in main_f, f"expected 0 add_chk in fused main:\n{main_f}"

    # 3. Soundness / trap-preservation: cap < n_iters MUST NOT contract away capacity trap
    src_cap_trap = """
fn main() -> i32 {
    total: i64 := 0;
    region {
        buf := i64[..16];
        for j in 0..32 {
            buf.push(j & 255);
        }
        acc: i64 := 0;
        for j in 0..32 {
            acc = acc + buf[j];
        }
        total = total + acc;
    }
    return if total > 0 { 0 } else { 1 };
}
"""
    rc_ct, c_ct, _, _ = compile_source(src_cap_trap, filename="cap_trap.zc")
    assert rc_ct == 0
    assert "contracted dead temp `buf`" not in c_ct, "MUST NOT contract buf when loop end > cap"

    # 4. Soundness: unbounded element pushed into buf MUST keep add_chk on acc = acc + buf[j]
    src_unbounded = """
fn sum_unbounded(x: i64) -> i64 {
    buf := i64[..8];
    for j in 0..8 {
        buf.push(x);
    }
    acc: i64 := 0;
    for j in 0..8 {
        acc = acc + buf[j];
    }
    return acc;
}

fn main() -> i32 {
    if sum_unbounded(10) != 80 {
        return 1;
    }
    return 0;
}
"""
    c_unb, _ = _compile_and_run(src_unbounded, "unbounded_elem_ovf", run_ubsan=True)
    fn_unb = _extract_c_fn(c_unb, "zc_fn_sum_unbounded")
    assert ("zc_rt_i64_add_chk" in fn_unb or "zc_rt_add_i64" in fn_unb), f"MUST preserve add_chk for unbounded element sum:\n{fn_unb}"

    # 5. Soundness: overflowing accumulator MUST keep add_chk
    src_ovf_acc = """
fn main() -> i32 {
    acc: i64 := 9223372036854775800;
    for i in 0..20 {
        acc = acc + 1;
    }
    return if acc > 0 { 0 } else { 1 };
}
"""
    rc_oa, c_oa, _, _ = compile_source(src_ovf_acc, filename="ovf_acc.zc")
    assert rc_oa == 0
    _oa_main = _extract_c_fn(c_oa, "zc_fn_main")
    assert ("zc_rt_i64_add_chk" in _oa_main or "zc_rt_add_i64" in _oa_main), "MUST preserve add_chk on overflowing accumulator"

    # 6. Soundness: two sequential push loops on the same VarArray MUST NOT fuse/interleave
    src_two_push = """
fn main() -> i32 {
    region {
        buf := i64[..32];
        for i in 0..4 {
            buf.push(i);
        }
        for i in 0..4 {
            buf.push(i + 100);
        }
        if buf[1] != 1 || buf[4] != 100 {
            return 1;
        }
    }
    return 0;
}
"""
    _compile_and_run(src_two_push, "two_push_no_interleave", run_ubsan=True)

    # 7. Soundness: conditional push & `next` before push MUST NOT emit false pre-loop cap trap
    src_cond_push = """
fn main() -> i32 {
    region {
        a := i64[..10];
        c: i64 := 0;
        for i in 0..100 {
            if i < 5 {
                a.push(i);
            }
            c = c + 1;
        }
        b := i64[..10];
        for i in 0..100 {
            if i >= 5 {
                next;
            }
            b.push(i);
        }
        if a.len() != 5 || b.len() != 5 || c != 100 {
            return 1;
        }
    }
    return 0;
}
"""
    _compile_and_run(src_cond_push, "cond_and_next_push_no_false_trap", run_ubsan=True)

    # 8. Soundness: interleaved scalar let shadowing a loop domain var MUST NOT be hoisted
    src_dom_shadow = """
fn main() -> i32 {
    region {
        a := i64[..16];
        b := i64[..16];
        for i in 0..10 {
            a.push(0);
            b.push(0);
        }
        n: i64 := 10;
        for i in 0..n {
            a[i] = i + 1;
        }
        n: i64 := 0;
        for i in 0..n {
            b[i] = a[i];
        }
        if a[5] != 6 || b[5] != 0 {
            return 1;
        }
    }
    return 0;
}
"""
    _compile_and_run(src_dom_shadow, "interleaved_let_domain_shadow", run_ubsan=True)

    # 9. Soundness: else-branch local var mutation & nested-for local VarArray mutation MUST keep add_chk
    src_else_mut = """
fn main() -> i32 {
    acc: i64 := 0;
    for i in 0..2 {
        x: i64 := 1;
        y: i64 := 0;
        if i == 0 {
            y = 2;
        } else {
            x = 9223372036854775800;
        }
        acc = acc + x;
        if y == 999 { return 9; }
    }
    acc = acc + 100;
    return if acc == 0 { 1 } else { 0 };
}
"""
    rc_em, c_em, _, _ = compile_source(src_else_mut, filename="else_mut_ovf.zc")
    assert rc_em == 0
    _em_main = _extract_c_fn(c_em, "zc_fn_main")
    assert ("zc_rt_i64_add_chk" in _em_main or "zc_rt_add_i64" in _em_main), (
        "MUST preserve add_chk when else-branch mutates local var"
    )

    src_nested_larr = """
fn main() -> i32 {
    total: i64 := 0;
    for r in 0..1 {
        region {
            buf := i64[..4];
            for j in 0..2 {
                buf.push(1);
                buf[0] = 9223372036854775800;
            }
            for j in 0..2 {
                total = total + buf[j];
            }
        }
    }
    total = total + 100;
    return if total == 0 { 1 } else { 0 };
}
"""
    rc_nl, c_nl, _, _ = compile_source(src_nested_larr, filename="nested_larr_ovf.zc", no_fusion=True)
    assert rc_nl == 0
    _nl_main = _extract_c_fn(c_nl, "zc_fn_main")
    assert ("zc_rt_i64_add_chk" in _nl_main or "zc_rt_add_i64" in _nl_main), (
        "MUST preserve add_chk when nested loop mutates local VarArray via index write"
    )
    print("  PASS  #29 Hoisted LIFO push view, generalized accumulator overflow elision & push-consumer fusion")


def main() -> int:
    print(f"Running Wave 2 Codegen & Static Analysis Tests (CC={CC})...")
    test_15_tbaa_typed_views()
    test_16_loop_nest_and_while_hoisting()
    test_17_fine_grained_restrict()
    test_19_guard_sensitive_exclusivity()
    test_20_bilinear_farkas_and_float_par_reduce()
    test_22_generalized_soa_hoisting()
    test_27_fbip_sentinel_and_storage_coloring()
    test_28_comptime_floats_and_cimport_qualifiers()
    test_29_lifo_push_hoist_accum_ovf_and_push_fusion()
    run_wave2_benchmarks()
    print("ALL 9 WAVE 2 CODEGEN & STATIC ANALYSIS TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
