#!/usr/bin/env python3
"""End-to-end acceptance, sanitizer, static-analysis, and negative test suite for ZcLang.

Pure Python 3 standard library only (zero external packages, zero floating-point decisions).
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Dict, List, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import (  # noqa: E402
    detect_c_compiler,
    link_libs_for_compiler,
    probe_stack_usage_flag,
    probe_tsan_supported,
    probe_ubasan_supported,
    simd_and_march_flags,
)
from zclang.errors import ZcError  # noqa: E402


BIN_ZCLANG = REPO_ROOT / "bin" / "zclang"
BIN_ZC = REPO_ROOT / "bin" / "zc"
EXAMPLES_DIR = REPO_ROOT / "examples"
FFI_HELPERS_C = REPO_ROOT / "csrc" / "zclang_ffi_helpers.c"
STD_SHIM_C = REPO_ROOT / "csrc" / "zclang_std_shim.c"
ZCLANG_RT_H = REPO_ROOT / "csrc" / "zclang_rt.h"

_ALLOC_RE = re.compile(r"\b(malloc|calloc|realloc|free)\s*\(")


def _strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    text = re.sub(r"//[^\n]*", "", text)
    return text


def _run_zclang(args: Sequence[str], cwd: Path = REPO_ROOT) -> subprocess.CompletedProcess[str]:
    cmd = [sys.executable, "-B", str(BIN_ZCLANG), *args]
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )


def _run_zc(args: Sequence[str], cwd: Path = REPO_ROOT) -> subprocess.CompletedProcess[str]:
    cmd = [sys.executable, "-B", str(BIN_ZC), *args]
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )


def _assert_zero_adhoc_alloc(path: Path) -> None:
    src = path.read_text(encoding="utf-8")
    stripped = _strip_c_comments(src)
    matches = _ALLOC_RE.findall(stripped)
    if matches:
        raise AssertionError(
            f"Forbidden ad-hoc heap allocation call(s) {matches} found in {path}"
        )


def _assert_no_double_parens_cond(path: Path) -> None:
    """Verify emitted C11 never triggers Clang -Wparentheses-equality (e.g. if ((a == b)))."""
    src = path.read_text(encoding="utf-8")
    stripped = _strip_c_comments(src)
    # Remove string literals so text inside strings cannot trigger false positives
    stripped = re.sub(r'"(?:\\.|[^"\\])*"', '""', stripped)
    n = len(stripped)
    for m in re.finditer(r"\b(?:if|while)\s*\(", stripped):
        outer_open = m.end() - 1
        # Find matching close for outer_open
        depth = 0
        outer_close = -1
        for i in range(outer_open, n):
            ch = stripped[i]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    outer_close = i
                    break
        if outer_close == -1:
            continue
        inner = stripped[outer_open + 1 : outer_close].strip()
        if inner.startswith("(") and inner.endswith(")"):
            # Check whether the leading '(' matches the trailing ')'
            d = 0
            matches_end = True
            for j, ch in enumerate(inner):
                if ch == "(":
                    d += 1
                elif ch == ")":
                    d -= 1
                    if d == 0 and j < len(inner) - 1:
                        matches_end = False
                        break
            if matches_end:
                snippet = stripped[m.start() : min(outer_close + 1, m.start() + 120)]
                raise AssertionError(
                    f"Redundant double-parentheses condition (Clang -Wparentheses-equality risk) "
                    f"in {path}: `{snippet}`"
                )


_STACK_FLAG_CACHE: Dict[Tuple[str, int], str | None] = {}


def _get_cached_stack_usage_flag(cc: str, max_bytes: int) -> str | None:
    key = (cc, max_bytes)
    if key not in _STACK_FLAG_CACHE:
        _STACK_FLAG_CACHE[key] = probe_stack_usage_flag(cc, max_bytes)
    return _STACK_FLAG_CACHE[key]


def _assert_bounded_stack_usage(c_path: Path, max_bytes: int = 32768) -> None:
    """Compile emitted C11 with -Wstack-usage=<N> (GCC) or -Wframe-larger-than=<N> (Clang/llvm-mingw) -Werror."""
    cc = detect_c_compiler("auto")
    stack_flag = _get_cached_stack_usage_flag(cc, max_bytes)
    if stack_flag is None:
        return
    with tempfile.TemporaryDirectory(prefix="zclang_stackchk_") as td:
        obj_path = Path(td) / "check.o"
        cmd = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wno-psabi",
            stack_flag,
            "-UNDEBUG",
            "-I",
            str(REPO_ROOT / "csrc"),
            "-c",
            str(c_path),
            "-o",
            str(obj_path),
        ]
        res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if res.returncode != 0 or res.stderr.strip():
            raise AssertionError(
                f"Stack usage check ({stack_flag}, <= {max_bytes} B) failed for {c_path}:\n{res.stderr}"
            )


def _assert_aara_zero_floats() -> None:
    """Verify zclang/aara_verifier.py uses exact Fraction/int only (zero float literals/calls)."""
    aara_path = REPO_ROOT / "zclang" / "aara_verifier.py"
    tree = ast.parse(aara_path.read_text(encoding="utf-8"), filename=str(aara_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(
                f"Forbidden float literal {node.value!r} at {aara_path}:{node.lineno}"
            )
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(
                f"Forbidden float() call at {aara_path}:{node.lineno}"
            )


def _assert_driver_link_libs() -> None:
    """Verify Windows MinGW/Clang GCC drivers always link -lpthread and -lm."""
    for comp in ("gcc", "clang", "gcc.exe", "clang.exe", "x86_64-w64-mingw32-gcc.exe"):
        got = link_libs_for_compiler(comp)
        if "-lpthread" not in got or "-lm" not in got:
            raise AssertionError(
                f"link_libs_for_compiler({comp!r}) expected -lpthread and -lm, got {got!r}"
            )
    if link_libs_for_compiler("cl.exe") != []:
        raise AssertionError(
            f"link_libs_for_compiler('cl.exe') expected [], got {link_libs_for_compiler('cl.exe')!r}"
        )


def _assert_toolchain_probes() -> None:
    """Unit-test Clang/llvm-mingw stack-flag probing and MSYS2 MinGW UBSan+ASan probing."""
    # 1. Simulated Clang / llvm-mingw: rejects -Wstack-usage=, accepts -Wframe-larger-than=
    seen_clang: List[List[str]] = []

    def _fake_clang(cmd: Sequence[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        _ = kwargs
        c_list = list(cmd)
        seen_clang.append(c_list)
        if any(a.startswith("-Wstack-usage=") for a in c_list):
            return subprocess.CompletedProcess(
                c_list, 1, "", "clang: error: unknown warning option '-Wstack-usage=32768'"
            )
        if any(a.startswith("-Wframe-larger-than=") for a in c_list):
            return subprocess.CompletedProcess(c_list, 0, "", "")
        return subprocess.CompletedProcess(c_list, 1, "", "unsupported")

    got_clang = probe_stack_usage_flag("clang.exe", 32768, runner=_fake_clang)
    if got_clang != "-Wframe-larger-than=32768":
        raise AssertionError(f"Expected -Wframe-larger-than=32768 for Clang, got {got_clang!r}")
    if len(seen_clang) != 2:
        raise AssertionError(f"Expected 2 probe attempts for Clang, got {len(seen_clang)}")

    # 2. Simulated GCC: accepts -Wstack-usage= on first try
    def _fake_gcc(cmd: Sequence[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        _ = kwargs
        c_list = list(cmd)
        if any(a.startswith("-Wstack-usage=") for a in c_list):
            return subprocess.CompletedProcess(c_list, 0, "", "")
        return subprocess.CompletedProcess(c_list, 1, "", "unexpected")

    got_gcc = probe_stack_usage_flag("gcc", 32768, runner=_fake_gcc)
    if got_gcc != "-Wstack-usage=32768":
        raise AssertionError(f"Expected -Wstack-usage=32768 for GCC, got {got_gcc!r}")

    # 3. Simulated toolchain supporting neither
    def _fake_none(cmd: Sequence[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        _ = kwargs
        return subprocess.CompletedProcess(list(cmd), 1, "", "unknown flag")

    if probe_stack_usage_flag("unknown-cc", 32768, runner=_fake_none) is not None:
        raise AssertionError("Expected None when neither stack flag is supported")

    # 4. Simulated MSYS2 MinGW GCC missing libasan/libubsan
    def _fake_mingw_no_asan(cmd: Sequence[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        _ = kwargs
        return subprocess.CompletedProcess(
            list(cmd), 1, "", "ld.exe: cannot find -lasan\nld.exe: cannot find -lubsan"
        )

    if probe_ubasan_supported("x86_64-w64-mingw32-gcc.exe", runner=_fake_mingw_no_asan):
        raise AssertionError("Expected probe_ubasan_supported=False on MSYS2 MinGW without libasan")

    # 5. Simulated Linux GCC/Clang supporting UBSan+ASan
    def _fake_linux_asan(cmd: Sequence[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
        _ = kwargs
        c_list = list(cmd)
        if "-fsanitize=undefined,address" in c_list:
            return subprocess.CompletedProcess(c_list, 0, "", "")
        return subprocess.CompletedProcess(c_list, 1, "", "missing sanitizer flag")

    if not probe_ubasan_supported("gcc", runner=_fake_linux_asan):
        raise AssertionError("Expected probe_ubasan_supported=True when compiler links UBSan+ASan")

    # 6. Real host compiler stack-flag probe sanity check
    host_cc = detect_c_compiler("auto")
    host_flag = _get_cached_stack_usage_flag(host_cc, 32768)
    if host_flag not in ("-Wstack-usage=32768", "-Wframe-larger-than=32768"):
        raise AssertionError(
            f"Expected host compiler `{host_cc}` to support -Wstack-usage=32768 or "
            f"-Wframe-larger-than=32768, got {host_flag!r}"
        )


def _assert_simd_and_march_flags() -> None:
    """Unit tests for v4 `--march` & `--simd` C11 flag generation."""
    cases = (
        ((None, "auto", None), []),
        (("native", "auto", None), ["-march=native"]),
        (("x86-64-v3", "avx2", "x86_64"), ["-march=x86-64-v3", "-mavx2", "-mfma"]),
        ((None, "scalar", None), ["-DZC_RT_FORCE_SCALAR_SIMD"]),
        ((None, "sse2", "x86_64"), ["-msse2"]),
        ((None, "ssse3", "x86_64"), ["-mssse3"]),
        (("armv8-a", "neon", "aarch64"), ["-march=armv8-a"]),
        ((None, "neon", "armv7l"), ["-mfpu=neon"]),
    )
    for (march, simd, arch), exp in cases:
        got = simd_and_march_flags(march, simd, arch=arch)
        if got != exp:
            raise AssertionError(
                f"simd_and_march_flags({march!r}, {simd!r}, arch={arch!r}) = {got!r}, expected {exp!r}"
            )
    for bad_march in ("", "   ", "-evil", "native -O0"):
        try:
            simd_and_march_flags(bad_march, "auto")
        except ZcError:
            pass
        else:
            raise AssertionError(f"Expected ZcError for invalid --march {bad_march!r}")
    try:
        simd_and_march_flags(None, "avx999")
    except ZcError:
        pass
    else:
        raise AssertionError("Expected ZcError for unknown --simd mode")


@dataclass(frozen=True)
class ExampleSpec:
    filename: str
    expected_stdout: Tuple[str, ...]
    required_c_symbols: Tuple[str, ...]


EXAMPLES: Tuple[ExampleSpec, ...] = (
    ExampleSpec(
        filename="01_enum_fbip_shape.zc",
        expected_stdout=(
            "shape_total: 64",
            "fbip_list_sum: 20",
            "shared_orig_sum: 60",
            "shared_mapped_sum: 75",
            "fbip_tree_sum: 38",
        ),
        required_c_symbols=(
            "ZcRegionStack",
            "ZcFbipSlab",
            "zc_rt_fbip_drop_or_reuse",
            "zc_rt_fbip_reuse_write",
            "zc_rt_fbip_inc_rc",
            "ZcAaraPoly",
        ),
    ),
    ExampleSpec(
        filename="02_vararray_coloring.zc",
        expected_stdout=(
            "lifo_sum: 160",
            "bipolar_sum: 439",
            "ring_sum: 220",
            "packed_k3_sum: 333",
        ),
        required_c_symbols=(
            "ZcRegionStack",
            "ZcBipolarStack",
            "ZcRtRingArray",
            "ZcMultiBipolarArena",
            "ZcRtMbLaneArray",
            "ZcAaraPoly",
        ),
    ),
    ExampleSpec(
        filename="03_vm_lane_large.zc",
        expected_stdout=(
            "vm_len: 256",
            "vm_first: 0",
            "vm_mid: 1300",
            "vm_last: 765",
            "vm_sum: 98920",
        ),
        required_c_symbols=(
            "ZcRegionStack",
            "ZcVmGraph",
            "ZcRtVmArray",
            "ZcAaraPoly",
        ),
    ),
    ExampleSpec(
        filename="04_parallel_chan.zc",
        expected_stdout=(
            "par_prod_sum: 100",
            "par_cons_sum: 310",
            "pair_sent_cnt: 3",
            "pair_acc: 6600",
            "nb_empty_ok: 1",
            "nb_val: 84",
        ),
        required_c_symbols=(
            "ZcRegionStack",
            "ZcFjPool",
            "ZcSpscChan",
            "ZcPingPongPool",
            "zc_rt_fj_run_pair",
            "ZcAaraPoly",
        ),
    ),
    ExampleSpec(
        filename="05_aara_extern_c.zc",
        expected_stdout=(
            "aara_dc_16: 112",
            "aara_loop_10: 100",
            "ffi_sum_before: 15",
            "ffi_sum_after: 45",
            "ffi_dot_i32: 300",
        ),
        required_c_symbols=(
            "ZcRegionStack",
            "ZcAaraPoly",
            "zc_logaara_phi",
        ),
    ),
    ExampleSpec(
        filename="06_closures_regions.zc",
        expected_stdout=(
            "hoisted_arr_sum: 70",
            "hoisted_pair_sum: 55",
            "affine_twice: 46",
            "general_closure: 46",
            "linear_closure: 50",
        ),
        required_c_symbols=(
            "ZcRegionStack",
            "ZcCloArena",
            "ZcAaraPoly",
        ),
    ),
    ExampleSpec(
        filename="07_zcrudp_simd_ffi.zc",
        expected_stdout=(
            "ge_counts: 20004",
            "ge_loss_positive: 1",
            "simd_fec_sum: 32384",
            "simd_f32_dot: 272",
            "zcv_bad_magic_status: 4",
            "wire_u16: 4660",
            "wire_u32_ok: 1",
            "wire_i64: -1234567890123",
        ),
        required_c_symbols=(
            "ZcOpaque_GeEstimator",
            "zc_rt_u8x16_tbl",
            "zc_rt_f32x4_fma",
            "zc_rt_write_u32_le_u",
            "zc_rt_read_i64_le_u",
        ),
    ),
    ExampleSpec(
        filename="08_udp_fbip_generics.zc",
        expected_stdout=(
            "v45_udp_val: 1515409719",
            "v45_par_val: 524",
            "v45_time_mono: 1",
        ),
        required_c_symbols=(
            "ZcOpaque_UdpSocket",
            "zc_std_udp_bind_loopback",
            "zc_rt_write_u32_be_u",
            "zc_rt_read_u32_be_u",
            "zc_rt_fj_run_pair",
            "Zc_RES_",
            "ZcAaraPoly",
        ),
    ),
    ExampleSpec(
        filename="09_syntax_tour.zc",
        expected_stdout=(),
        required_c_symbols=(
            "ZcStruct_AutoCompact",
            "ZcStruct_CAbiLayout",
            "ZcStruct_WireHdr",
            "zc_rt_bits_get_u64",
            "zc_rt_bits_set_u64",
            "zc_rt_cmp_lt_su",
            "zc_rt_select_i64",
            "zc_rt_u8x16_select",
            "zc_rt_f32x4_select",
            "ZC_RT_UNLIKELY",
            "ZC_RT_LIKELY",
            "ZcAaraPoly",
        ),
    ),
    ExampleSpec(
        filename="10_comptime_cimport.zc",
        expected_stdout=(),
        required_c_symbols=(
            '#include "zcrudp_fec_ge.h"',
            '#include "zcrudp_pacer_hull.h"',
            "static const",
            "zc_const_GF_EXP",
            "ZcStruct_ZcrudpWireHdr",
            "zc_rt_u8x16_tbl",
            "zc_rt_u8x32_tbl",
            "/* AARA [",
        ),
    ),
    ExampleSpec(
        filename="11_soa_simd_magic_div.zc",
        expected_stdout=(),
        required_c_symbols=(
            "_Alignas(128) float x[4128u]",
            "zc_rt_f32x8_fma",
            "fmaf(",
            "ZcMultiBipolarArena",
            "ZcRtMbLaneArray",
            "zc_rt_magic_div_u32_typed",
            "zc_rt_magic_mod_u32_typed",
            "zc_rt_u32x8_div_const",
            "ZcAaraPoly",
        ),
    ),
)

GATE2_POS_REGRESSION_SOURCE = """
extern "C" {
    fn zc_ffi_print_i64(label: cstr, val: i64);
}

struct Pair {
    x: i64,
    y: i64,
}

enum MultiTree {
    MLeaf(i64),
    MNode(MultiTree, MultiTree, i64, i64),
}

enum FiveList {
    FNil,
    FCons(i64, i64, i64, i64, i64, FiveList),
}

enum PatList {
    PNil,
    PCons(i64, PatList),
}

fn multitree_fbip(own t: MultiTree) -> MultiTree {
    match t {
        MultiTree::MLeaf(v) => MultiTree::MLeaf(v + 1),
        MultiTree::MNode(l, r, a, b) => {
            let own nl: MultiTree = multitree_fbip(l);
            let own nr: MultiTree = multitree_fbip(r);
            MultiTree::MNode(nr, nl, a + 10, b + 20)
        },
    }
}

fn multitree_sum(own t: MultiTree) -> i64 {
    match t {
        MultiTree::MLeaf(v) => v,
        MultiTree::MNode(l, r, a, b) => multitree_sum(l) + multitree_sum(r) + a + b,
    }
}

fn fivelist_fbip(own xs: FiveList) -> FiveList {
    match xs {
        FiveList::FNil => FiveList::FNil,
        FiveList::FCons(a, b, c, d, e, tail) => {
            let own nt: FiveList = fivelist_fbip(tail);
            FiveList::FCons(a + 1, b + 2, c + 3, d + 4, e + 5, nt)
        },
    }
}

fn fivelist_sum(own xs: FiveList) -> i64 {
    match xs {
        FiveList::FNil => 0,
        FiveList::FCons(a, b, c, d, e, tail) => a + b + c + d + e + fivelist_sum(tail),
    }
}

fn nested_pat_score(shared xs: PatList) -> i64 {
    match xs {
        PatList::PNil => 0,
        PatList::PCons(0, _) => 100,
        PatList::PCons(h, PatList::PNil) => h,
        PatList::PCons(h, PatList::PCons(h2, _)) => h * 10 + h2,
    }
}

fn read_arr_sum(arr: VarArray<i64>) -> i64 {
    let mut s: i64 = 0;
    let n: i64 = len(arr);
    for i in 0..n {
        s = s + arr[i];
    }
    s
}

fn make_if(flag: bool) -> VarArray<i64> {
    if flag {
        let mut a: VarArray<i64> = vararray<i64>(2);
        push(a, 11);
        push(a, 22);
        a
    } else {
        let mut b: VarArray<i64> = vararray<i64>(2);
        push(b, 33);
        push(b, 44);
        b
    }
}

fn alloc_2000(n: i64) -> i64 {
    let mut big: VarArray<i64> = vararray<i64>(2000);
    push(big, n);
    push(big, n + 1);
    big[0] + big[1]
}

fn depth_rec(d: i64) -> i64 {
    if d <= 0 {
        return 1;
    };
    let tmp: VarArray<i64> = vararray<i64>[d, 2];
    tmp[0] + depth_rec(d - 1)
}

fn test_bipolar_pop_coloring() -> i64 {
    #[storage(bipolar)]
    let mut b1: VarArray<i64> = vararray<i64>(4);
    #[storage(bipolar)]
    let mut b2: VarArray<i64> = vararray<i64>(4);
    push(b1, 10);
    push(b1, 20);
    push(b2, 30);
    let p: i64 = pop(b1);
    let s1: i64 = b1[0] + p;
    push(b2, 40);
    let s2: i64 = b2[0] + b2[1];
    s1 + s2
}

fn test_vm_loop_80() -> i64 {
    let mut acc: i64 = 0;
    for i in 0..80 {
        #[storage(vm)]
        let mut v: VarArray<i64> = vararray<i64>(4);
        push(v, i);
        acc = acc + v[0];
    }
    acc
}

fn main() -> i64 {
    let own mt: MultiTree = MultiTree::MNode(
        MultiTree::MLeaf(1),
        MultiTree::MLeaf(2),
        3,
        4
    );
    let own mt2: MultiTree = multitree_fbip(mt);
    let mt_sum: i64 = multitree_sum(mt2);

    let own fl: FiveList = FiveList::FCons(1, 2, 3, 4, 5, FiveList::FNil);
    let own fl2: FiveList = fivelist_fbip(fl);
    let fl_sum: i64 = fivelist_sum(fl2);

    let shared p0: PatList = PatList::PNil;
    let shared p1: PatList = PatList::PCons(0, PatList::PCons(9, PatList::PNil));
    let shared p2: PatList = PatList::PCons(7, PatList::PNil);
    let shared p3: PatList = PatList::PCons(3, PatList::PCons(4, PatList::PNil));
    let pat_sum: i64 = nested_pat_score(p0) + nested_pat_score(p1) + nested_pat_score(p2) + nested_pat_score(p3);

    // Non-LIFO VarArrays across fn params & tuple shared in parallel
    #[storage(bipolar)]
    let b_in: VarArray<i64> = vararray<i64>[1, 2];
    #[storage(packed)]
    let p_in: VarArray<i64> = vararray<i64>[3, 4];
    #[storage(ring)]
    let r_in: VarArray<i64> = vararray<i64>[5, 6];
    #[storage(vm)]
    let v_in: VarArray<i64> = vararray<i64>[7, 8];

    let param_sum: i64 = read_arr_sum(b_in) + read_arr_sum(p_in) + read_arr_sum(r_in) + read_arr_sum(v_in);

    #[storage(bipolar)]
    let l1: VarArray<i64> = vararray<i64>[1, 2];
    #[storage(packed)]
    let p2: VarArray<i64> = vararray<i64>[3, 4];
    let (par_l, par_r): (i64, i64) = parallel(
        { l1[0] + p2[1] },
        { l1[1] + p2[0] },
        (l1, p2)
    );

    // if/else DPS hoisting
    let if_t: VarArray<i64> = make_if(true);
    let if_f: VarArray<i64> = make_if(false);
    let if_sum: i64 = if_t[0] + if_t[1] + if_f[0] + if_f[1];

    // struct Pair constructor inside VarArray<Pair>
    let mut pairs: VarArray<Pair> = vararray<Pair>(2);
    push(pairs, Pair(1, 2));
    push(pairs, Pair(5, 6));
    let p_a: Pair = pairs[0];
    let p_b: Pair = pairs[1];
    let pair_sum: i64 = p_a.x + p_a.y + p_b.x + p_b.y;

    let big2000: i64 = alloc_2000(10);
    let rec20: i64 = depth_rec(20);
    let bip_pop_sum: i64 = test_bipolar_pop_coloring();
    let vm80_sum: i64 = test_vm_loop_80();

    // MPSC chan<(i64, i64)>(2, 8)
    let mch: chan<(i64, i64)> = chan<(i64, i64)>(2, 8);
    let (msent, msum): (i64, i64) = parallel(
        {
            send(mch, 0, (10, 1));
            send(mch, 1, (20, 2));
            2
        },
        {
            let mut acc: i64 = 0;
            for i in 0..2 {
                match recv(mch) {
                    Some(pr) => { acc = acc + pr.0 + pr.1; },
                    None => { acc = acc - 1000; },
                };
            }
            acc
        },
        ()
    );

    // ClosureExpr early return
    let clo_early: fn(i64) -> i64 = |x: i64| -> i64 {
        if x > 0 {
            return x * 10;
        };
        -1
    };
    let clo_val: i64 = clo_early(4) + clo_early(0);

    zc_ffi_print_i64("g2_mt_sum", mt_sum);
    zc_ffi_print_i64("g2_fl_sum", fl_sum);
    zc_ffi_print_i64("g2_pat_sum", pat_sum);
    zc_ffi_print_i64("g2_param_sum", param_sum);
    zc_ffi_print_i64("g2_par_sum", par_l + par_r);
    zc_ffi_print_i64("g2_if_sum", if_sum);
    zc_ffi_print_i64("g2_pair_sum", pair_sum);
    zc_ffi_print_i64("g2_big2000", big2000);
    zc_ffi_print_i64("g2_rec20", rec20);
    zc_ffi_print_i64("g2_bip_pop", bip_pop_sum);
    zc_ffi_print_i64("g2_vm80", vm80_sum);
    zc_ffi_print_i64("g2_mpsc", msent * 100 + msum);
    zc_ffi_print_i64("g2_clo_early", clo_val);

    if mt_sum != 42 { return 1; };
    if fl_sum != 30 { return 2; };
    if pat_sum != 141 { return 3; };
    if param_sum != 36 { return 4; };
    if par_l + par_r != 10 { return 5; };
    if if_sum != 110 { return 6; };
    if pair_sum != 14 { return 7; };
    if big2000 != 21 { return 8; };
    if rec20 != 211 { return 9; };
    if bip_pop_sum != 100 { return 10; };
    if vm80_sum != 3160 { return 11; };
    if msent != 2 || msum != 33 { return 12; };
    if clo_val != 39 { return 13; };
    0
}
"""

GATE2_EXPECTED_STDOUT: Tuple[str, ...] = (
    "g2_mt_sum: 42",
    "g2_fl_sum: 30",
    "g2_pat_sum: 141",
    "g2_param_sum: 36",
    "g2_par_sum: 10",
    "g2_if_sum: 110",
    "g2_pair_sum: 14",
    "g2_big2000: 21",
    "g2_rec20: 211",
    "g2_bip_pop: 100",
    "g2_vm80: 3160",
    "g2_mpsc: 233",
    "g2_clo_early: 39",
)

V2_PERF_AND_TYPES_SOURCE = """
extern "C" {
    fn zc_ffi_print_i64(label: cstr, val: i64);
}

fn test_primitives() -> i64 {
    let a: u8 = 0xF0u8;
    let b: u8 = 0b0000_1111u8;
    let c: u8 = (a | b) ^ 0x55u8;
    let d: u8 = (~0x0Fu8) & 0xFFu8;
    let x16: u16 = (1u16 << 8) | 0x2Au16;
    let x32: u32 = (0x12340000u32 >> 16) + 10u32;
    let y32: i32 = -50i32 + 120i32;
    let fa: f32 = 1.5f32;
    let fb: f32 = 2.5f32;
    let fc: f32 = (fa + fb) * 2.0f32;
    let da: f64 = 1e2f64 / 4.0f64 - 0.5f64;
    let d_int: i64 = (da * 2.0f64) as i64;
    (c as i64) + (d as i64) + (x16 as i64) + (x32 as i64) + (y32 as i64) + (fc as i64) + d_int
}

fn make_quad(k: i32) -> [i32; 4] {
    [k, k + 1i32, k + 2i32, k + 3i32]
}

fn xor_fixed(shared mut dst: [u8; 1024], shared src: [u8; 1024], shared lut: [u8; 256]) -> i64 {
    for i in 0..1024 {
        let b: i64 = src[i] as i64;
        dst[i] = dst[i] ^ lut[b];
    }
    dst.len() + len(src) + lut.len()
}

fn test_large_4096() -> i64 {
    let mut big: [u8; 4096] = [0 as u8; 4096];
    for i in 0..4096 {
        big[i] = (i & 15) as u8;
    }
    let mut s: i64 = 0;
    for i in 0..4096 {
        s = s + big[i] as i64;
    }
    s
}

fn add_into_va(shared mut dst: VarArray<u8>, shared src: VarArray<u8>, n: i64) -> i64 {
    for i in 0..n {
        dst[i] = (dst[i] + src[i]) as u8;
    }
    let mut s: i64 = 0;
    for i in 0..n {
        s = s + dst[i] as i64;
    }
    s
}

fn sum_i32_va(shared xs: VarArray<i32>) -> i64 {
    let n: i64 = xs.len();
    let mut s: i64 = 0;
    for i in 0..n {
        s = s + xs[i] as i64;
    }
    s
}

fn sum_f32_va(shared xs: VarArray<f32>) -> i64 {
    let n: i64 = xs.len();
    let mut s: f32 = 0.0f32;
    for i in 0..n {
        s = s + xs[i];
    }
    s as i64
}

fn test_edge_loops() -> i64 {
    let mut arr: VarArray<u8> = vararray<u8>(4);
    push(arr, 10u8);
    push(arr, 20u8);
    push(arr, 30u8);
    push(arr, 40u8);

    let mut acc: i64 = 0;
    // Empty loop with lo > hi > len must never trap
    for i in 10..5 {
        acc = acc + arr[i] as i64;
    }
    // Conditionally guarded loop with hi > len must never trap
    for i in 0..20 {
        if i < len(arr) {
            acc = acc + arr[i] as i64;
        };
    }
    // Offset affine index arr[i + 2]
    for i in 0..2 {
        acc = acc + arr[i + 2] as i64;
    }
    // Bitmask lookup tbl[i & 15]
    let tbl: [u16; 16] = [7u16; 16];
    for i in 0..32 {
        acc = acc + tbl[i & 15] as i64;
    }
    // Wrapped RING buffer in hoisted-candidate loop must fall back safely
    #[storage(ring)]
    let mut q: VarArray<u8> = vararray<u8>(4);
    push(q, 1u8);
    push(q, 2u8);
    push(q, 3u8);
    push(q, 4u8);
    let _p0: u8 = pop(q);
    let _p1: u8 = pop(q);
    push(q, 5u8);
    push(q, 6u8);
    for i in 0..4 {
        acc = acc + q[i] as i64;
    }
    acc
}

fn main() -> i64 {
    let prim: i64 = test_primitives();

    let q4: [i32; 4] = make_quad(10i32);
    let quad_sum: i64 = (q4[0] + q4[1] + q4[2] + q4[3]) as i64;

    let mut fdst: [u8; 1024] = [0 as u8; 1024];
    let mut fsrc: [u8; 1024] = [0 as u8; 1024];
    let mut flut: [u8; 256] = [0 as u8; 256];
    for i in 0..256 {
        flut[i] = (i ^ 0x5A) as u8;
    }
    for i in 0..1024 {
        fdst[i] = (i & 255) as u8;
        fsrc[i] = ((i * 3) & 255) as u8;
    }
    let flens: i64 = xor_fixed(fdst, fsrc, flut);
    let mut fxor_chk: i64 = 0;
    for i in 0..1024 {
        fxor_chk = fxor_chk + fdst[i] as i64;
    }

    let big4096: i64 = test_large_4096();

    let mut va: VarArray<u8> = vararray<u8>(16);
    let mut vb: VarArray<u8> = vararray<u8>(16);
    for i in 0..16 {
        push(va, i as u8);
        push(vb, 1u8);
    }
    let va_disjoint: i64 = add_into_va(va, vb, 16);
    let va_aliased: i64 = add_into_va(va, va, 16);

    let mut vi32: VarArray<i32> = vararray<i32>(4);
    push(vi32, 10i32);
    push(vi32, -3i32);
    push(vi32, 25i32);
    push(vi32, 8i32);
    let i32_sum: i64 = sum_i32_va(vi32);

    let mut vf32: VarArray<f32> = vararray<f32>(4);
    push(vf32, 1.25f32);
    push(vf32, 2.75f32);
    push(vf32, 3.5f32);
    push(vf32, 4.5f32);
    let f32_sum: i64 = sum_f32_va(vf32);

    let edge_sum: i64 = test_edge_loops();

    let p_arr: [u8; 16] = [3u8; 16];
    let (pl, pr): (i64, i64) = parallel(
        {
            let mut s: i64 = 0;
            for i in 0..8 {
                s = s + p_arr[i] as i64;
            }
            s
        },
        {
            let mut s: i64 = 0;
            for i in 8..16 {
                s = s + p_arr[i] as i64;
            }
            s
        },
        p_arr
    );
    let par_arr_sum: i64 = pl + pr;

    zc_ffi_print_i64("v2_prim", prim);
    zc_ffi_print_i64("v2_quad", quad_sum);
    zc_ffi_print_i64("v2_flens", flens);
    zc_ffi_print_i64("v2_big4096", big4096);
    zc_ffi_print_i64("v2_va_disjoint", va_disjoint);
    zc_ffi_print_i64("v2_va_aliased", va_aliased);
    zc_ffi_print_i64("v2_i32_sum", i32_sum);
    zc_ffi_print_i64("v2_f32_sum", f32_sum);
    zc_ffi_print_i64("v2_edge_sum", edge_sum);
    zc_ffi_print_i64("v2_par_arr", par_arr_sum);

    if prim != 5505 { return 1; };
    if quad_sum != 46 { return 2; };
    if flens != 2304 { return 3; };
    if fxor_chk <= 0 { return 4; };
    if big4096 != 30720 { return 5; };
    if va_disjoint != 136 { return 6; };
    if va_aliased != 272 { return 7; };
    if i32_sum != 40 { return 8; };
    if f32_sum != 12 { return 9; };
    if edge_sum != 412 { return 10; };
    if par_arr_sum != 48 { return 11; };
    0
}
"""

V2_EXPECTED_STDOUT: Tuple[str, ...] = (
    "v2_prim: 5505",
    "v2_quad: 46",
    "v2_flens: 2304",
    "v2_big4096: 30720",
    "v2_va_disjoint: 136",
    "v2_va_aliased: 272",
    "v2_i32_sum: 40",
    "v2_f32_sum: 12",
    "v2_edge_sum: 412",
    "v2_par_arr: 48",
)

V2_HARDENING_REGRESSION_SOURCE = r"""
extern "C" {
    fn zc_ffi_print_i64(label: cstr, val: i64);
}

fn make_u8_arr() -> VarArray<u8> {
    let mut v: VarArray<u8> = vararray<u8>(16);
    push(v, 7u8);
    push(v, 8u8);
    push(v, 9u8);
    v
}

fn sum_u8_view(shared a: VarArray<u8>) -> i64 {
    let mut s: i64 = 0;
    for i in 0..a.len() {
        s = s + (a[i] as i64);
    }
    s
}

fn par_sum_shared(shared a: VarArray<u8>) -> i64 {
    let (x, y) = parallel({ a[0] as i64 }, { a[1] as i64 }, a);
    x + y
}

fn par_one_branch(shared a: VarArray<u8>) -> i64 {
    let (x, y) = parallel({ a[0] as i64 }, { 42 }, ());
    x + y
}

fn clo_capture_shared(shared a: VarArray<u8>) -> i64 {
    let f = |i: i64| -> i64 { a[i] as i64 };
    f(0) + f(1)
}

fn add_shift_aliased(mut dst: [i64; 8], src: [i64; 8]) {
    for i in 1..8 {
        dst[i] = src[i] + dst[i - 1];
    }
}

fn dead_overflow_hoist(shared a: VarArray<i64>, big: i64, n: i64) -> i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        if i < 0 {
            s = s + a[i + big];
        };
    }
    s
}

fn rec_large_fixed(n: i64) -> i64 {
    let mut buf: [u8; 4096] = [1u8; 4096];
    buf[0] = (n & 255) as u8;
    if n <= 0 {
        buf[0] as i64
    } else {
        (buf[0] as i64) + rec_large_fixed(n - 1)
    }
}

fn sum_big_temp(a: [u8; 40960], n: i64) -> i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s = s + (a[i] as i64);
    }
    s
}

fn main() -> i64 {
    // 1. Array shadowing inside hoisted for loops (fixed + VarArray)
    let af: [i64; 4] = [1, 2, 3, 4];
    let mut sf: i64 = 0;
    for i in 0..4 {
        sf = sf + af[i];
        {
            let af: [i64; 2] = [100, 200];
            sf = sf + af[0];
        };
    }
    let mut av: VarArray<i64> = vararray<i64>(4);
    push(av, 1); push(av, 2); push(av, 3); push(av, 4);
    let mut sv: i64 = 0;
    for i in 0..4 {
        sv = sv + av[i];
        {
            let mut av: VarArray<i64> = vararray<i64>(2);
            push(av, 100);
            sv = sv + av[0];
        };
    }

    // 2. View-only fn called with ZcRtAnyArray returned from fn
    let ret_va: VarArray<u8> = make_u8_arr();
    let v_ret: i64 = sum_u8_view(ret_va);

    // 3. Shared VarArray param in parallel (shared & single-branch) and closure
    let mut v8: VarArray<u8> = vararray<u8>(8);
    push(v8, 10u8);
    push(v8, 20u8);
    let p_both: i64 = par_sum_shared(v8);
    let p_one: i64 = par_one_branch(v8);
    let c_cap: i64 = clo_capture_shared(v8);

    // 4. Aliased [T; N] param call (must compile with -Werror=restrict and compute prefix sum)
    let mut pref: [i64; 8] = [1, 1, 1, 1, 1, 1, 1, 1];
    add_shift_aliased(pref, pref);

    // 5. Overflow-safe dynamic hoist guard on dead branch (UBSan clean)
    let mut big: i64 = 9223372036854775800;
    for k in 0..7 { big = big + 1; }
    let ovf_res: i64 = dead_overflow_hoist(av, big, 2);

    // 6. Large [u8; 4096] in parallel, deep recursion, and large temporary call arg (stack <= 32 KB)
    let (pl, pr) = parallel(
        { let mut b: [u8; 4096] = [1u8; 4096]; b[0] as i64 },
        { let mut b: [u8; 4096] = [2u8; 4096]; b[0] as i64 },
        ()
    );
    let rec20: i64 = rec_large_fixed(20);
    let mut n10: i64 = 0;
    for k in 0..10 { n10 = n10 + 1; }
    let big_tmp: i64 = sum_big_temp([3u8; 40960], n10);

    zc_ffi_print_i64("h_shadow_fixed", sf);
    zc_ffi_print_i64("h_shadow_va", sv);
    zc_ffi_print_i64("h_view_ret", v_ret);
    zc_ffi_print_i64("h_par_clo", p_both + p_one + c_cap);
    zc_ffi_print_i64("h_aliased_pref", pref[7]);
    zc_ffi_print_i64("h_ovf_dead", ovf_res);
    zc_ffi_print_i64("h_large_par_rec_tmp", (pl + pr) + rec20 + big_tmp);

    if sf != 410 { return 1; };
    if sv != 410 { return 2; };
    if v_ret != 24 { return 3; };
    if p_both + p_one + c_cap != 112 { return 4; };
    if pref[7] != 8 { return 5; };
    if ovf_res != 0 { return 6; };
    if (pl + pr) + rec20 + big_tmp != 243 { return 7; };
    0
}
"""

V2_HARDENING_EXPECTED_STDOUT: Tuple[str, ...] = (
    "h_shadow_fixed: 410",
    "h_shadow_va: 410",
    "h_view_ret: 24",
    "h_par_clo: 112",
    "h_aliased_pref: 8",
    "h_ovf_dead: 0",
    "h_large_par_rec_tmp: 243",
)

OOB_TRAP_CASES: Tuple[Tuple[str, str], ...] = (
    (
        "oob_vararray_hoisted_for",
        """
fn main() -> i64 {
    let mut a: VarArray<u8> = vararray<u8>(4);
    push(a, 1u8);
    push(a, 2u8);
    push(a, 3u8);
    push(a, 4u8);
    let mut s: i64 = 0;
    for i in 0..10 {
        s = s + a[i] as i64;
    }
    s
}
""",
    ),
    (
        "oob_fixed_array_upper",
        """
fn read_at(shared a: [u8; 4], idx: i64) -> i64 {
    a[idx] as i64
}
fn main() -> i64 {
    let a: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    read_at(a, 4)
}
""",
    ),
    (
        "oob_fixed_array_negative",
        """
fn read_at(shared a: [u8; 4], idx: i64) -> i64 {
    a[idx] as i64
}
fn main() -> i64 {
    let a: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    read_at(a, -1)
}
""",
    ),
    (
        "oob_vararray_view_upper",
        """
fn sum_n(shared a: VarArray<i32>, n: i64) -> i64 {
    let mut s: i64 = 0;
    for i in 0..n {
        s = s + a[i] as i64;
    }
    s
}
fn main() -> i64 {
    let mut a: VarArray<i32> = vararray<i32>(3);
    push(a, 1i32);
    push(a, 2i32);
    push(a, 3i32);
    sum_n(a, 5)
}
""",
    ),
    (
        "oob_shadow_let_mut_hoist",
        """
fn main() -> i64 {
    let j: i64 = 0;
    let a: [i64; 4] = [10, 20, 30, 40];
    let mut s: i64 = 0;
    for i in 0..2 {
        let mut j: i64 = 100;
        s = s + a[j];
    }
    s
}
""",
    ),
    (
        "oob_shadow_loop_var_hoist",
        """
fn main() -> i64 {
    let a: [i64; 4] = [10, 20, 30, 40];
    let mut s: i64 = 0;
    for i in 0..4 {
        let mut i: i64 = 100;
        s = s + a[i];
    }
    s
}
""",
    ),
    (
        "oob_match_shadow_hoist",
        """
fn get_opt(x: i64) -> Option<i64> { Some(x + 100) }
fn main() -> i64 {
    let k: i64 = 0;
    let a: [i64; 4] = [10, 20, 30, 40];
    let mut s: i64 = 0;
    for i in 0..2 {
        let opt: Option<i64> = get_opt(i);
        match opt {
            Some(k) => { s = s + a[k]; },
            None => {},
        };
    }
    s
}
""",
    ),
    (
        "oob_u32_wrap_vararray_hoist",
        """
fn main() -> i64 {
    let mut a: VarArray<i64> = vararray<i64>(10);
    for k in 0..10 { push(a, k); }
    let mut s: i64 = 0;
    for i in 0u32..4u32 {
        let idx: i64 = ((i - 1u32) as i64) + 1;
        s = s + a[idx];
    }
    s
}
""",
    ),
    (
        "oob_u8x16_load_fixed_edge",
        """
fn main() -> i64 {
    let buf: [u8; 16] = [1u8; 16];
    let v: u8x16 = u8x16_load(buf, 1);
    let mut out: [u8; 16] = [0u8; 16];
    u8x16_store(out, 0, v);
    out[0] as i64
}
""",
    ),
    (
        "oob_u8x16_store_hoisted_for",
        """
fn main() -> i64 {
    let mut va: VarArray<u8> = vararray<u8>(64);
    for _i in 0..64 { push(va, 0u8); }
    let z: u8x16 = u8x16_splat(7u8);
    for k in 0..5 {
        u8x16_store(va, k * 16, z);
    }
    va[0] as i64
}
""",
    ),
    (
        "oob_read_u32_le_edge",
        """
fn main() -> i64 {
    let buf: [u8; 16] = [0u8; 16];
    read_u32_le(buf, 13) as i64
}
""",
    ),
    (
        "oob_write_i64_le_negative",
        """
fn main() -> i64 {
    let mut buf: [u8; 16] = [0u8; 16];
    write_i64_le(buf, -1, 42);
    buf[0] as i64
}
""",
    ),
    (
        "oob_2d_nested_loop_hoist",
        """
fn fill_2d(shared mut a: VarArray<i64>, rows: i64, cols: i64) {
    for r in 0..rows {
        for c in 0..cols {
            a[r * cols + c] = r * cols + c;
        }
    }
}
fn main() -> i64 {
    let mut a: VarArray<i64> = vararray<i64>(16);
    for _i in 0..16 { push(a, 0); }
    fill_2d(a, 4, 5);
    a[0]
}
""",
    ),
    (
        "oob_vararray_64bit_read_trunc",
        """
fn main() -> i64 {
    let mut v: VarArray<i32> = vararray<i32>(4);
    push(v, 42i32);
    let idx: i64 = 4294967296;
    v[idx] as i64
}
""",
    ),
    (
        "oob_vararray_64bit_store_trunc",
        """
fn main() -> i64 {
    let mut v: VarArray<i32> = vararray<i32>(4);
    push(v, 42i32);
    let idx: i64 = 4294967296;
    v[idx] = 99i32;
    v[0] as i64
}
""",
    ),
    (
        "oob_2d_stride_overflow_nonview",
        """
fn sum_2d_nv(arr: VarArray<i32>, rows: i64, cols: i64, stride: i64) -> i32 {
    let mut s: i32 = 0i32;
    for r in 0..rows {
        for c in 0..cols {
            s = s + arr[r * stride + c];
        }
    }
    s
}
fn main() -> i64 {
    let mut v: VarArray<i32> = vararray<i32>(4);
    push(v, 1i32);
    let big: i64 = 4294967296;
    sum_2d_nv(v, 4, 1, big) as i64
}
""",
    ),
    # --- ZcLang v3.5 adversarial OOB traps ---
    (
        "oob_v35_slice_off_plus_len",
        """
fn main() -> i64 {
    let buf: [u8; 16] = [1u8; 16];
    let s: Slice<u8> = slice(buf, 12u32, 5u32);
    s.len()
}
""",
    ),
    (
        "oob_v35_slice_negative_off",
        """
fn main() -> i64 {
    let buf: [u8; 16] = [1u8; 16];
    let off: i64 = -1;
    let s: Slice<u8> = slice(buf, off, 4);
    s.len()
}
""",
    ),
    (
        "oob_v35_slice_negative_len",
        """
fn main() -> i64 {
    let buf: [u8; 16] = [1u8; 16];
    let n: i64 = -1;
    let s: Slice<u8> = slice(buf, 0, n);
    s.len()
}
""",
    ),
    (
        "oob_v35_slice_u64_overflow",
        """
fn main() -> i64 {
    let buf: [u8; 16] = [1u8; 16];
    let big_off: u64 = 18446744073709551615u64;
    let s: Slice<u8> = slice(buf, big_off, 2u64);
    s.len()
}
""",
    ),
    (
        "oob_v35_mut_slice_subslice_oob",
        """
fn main() -> i64 {
    let mut buf: [u8; 32] = [0u8; 32];
    let m1: MutSlice<u8> = mut_slice(buf, 8u32, 8u32);
    let m2: MutSlice<u8> = mut_slice(m1, 4u32, 5u32);
    m2.len()
}
""",
    ),
    (
        "oob_v35_empty_slice_index",
        """
fn main() -> i64 {
    let buf: [u8; 16] = [7u8; 16];
    let empty: Slice<u8> = slice(buf, 16u32, 0u32);
    empty[0u32] as i64
}
""",
    ),
    (
        "oob_v35_mutated_pos_after_if_guard",
        """
fn bad(s: Slice<u8>, init: u32) -> i64 {
    let mut pos: u32 = init;
    if pos < (s.len() as u32) {
        pos = pos + 1u32;
        return s[pos] as i64;
    };
    0
}
fn main() -> i64 {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    bad(buf, 3u32)
}
""",
    ),
    (
        "oob_v35_mutated_pos_in_while_before_access",
        """
fn bad(s: Slice<u8>) -> i64 {
    let mut pos: u32 = 0u32;
    let mut acc: i64 = 0;
    while pos < (s.len() as u32) {
        pos = pos + 1u32;
        acc = acc + (s[pos] as i64);
    }
    acc
}
fn main() -> i64 {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    bad(buf)
}
""",
    ),
    (
        "oob_v35_signed_negative_pos_in_if_guard",
        """
fn bad(s: Slice<u8>, pos: i64) -> i64 {
    if pos < s.len() {
        return s[pos] as i64;
    };
    0
}
fn main() -> i64 {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    bad(buf, -1)
}
""",
    ),
    (
        "oob_v35_u32_add_wrap_vs_i64_index",
        """
fn bad(s: Slice<u8>, base: u32, off: u32) -> i64 {
    if base + off < (s.len() as u32) {
        return s[(base as i64) + (off as i64)] as i64;
    };
    0
}
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    bad(buf, 4294967295u32, 2u32)
}
""",
    ),
    (
        "oob_v35_additive_margin_too_small",
        """
fn bad(s: Slice<u8>, base: i64, sym: u8) -> i64 {
    if base >= 0 && base <= s.len() - 100 {
        return s[base + (sym as i64)] as i64;
    };
    0
}
fn main() -> i64 {
    let buf: [u8; 128] = [1u8; 128];
    bad(buf, 10, 200u8)
}
""",
    ),
    (
        "oob_v35_mask_ge_len",
        """
fn bad(a: [u8; 16], idx: u32) -> i64 {
    a[idx & 16u32] as i64
}
fn main() -> i64 {
    let a: [u8; 16] = [1u8; 16];
    bad(a, 16u32)
}
""",
    ),
    (
        "oob_v35_signed_negative_mask",
        """
fn bad(a: [u8; 16], idx: i64) -> i64 {
    a[idx & -1] as i64
}
fn main() -> i64 {
    let a: [u8; 16] = [1u8; 16];
    bad(a, 16)
}
""",
    ),
    (
        "oob_v35_shrunk_vararray_after_guard",
        """
fn main() -> i64 {
    let mut va: VarArray<u8> = vararray<u8>(8);
    push(va, 10u8);
    push(va, 20u8);
    let pos: u32 = 1u32;
    if pos < (va.len() as u32) {
        let _d: u8 = pop(va);
        return va[pos] as i64;
    };
    0
}
""",
    ),
    (
        "oob_v35_reassigned_slice_after_guard",
        """
fn main() -> i64 {
    let a: [u8; 8] = [1u8; 8];
    let b: [u8; 2] = [2u8; 2];
    let mut s: Slice<u8> = a;
    let pos: u32 = 5u32;
    if pos < (s.len() as u32) {
        s = b;
        return s[pos] as i64;
    };
    0
}
""",
    ),
    (
        "oob_v35_cond_rhs_shrink_slice",
        """
fn main() -> i64 {
    let buf: [u8; 8] = [10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8];
    let mut s: Slice<u8> = slice(buf, 0u32, 8u32);
    let pos: u32 = 5u32;
    if pos < (s.len() as u32) && { s = slice(buf, 0u32, 1u32); true } {
        return s[pos] as i64;
    };
    0
}
""",
    ),
    (
        "oob_v35_for_loop_shrink_slice",
        """
fn main() -> i64 {
    let buf: [u8; 8] = [10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8];
    let mut s: Slice<u8> = slice(buf, 0u32, 8u32);
    let mut acc: i64 = 0;
    for i in 0..s.len() {
        acc = acc + (s[i] as i64);
        s = slice(s, 0u32, 1u32);
    }
    acc
}
""",
    ),
    (
        "oob_v4_u8x32_load_edge",
        """
fn main() -> i64 {
    let buf: [u8; 32] = [1u8; 32];
    let v: u8x32 = u8x32_load(buf, 1);
    let mut out: [u8; 32] = [0u8; 32];
    u8x32_store(out, 0, v);
    out[0] as i64
}
""",
    ),
    (
        "oob_v4_u8x32_store_hoisted",
        """
fn bad(mut out: [u8; 64], n: i64) -> i64 {
    let v: u8x32 = u8x32_splat(7u8);
    for blk in 0..n {
        u8x32_store(out, blk * 32, v);
    }
    out[0] as i64
}
fn main() -> i64 {
    let mut out: [u8; 64] = [0u8; 64];
    bad(out, 3)
}
""",
    ),
    (
        "oob_v4_f32x8_load_edge",
        """
fn main() -> i64 {
    let buf: [f32; 8] = [1.0f32; 8];
    let v: f32x8 = f32x8_load(buf, 1);
    f32x8_hsum(v) as i64
}
""",
    ),
    (
        "oob_v4_read_u64_be_edge",
        """
fn main() -> i64 {
    let buf: [u8; 8] = [0u8; 8];
    read_u64_be(buf, 1) as i64
}
""",
    ),
    (
        "oob_v4_write_i64_be_negative",
        """
fn bad(mut buf: [u8; 16], off: i64) -> i64 {
    write_i64_be(buf, off, 42);
    buf[0] as i64
}
fn main() -> i64 {
    let mut buf: [u8; 16] = [0u8; 16];
    bad(buf, -1)
}
""",
    ),
    (
        "oob_v4_subslice_a_gt_b",
        """
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    let s: Slice<u8> = buf[5..3];
    s.len()
}
""",
    ),
    (
        "oob_v4_subslice_a_negative",
        """
fn bad(buf: [u8; 8], a: i64) -> i64 {
    let s: Slice<u8> = buf[a..4];
    s.len()
}
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    bad(buf, -1)
}
""",
    ),
    (
        "oob_v4_subslice_b_negative",
        """
fn bad(buf: [u8; 8], b: i64) -> i64 {
    let s: Slice<u8> = buf[0..b];
    s.len()
}
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    bad(buf, -1)
}
""",
    ),
    (
        "oob_v4_subslice_both_negative",
        """
fn bad(buf: [u8; 8], a: i64, b: i64) -> i64 {
    let s: Slice<u8> = buf[a..b];
    s.len()
}
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    bad(buf, -4, -1)
}
""",
    ),
    (
        "oob_v4_subslice_b_gt_len",
        """
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    let s: Slice<u8> = buf[2..9];
    s.len()
}
""",
    ),
    (
        "oob_v4_bce_post_increment_if_trap",
        """
fn bad(arr: MutSlice<u8>, n: i64) -> i64 {
    let mut rev_len: i64 = 0;
    for i in 0..n {
        if rev_len < arr.len() {
            arr[rev_len] = (i & 255) as u8;
            rev_len = rev_len + 1;
            let x: u8 = arr[rev_len];
            if x == 255u8 { return 1; };
        };
    }
    rev_len
}
fn main() -> i64 {
    let mut buf: [u8; 4] = [0u8; 4];
    bad(mut buf[0..4], 4)
}
""",
    ),
    (
        "oob_v4_bce_post_increment_while_trap",
        """
fn bad(arr: MutSlice<u8>) -> i64 {
    let mut rev_len: i64 = 0;
    while rev_len < arr.len() {
        rev_len = rev_len + 1;
        arr[rev_len] = 1u8;
    }
    rev_len
}
fn main() -> i64 {
    let mut buf: [u8; 4] = [0u8; 4];
    bad(mut buf[0..4])
}
""",
    ),
    (
        "oob_v4_bce_affine_off_by_one",
        """
fn bad(table: [u8; 1023], a: u8, b: i64) -> i64 {
    if b >= 0 && b < 4 {
        return table[(a as i64) * 4 + b] as i64;
    };
    0
}
fn main() -> i64 {
    let t: [u8; 1023] = [1u8; 1023];
    bad(t, 255u8, 3)
}
""",
    ),
    (
        "oob_v4_bce_mutated_base_trap",
        """
fn bad(arr: Slice<u8>, mut base: i64) -> i64 {
    if base >= 0 && base + 4 <= arr.len() {
        base = base + 10;
        return arr[base + 0] as i64;
    };
    0
}
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    bad(buf[0..8], 0)
}
""",
    ),
    (
        "oob_v4_bce_u32_wrap_base_plus_k_trap",
        """
fn bad(arr: Slice<u8>, base: u32) -> i64 {
    if base + 4u32 <= (arr.len() as u32) {
        return arr[base + 0u32] as i64;
    };
    0
}
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    bad(buf[0..8], 4294967294u32)
}
""",
    ),
    (
        "oob_v45_compound_assign_slice",
        """
fn bump(mut s: MutSlice<u8>, idx: i64) {
    s[idx] += 1u8;
}
fn main() -> i64 {
    let mut buf = [0u8; 4];
    bump(mut buf[0..4], 4);
    0
}
""",
    ),
    (
        "oob_v45_generic_const_n_oob",
        """
fn bad_read<const N: usize>(a: [i64; N]) -> i64 {
    a[N]
}
fn main() -> i64 {
    let arr = [1i64, 2, 3, 4];
    bad_read(arr)
}
""",
    ),
    (
        "oob_v45_break_continue_bce_post_inc_trap",
        """
fn bad(a: Slice<u8>) -> i64 {
    let mut i = 0;
    let mut acc = 0;
    while i < a.len() {
        i += 1;
        if i == 1 {
            continue;
        }
        acc += a[i] as i64;
    }
    acc
}
fn main() -> i64 {
    let b = [1u8, 2, 3, 4];
    bad(b[0..4])
}
""",
    ),
    (
        "oob_v45_u8_compound_overflow_bce_trap",
        """
fn bad() -> u8 {
    let arr = [42u8; 10];
    let mut x: u8 = 250u8;
    x += 10u8;
    let idx: i64 = (x as i64) - 258;
    arr[idx]
}
fn main() -> i64 {
    bad() as i64
}
""",
    ),
    (
        "oob_zc10_u7_into_64",
        """
fn read_u7(arr: u32[64], idx: u7) -> u32 {
    arr[idx]
}
fn main() -> i32 {
    a := [7u32; 64]
    i32(read_u7(a, 64u7))
}
""",
    ),
    (
        "oob_zc10_u6_into_63",
        """
fn read_u6_63(arr: u32[63], idx: u6) -> u32 {
    arr[idx]
}
fn main() -> i32 {
    a := [7u32; 63]
    i32(read_u6_63(a, 63u6))
}
""",
    ),
    (
        "oob_zc10_signed_i6_negative",
        """
fn read_i6(arr: u32[64], idx: i6) -> u32 {
    arr[idx]
}
fn main() -> i32 {
    a := [7u32; 64]
    i32(read_i6(a, -1i6))
}
""",
    ),
    (
        "oob_zc10_null_coalesce_guard_soundness",
        """
fn bad_nc(idx_in: i64) -> u32 {
    arr: u32[4] := [10u32, 20u32, 30u32, 40u32]
    idx := idx_in
    o: ?i32 := Some(1i32)
    _ := o ?? { idx = 0; 0i32 }
    arr[idx]
}
fn main() -> i32 {
    i32(bad_nc(5))
}
""",
    ),
    (
        "oob_zc10_chained_cmp_guard_soundness",
        """
fn bad_cc(idx_in: i64) -> u32 {
    arr: u32[4] := [10u32, 20u32, 30u32, 40u32]
    idx := idx_in
    _ := 10 <= 5 < { idx = 0; 20 }
    arr[idx]
}
fn main() -> i32 {
    i32(bad_cc(5))
}
""",
    ),
)

V3_FEATURES_SOURCE = """
opaque GeSession;

extern "C" {
    fn zc_ffi_print_i64(label: cstr, val: i64);
    fn zc_ffi_ge_open(decay_shift: u8) -> GeSession;
    fn zc_ffi_ge_close(ge: GeSession);
    fn zc_ffi_ge_ingest_ackvec_bytes(ge: GeSession, buf: ptr<u8>, len: i64) -> i32;
    fn zc_ffi_gf256_nibble_luts(coeff: u8, lo_lut16: ptr<u8>, hi_lut16: ptr<u8>);
    fn zc_ffi_zcv_validate_bytes(buf: ptr<u8>, len: i64) -> i32;
}

struct V3FieldBufs { hdr: [u8; 48], lo: [u8; 16], hi: [u8; 16] }

// Pure leaf function (must NOT receive ZcRtEnv *zc_env)
fn pure_leaf_2d_sum(shared mut dst: VarArray<i32>, shared src: VarArray<i32>, rows: i64, cols: i64) -> i64 {
    for r in 0..rows {
        for c in 0..cols {
            let idx: i64 = r * cols + c;
            dst[idx] = src[idx] * 2 + 1;
        }
    }
    let mut s: i64 = 0;
    for i in 0..(rows * cols) {
        s = s + (dst[i] as i64);
    }
    s
}

// Recursive function allocating >= 16384 B [i32; 4096] off-stack with strict-aliasing-safe uint8_t* + memcpy
// AND capturing it in `parallel(...)`!
fn touch_large_fixed(mut buf: [i32; 4096], idx: i64, v: i32) -> i32 {
    buf[idx] = v;
    buf[idx]
}

fn rec_large_i32_fixed(n: i64) -> i64 {
    if n <= 0 {
        return 0;
    };
    let mut big: [i32; 4096] = [0i32; 4096];
    let got: i32 = touch_large_fixed(big, 4095, (n * 11) as i32);
    let (p0, p1): (i32, i32) = parallel(big[0], big[4095], ());
    ((got + p0 + p1 - got) as i64) + rec_large_i32_fixed(n - 1)
}

// Aliasing call soundness test: same array passed to both params (direct, transitive, and with pure leaf call)
fn alias_shift_i32(mut dst: [i32; 8], src: [i32; 8]) {
    for i in 0..7 {
        dst[i] = src[i + 1] + 10;
    }
}

fn leaf_read_i32(x: [i32; 8], k: i64) -> i32 {
    x[k]
}

fn aliased_call_used(mut a: [i32; 8], mut c: [i32; 8]) -> i32 {
    let mut s: i32 = 0i32;
    for i in 0..8 {
        s = s + leaf_read_i32(a, i);
        c[i] = a[i] + 1i32;
    }
    s
}

// `own` FixedArray param (without `mut`) supports write_*_le, *_store, as_mut_bytes_ptr without mutating immutable caller
fn fill_own_buf(own buf: [u8; 64]) -> [u8; 64] {
    write_u32_le(buf, 0, 0x01020304u32);
    u8x16_store(buf, 16, u8x16_splat(7u8));
    buf
}

// SIMD u8x16 + i32x4 + u32x4 + f32x4 comprehensive pass on VarArray<T>
fn simd_va_all(
    shared mut ub: VarArray<u8>,
    shared mut ib: VarArray<i32>,
    shared mut u32b: VarArray<u32>,
    shared mut fb: VarArray<f32>
) -> i64 {
    // u8x16: splat, add, xor, and, or, shr4, tbl (including >=16 zeroing!)
    let lut_arr: [u8; 16] = [10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8, 18u8, 19u8, 20u8, 21u8, 22u8, 23u8, 24u8, 25u8];
    let lut: u8x16 = u8x16_load(lut_arr, 0);
    let raw: u8x16 = u8x16_load(ub, 0);
    let m0f: u8x16 = u8x16_splat(0x0fu8);
    let lo: u8x16 = u8x16_tbl(lut, u8x16_and(raw, m0f));
    let hi: u8x16 = u8x16_tbl(lut, u8x16_shr4(raw));
    let oob_tbl: u8x16 = u8x16_tbl(lut, u8x16_splat(20u8));
    let combined: u8x16 = u8x16_or(u8x16_add(lo, oob_tbl), u8x16_xor(hi, hi));
    u8x16_store(ub, 0, combined);

    // i32x4: load, splat, mul, add, sub, store, hsum
    let vi: i32x4 = i32x4_load(ib, 0);
    let vr: i32x4 = i32x4_sub(i32x4_add(i32x4_mul(vi, i32x4_splat(3i32)), i32x4_splat(5i32)), i32x4_splat(1i32));
    i32x4_store(ib, 0, vr);
    let isum: i32 = i32x4_hsum(vr);

    // u32x4: load, splat, xor, and, add, store, hsum
    let vu: u32x4 = u32x4_load(u32b, 0);
    let vur: u32x4 = u32x4_add(u32x4_and(u32x4_xor(vu, u32x4_splat(0xffu32)), u32x4_splat(0x0fu32)), u32x4_splat(1u32));
    u32x4_store(u32b, 0, vur);
    let usum: u32 = u32x4_hsum(vur);

    // f32x4: load, splat, mul, add, sub, fma, store, hsum
    let vf: f32x4 = f32x4_load(fb, 0);
    let vfr: f32x4 = f32x4_sub(
        f32x4_add(f32x4_fma(vf, f32x4_splat(2.0f32), f32x4_splat(1.0f32)), f32x4_mul(vf, f32x4_splat(0.5f32))),
        f32x4_splat(1.0f32)
    );
    f32x4_store(fb, 0, vfr);
    let fsum: f32 = f32x4_hsum(vfr);

    (ub[0] as i64) + (ub[15] as i64) + (isum as i64) + (usum as i64) + (fsum as i64)
}

fn main() -> i64 {
    // 1. 2D dynamic nested-loop hoisting in pure leaf function
    let mut s2d: VarArray<i32> = vararray<i32>(12);
    let mut d2d: VarArray<i32> = vararray<i32>(12);
    for i in 0..12 {
        push(s2d, i as i32);
        push(d2d, 0i32);
    }
    let sum2d: i64 = pure_leaf_2d_sum(d2d, s2d, 3, 4);
    zc_ffi_print_i64("v3_2d_sum", sum2d);

    // 2. >= 16384 B non-static recursive fixed array (strict-aliasing safe uint8_t* + memcpy)
    let r_big: i64 = rec_large_i32_fixed(2);
    zc_ffi_print_i64("v3_rec_big", r_big);

    // 3. Aliasing call soundness
    let mut ax: [i32; 8] = [1i32, 2i32, 3i32, 4i32, 5i32, 6i32, 7i32, 8i32];
    alias_shift_i32(ax, ax);
    zc_ffi_print_i64("v3_alias0", ax[0] as i64);
    zc_ffi_print_i64("v3_alias6", ax[6] as i64);

    // 4. All 4 SIMD types on VarArray
    let mut ub: VarArray<u8> = vararray<u8>(16);
    for i in 0..16 { push(ub, i as u8); }
    let mut ib: VarArray<i32> = vararray<i32>(4);
    for i in 0..4 { push(ib, (i + 1) as i32); }
    let mut u32b: VarArray<u32> = vararray<u32>(4);
    for i in 0..4 { push(u32b, (i + 1) as u32); }
    let mut fb: VarArray<f32> = vararray<f32>(4);
    for i in 0..4 { push(fb, ((i + 1) * 2) as f32); }
    let simd_tot: i64 = simd_va_all(ub, ib, u32b, fb);
    zc_ffi_print_i64("v3_simd_tot", simd_tot);

    // 5. Wire I/O on wrapped RING VarArray<u8> + opaque FFI with VarArray<u8> as_bytes_ptr
    #[storage(ring)]
    let mut rb: VarArray<u8> = vararray<u8>(16);
    for i in 0..12 { push(rb, i as u8); }
    for _k in 0..8 { let _d: u8 = pop(rb); }
    for i in 12..20 { push(rb, i as u8); }
    write_u32_le(rb, 6, 0x04030201u32);
    let rring: u32 = read_u32_le(rb, 6);
    zc_ffi_print_i64("v3_ring_wire", rring as i64);

    let mut va_ack: VarArray<u8> = vararray<u8>(8);
    for _i in 0..8 { push(va_ack, 0u8); }
    write_u16_le(va_ack, 0, 0x8201u16);
    write_u32_le(va_ack, 4, 0x0000820au32);
    let ge: GeSession = zc_ffi_ge_open(3u8);
    let ge_c: i32 = zc_ffi_ge_ingest_ackvec_bytes(ge, as_bytes_ptr(va_ack), len(va_ack));
    zc_ffi_ge_close(ge);
    zc_ffi_print_i64("v3_va_ffi_ge", ge_c as i64);

    // 6. Struct field as_bytes_ptr/as_mut_bytes_ptr, aliased call_used restrict safety, and `own` FixedArray param
    let mut fb2: V3FieldBufs = V3FieldBufs([0u8; 48], [0u8; 16], [0u8; 16]);
    zc_ffi_gf256_nibble_luts(7u8, as_mut_bytes_ptr(fb2.lo), as_mut_bytes_ptr(fb2.hi));
    let fst: i32 = zc_ffi_zcv_validate_bytes(as_bytes_ptr(fb2.hdr), 48);
    zc_ffi_print_i64("v3_field_ffi", (fst as i64) * 100 + (fb2.lo[1] as i64));

    let mut cu_arr: [i32; 8] = [1i32; 8];
    let cu_s: i32 = aliased_call_used(cu_arr, cu_arr);
    zc_ffi_print_i64("v3_call_alias", (cu_s as i64) * 10 + (cu_arr[0] as i64));

    let orig_own: [u8; 64] = [0u8; 64];
    let out_own: [u8; 64] = fill_own_buf(orig_own);
    zc_ffi_print_i64("v3_own_ok", if read_u32_le(orig_own, 0) == 0u32 && read_u32_le(out_own, 0) == 0x01020304u32 && out_own[16] == 7u8 { 1 } else { 0 });

    0
}
"""

V3_EXPECTED_STDOUT = (
    "v3_2d_sum: 144",
    "v3_rec_big: 33",
    "v3_alias0: 12",
    "v3_alias6: 18",
    # ub[0]=10, ub[15]=25 -> 35; isum=3*(1+2+3+4)+16=46; usum=(14+1)+(13+1)+(12+1)+(11+1)=54; fsum=2.5*(2+4+6+8)=50 -> 185
    "v3_simd_tot: 185",
    "v3_ring_wire: 67305985",
    "v3_va_ffi_ge: 10002",
    "v3_field_ffi: 407",
    "v3_call_alias: 82",
    "v3_own_ok: 1",
)

V35_FEATURES_SOURCE = """
extern "C" {
    fn zc_ffi_print_i64(label: cstr, val: i64);
    fn zc_ffi_gf256_nibble_luts(coeff: u8, lo_lut16: ptr<u8>, hi_lut16: ptr<u8>);
    fn zc_ffi_zcv_validate_bytes(buf: const *u8, len: i64) -> i32;
    fn zc_ffi_sum_i64(arr: ptr<i64>, len: i64) -> i64;
}

struct PaddedRec {
    tag: u8,
    val: i64,
    lanes: [u16; 4],
}

fn slice_struct_sum_copy(src: Slice<PaddedRec>, dst: MutSlice<PaddedRec>) -> i64 {
    let mut acc: i64 = 0;
    for i in 0..src.len() {
        let r: PaddedRec = src[i];
        acc = acc + r.val + (r.tag as i64) + (r.lanes[2u8] as i64);
        dst[i] = PaddedRec(r.tag + 1u8, r.val + 10, r.lanes);
    }
    acc
}

fn split_head_tuple(s: Slice<u8>) -> (Slice<u8>, i64) {
    (s, s.len())
}

fn maybe_head_opt(s: Slice<u8>) -> Option<Slice<u8>> {
    if s.len() > 0 { Some(s) } else { None }
}

fn bump_mut_slice(s: MutSlice<u8>) -> MutSlice<u8> {
    s[0u8] = s[0u8] + 1u8;
    s
}

fn reassign_restrict_param(mut a: MutSlice<u8>, b: MutSlice<u8>) -> i64 {
    a = bump_mut_slice(a);
    (a[0u8] as i64) + (b[0u8] as i64)
}

fn touch_same_lit_slice(a: Slice<u8>, b: Slice<u8>) -> i64 {
    (a[0u8] as i64) + (b[0u8] as i64)
}

fn copy_cond_alias(a: MutSlice<u8>, b: MutSlice<u8>) -> i64 {
    let mut i: i64 = 0;
    while i < 4 {
        a[i] = b[i] + 1u8;
        i = i + 1;
    }
    a[0u8] as i64
}

fn fixed_plus_local_slice_overlap() -> i64 {
    let mut buf: [u8; 64] = [0u8; 64];
    buf[0u8] = 1u8;
    let s: Slice<u8> = slice(buf, 0u32, 32u32);
    for i in 0..32 {
        buf[i + 1] = s[i] + 1u8;
    }
    buf[32u8] as i64
}

// 1. Polymorphic unboxed Slice<u8> / MutSlice<u8> (accepts [u8; 132], [u8; 256], VarArray<u8>, mut_slice/slice)
fn pack_frame_8b(dst: MutSlice<u8>, src: Slice<u8>) -> i64 {
    if dst.len() >= 8 && src.len() >= 8 {
        for i in 0u8..8u8 {
            dst[i] = src[i] ^ 0x5au8;
        }
        return dst.len() + src.len() + (dst[0u8] as i64);
    };
    -1
}

fn sum_slice_u8(s: Slice<u8>, lo: u32, hi: u32) -> i64 {
    let mut acc: i64 = 0;
    for i in lo..hi {
        acc = acc + (s[i] as i64);
    }
    acc
}

fn slice_wire_simd_ffi(dst: MutSlice<u8>, src: Slice<u8>, fdst: MutSlice<f32>, fsrc: Slice<f32>, si64: Slice<i64>) -> i64 {
    write_u16_le(dst, 0u8, 0x1234u16);
    write_u32_le(dst, 4u16, 0x01020304u32);
    write_i64_le(dst, 8u32, -123456);
    let r16: u16 = read_u16_le(dst, 0u32);
    let r32: u32 = read_u32_le(dst, 4u8);
    let r64: i64 = read_i64_le(dst, 8u16);

    let v: u8x16 = u8x16_load(src, 0u8);
    u8x16_store(dst, 16u16, u8x16_add(v, u8x16_splat(1u8)));

    let fv: f32x4 = f32x4_load(fsrc, 0u32);
    f32x4_store(fdst, 0u8, f32x4_add(fv, f32x4_splat(2.0f32)));
    let fsum: f32 = f32x4_hsum(f32x4_load(fdst, 0u16));

    let lo_ms: MutSlice<u8> = mut_slice(dst, 32u32, 16u32);
    let hi_ms: MutSlice<u8> = mut_slice(dst, 48u32, 16u32);
    zc_ffi_gf256_nibble_luts(7u8, as_mut_bytes_ptr(lo_ms), as_mut_bytes_ptr(hi_ms));
    let st: i32 = zc_ffi_zcv_validate_bytes(as_bytes_ptr(src), src.len());
    let s64: i64 = zc_ffi_sum_i64(as_ptr(si64), len(si64));

    (r16 as i64) + ((r32 & 0xffu32) as i64) + (r64 + 123456) + (dst[16u8] as i64) + (fsum as i64) + (lo_ms[1u8] as i64) + (st as i64) + s64
}

// 2. Dedicated BCE functions (emitted C11 MUST have 0 zc_rt_check_idx calls inside these bodies!)
fn bce_u8_lut(dst: MutSlice<u8>, src: Slice<u8>, lut: [u8; 256]) -> u64 {
    let n: i64 = if dst.len() < src.len() { dst.len() } else { src.len() };
    let mut acc: u64 = 0u64;
    for i in 0..n {
        let v: u8 = lut[src[i]];
        dst[i] = dst[i] ^ v;
        acc = acc + (dst[i] as u64);
    }
    acc
}

fn bce_mask_ring(ring: [u32; 256], seed: u32, steps: i64) -> u64 {
    let mut acc: u64 = 0u64;
    let mut idx: u32 = seed;
    for _k in 0..steps {
        let v: u32 = ring[idx & 255u32];
        acc = acc + (v as u64);
        idx = idx + 13u32;
    }
    acc
}

fn bce_guard_if_u32(s: Slice<u8>, pos: u32) -> u8 {
    if pos < (s.len() as u32) { s[pos] } else { 0u8 }
}

fn bce_guard_if_u32_cast(s: Slice<u8>, pos: u32) -> u8 {
    if (pos as i64) < s.len() { s[pos] } else { 0u8 }
}

fn bce_guard_while_u32(encoded: Slice<u8>) -> u64 {
    let mut pos: u32 = 0u32;
    let mut acc: u64 = 0u64;
    while pos < (encoded.len() as u32) {
        let b: u8 = encoded[pos];
        acc = (acc * 31u64) + (b as u64);
        pos = pos + 1u32;
    }
    acc
}

fn bce_guard_while_i64(encoded: Slice<u8>) -> u64 {
    let mut pos: i64 = 0;
    let mut acc: u64 = 0u64;
    while pos < encoded.len() {
        let b: u8 = encoded[pos];
        acc = (acc * 31u64) + (b as u64);
        pos = pos + 1;
    }
    acc
}

fn bce_guard_signed_pos(s: Slice<u8>, pos: i64) -> u8 {
    if pos >= 0 && pos < s.len() { s[pos] } else { 0u8 }
}

fn bce_guard_additive(mut out: [u8; 256], cum: Slice<u16>, base: i64, sym: u8) -> u64 {
    for k in 0..8 {
        out[17 + k] = (k as u8) + sym;
    }
    let mut acc: u64 = out[17] as u64;
    if base >= 0 && base <= cum.len() - 256 {
        acc = acc + (cum[base + (sym as i64)] as u64);
    };
    if base >= 0 && base < 1000000 && base + (sym as i64) < cum.len() {
        acc = acc + (cum[base + (sym as i64)] as u64);
    };
    acc
}

fn main() -> i64 {
    let mut b132: [u8; 132] = [0u8; 132];
    let mut b256: [u8; 256] = [0u8; 256];
    for i in 0u16..132u16 {
        b132[i] = (i & 255u16) as u8;
    }
    for i in 0u32..256u32 {
        b256[i] = ((i * 3u32) & 255u32) as u8;
    }

    // Polymorphic Slice/MutSlice on [u8; 132], [u8; 256], sub-slices, MutSlice->Slice reborrow
    let mut out132: [u8; 132] = [0u8; 132];
    let mut out256: [u8; 256] = [0u8; 256];
    let r_132: i64 = pack_frame_8b(out132, b132);
    let r_256: i64 = pack_frame_8b(out256, b256);
    let ms_sub: MutSlice<u8> = mut_slice(out256, 16u32, 16u32);
    let s_sub: Slice<u8> = slice(b132, 8u32, 16u32);
    let ms_sub2: MutSlice<u8> = mut_slice(ms_sub, 4u32, 8u32);
    let s_sub2: Slice<u8> = slice(s_sub, 2u32, 8u32);
    let r_sub: i64 = pack_frame_8b(ms_sub2, s_sub2);
    // Reborrow MutSlice<u8> as immutable Slice<u8>
    let reborrow_sum: i64 = sum_slice_u8(ms_sub2, 0u32, 8u32);
    // Empty slice at end boundary
    let empty_s: Slice<u8> = slice(b132, 132u32, 0u32);
    zc_ffi_print_i64("v35_pack", r_132 + r_256 + r_sub + reborrow_sum + empty_s.len());

    // Contiguous VarArray<u8>: LIFO, BIPOLAR, VM_LANE passed to Slice/MutSlice
    let mut va_lifo: VarArray<u8> = vararray<u8>(16);
    for i in 0u8..16u8 { push(va_lifo, i); }
    let mut va_out: VarArray<u8> = vararray<u8>(16);
    for _i in 0u8..16u8 { push(va_out, 0u8); }
    let r_va_lifo: i64 = pack_frame_8b(va_out, va_lifo);

    #[storage(bipolar)]
    let mut va_bip_a: VarArray<u8> = vararray<u8>(16);
    #[storage(bipolar)]
    let mut va_bip_b: VarArray<u8> = vararray<u8>(16);
    for i in 0u8..16u8 { push(va_bip_a, i + 1u8); push(va_bip_b, 0u8); }
    let r_va_bip: i64 = pack_frame_8b(va_bip_b, va_bip_a);

    #[storage(vm)]
    let mut va_vm: VarArray<u8> = vararray<u8>(16);
    for i in 0u8..16u8 { push(va_vm, i + 2u8); }
    let r_va_vm: i64 = pack_frame_8b(mut_slice(out132, 32u32, 8u32), slice(va_vm, 0u32, 8u32));
    zc_ffi_print_i64("v35_va_slices", r_va_lifo + r_va_bip + r_va_vm);

    // Wire I/O + SIMD + FFI on Slice/MutSlice
    let mut wdst: [u8; 64] = [0u8; 64];
    let mut wsrc: [u8; 48] = [0u8; 48];
    for i in 0u8..48u8 { wsrc[i] = i + 5u8; }
    let mut fdst: [f32; 4] = [0.0f32; 4];
    let fsrc: [f32; 4] = [1.0f32, 2.0f32, 3.0f32, 4.0f32];
    let a64: [i64; 4] = [10, 20, 30, 40];
    let r_wsf: i64 = slice_wire_simd_ffi(wdst, wsrc, fdst, fsrc, a64);
    zc_ffi_print_i64("v35_wsf", r_wsf);

    // Parallel with immutable Slice<u8> in shared
    let ro_sl: Slice<u8> = slice(b132, 0u32, 64u32);
    let (pa, pb): (i64, i64) = parallel(
        sum_slice_u8(ro_sl, 0u32, 32u32),
        sum_slice_u8(ro_sl, 32u32, 64u32),
        ro_sl
    );
    zc_ffi_print_i64("v35_par_slice", pa + pb);

    // BCE kernels: u8 LUT, bitmask ring, guard-if/while, guard-additive
    let mut lut: [u8; 256] = [0u8; 256];
    for k in 0u16..256u16 { lut[k] = ((k * 7u16 + 3u16) & 255u16) as u8; }
    let mut bce_dst: [u8; 32] = [0u8; 32];
    let bce_src: Slice<u8> = slice(b132, 0u32, 32u32);
    let r_lut: u64 = bce_u8_lut(bce_dst, bce_src, lut);

    let mut ring: [u32; 256] = [0u32; 256];
    for k in 0u16..256u16 { ring[k] = (k as u32) + 1u32; }
    let r_ring: u64 = bce_mask_ring(ring, 5u32, 16);

    let r_gif: i64 = (bce_guard_if_u32(bce_src, 10u32) as i64)
        + (bce_guard_if_u32(bce_src, 99u32) as i64)
        + (bce_guard_if_u32_cast(bce_src, 11u32) as i64)
        + (bce_guard_signed_pos(bce_src, 12) as i64)
        + (bce_guard_signed_pos(bce_src, -1) as i64);

    let enc: [u8; 6] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8];
    let r_wh1: u64 = bce_guard_while_u32(enc);
    let r_wh2: u64 = bce_guard_while_i64(enc);

    let mut out256_b: [u8; 256] = [0u8; 256];
    let mut cum: [u16; 512] = [0u16; 512];
    for k in 0u16..512u16 { cum[k] = k + 10u16; }
    let r_add: u64 = bce_guard_additive(out256_b, cum, 100, 7u8);

    zc_ffi_print_i64("v35_bce_lut", r_lut as i64);
    zc_ffi_print_i64("v35_bce_ring", r_ring as i64);
    zc_ffi_print_i64("v35_bce_gif", r_gif);
    zc_ffi_print_i64("v35_bce_wh_eq", if r_wh1 == r_wh2 && r_wh1 > 0u64 { r_wh1 as i64 } else { -1 });
    zc_ffi_print_i64("v35_bce_add", r_add as i64);

    // Hardening regressions: padded struct slices, tuple/Option Slice returns, single-eval mut param,
    // non-restrict aliasing with literal/conditional slices, and local FixedArray+Slice overlap
    let rec_src: [PaddedRec; 2] = [
        PaddedRec(1u8, 100, [1u16, 2u16, 3u16, 4u16]),
        PaddedRec(2u8, 200, [5u16, 6u16, 7u16, 8u16]),
    ];
    let mut rec_dst: [PaddedRec; 2] = [PaddedRec(0u8, 0, [0u16; 4]); 2];
    let r_rec: i64 = slice_struct_sum_copy(rec_src, rec_dst);
    let rec_sub: Slice<PaddedRec> = slice(rec_dst, 1u32, 1u32);
    let (h_sl, h_n): (Slice<u8>, i64) = split_head_tuple(enc);
    let opt_v: i64 = match maybe_head_opt(enc) {
        Some(hs) => hs[0u8] as i64,
        None => -1,
    };
    let mut rx: [u8; 4] = [1u8; 4];
    let mut ry: [u8; 4] = [2u8; 4];
    let r_single: i64 = reassign_restrict_param(rx, ry);
    let lit_sl: Slice<u8> = slice([7u8; 8], 0u32, 4u32);
    let r_lit: i64 = touch_same_lit_slice(lit_sl, lit_sl);
    let mut ca1: [u8; 8] = [1u8; 8];
    let mut ca2: [u8; 8] = [2u8; 8];
    let mut ca3: [u8; 8] = [2u8; 8];
    let mut ca_s: MutSlice<u8> = ca1;
    if ca1[0u8] == 1u8 {
        ca_s = ca2;
    };
    let r_ca: i64 = copy_cond_alias(ca_s, ca3);
    let r_ov: i64 = fixed_plus_local_slice_overlap();
    // 313 + 210 + 1 + 6 + 1 + 4 + 14 + 3 + 33 = 585
    zc_ffi_print_i64(
        "v35_hardening",
        r_rec + rec_sub[0u8].val + (h_sl[0u8] as i64) + h_n + opt_v + r_single + r_lit + r_ca + r_ov
    );

    0
}
"""

# Arithmetic verification of V35_EXPECTED_STDOUT:
# - r_132: 132 + 132 + (0 ^ 0x5a = 90) = 354
# - r_256: 256 + 256 + (0 ^ 0x5a = 90) = 602
# - s_sub2 = b132[10..18] = [10..17], ms_sub2 = [10^90, 11^90, ..., 17^90]
#   10^90=80, 11^90=81, 12^90=86, 13^90=87, 14^90=84, 15^90=85, 16^90=74, 17^90=75
#   r_sub = 8 + 8 + 80 = 96; reborrow_sum = 80+81+86+87+84+85+74+75 = 652
#   v35_pack = 354 + 602 + 96 + 652 + 0 = 1704
# - r_va_lifo: 16 + 16 + (0 ^ 90) = 122
# - r_va_bip: 16 + 16 + (1 ^ 90 = 91) = 123
# - r_va_vm: 8 + 8 + (2 ^ 90 = 88) = 104
#   v35_va_slices = 122 + 123 + 104 = 349
# - v35_wsf: 0x1234(4660) + 4 + 0 + (5+1=6) + (3+4+5+6=18) + 7 + 4 + (10+20+30+40=100) = 4799
# - v35_par_slice: sum(0..63) = 63*64/2 = 2016
# - v35_bce_lut: sum(((i*7+3)&255) for i in 0..32) = sum(3+7i for i=0..31) = 32*3 + 7*31*32/2 = 96 + 3472 = 3568
# - v35_bce_ring: sum(((5+13*k)&255)+1 for k in 0..16) = sum(6+13k for k=0..15) = 16*6 + 13*15*16/2 = 96 + 1560 = 1656
# - v35_bce_gif: 10 + 0 + 11 + 12 + 0 = 33
# - v35_bce_wh_eq: ((((1*31+2)*31+3)*31+4)*31+5)*31+6 = 30569571
# - v35_bce_add: 7 + (107+10) + (107+10) = 241
V35_EXPECTED_STDOUT = (
    "v35_pack: 1704",
    "v35_va_slices: 349",
    "v35_wsf: 4799",
    "v35_par_slice: 2016",
    "v35_bce_lut: 3568",
    "v35_bce_ring: 1656",
    "v35_bce_gif: 33",
    "v35_bce_wh_eq: 30569571",
    "v35_bce_add: 241",
    "v35_hardening: 585",
)

# Multi-file diamond import test: main.zc -> {codec.zc, fec.zc} -> common.zc
V35_IMPORT_FILES: Dict[str, str] = {
    "common/types.zc": """
opaque GeHandle;

extern "C" {
    fn zc_ffi_print_i64(label: cstr, val: i64);
    fn zc_ffi_ge_open(decay_shift: u8) -> GeHandle;
    fn zc_ffi_ge_close(ge: GeHandle);
}

struct FrameHdr {
    seq: u32,
    tag: u8,
}

enum Mode {
    Fast,
    Safe(i64),
}

fn xor_checksum(s: Slice<u8>) -> i64 {
    let mut acc: i64 = 0;
    for i in 0..s.len() {
        acc = acc + (s[i] as i64);
    }
    acc
}
""",
    "codec/enc.zc": """
import "../common/types.zc";

fn encode_frame(dst: MutSlice<u8>, hdr: FrameHdr, mode: Mode) -> i64 {
    write_u32_le(dst, 0u32, hdr.seq);
    dst[4u32] = hdr.tag;
    let bonus: i64 = match mode {
        Mode::Fast => 10,
        Mode::Safe(k) => k,
    };
    xor_checksum(slice(dst, 0u32, 5u32)) + bonus
}
""",
    "fec/xor_fec.zc": """
import "../common/types.zc";

fn apply_fec_xor(dst: MutSlice<u8>, src: Slice<u8>) -> i64 {
    let n: i64 = if dst.len() < src.len() { dst.len() } else { src.len() };
    for i in 0..n {
        dst[i] = dst[i] ^ src[i];
    }
    xor_checksum(dst)
}
""",
    "main.zc": """
import "codec/enc.zc";
import "fec/xor_fec.zc";
import "common/types.zc";

fn main() -> i64 {
    let mut a: [u8; 8] = [0u8; 8];
    let mut b: [u8; 8] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8];
    let h: FrameHdr = FrameHdr(0x00000102u32, 9u8);
    let r1: i64 = encode_frame(a, h, Mode::Safe(20));
    let r2: i64 = apply_fec_xor(b, a);
    let ge: GeHandle = zc_ffi_ge_open(2u8);
    zc_ffi_ge_close(ge);
    zc_ffi_print_i64("imp_enc", r1);
    zc_ffi_print_i64("imp_fec", r2);
    0
}
""",
}

# a = [2, 1, 0, 0, 9, 0, 0, 0] -> sum(0..5) = 12, + 20 = 32
# b ^ a = [1^2=3, 2^1=3, 3, 4, 5^9=12, 6, 7, 8] -> sum = 46
V35_IMPORT_EXPECTED_STDOUT = (
    "imp_enc: 32",
    "imp_fec: 46",
)

V4_FEATURES_SOURCE = """
extern "C" {
    fn zc_ffi_print_i64(label: cstr, val: i64);
    fn zc_ffi_sum_i64(arr: ptr<i64>, len: i64) -> i64;
    fn zc_ffi_ptr_mod32(p: ptr<void>) -> i64;
    fn zc_ffi_gf256_nibble_luts(coeff: u8, lo_lut16: ptr<u8>, hi_lut16: ptr<u8>);
}

// 1. 32-byte alignment check on LIFO & Bipolar (left & right) after cap=1 and cap=132 u8 allocations
fn test_v4_align32() -> i64 {
    // Strictly nested (laminar) lifetimes -> storage-colored as LIFO!
    let mut l_u1: VarArray<u8> = vararray<u8>(1);
    push(l_u1, 7u8);
    let mut l_u132: VarArray<u8> = vararray<u8>(132);
    for i in 0..132 { push(l_u132, (i & 255) as u8); }
    let mut l_i64: VarArray<i64> = vararray<i64>(8);
    for i in 1..9 { push(l_i64, i); }
    let mut l_f32: VarArray<f32> = vararray<f32>(8);
    for i in 0..8 { push(l_f32, (i + 1) as f32); }

    let mf: i64 = zc_ffi_ptr_mod32(as_ptr(l_f32));
    let _kf: f32 = l_f32[0];
    let mi: i64 = zc_ffi_ptr_mod32(as_ptr(l_i64));
    let s_lifo: i64 = zc_ffi_sum_i64(as_ptr(l_i64), len(l_i64));
    let m132: i64 = zc_ffi_ptr_mod32(as_ptr(l_u132));
    let _k132: u8 = l_u132[131];
    let m1: i64 = zc_ffi_ptr_mod32(as_ptr(l_u1));
    let _k1: u8 = l_u1[0];
    let m_lifo: i64 = mf + mi + m132 + m1;

    // Crossing lifetimes (b1 < b2 < d1 < d2) -> 2-colored onto Bipolar LEFT & RIGHT!
    let mut b_u132: VarArray<u8> = vararray<u8>(132);
    for i in 0..132 { push(b_u132, 3u8); }
    let mut b_i64: VarArray<i64> = vararray<i64>(6);
    for i in 1..7 { push(b_i64, i * 10); }
    let mb_l: i64 = zc_ffi_ptr_mod32(as_ptr(b_u132));
    let _kb: u8 = b_u132[131];
    let mb_r: i64 = zc_ffi_ptr_mod32(as_ptr(b_i64));
    let s_bip: i64 = zc_ffi_sum_i64(as_ptr(b_i64), len(b_i64));
    let m_bip: i64 = mb_l + mb_r;

    if m_lifo != 0 || m_bip != 0 { return -999; };
    s_lifo + s_bip
}

// 2. Portable 256-bit SIMD (u8x32, f32x8, i32x8, u32x8) across fixed arrays, VarArray, Slice, MutSlice
fn test_v4_simd256() -> i64 {
    let mut lo_lut: [u8; 16] = [0u8; 16];
    let mut hi_lut: [u8; 16] = [0u8; 16];
    zc_ffi_gf256_nibble_luts(0x5bu8, as_mut_bytes_ptr(lo_lut), as_mut_bytes_ptr(hi_lut));
    let vlo: u8x16 = u8x16_load(lo_lut, 0);
    let vhi: u8x16 = u8x16_load(hi_lut, 0);
    let mask: u8x32 = u8x32_splat(0x0fu8);

    let mut src: [u8; 64] = [0u8; 64];
    let mut dst: [u8; 64] = [0u8; 64];
    for i in 0..64 {
        src[i] = ((i * 7 + 3) & 255) as u8;
        dst[i] = ((i * 5 + 1) & 255) as u8;
    }
    let src_sl: Slice<u8> = src[0..64];
    let dst_sl: MutSlice<u8> = mut dst[0..64];
    for blk in 0..2 {
        let off: i64 = blk * 32;
        let vs: u8x32 = u8x32_load(src_sl, off);
        let vd: u8x32 = u8x32_load(dst_sl, off);
        let p_lo: u8x32 = u8x32_tbl(vlo, u8x32_and(vs, mask));
        let p_hi: u8x32 = u8x32_tbl(vhi, u8x32_shr4(vs));
        u8x32_store(dst_sl, off, u8x32_xor(vd, u8x32_xor(p_lo, p_hi)));
    }
    let mut u8_sum: i64 = 0;
    for i in 0..64 { u8_sum = u8_sum + (dst[i] as i64); }

    // u8x32_tbl32 per-lane shuffle (including OOB index >= 16 -> 0)
    let mut lut32: [u8; 32] = [0u8; 32];
    let mut idx32: [u8; 32] = [0u8; 32];
    for k in 0..16 {
        lut32[k] = (k + 1) as u8;
        lut32[16 + k] = (k + 101) as u8;
    }
    for k in 0..32 {
        idx32[k] = if k == 0 { 20u8 } else { (k & 15) as u8 };
    }
    let shuf: u8x32 = u8x32_tbl32(u8x32_load(lut32, 0), u8x32_load(idx32, 0));
    let mut shuf_out: [u8; 32] = [0u8; 32];
    u8x32_store(shuf_out, 0, shuf);
    let tbl32_check: i64 = (shuf_out[0] as i64) + (shuf_out[1] as i64) + (shuf_out[16] as i64);

    // f32x8 on VarArray<f32>
    let mut fa: VarArray<f32> = vararray<f32>(16);
    let mut fb: VarArray<f32> = vararray<f32>(16);
    for i in 0..16 {
        push(fa, (i + 1) as f32);
        push(fb, 2.0f32);
    }
    let mut facc: f32x8 = f32x8_splat(0.0f32);
    for blk in 0..2 {
        facc = f32x8_fma(f32x8_load(fa, blk * 8), f32x8_load(fb, blk * 8), facc);
    }
    let fsum: i64 = f32x8_hsum(facc) as i64;

    // i32x8 + u32x8
    let mut ia: [i32; 8] = [1i32, -2i32, 3i32, -4i32, 5i32, -6i32, 7i32, -8i32];
    let mut ib: [i32; 8] = [10i32; 8];
    let iv: i32x8 = i32x8_sub(i32x8_add(i32x8_mul(i32x8_load(ia, 0), i32x8_load(ib, 0)), i32x8_splat(5i32)), i32x8_splat(5i32));
    let isum: i64 = i32x8_hsum(iv) as i64;

    let mut ua: [u32; 8] = [1u32, 2u32, 3u32, 4u32, 5u32, 6u32, 7u32, 8u32];
    let uv: u32x8 = u32x8_xor(u32x8_or(u32x8_and(u32x8_load(ua, 0), u32x8_splat(0xFu32)), u32x8_splat(0x10u32)), u32x8_add(u32x8_splat(0x10u32), u32x8_splat(0u32)));
    let mut uout: [u32; 8] = [0u32; 8];
    u32x8_store(uout, 0, uv);
    let usum: i64 = u32x8_hsum(u32x8_load(uout, 0)) as i64;

    u8_sum + tbl32_check + fsum + isum + usum
}

// 3. Big-Endian Wire I/O + u64_le + Ergonomic Sub-Slices buf[a..b] & mut buf[a..b]
fn test_v4_wire_be_and_subslice() -> i64 {
    let mut buf: [u8; 64] = [0u8; 64];
    let win: MutSlice<u8> = mut buf[4..44];
    write_u16_be(win, 0, 0x1234u16);
    write_u32_be(win, 2, 0x00010203u32);
    write_u64_be(win, 6, 0x00000000000000AAu64);
    write_i64_be(win, 14, -42);
    write_u64_le(win, 22, 0x0000000000000123u64);

    // Check raw big-endian byte layout directly via chained sub-slice
    let ro: Slice<u8> = buf[4..44];
    let hdr_bytes: Slice<u8> = ro[0..6];
    let empty_sl: Slice<u8> = ro[10..10];
    if hdr_bytes[0] != 0x12u8 || hdr_bytes[1] != 0x34u8 || hdr_bytes[5] != 0x03u8 || empty_sl.len() != 0 {
        return -1;
    };
    let a: i64 = read_u16_be(ro, 0) as i64;
    let b: i64 = read_u32_be(ro, 2) as i64;
    let c: i64 = read_u64_be(ro, 6) as i64;
    let d: i64 = read_i64_be(ro, 14);
    let e: i64 = read_u64_le(ro, 22) as i64;
    a + b + c + d + e
}

// 4. Tighter BCE kernels (all asserted to emit ZERO zc_rt_check_idx!)
fn bce_v4_affine_2d_lut(table: [u8; 1024], src: Slice<u8>) -> i64 {
    let mut acc: i64 = 0;
    for i in 0..src.len() {
        let a: u8 = src[i];
        for b in 0..4 {
            acc = acc + (table[(a as i64) * 4 + b] as i64);
        }
    }
    acc
}

fn bce_v4_affine_guard_base_k(src: Slice<u8>, dst: MutSlice<u8>, base: i64) -> i64 {
    if base >= 0 && base + 4 <= src.len() && base + 4 <= dst.len() {
        for s in 0..4 {
            dst[base + s] = src[base + s];
        }
        return (dst[base + 0] as i64) + (dst[base + 3] as i64);
    };
    0
}

fn bce_v4_guard_base_plus_s_u32(arr: Slice<u8>, base: u32, s: u32) -> i64 {
    if (base + s) < (arr.len() as u32) {
        return arr[base + s] as i64;
    };
    0
}

fn bce_v4_monotonic_if_cursor(src: Slice<u8>, out: MutSlice<u8>) -> i64 {
    let mut rev_len: i64 = 0;
    for i in 0..src.len() {
        if rev_len < out.len() {
            out[rev_len] = src[i];
            rev_len = rev_len + 1;
        };
    }
    rev_len
}

fn bce_v4_rans_enc_nested_while(src: Slice<u8>, lut2d: [u8; 1024], out: MutSlice<u8>) -> i64 {
    let mut rev_len: i64 = 0;
    let mut state: u32 = 0x10000u32;
    for i in 0..src.len() {
        let sym: u8 = src[i];
        let lane: i64 = i & 3;
        let m: u8 = lut2d[lane * 256 + (sym as i64)];
        state = state + ((m as u32) << 16) + 0x10001u32;
        while state >= 0x1000000u32 {
            if rev_len < out.len() {
                out[rev_len] = (state & 0xFFu32) as u8;
                rev_len = rev_len + 1;
            };
            state = state >> 8;
        }
        state = state | 0x10000u32;
    }
    rev_len
}

fn bce_v4_while_cursor_step4(out: MutSlice<u8>) -> i64 {
    let mut base: i64 = 0;
    let mut acc: i64 = 0;
    while base + 4 <= out.len() {
        out[base + 0] = 1u8;
        out[base + 1] = 2u8;
        out[base + 2] = 3u8;
        out[base + 3] = 4u8;
        acc = acc + 10;
        base = base + 4;
    }
    acc
}

fn main() -> i64 {
    let r_align: i64 = test_v4_align32();
    let r_simd: i64 = test_v4_simd256();
    let r_wire: i64 = test_v4_wire_be_and_subslice();

    let mut lut: [u8; 1024] = [0u8; 1024];
    for k in 0..1024 { lut[k] = ((k * 3 + 1) & 15) as u8; }
    let mut src: [u8; 16] = [0u8; 16];
    let mut dst: [u8; 16] = [0u8; 16];
    for k in 0..16 { src[k] = (k + 1) as u8; }

    let r_b1: i64 = bce_v4_affine_2d_lut(lut, src[0..8]);
    let r_b2: i64 = bce_v4_affine_guard_base_k(src[0..16], mut dst[0..16], 4);
    let r_b3: i64 = bce_v4_guard_base_plus_s_u32(src[0..16], 3u32, 5u32);
    let r_b4: i64 = bce_v4_monotonic_if_cursor(src[0..16], mut dst[0..8]);
    let r_b5: i64 = bce_v4_rans_enc_nested_while(src[0..16], lut, mut dst[0..16]);
    let r_b6: i64 = bce_v4_while_cursor_step4(mut dst[0..16]);

    zc_ffi_print_i64("v4_align32", r_align);
    zc_ffi_print_i64("v4_simd256", r_simd);
    zc_ffi_print_i64("v4_wire_be", r_wire);
    zc_ffi_print_i64("v4_bce_all", r_b1 + r_b2 + r_b3 + r_b4 + r_b5 + r_b6);
    0
}
"""

# Exact hand-checked arithmetic for V4_FEATURES_SOURCE:
# - v4_align32: sum(1..8)=36 + sum(10,20..60)=210 = 246
# - v4_wire_be: 0x1234(4660) + 0x00010203(66051) + 0xAA(170) - 42 + 0x123(291) = 71130
# - v4_bce_all:
#   r_b1: src[0..8]=[1..8]; for a in 1..8, b in 0..3: ((4a+b)*3+1)&15 -> sum = 240
#   r_b2: src[4]=5, src[7]=8 -> 5 + 8 = 13
#   r_b3: src[8]=9
#   r_b4: min(16, 8) = 8
#   r_b6: 4 blocks * 10 = 40
# (r_simd and r_b5 are also checked bit-exact across -O3, -O3 --flto, --simd scalar, and UBSan+ASan!)

V4_LIB_ZC_SOURCE = """
pub struct PacketEnvelope {
    magic: [u8; 4],
    hdr: PacketHdr,
}

pub struct PacketHdr {
    seq: u32,
    flags: u16,
    payload_len: u16,
}

pub opaque LibHandle;

pub fn internal_checksum(s: Slice<u8>) -> u64 {
    let mut acc: u64 = 0u64;
    for i in 0..s.len() {
        acc = acc + (s[i] as u64);
    }
    acc
}

pub extern "C" fn zclib_parse_hdr(buf: Slice<u8>) -> PacketHdr {
    if buf.len() < 8 {
        return PacketHdr(0u32, 0u16, 0u16);
    };
    let seq: u32 = read_u32_be(buf, 0);
    let flags: u16 = read_u16_be(buf, 4);
    let plen: u16 = read_u16_be(buf, 6);
    PacketHdr(seq, flags, plen)
}

pub extern "C" fn zclib_make_envelope(buf: Slice<u8>) -> PacketEnvelope {
    let hdr: PacketHdr = zclib_parse_hdr(buf);
    PacketEnvelope([0x5Au8, 0x43u8, 0x56u8, 0x34u8], hdr)
}

pub extern "C" fn zclib_subslice_safe(buf: Slice<u8>, a: u32, b: u32) -> Slice<u8> {
    buf[a..b]
}

pub extern "C" fn zclib_bce_overflow_safe_k(buf: Slice<u8>, base: i64) -> u8 {
    if base >= 0 && base + 4 <= buf.len() {
        return buf[base];
    };
    42u8
}

pub extern "C" fn zclib_bce_overflow_safe_add(buf: Slice<u8>, base: i64, s: i64) -> u8 {
    if base >= 0 && s >= 0 && base + s < buf.len() {
        return buf[base + s];
    };
    42u8
}

pub extern "C" fn zclib_xor_inplace(dst: MutSlice<u8>, src: Slice<u8>) -> u64 {
    let n: i64 = if dst.len() < src.len() { dst.len() } else { src.len() };
    let mut off: i64 = 0;
    while off + 32 <= n {
        let vd: u8x32 = u8x32_load(dst, off);
        let vs: u8x32 = u8x32_load(src, off);
        u8x32_store(dst, off, u8x32_xor(vd, vs));
        off = off + 32;
    }
    while off < n {
        dst[off] = dst[off] ^ src[off];
        off = off + 1;
    }
    internal_checksum(dst[0..n])
}

pub extern "C" fn zclib_pass_opaque(h: LibHandle) -> LibHandle {
    h
}

pub extern "C" fn zclib_region_weighted_sum(inp: Slice<i64>) -> i64 {
    region {
        let n: i64 = inp.len();
        let mut tmp: VarArray<i64> = vararray<i64>(64);
        let lim: i64 = if n < 64 { n } else { 64 };
        for i in 0..lim {
            push(tmp, inp[i] * (i + 1));
        }
        let mut acc: i64 = 0;
        for i in 0..len(tmp) {
            acc = acc + tmp[i];
        }
        acc
    }
}
"""

V4_LIB_CONSUMER_C = r"""
#if !defined(_WIN32)
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif
#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcmylib.h"

typedef struct {
    int64_t seed;
    int64_t out_sum;
} ThreadArg;

static void *worker_fn(void *raw) {
    ThreadArg *arg = (ThreadArg *)raw;
    int64_t vals[16];
    for (int64_t i = 0; i < 16; ++i) {
        vals[i] = arg->seed + i;
    }
    ZcSlice_i64 sl = { vals, 16u };
    int64_t tot = 0;
    for (int r = 0; r < 64; ++r) {
        tot += zclib_region_weighted_sum(sl);
    }
    arg->out_sum = tot;
    return NULL;
}

int main(void) {
    /* 1. Pure leaf BE header parse returning C-ABI struct & out-of-order nested struct w/ [u8; 4] */
    uint8_t pkt[8] = { 0x00u, 0x01u, 0x02u, 0x03u, 0xABu, 0xCDu, 0x00u, 0x40u };
    ZcSlice_u8 pkt_sl = { pkt, 8u };
    PacketHdr hdr = zclib_parse_hdr(pkt_sl);
    assert(hdr.seq == 0x00010203u);
    assert(hdr.flags == 0xABCDu);
    assert(hdr.payload_len == 0x0040u);
    PacketEnvelope env = zclib_make_envelope(pkt_sl);
    assert(env.magic[0] == 0x5Au && env.magic[1] == 0x43u && env.magic[2] == 0x56u && env.magic[3] == 0x34u);
    assert(env.hdr.seq == 0x00010203u && env.hdr.flags == 0xABCDu && env.hdr.payload_len == 0x0040u);

    /* 1b. Empty NULL slice sub-slice (UBSan pointer-overflow safe) + signed-overflow BCE soundness */
    ZcSlice_u8 null_sl = { NULL, 0u };
    ZcSlice_u8 null_sub = zclib_subslice_safe(null_sl, 0u, 0u);
    assert(null_sub.data == NULL && null_sub.len == 0u);
    ZcSlice_u8 pkt_sub = zclib_subslice_safe(pkt_sl, 2u, 6u);
    assert(pkt_sub.len == 4u && pkt_sub.data[0] == 0x02u && pkt_sub.data[3] == 0xCDu);
    assert(zclib_bce_overflow_safe_k(pkt_sl, INT64_MAX) == 42u);
    assert(zclib_bce_overflow_safe_k(pkt_sl, INT64_MAX - 1) == 42u);
    assert(zclib_bce_overflow_safe_k(pkt_sl, -1) == 42u);
    assert(zclib_bce_overflow_safe_k(pkt_sl, 4) == 0xABu);
    assert(zclib_bce_overflow_safe_add(pkt_sl, INT64_MAX, 1) == 42u);
    assert(zclib_bce_overflow_safe_add(pkt_sl, INT64_MAX, INT64_MAX) == 42u);
    assert(zclib_bce_overflow_safe_add(pkt_sl, 2, 3) == 0xCDu);

    /* 2. Pure leaf MutSlice + Slice with u8x32 SIMD */
    uint8_t dst[40];
    uint8_t src[40];
    for (unsigned i = 0u; i < 40u; ++i) {
        dst[i] = (uint8_t)(i + 1u);
        src[i] = 0x5Au;
    }
    ZcMutSlice_u8 dst_sl = { dst, 40u };
    ZcSlice_u8 src_sl = { src, 40u };
    uint64_t xsum = zclib_xor_inplace(dst_sl, src_sl);
    uint64_t exp_xsum = 0u;
    for (unsigned i = 0u; i < 40u; ++i) {
        uint8_t ev = (uint8_t)((i + 1u) ^ 0x5Au);
        assert(dst[i] == ev);
        exp_xsum += (uint64_t)ev;
    }
    assert(xsum == exp_xsum);

    /* 3. Opaque handle round-trip */
    int sentinel = 123;
    LibHandle h_in = (LibHandle)&sentinel;
    LibHandle h_out = zclib_pass_opaque(h_in);
    assert(h_out == h_in);

    /* 4. Multi-threaded non-leaf exported fn (thread-local non-heap ZcRtEnv, zero races) */
    pthread_t th[4];
    ThreadArg args[4];
    for (int t = 0; t < 4; ++t) {
        args[t].seed = (int64_t)(t + 1);
        args[t].out_sum = 0;
        int rc = pthread_create(&th[t], NULL, worker_fn, &args[t]);
        assert(rc == 0);
    }
    int64_t grand = 0;
    for (int t = 0; t < 4; ++t) {
        int rc = pthread_join(th[t], NULL);
        assert(rc == 0);
        int64_t exp_one = 0;
        for (int64_t i = 0; i < 16; ++i) {
            exp_one += (args[t].seed + i) * (i + 1);
        }
        assert(args[t].out_sum == exp_one * 64);
        grand += args[t].out_sum;
    }
    printf("v4_lib_ok: %lld\n", (long long)grand);
    return 0;
}
"""


V45_FEATURES_SOURCE = """
import "std/net.zc";
import "std/time.zc";
import "std/io.zc";

struct Counter {
    val: u32,
    tag: u8,
}

struct OuterBox {
    inner: Counter,
    scale: u32,
}

impl Counter {
    fn new(v: u32) -> Self {
        Self { tag: 'C', val: v }
    }

    fn new_pos(v: u32) -> Self {
        Self(v, 'P')
    }

    fn get(self) -> u32 {
        self.val
    }

    fn bump(mut self, d: u32) {
        self.val += d;
    }

    fn add_block<const N: usize>(mut self, blk: [u32; N]) {
        for i in 0..N {
            self.val += blk[i];
        }
    }
}

fn xor_block<const N: usize>(mut dst: [u8; N], src: [u8; N]) -> [u8; N] {
    for i in 0..N {
        dst[i] ^= src[i];
    }
    dst
}

fn clamp_val<T>(x: T, lo: T, hi: T) -> T {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

fn sum_fixed<const N: usize>(a: [i64; N]) -> i64 {
    let mut acc = 0;
    for i in 0..N {
        acc += a[i];
    }
    acc
}

fn swap_pair<T>(a: T, b: T) -> (T, T) {
    (b, a)
}

fn gen_fact<T>(n: T) -> T {
    if n <= 1 {
        1
    } else {
        n * gen_fact(n - 1)
    }
}

fn inner_gen<const N: usize>(a: [u8; N]) -> i64 {
    let mut s = 0;
    for i in 0..N {
        s += a[i] as i64;
    }
    s
}

fn outer_gen<const N: usize>(a: [u8; N]) -> i64 {
    inner_gen::<N>(a) + (N as i64)
}

fn sum_typed<T, const N: usize>(a: [T; N]) -> T {
    let mut acc = a[0];
    for i in 1..N {
        acc += a[i];
    }
    acc
}

fn dup_pair<T>(x: T) -> (T, T) {
    (x, x)
}

fn safe_try_local_slice() -> Result<i64, i32> {
    let buf: [u8; 4] = [10u8, 20u8, 30u8, 40u8];
    let r: Result<Slice<u8>, i32> = Ok(slice(buf, 0, 4));
    let s = r?;
    Ok((s[0] + s[3]) as i64)
}

fn mutate_counter_slice(mut s: MutSlice<Counter>) -> i64 {
    let mut tot = 0;
    for i in 0..s.len() {
        s[i].val = (i as u32) + 10u32;
        s[i].val += 2u32;
        s[i].bump(3u32);
        tot += s[i].get() as i64;
    }
    tot
}

fn test_v45_edge_regressions() -> i64 {
    // Self(...) positional ctor inside impl
    let cp = Counter::new_pos(7u32);
    // Turbofish with unsuffixed array literal + expected return type generic inference
    let st = sum_typed::<u8, 4>([1, 2, 3, 4]) as i64;
    let dp: (u32, u32) = dup_pair(11);
    // Safe Result<Slice<u8>, i32> with ? (Err is i32)
    let sr = match safe_try_local_slice() {
        Ok(v) => v,
        Err(e) => e as i64,
    };
    // Match cross-branch Result & Option inference with pattern bindings
    let opt_in: Option<i64> = Some(13);
    let m_res = match opt_in {
        Some(v) => Ok(v * 2),
        None => Err(-9i32),
    };
    let mr_v = match m_res {
        Ok(v) => v,
        Err(e) => e as i64,
    };
    let m_opt = match mr_v {
        0 => None,
        n => Some(n + 4),
    };
    let mo_v = match m_opt {
        Some(v) => v,
        None => -1,
    };
    // FixedArray loop mut self + field assign (no const restrict UB), MutSlice & VarArray RMW
    let mut arr = [Counter::new(1u32); 4];
    let mut diff_sum = 0;
    for i in 0..4 {
        let before = arr[i].val as i64;
        arr[i].bump(2u32);
        arr[i].val += 3u32;
        let after = arr[i].val as i64;
        diff_sum += after - before;
    }
    let msl_tot = mutate_counter_slice(mut arr[0..4]);
    let mut va = vararray<Counter>(4);
    push(va, Counter::new(20u32));
    va[0].val = 30u32;
    va[0].val += 5u32;
    va[0].bump(5u32);
    (cp.get() as i64) + st + ((dp.0 + dp.1) as i64) + sr + mr_v + mo_v + diff_sum + msl_tot + (va[0].get() as i64)
}

// Single-evaluation check: mutates calls[0] once per call and returns index 1
fn side_effect_idx(mut calls: MutSlice<i64>) -> i64 {
    calls[0] += 1;
    1
}

fn test_single_eval_compound() -> i64 {
    let mut calls = [0i64; 2];
    let mut arr = [10i64, 20, 30, 40];
    arr[side_effect_idx(mut calls[0..2])] += 5;
    let mut sl = mut_slice(arr, 0, 4);
    sl[side_effect_idx(mut calls[0..2])] *= 2;

    let mut boxes = [
        Counter { val: 1u32, tag: 'a' },
        Counter { val: 10u32, tag: 'b' },
    ];
    boxes[side_effect_idx(mut calls[0..2])].val += 7u32;

    // calls[0] MUST be exactly 3 (never 6!), arr[1] == (20+5)*2 == 50, boxes[1].val == 17
    calls[0] * 10000 + arr[1] * 100 + (boxes[1].val as i64)
}

fn test_break_continue_region_unwind() -> i64 {
    let mut acc = 0;
    for iter in 0..200 {
        region {
            let mut a = vararray<i64>(16);
            push(a, iter);
            if iter == 150 {
                break;
            }
            if (iter & 1) == 1 {
                continue;
            }
            acc += a[0];
        }
    }
    acc
}

fn test_bce_while_break_continue(a: Slice<u32>) -> i64 {
    let mut i = 0;
    let mut sum = 0;
    while i < a.len() {
        let v = a[i];
        if v == 999u32 {
            break;
        }
        if v == 0u32 {
            i += 1;
            continue;
        }
        sum += v as i64;
        i += 1;
    }
    sum
}

fn maybe_div(a: i64, b: i64) -> Result<i64, i32> {
    if b == 0 {
        Err(-1i32)
    } else {
        Ok(a / b)
    }
}

fn try_in_nested_region(a: i64, b: i64) -> Result<i64, i32> {
    let x = region {
        let mut scratch = vararray<i64>(16);
        push(scratch, a);
        let q = maybe_div(scratch[0], b)?;
        q + 10
    };
    Ok(x)
}

fn opt_lookup(flag: bool) -> Option<i64> {
    if flag {
        Some(42)
    } else {
        None
    }
}

fn try_option_chain(f1: bool, f2: bool) -> Option<i64> {
    let a = opt_lookup(f1)?;
    let b = opt_lookup(f2)?;
    Some(a + b)
}

fn test_udp_and_errors() -> Result<i64, i32> {
    let s1 = udp_bind_loopback(0u16)?;
    let p1 = udp_local_port(s1);
    let s2 = udp_bind_loopback(0u16)?;
    let p2 = udp_local_port(s2);

    // Binding already-bound port on loopback MUST fail with Err
    let dup_err = match udp_bind_loopback(p1) {
        Ok(s_dup) => {
            udp_close(s_dup);
            0
        }
        Err(_) => 1,
    };

    let msg = [b'O', b'K', b'!', b'4', b'5'];
    let sent = udp_send_loopback(s1, p2, msg[0..5])?;
    let mut rx = [0u8; 16];
    let got = udp_recv(s2, mut rx[0..16])?;

    // Sending to port 0 MUST fail with Err
    let bad_port_err = match udp_send_loopback(s1, 0u16, msg[0..5]) {
        Ok(_) => 0,
        Err(_) => 1,
    };

    udp_close(s1);
    udp_close(s2);

    // Sending/receiving on closed socket MUST fail with Err
    let closed_send_err = match udp_send_loopback(s1, p2, msg[0..5]) {
        Ok(_) => 0,
        Err(_) => 1,
    };
    let closed_recv_err = match udp_recv(s2, mut rx[0..16]) {
        Ok(_) => 0,
        Err(_) => 1,
    };

    let mut payload_ok = 0;
    if sent == 5u32 && got == 5u32 && rx[0] == 'O' && rx[4] == '5' {
        payload_ok = 1;
    }
    Ok(payload_ok * 10000 + dup_err * 1000 + bad_port_err * 100 + closed_send_err * 10 + closed_recv_err)
}

fn main() -> i64 {
    // 1. Type inference + char literals + compound ops
    let mut x = 100i64;
    x += 20;
    x -= 5;
    x *= 2;
    x /= 5;
    x %= 40;
    let mut m = 0x0Fu32;
    m |= 0xF0u32;
    m &= 0xAAu32;
    m ^= 0x0Fu32;
    m <<= 1;
    m >>= 1;
    let ch = 'A';
    let bch = b'z';
    let inferred_res = if true { Ok(7u32) } else { Err(-1i32) };
    let ir_v = match inferred_res {
        Ok(v) => v as i64,
        Err(_) => -1,
    };
    let tf_ok = Ok::<u32, i32>(9u32);
    let tf_v = match tf_ok {
        Ok(v) => v as i64,
        Err(_) => -1,
    };
    print_i64("v45_infer_ops", x + (m as i64) + (ch as i64) + (bch as i64) + ir_v + tf_v);

    // 2. Single evaluation of compound assignments
    print_i64("v45_single_eval", test_single_eval_compound());

    // 3. Break/continue with nested regions + BCE
    print_i64("v45_break_reg", test_break_continue_region_unwind());
    let bce_arr = [10u32, 0, 20, 0, 30, 999, 100];
    print_i64("v45_bce_bc", test_bce_while_break_continue(bce_arr[0..7]));

    // 4. Impl methods (new, self, mut self, generic method, nested field mut self)
    let mut ob = OuterBox { scale: 3u32, inner: Counter::new(10u32) };
    ob.inner.bump(5u32);
    ob.inner.add_block([1u32, 2, 3, 4]);
    let chained = Counter::new(7u32).get();
    print_i64("v45_impl", (ob.inner.get() as i64) * (ob.scale as i64) + (chained as i64));

    // 5. Monomorphized generics + const generics + turbofish + recursion
    let xored = xor_block([0xFFu8; 4], [0x0Fu8, 0xF0u8, 0xAAu8, 0x55u8]);
    let clamped = clamp_val(150i32, 0, 100) as i64;
    let summed = sum_fixed([10i64, 20, 30, 40]);
    let (sp_a, sp_b) = swap_pair(1u64, 2u64);
    let fac = gen_fact::<i64>(5);
    let nested_g = outer_gen([1u8, 2, 3]);
    print_i64(
        "v45_generics",
        (xored[0] as i64) + (xored[1] as i64) + clamped + summed + ((sp_a * 10 + sp_b) as i64) + fac + nested_g,
    );

    // 6. Result/? + Option/? including 200x nested region early-return error path
    let mut err_cnt = 0;
    for k in 0..200 {
        let r = try_in_nested_region(100, if (k & 1) == 0 { 0 } else { 5 });
        match r {
            Ok(v) => {
                err_cnt += v;
            }
            Err(_) => {
                err_cnt += 1;
            }
        }
    }
    let has_first: bool = true;
    let has_second: bool = true;
    let missing_second: bool = false;
    let o_ok = match try_option_chain(has_first, has_second) {
        Some(v) => v,
        None => -1,
    };
    let o_no = match try_option_chain(has_first, missing_second) {
        Some(v) => v,
        None => 7,
    };
    print_i64("v45_try_reg", err_cnt + o_ok + o_no);

    // 7. Real loopback UDP + error paths + std/time + std/io stdout_write
    let t0 = now_ns();
    let udp_rc = match test_udp_and_errors() {
        Ok(v) => v,
        Err(e) => e as i64,
    };
    let t1 = now_ns();
    let tag_bytes = [b'i', b'o', b'_', b'o', b'k', b'\\n'];
    let io_w = match stdout_write(tag_bytes[0..6]) {
        Ok(n) => n as i64,
        Err(_) => -1,
    };
    print_i64("v45_udp_errs", udp_rc + (if t1 >= t0 { 1 } else { 0 }) + io_w);
    print_i64("v45_edges", test_v45_edge_regressions());
    0
}
"""

V45_EXPECTED_STDOUT: Tuple[str, ...] = (
    "v45_infer_ops: 374",
    "v45_single_eval: 35017",
    "v45_break_reg: 5550",
    "v45_bce_bc: 60",
    "v45_impl: 82",
    "v45_generics: 605",
    "v45_try_reg: 3191",
    "io_ok",
    "v45_udp_errs: 11118",
    "v45_edges: 271",
)

ZC10_ADVERSARIAL_SOURCE = """
struct AutoLayout {
    a: u8
    b: u64
    c: u8
}

extern struct ExternLayout {
    a: u8
    b: u64
    c: u8
}

packed struct UnalignedPacked {
    flag: u1
    addr: u24
    delta: i7
    seq: u32
}

struct EvalCounter {
    calls: i64
    next_val: i64
}

fn bump_eval(mut c: EvalCounter) -> i64 {
    c.calls += 1
    v := c.next_val
    c.next_val += 1
    v
}

fn stream_next(mut c: EvalCounter) -> i64 {
    if c.next_val <= 0 => return 0
    v := c.next_val
    c.next_val -= 1
    v
}

fn bce_u6_fixed(arr: u32[64], idx: u6) -> u32 {
    arr[idx]
}

fn bce_u6_slice(s: const u32[], idx: u6) -> u32 {
    cold if s.len < 64 => return 0u32
    s[idx]
}

fn test_labeled_region_bipolar_unwind() -> i64 {
    acc := 0
    outer: for i in 0..200 {
        for j in 0..4 {
            region {
                #[storage(bipolar)]
                a := i64[..8]
                a.push(i + j)
                #[storage(bipolar)]
                b := i64[..8]
                b.push(i * 2 + j)
                acc += a[0] + b[0]
                if i == 150 and j == 2 => stop outer
                if j == 1 => next outer
            }
        }
    }
    acc
}

fn main() -> i32 {
    // 1. Struct layout sizes & positional vs named constructor parity
    cold if sizeof(AutoLayout) != 16u64 => return 1
    cold if sizeof(ExternLayout) != 24u64 => return 2
    cold if sizeof(UnalignedPacked) != 8u64 => return 3
    s_named := AutoLayout { a: 11u8, b: 2222u64, c: 33u8 }
    s_pos := AutoLayout(11u8, 2222u64, 33u8)
    cold if s_named.a != s_pos.a or s_named.b != s_pos.b or s_named.c != s_pos.c => return 4

    // 2. Packed struct unaligned bitfields (u1, u24, signed i7 min/max, u32) + neighbor isolation
    up := UnalignedPacked { flag: 1u1, addr: 0xAB_CDEFu24, delta: -64i7, seq: 0xDEAD_BEEFu32 }
    cold if up.flag != 1u1 or up.addr != 0xAB_CDEFu24 or up.delta != -64i7 or up.seq != 0xDEAD_BEEFu32 => return 5
    up.delta = 63i7
    cold if up.flag != 1u1 or up.addr != 0xAB_CDEFu24 or up.delta != 63i7 or up.seq != 0xDEAD_BEEFu32 => return 6
    up.delta = -1i7
    up.addr = 0x12_3456u24
    cold if up.flag != 1u1 or up.addr != 0x12_3456u24 or up.delta != -1i7 or up.seq != 0xDEAD_BEEFu32 => return 7

    arr_p := [up; 4]
    arr_p[2].delta = -10i7
    arr_p[2].delta += 3i7
    cold if arr_p[2].delta != -7i7 or arr_p[2].seq != 0xDEAD_BEEFu32 or arr_p[1].delta != -1i7 => return 8

    // 3. Chained comparison single-evaluation & short-circuit
    c1 := EvalCounter { calls: 0, next_val: 5 }
    c2 := EvalCounter { calls: 0, next_val: 100 }
    ok1 := 0 <= c1.bump_eval() < 10
    cold if not ok1 or c1.calls != 1 => return 9
    ok2 := 10 <= c1.bump_eval() < c2.bump_eval()
    cold if ok2 or c1.calls != 2 or c2.calls != 0 => return 10

    // 4. Mathematically exact mixed signed/unsigned comparisons
    i64_max := 9223372036854775807
    i64_min := -9223372036854775807 - 1
    u64_max := 0xFFFF_FFFF_FFFF_FFFFu64
    u64_hi := 0x8000_0000_0000_0000u64
    neg1 := -1
    cold if not (neg1 < 1u32) => return 11
    cold if not (i64_min < 0u64) => return 12
    cold if not (0u64 > i64_min) => return 13
    cold if not (i64_max < u64_max) => return 14
    cold if not (u64_hi > i64_max) => return 15
    cold if (neg1 == u64_max) => return 16
    cold if not (-1i7 < 0u1) or not (0u1 > -1i7) => return 17

    // 5. Arbitrary-width modular wraparound & saturating arithmetic + abs(INT64_MIN + 1)
    cold if (63u6 +% 1u6) != 0u6 or (0u6 -% 1u6) != 63u6 => return 18
    cold if (60u6 +| 10u6) != 63u6 or (3u6 -| 10u6) != 0u6 => return 19
    cold if (63i7 +% 1i7) != -64i7 or (-64i7 -% 1i7) != 63i7 => return 20
    cold if (60i7 +| 10i7) != 63i7 or (-60i7 -| 10i7) != -64i7 => return 21
    cold if (i64_max +% 1) != i64_min or (i64_min -% 1) != i64_max => return 22
    cold if (i64_max +| 1) != i64_max or (i64_min -| 1) != i64_min => return 23
    cold if abs(i64_min + 1) != i64_max => return 24

    // 6. u6 zero-BCE on fixed array and guarded slice
    ring64 := [0u32; 64]
    for i in 0..64 {
        ring64[i] = u32(i * 3 + 1)
    }
    cold if bce_u6_fixed(ring64, 63u6) != 190u32 => return 25
    cold if bce_u6_slice(ring64[0..64], 42u6) != 127u32 => return 26

    // 7. Mixed-lane SIMD select (u8x16_select & f32x4_select)
    mbytes := [0xFFu8, 0x00u8, 0xFFu8, 0x00u8, 0xFFu8, 0x00u8, 0xFFu8, 0x00u8,
               0xFFu8, 0x00u8, 0xFFu8, 0x00u8, 0xFFu8, 0x00u8, 0xFFu8, 0x00u8]
    mv := u8x16_load(mbytes, 0)
    sv := u8x16_select(mv, u8x16_splat(0xAAu8), u8x16_splat(0x55u8))
    sout := [0u8; 16]
    u8x16_store(sout, 0, sv)
    cold if sout[0] != 0xAAu8 or sout[1] != 0x55u8 or sout[14] != 0xAAu8 or sout[15] != 0x55u8 => return 27

    fmbuf := [0xFFFF_FFFFu32, 0u32, 0xFFFF_FFFFu32, 0u32]
    fm := u32x4_load(fmbuf, 0)
    fsv := f32x4_select(fm, f32x4_splat(1.25f32), f32x4_splat(7.75f32))
    fsout := [0.0f32; 4]
    f32x4_store(fsout, 0, fsv)
    cold if fsout[0] != 1.25f32 or fsout[1] != 7.75f32 or fsout[2] != 1.25f32 or fsout[3] != 7.75f32 => return 28

    // 8. Safe if/while assignments including `if (n = f(); n > 0)` and `while (c := ...) != 0`
    outer_n := 0
    if (outer_n = 77; outer_n > 50) {
        outer_n += 3
    } else {
        return 29
    }
    cold if outer_n != 80 => return 30

    st := EvalCounter { calls: 0, next_val: 5 }
    wsum := 0
    while (v := st.stream_next()) != 0 {
        wsum += v
    }
    cold if wsum != 15 => return 31

    // 9. Labeled `next outer` & `stop outer` across 150+ region/bipolar iterations
    unwind_acc := test_labeled_region_bipolar_unwind()
    cold if unwind_acc <= 0 => return 32

    // 10. Postfix `?` followed by typed decl & labeled loop (no semicolons)
    tr_ok := test_try_newline_disambig()
    switch tr_ok {
        Ok(v) => { cold if v != 26i32 => return 33 }
        Err(_) => return 34
    }

    // 11. `i1`/`u1` domain normalization + UB-free negative signed left shifts + `i40`
    b_i1: i1 := i1(true)
    cold if b_i1 != -1i1 or i1(false) != 0i1 => return 35
    cold if (-1i1 +% -1i1) != 0i1 or (-1i1 +| -1i1) != -1i1 or abs(0i1) != 0i1 => return 36
    cold if (1u1 +| 1u1) != 1u1 or (1u1 +% 1u1) != 0u1 or (~0u1) != 1u1 => return 37
    sh_v: i7 := -1i7
    cold if (sh_v << 1i7) != -2i7 => return 38
    sh_v <<= 1i7
    cold if sh_v != -2i7 or (1i32 << 31i32) != -2147483648i32 => return 39
    big40: i40 := 500_000_000_000i40
    cold if (big40 + -500_000_000_000i40) != 0i40 => return 40

    // 12. Unaligned 64-bit fields in `packed struct` (bit offset 3, spanning 9 bytes)
    cold if sizeof(WidePacked) != 17u64 => return 41
    wp := WidePacked { a: 5u3, b: 0xFEDC_BA98_7654_3210u64, c: -123456789012345i64, d: 27u5 }
    cold if wp.a != 5u3 or wp.b != 0xFEDC_BA98_7654_3210u64 or wp.c != -123456789012345i64 or wp.d != 27u5 => return 42

    // 13. SIMD select bit-exactness across backends on MSB-only masks (0x80 vs 0x7F)
    ms_hi := u8x16_splat(0x80u8)
    ms_lo := u8x16_splat(0x7Fu8)
    sa := u8x16_splat(0xAAu8)
    sb := u8x16_splat(0x55u8)
    so1: u8[16] := [0u8; 16]
    so2: u8[16] := [0u8; 16]
    u8x16_store(so1, 0, u8x16_select(ms_hi, sa, sb))
    u8x16_store(so2, 0, u8x16_select(ms_lo, sa, sb))
    cold if so1[0] != 0xAAu8 or so2[0] != 0x55u8 => return 43
    fso1: f32[4] := [0.0f32; 4]
    fso2: f32[4] := [0.0f32; 4]
    f32x4_store(fso1, 0, f32x4_select(u32x4_splat(0x8000_0000u32), f32x4_splat(3.5f32), f32x4_splat(1.25f32)))
    f32x4_store(fso2, 0, f32x4_select(u32x4_splat(0x7FFF_FFFFu32), f32x4_splat(3.5f32), f32x4_splat(1.25f32)))
    cold if fso1[0] != 3.5f32 or fso2[0] != 1.25f32 => return 44

    // 14. `raw { ... }` `*void` `ptr_add` and pointer casts
    vbytes: u8[8] := [10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8, 80u8]
    vread := raw {
        vp: *void := as_mut_bytes_ptr(vbytes) as *void
        vp2: *void := ptr_add(vp, 3)
        raw_read(vp2 as *u8)
    }
    cold if vread != 40u8 => return 45

    0i32
}

packed struct WidePacked {
    a: u3
    b: u64
    c: i64
    d: u5
}

fn fallible_ok(v: i32) -> i32 ! i32 {
    Ok(v * 2i32)
}

fn test_try_newline_disambig() -> i32 ! i32 {
    x := fallible_ok(5i32)?
    y: i32 := 10i32
    z := fallible_ok(2i32)?
    outer: for i in 0..3 {
        if i == 2 => stop outer
        y += i32(i)
    }
    Ok(x + y + z + 1i32)
}
"""

ZC10_VIS_MODULE = """
pub const PUB_DIM := 4
const PRIV_DIM := 8

enum PrivKind {
    A
    B
}

pub struct PubBox {
    pub x: i64
    secret: i64
}

struct PrivBox {
    v: i64
}

pub fn make_box(x: i64) -> PubBox {
    PubBox { x: x, secret: x * 10 }
}

pub fn add_box(mut b: PubBox, d: i64) {
    b.x += d
    b.secret += d
}

fn secret_helper(b: PubBox) -> i64 {
    b.secret
}
"""


def _run_compiled_binary(bin_path: Path, expected_lines: Tuple[str, ...], label: str) -> None:
    run = subprocess.run(
        [str(bin_path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if run.returncode != 0:
        raise AssertionError(
            f"[{label}] runtime failed rc={run.returncode}\n"
            f"stdout:\n{run.stdout}\nstderr:\n{run.stderr}"
        )
    actual_lines = tuple(line.strip() for line in run.stdout.splitlines() if line.strip())
    if actual_lines != expected_lines:
        raise AssertionError(
            f"[{label}] stdout mismatch:\n"
            f"  expected: {expected_lines}\n"
            f"  actual:   {actual_lines}"
        )


def _extract_c_fn_body(c_text: str, c_fn_name: str) -> str:
    """Extract the emitted C11 function body for `c_fn_name` (from `{` to matching `}`)."""
    lines = c_text.splitlines()
    start_idx = -1
    for i, ln in enumerate(lines):
        if f"{c_fn_name}(" in ln and ln.rstrip().endswith("{"):
            start_idx = i
            break
    if start_idx == -1:
        raise AssertionError(f"Could not locate C11 function `{c_fn_name}` in emitted output")
    out: List[str] = []
    for ln in lines[start_idx:]:
        out.append(ln)
        if ln == "}":
            break
    return "\n".join(out)


def _write_import_tree(root: Path, files: Dict[str, str]) -> Path:
    for rel, content in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content.lstrip(), encoding="utf-8")
    return root / "main.zc"


def run_o3_mode() -> None:
    print("[mode=o3] Verifying zero ad-hoc alloc, zero floats in AARA, driver link libs, toolchain probes, stack bounds, zero double-parens, and compiling examples (-O3, -O3 -flto)...")
    _assert_zero_adhoc_alloc(ZCLANG_RT_H)
    _assert_zero_adhoc_alloc(FFI_HELPERS_C)
    _assert_zero_adhoc_alloc(STD_SHIM_C)
    _assert_aara_zero_floats()
    _assert_driver_link_libs()
    _assert_toolchain_probes()
    _assert_simd_and_march_flags()

    with tempfile.TemporaryDirectory(prefix="zclang_e2e_o3_") as td:
        tmp = Path(td)
        for ex in EXAMPLES:
            src_zc = EXAMPLES_DIR / ex.filename
            emitted_c = tmp / f"{src_zc.stem}.c"
            bin_o3 = tmp / f"{src_zc.stem}_o3"
            bin_lto = tmp / f"{src_zc.stem}_lto"

            # 1. -O3 + --emit-c
            proc = _run_zclang([
                str(src_zc),
                str(FFI_HELPERS_C),
                "--opt", "O3",
                "--emit-c", str(emitted_c),
                "-o", str(bin_o3),
            ])
            if proc.returncode != 0 or proc.stderr.strip():
                raise AssertionError(
                    f"[o3] {ex.filename} failed rc={proc.returncode}\n"
                    f"stderr:\n{proc.stderr}"
                )

            _assert_zero_adhoc_alloc(emitted_c)
            _assert_no_double_parens_cond(emitted_c)
            _assert_bounded_stack_usage(emitted_c)
            c_text = emitted_c.read_text(encoding="utf-8")
            for sym in ex.required_c_symbols:
                if sym not in c_text:
                    raise AssertionError(
                        f"[o3] {ex.filename}: emitted C11 missing certified runtime symbol `{sym}`"
                    )

            _run_compiled_binary(bin_o3, ex.expected_stdout, f"o3:{ex.filename}")

            # 2. -O3 --flto
            proc_lto = _run_zclang([
                str(src_zc),
                str(FFI_HELPERS_C),
                "--opt", "O3",
                "--flto",
                "-o", str(bin_lto),
            ])
            if proc_lto.returncode != 0 or proc_lto.stderr.strip():
                raise AssertionError(
                    f"[o3+flto] {ex.filename} failed rc={proc_lto.returncode}\n"
                    f"stderr:\n{proc_lto.stderr}"
                )
            _run_compiled_binary(bin_lto, ex.expected_stdout, f"o3+flto:{ex.filename}")
            print(f"  PASS {ex.filename} (-O3 and -O3 --flto, 0 warnings, 0 malloc, stack<=32KB)")

        # Gate 2 positive regression program under -O3 and -O3 --flto
        g2_zc = tmp / "gate2_regressions.zc"
        g2_zc.write_text(GATE2_POS_REGRESSION_SOURCE.lstrip(), encoding="utf-8")
        g2_c = tmp / "gate2_regressions.c"
        g2_o3 = tmp / "gate2_regressions_o3"
        g2_lto = tmp / "gate2_regressions_lto"

        proc_g2 = _run_zclang([
            str(g2_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--emit-c", str(g2_c),
            "-o", str(g2_o3),
        ])
        if proc_g2.returncode != 0 or proc_g2.stderr.strip():
            raise AssertionError(
                f"[o3] gate2_regressions.zc failed rc={proc_g2.returncode}\n"
                f"stderr:\n{proc_g2.stderr}"
            )
        _assert_zero_adhoc_alloc(g2_c)
        _assert_no_double_parens_cond(g2_c)
        _assert_bounded_stack_usage(g2_c)
        _run_compiled_binary(g2_o3, GATE2_EXPECTED_STDOUT, "o3:gate2_regressions")

        proc_g2_lto = _run_zclang([
            str(g2_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--flto",
            "-o", str(g2_lto),
        ])
        if proc_g2_lto.returncode != 0 or proc_g2_lto.stderr.strip():
            raise AssertionError(
                f"[o3+flto] gate2_regressions.zc failed rc={proc_g2_lto.returncode}\n"
                f"stderr:\n{proc_g2_lto.stderr}"
            )
        _run_compiled_binary(g2_lto, GATE2_EXPECTED_STDOUT, "o3+flto:gate2_regressions")
        print("  PASS gate2_regressions.zc (-O3 and -O3 --flto, 0 warnings, 0 malloc, stack<=32KB)")

        # v2 compact primitives, [T; N], unboxed VarArray views, hoisted loops & edge cases
        v2_zc = tmp / "v2_perf_and_types.zc"
        v2_zc.write_text(V2_PERF_AND_TYPES_SOURCE.lstrip(), encoding="utf-8")
        v2_c = tmp / "v2_perf_and_types.c"
        v2_o3 = tmp / "v2_perf_and_types_o3"
        v2_lto = tmp / "v2_perf_and_types_lto"

        proc_v2 = _run_zclang([
            str(v2_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--emit-c", str(v2_c),
            "-o", str(v2_o3),
        ])
        if proc_v2.returncode != 0 or proc_v2.stderr.strip():
            raise AssertionError(
                f"[o3] v2_perf_and_types.zc failed rc={proc_v2.returncode}\n"
                f"stderr:\n{proc_v2.stderr}"
            )
        _assert_zero_adhoc_alloc(v2_c)
        _assert_no_double_parens_cond(v2_c)
        _assert_bounded_stack_usage(v2_c)
        v2_c_text = v2_c.read_text(encoding="utf-8")
        for sym in ("Zc_VWRO_", "Zc_VWRW_", "static _Alignas(128)"):
            if sym not in v2_c_text:
                raise AssertionError(
                    f"[o3] v2_perf_and_types.zc emitted C11 missing `{sym}`"
                )
        if "ZcRtAnyArray" in v2_c_text:
            raise AssertionError(
                "[o3] v2_perf_and_types.zc unexpectedly boxed VarArray params into ZcRtAnyArray"
            )
        _run_compiled_binary(v2_o3, V2_EXPECTED_STDOUT, "o3:v2_perf_and_types")

        proc_v2_lto = _run_zclang([
            str(v2_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--flto",
            "-o", str(v2_lto),
        ])
        if proc_v2_lto.returncode != 0 or proc_v2_lto.stderr.strip():
            raise AssertionError(
                f"[o3+flto] v2_perf_and_types.zc failed rc={proc_v2_lto.returncode}\n"
                f"stderr:\n{proc_v2_lto.stderr}"
            )
        _run_compiled_binary(v2_lto, V2_EXPECTED_STDOUT, "o3+flto:v2_perf_and_types")
        print("  PASS v2_perf_and_types.zc (-O3 and -O3 --flto, unboxed views, 0 malloc, stack<=32KB)")

        # v2 hardening regressions (shadowing, overflow-safe hoisting, aliased [T; N], parallel/rec/temp large arrays)
        v2h_zc = tmp / "v2_hardening.zc"
        v2h_zc.write_text(V2_HARDENING_REGRESSION_SOURCE.lstrip(), encoding="utf-8")
        v2h_c = tmp / "v2_hardening.c"
        v2h_o3 = tmp / "v2_hardening_o3"
        v2h_lto = tmp / "v2_hardening_lto"

        proc_v2h = _run_zclang([
            str(v2h_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--emit-c", str(v2h_c),
            "-o", str(v2h_o3),
        ])
        if proc_v2h.returncode != 0 or proc_v2h.stderr.strip():
            raise AssertionError(
                f"[o3] v2_hardening.zc failed rc={proc_v2h.returncode}\n"
                f"stderr:\n{proc_v2h.stderr}"
            )
        _assert_zero_adhoc_alloc(v2h_c)
        _assert_no_double_parens_cond(v2h_c)
        _assert_bounded_stack_usage(v2h_c)
        _run_compiled_binary(v2h_o3, V2_HARDENING_EXPECTED_STDOUT, "o3:v2_hardening")

        proc_v2h_lto = _run_zclang([
            str(v2h_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--flto",
            "-o", str(v2h_lto),
        ])
        if proc_v2h_lto.returncode != 0 or proc_v2h_lto.stderr.strip():
            raise AssertionError(
                f"[o3+flto] v2_hardening.zc failed rc={proc_v2h_lto.returncode}\n"
                f"stderr:\n{proc_v2h_lto.stderr}"
            )
        _run_compiled_binary(v2h_lto, V2_HARDENING_EXPECTED_STDOUT, "o3+flto:v2_hardening")
        print("  PASS v2_hardening.zc (-O3 and -O3 --flto, 0 warnings, 0 malloc, stack<=32KB)")

        # v3 features (SIMD, wire I/O, 2D hoisting, pure leaf env omission, strict-aliasing >=16KB arrays, opaque FFI)
        v3_zc = tmp / "v3_features.zc"
        v3_zc.write_text(V3_FEATURES_SOURCE.lstrip(), encoding="utf-8")
        v3_c = tmp / "v3_features.c"
        v3_o3 = tmp / "v3_features_o3"
        v3_lto = tmp / "v3_features_lto"

        proc_v3 = _run_zclang([
            str(v3_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--emit-c", str(v3_c),
            "-o", str(v3_o3),
        ])
        if proc_v3.returncode != 0 or proc_v3.stderr.strip():
            raise AssertionError(
                f"[o3] v3_features.zc failed rc={proc_v3.returncode}\n"
                f"stderr:\n{proc_v3.stderr}"
            )
        _assert_zero_adhoc_alloc(v3_c)
        _assert_no_double_parens_cond(v3_c)
        _assert_bounded_stack_usage(v3_c)
        v3_c_text = v3_c.read_text(encoding="utf-8")
        # Verify pure leaf function omits ZcRtEnv *zc_env
        for ln in v3_c_text.splitlines():
            if "zc_fn_pure_leaf_2d_sum(" in ln and "ZcRtEnv" in ln:
                raise AssertionError(f"Pure leaf function unexpectedly kept ZcRtEnv param:\n{ln}")
        # Verify >= 16384 B non-static fixed array has ZERO raw (int32_t *) pointer casts
        if "(int32_t *)" in v3_c_text:
            raise AssertionError("Strict-aliasing violation: raw (int32_t *) cast found in v3_features.c!")
        # Verify aliased_call_used emits ZERO `restrict` qualifiers (aliasing soundness with pure leaf calls)
        in_aliased_cu = False
        for ln in v3_c_text.splitlines():
            if "zc_fn_aliased_call_used(" in ln and ln.endswith("{"):
                in_aliased_cu = True
            elif in_aliased_cu and ln == "}":
                in_aliased_cu = False
            elif in_aliased_cu and "restrict" in ln:
                raise AssertionError(f"Soundness violation: `restrict` emitted in aliased_call_used:\n{ln}")
        _run_compiled_binary(v3_o3, V3_EXPECTED_STDOUT, "o3:v3_features")

        proc_v3_lto = _run_zclang([
            str(v3_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--flto",
            "-o", str(v3_lto),
        ])
        if proc_v3_lto.returncode != 0 or proc_v3_lto.stderr.strip():
            raise AssertionError(
                f"[o3+flto] v3_features.zc failed rc={proc_v3_lto.returncode}\n"
                f"stderr:\n{proc_v3_lto.stderr}"
            )
        _run_compiled_binary(v3_lto, V3_EXPECTED_STDOUT, "o3+flto:v3_features")
        print("  PASS v3_features.zc (-O3 and -O3 --flto, pure leaf, zero (int32_t*) cast, SIMD/wire/opaque, stack<=32KB)")

        # v3.5 features (unboxed Slice/MutSlice, compact u8/u16/u32 indexing, mask & guard-dominated BCE)
        v35_zc = tmp / "v35_features.zc"
        v35_zc.write_text(V35_FEATURES_SOURCE.lstrip(), encoding="utf-8")
        v35_c = tmp / "v35_features.c"
        v35_o3 = tmp / "v35_features_o3"
        v35_lto = tmp / "v35_features_lto"

        proc_v35 = _run_zclang([
            str(v35_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--emit-c", str(v35_c),
            "-o", str(v35_o3),
        ])
        if proc_v35.returncode != 0 or proc_v35.stderr.strip():
            raise AssertionError(
                f"[o3] v35_features.zc failed rc={proc_v35.returncode}\n"
                f"stderr:\n{proc_v35.stderr}"
            )
        _assert_zero_adhoc_alloc(v35_c)
        _assert_no_double_parens_cond(v35_c)
        _assert_bounded_stack_usage(v35_c)
        v35_c_text = v35_c.read_text(encoding="utf-8")
        for sym in ("Zc_SLRO_", "Zc_SLRW_"):
            if sym not in v35_c_text:
                raise AssertionError(f"[o3] v35_features.zc emitted C11 missing `{sym}`")
        if "ZcRtAnyArray" in v35_c_text:
            raise AssertionError("[o3] v35_features.zc unexpectedly boxed slices/arrays into ZcRtAnyArray")
        # Pure leaf slice functions must omit ZcRtEnv
        for leaf_fn in ("zc_fn_pack_frame_8b", "zc_fn_bce_u8_lut", "zc_fn_bce_guard_while_u32"):
            body_head = _extract_c_fn_body(v35_c_text, leaf_fn).splitlines()[0]
            if "ZcRtEnv" in body_head:
                raise AssertionError(f"Pure leaf slice function unexpectedly kept ZcRtEnv:\n{body_head}")
        # Verify bounds-check elimination actually eliminated zc_rt_check_idx in all 8 BCE kernels!
        for bce_fn in (
            "zc_fn_bce_u8_lut",
            "zc_fn_bce_mask_ring",
            "zc_fn_bce_guard_if_u32",
            "zc_fn_bce_guard_if_u32_cast",
            "zc_fn_bce_guard_while_u32",
            "zc_fn_bce_guard_while_i64",
            "zc_fn_bce_guard_signed_pos",
            "zc_fn_bce_guard_additive",
        ):
            fn_body = _extract_c_fn_body(v35_c_text, bce_fn)
            if "zc_rt_check_idx" in fn_body:
                raise AssertionError(
                    f"[o3] Bounds check was NOT eliminated in `{bce_fn}`:\n{fn_body}"
                )
        # Verify aliasing safety: aliasing call sites must NOT receive restrict slice types,
        # and local FixedArray + local Slice loop must keep runtime zc_rt_disjoint_ranges guard!
        touch_head = _extract_c_fn_body(v35_c_text, "zc_fn_touch_same_lit_slice").splitlines()[0]
        if "Zc_SLRO_R_" in touch_head:
            raise AssertionError(f"[o3] Aliasing literal slice falsely marked restrict:\n{touch_head}")
        cond_head = _extract_c_fn_body(v35_c_text, "zc_fn_copy_cond_alias").splitlines()[0]
        if "Zc_SLRW_R_" in cond_head:
            raise AssertionError(f"[o3] Conditionally reassigned slice falsely marked restrict:\n{cond_head}")
        ov_body = _extract_c_fn_body(v35_c_text, "zc_fn_fixed_plus_local_slice_overlap")
        if "zc_rt_disjoint_ranges" not in ov_body:
            raise AssertionError(f"[o3] Local FixedArray+Slice loop missing runtime disjointness guard:\n{ov_body}")
        _run_compiled_binary(v35_o3, V35_EXPECTED_STDOUT, "o3:v35_features")

        proc_v35_lto = _run_zclang([
            str(v35_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--flto",
            "-o", str(v35_lto),
        ])
        if proc_v35_lto.returncode != 0 or proc_v35_lto.stderr.strip():
            raise AssertionError(
                f"[o3+flto] v35_features.zc failed rc={proc_v35_lto.returncode}\n"
                f"stderr:\n{proc_v35_lto.stderr}"
            )
        _run_compiled_binary(v35_lto, V35_EXPECTED_STDOUT, "o3+flto:v35_features")
        print("  PASS v35_features.zc (-O3 and -O3 --flto, unboxed Slice/MutSlice, 8/8 BCE kernels 0 zc_rt_check_idx, stack<=32KB)")

        # Multi-file `.zc` diamond import test
        imp_root = tmp / "imp_proj"
        imp_main = _write_import_tree(imp_root, V35_IMPORT_FILES)
        imp_c = tmp / "imp_main.c"
        imp_o3 = tmp / "imp_main_o3"
        imp_lto = tmp / "imp_main_lto"

        proc_imp = _run_zclang([
            str(imp_main),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--emit-c", str(imp_c),
            "-o", str(imp_o3),
        ])
        if proc_imp.returncode != 0 or proc_imp.stderr.strip():
            raise AssertionError(
                f"[o3] multi-file import test failed rc={proc_imp.returncode}\n"
                f"stderr:\n{proc_imp.stderr}"
            )
        _assert_zero_adhoc_alloc(imp_c)
        _assert_no_double_parens_cond(imp_c)
        _assert_bounded_stack_usage(imp_c)
        _run_compiled_binary(imp_o3, V35_IMPORT_EXPECTED_STDOUT, "o3:v35_imports")

        proc_imp_lto = _run_zclang([
            str(imp_main),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--flto",
            "-o", str(imp_lto),
        ])
        if proc_imp_lto.returncode != 0 or proc_imp_lto.stderr.strip():
            raise AssertionError(
                f"[o3+flto] multi-file import test failed rc={proc_imp_lto.returncode}\n"
                f"stderr:\n{proc_imp_lto.stderr}"
            )
        _run_compiled_binary(imp_lto, V35_IMPORT_EXPECTED_STDOUT, "o3+flto:v35_imports")
        print("  PASS multi-file .zc diamond imports (-O3 and -O3 --flto, 0 warnings, 0 malloc, stack<=32KB)")

        # v4 features: 32B alignment, 256-bit SIMD (native & --simd scalar), BE wire I/O, buf[a..b], tighter BCE
        v4_zc = tmp / "v4_features.zc"
        v4_zc.write_text(V4_FEATURES_SOURCE.lstrip(), encoding="utf-8")
        v4_c = tmp / "v4_features.c"
        v4_o3 = tmp / "v4_features_o3"
        v4_lto = tmp / "v4_features_lto"
        v4_scalar = tmp / "v4_features_scalar"

        proc_v4 = _run_zclang([
            str(v4_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--emit-c", str(v4_c),
            "-o", str(v4_o3),
        ])
        if proc_v4.returncode != 0 or proc_v4.stderr.strip():
            raise AssertionError(
                f"[o3] v4_features.zc failed rc={proc_v4.returncode}\n"
                f"stderr:\n{proc_v4.stderr}"
            )
        _assert_zero_adhoc_alloc(v4_c)
        _assert_no_double_parens_cond(v4_c)
        _assert_bounded_stack_usage(v4_c)
        v4_c_text = v4_c.read_text(encoding="utf-8")
        align_body = _extract_c_fn_body(v4_c_text, "zc_fn_test_v4_align32")
        for req_alloc in ("zc_rt_lifo_init", "zc_rt_bip_init_left", "zc_rt_bip_init_right"):
            if req_alloc not in align_body:
                raise AssertionError(
                    f"[o3] test_v4_align32 did not exercise `{req_alloc}`:\n{align_body}"
                )
        for bce_fn in (
            "zc_fn_bce_v4_affine_2d_lut",
            "zc_fn_bce_v4_affine_guard_base_k",
            "zc_fn_bce_v4_guard_base_plus_s_u32",
            "zc_fn_bce_v4_monotonic_if_cursor",
            "zc_fn_bce_v4_rans_enc_nested_while",
            "zc_fn_bce_v4_while_cursor_step4",
        ):
            fn_body = _extract_c_fn_body(v4_c_text, bce_fn)
            if "zc_rt_check_idx" in fn_body:
                raise AssertionError(
                    f"[o3] v4 BCE did NOT eliminate zc_rt_check_idx in `{bce_fn}`:\n{fn_body}"
                )
        run_v4 = subprocess.run([str(v4_o3)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if run_v4.returncode != 0:
            raise AssertionError(f"[o3:v4_features] rc={run_v4.returncode}\nstderr:\n{run_v4.stderr}")
        v4_lines = tuple(ln.strip() for ln in run_v4.stdout.splitlines() if ln.strip())
        if len(v4_lines) != 4 or v4_lines[0] != "v4_align32: 246" or v4_lines[2] != "v4_wire_be: 71130":
            raise AssertionError(f"[o3:v4_features] unexpected stdout: {v4_lines}")

        proc_v4_lto = _run_zclang([
            str(v4_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--flto",
            "-o", str(v4_lto),
        ])
        if proc_v4_lto.returncode != 0 or proc_v4_lto.stderr.strip():
            raise AssertionError(
                f"[o3+flto] v4_features.zc failed rc={proc_v4_lto.returncode}\nstderr:\n{proc_v4_lto.stderr}"
            )
        _run_compiled_binary(v4_lto, v4_lines, "o3+flto:v4_features")

        proc_v4_sc = _run_zclang([
            str(v4_zc),
            str(FFI_HELPERS_C),
            "--opt", "O3",
            "--simd", "scalar",
            "-o", str(v4_scalar),
        ])
        if proc_v4_sc.returncode != 0 or proc_v4_sc.stderr.strip():
            raise AssertionError(
                f"[o3+scalar] v4_features.zc failed rc={proc_v4_sc.returncode}\nstderr:\n{proc_v4_sc.stderr}"
            )
        _run_compiled_binary(v4_scalar, v4_lines, "o3+scalar:v4_features")
        print("  PASS v4_features.zc (-O3, -O3 --flto, --simd scalar; 32B align, 256b SIMD, BE wire, buf[a..b], 6/6 v4 BCE 0 checks)")

        # v4 Library Mode (`--emit-lib` + auto `.h` + pure C11 consumer link & multi-threaded TLS run)
        lib_zc = tmp / "zcmylib.zc"
        lib_zc.write_text(V4_LIB_ZC_SOURCE.lstrip(), encoding="utf-8")
        lib_c = tmp / "zcmylib.c"
        lib_obj = tmp / "zcmylib.o"
        lib_hdr = tmp / "zcmylib.h"
        proc_lib = _run_zclang([
            str(lib_zc),
            "--emit-lib",
            "--opt", "O3",
            "--emit-c", str(lib_c),
            "-o", str(lib_obj),
        ])
        if proc_lib.returncode != 0 or proc_lib.stderr.strip():
            raise AssertionError(
                f"[o3:emit-lib] compile failed rc={proc_lib.returncode}\nstderr:\n{proc_lib.stderr}"
            )
        if not lib_obj.is_file() or not lib_hdr.is_file():
            raise AssertionError(f"[o3:emit-lib] expected {lib_obj} and default header {lib_hdr}")
        _assert_zero_adhoc_alloc(lib_c)
        _assert_no_double_parens_cond(lib_c)
        _assert_bounded_stack_usage(lib_c)
        lib_c_text = lib_c.read_text(encoding="utf-8")
        if "int main(" in lib_c_text:
            raise AssertionError("[o3:emit-lib] library mode unexpectedly emitted `int main(`")
        for leaf_export in (
            "zclib_parse_hdr",
            "zclib_make_envelope",
            "zclib_subslice_safe",
            "zclib_bce_overflow_safe_k",
            "zclib_bce_overflow_safe_add",
            "zclib_xor_inplace",
            "zclib_pass_opaque",
        ):
            wbody = _extract_c_fn_body(lib_c_text, leaf_export)
            if "ZcRtEnv" in wbody or "zc_rt_tls_" in wbody:
                raise AssertionError(f"[o3:emit-lib] pure leaf export `{leaf_export}` has ZcRtEnv overhead:\n{wbody}")
            if "restrict" in wbody:
                raise AssertionError(f"[o3:emit-lib] exported function `{leaf_export}` unexpectedly uses `restrict`:\n{wbody}")
        for bce_lib_fn in ("zc_fn_zclib_bce_overflow_safe_k", "zc_fn_zclib_bce_overflow_safe_add"):
            fbody = _extract_c_fn_body(lib_c_text, bce_lib_fn)
            if "zc_rt_check_idx" in fbody:
                raise AssertionError(f"[o3:emit-lib] overflow-safe BCE failed in `{bce_lib_fn}`:\n{fbody}")
        lib_hdr_text = lib_hdr.read_text(encoding="utf-8")
        for req_tok in (
            "#ifndef ",
            'extern "C"',
            "ZcSlice_u8",
            "ZcMutSlice_u8",
            "ZcSlice_i64",
            "PacketHdr",
            "LibHandle",
            "AARA CERTIFIED: OPTIMAL",
            "zclib_parse_hdr(",
            "zclib_xor_inplace(",
            "zclib_pass_opaque(",
            "zclib_region_weighted_sum(",
        ):
            if req_tok not in lib_hdr_text:
                raise AssertionError(f"[o3:emit-lib] generated header missing `{req_tok}`:\n{lib_hdr_text}")

        # Also test explicit `--emit-header <custom.h>`
        custom_hdr = tmp / "custom_api.h"
        custom_obj = tmp / "zcmylib_custom.o"
        proc_lib2 = _run_zclang([
            str(lib_zc),
            "--emit-lib",
            "--emit-header", str(custom_hdr),
            "--opt", "O3",
            "-o", str(custom_obj),
        ])
        if proc_lib2.returncode != 0 or proc_lib2.stderr.strip() or not custom_hdr.is_file():
            raise AssertionError(
                f"[o3:emit-header] failed rc={proc_lib2.returncode}\nstderr:\n{proc_lib2.stderr}"
            )

        consumer_c = tmp / "v4_lib_consumer.c"
        consumer_c.write_text(V4_LIB_CONSUMER_C.lstrip(), encoding="utf-8")
        consumer_bin = tmp / "v4_lib_consumer_o3"
        host_cc = detect_c_compiler("auto")
        cc_cmd = [
            host_cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-UNDEBUG",
            f"-I{tmp}",
            str(consumer_c),
            str(lib_obj),
            "-o",
            str(consumer_bin),
        ] + link_libs_for_compiler(host_cc)
        proc_cons = subprocess.run(cc_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if proc_cons.returncode != 0 or proc_cons.stderr.strip():
            raise AssertionError(
                f"[o3:lib-consumer] C11 consumer compile/link failed rc={proc_cons.returncode}\n"
                f"cmd: {' '.join(cc_cmd)}\nstderr:\n{proc_cons.stderr}"
            )
        _run_compiled_binary(consumer_bin, ("v4_lib_ok: 435200",), "o3:v4_lib_consumer")

        # Also verify `--emit-lib` static archive (.a) with an extra `.c` helper compiles & links cleanly
        lib_a_zc = tmp / "zcmylib_a.zc"
        lib_a_zc.write_text(
            'extern "C" { fn zc_test_helper_add(a: i32, b: i32) -> i32; }\n'
            'pub extern "C" fn zclib_add_plus1(a: i32, b: i32) -> i32 { zc_test_helper_add(a, b) + 1i32 }\n',
            encoding="utf-8",
        )
        lib_a_helper = tmp / "helper_add.c"
        lib_a_helper.write_text("int zc_test_helper_add(int a, int b) { return a + b; }\n", encoding="utf-8")
        lib_a_out = tmp / "libzcmylib_a.a"
        lib_a_hdr = tmp / "libzcmylib_a.h"
        proc_lib_a = _run_zclang([
            str(lib_a_zc),
            str(lib_a_helper),
            "--emit-lib",
            "--opt", "O3",
            "-o", str(lib_a_out),
        ])
        if proc_lib_a.returncode != 0 or proc_lib_a.stderr.strip() or not lib_a_out.is_file() or not lib_a_hdr.is_file():
            raise AssertionError(
                f"[o3:emit-lib-a] failed rc={proc_lib_a.returncode}\nstderr:\n{proc_lib_a.stderr}"
            )
        cons_a_c = tmp / "cons_a.c"
        cons_a_c.write_text(
            '#include <assert.h>\n#include "libzcmylib_a.h"\n'
            'int main(void) { assert(zclib_add_plus1(20, 21) == 42); return 0; }\n',
            encoding="utf-8",
        )
        cons_a_bin = tmp / "cons_a_bin"
        proc_cons_a = subprocess.run(
            [host_cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
             f"-I{tmp}", str(cons_a_c), str(lib_a_out), "-o", str(cons_a_bin)] + link_libs_for_compiler(host_cc),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        if proc_cons_a.returncode != 0 or proc_cons_a.stderr.strip():
            raise AssertionError(f"[o3:emit-lib-a] consumer link failed:\n{proc_cons_a.stderr}")
        _run_compiled_binary(cons_a_bin, (), "o3:emit-lib-a")

        # Negative BCE soundness: nested loop inside `while rev_len < out.len()` and double +1000000
        # inside `if rev_len < out.len()` MUST retain `zc_rt_check_idx` (never over-elide!).
        bce_neg_zc = tmp / "bce_soundness_guard.zc"
        bce_neg_zc.write_text(
            """
fn bce_keep_nested_while(out: Slice<u8>) -> i64 {
    let mut rev_len: i64 = 0;
    let mut acc: i64 = 0;
    while rev_len < out.len() {
        acc = acc + (out[rev_len] as i64);
        for k in 0..10 {
            rev_len = rev_len + 1000000;
        }
        rev_len = rev_len + 1;
    }
    acc
}
fn bce_keep_double_inc(out: MutSlice<u8>, n: i64) -> i64 {
    // dynamic trip count: the whole-function counter range (counter_ranges.py)
    // cannot bound rev_len, so the guard heuristic alone must keep the check.
    let mut rev_len: i64 = 0;
    for i in 0..n {
        if rev_len < out.len() {
            out[rev_len] = 1u8;
            if i >= 0 {
                rev_len = rev_len + 1000000;
            };
            rev_len = rev_len + 1000000;
        };
    }
    rev_len
}
fn main() -> i64 {
    let mut b: [u8; 8] = [1u8; 8];
    bce_keep_nested_while(b[0..8]) + bce_keep_double_inc(mut b[0..8], 4)
}
""".lstrip(),
            encoding="utf-8",
        )
        bce_neg_c = tmp / "bce_soundness_guard.c"
        proc_bneg = _run_zclang([str(bce_neg_zc), "--emit-c", str(bce_neg_c)])
        if proc_bneg.returncode != 0 or proc_bneg.stderr.strip():
            raise AssertionError(f"[o3:bce-neg] failed rc={proc_bneg.returncode}\nstderr:\n{proc_bneg.stderr}")
        bneg_text = bce_neg_c.read_text(encoding="utf-8")
        for keep_fn in ("zc_fn_bce_keep_nested_while", "zc_fn_bce_keep_double_inc"):
            fbody = _extract_c_fn_body(bneg_text, keep_fn)
            if "zc_rt_check_idx" not in fbody:
                raise AssertionError(f"[o3:bce-neg] UNSOUND BCE elision in `{keep_fn}`:\n{fbody}")

        print("  PASS v4 library mode (--emit-lib .o/.a, auto .h + --emit-header, pure C11 consumer -O3 -Wpedantic -Werror, 4-thread TLS, BCE soundness guards)")

        # v4.5 comprehensive ergonomics, Result/?, impl, monomorphized generics, stdlib UDP/time/io
        v45_zc = tmp / "v45_features.zc"
        v45_zc.write_text(V45_FEATURES_SOURCE.lstrip(), encoding="utf-8")
        v45_c = tmp / "v45_features.c"
        v45_o3 = tmp / "v45_features_o3"
        v45_lto = tmp / "v45_features_lto"
        proc_v45 = _run_zclang([str(v45_zc), "--opt", "O3", "--emit-c", str(v45_c), "-o", str(v45_o3)])
        if proc_v45.returncode != 0 or proc_v45.stderr.strip():
            raise AssertionError(f"[o3:v45] failed rc={proc_v45.returncode}\nstderr:\n{proc_v45.stderr}")
        _assert_zero_adhoc_alloc(v45_c)
        _assert_no_double_parens_cond(v45_c)
        _assert_bounded_stack_usage(v45_c)
        v45_c_text = v45_c.read_text(encoding="utf-8")
        # Verify BCE elided checks in while-with-break/continue loop and monomorphized xor_block
        bce_bc_body = _extract_c_fn_body(v45_c_text, "zc_fn_test_bce_while_break_continue")
        if "zc_rt_check_idx" in bce_bc_body:
            raise AssertionError(f"[o3:v45] expected 0 zc_rt_check_idx in test_bce_while_break_continue:\n{bce_bc_body}")
        xor4_body = _extract_c_fn_body(v45_c_text, "zc_fn_xor_block__4")
        if "zc_rt_check_idx" in xor4_body:
            raise AssertionError(f"[o3:v45] expected 0 zc_rt_check_idx in monomorphized xor_block__4:\n{xor4_body}")
        # Verify mut self passes pointer in Counter__bump and no const restrict UB in test_v45_edge_regressions
        bump_head = _extract_c_fn_body(v45_c_text, "zc_fn_Counter__bump").splitlines()[0]
        if "ZcStruct_Counter *" not in bump_head or "ZcRtEnv" in bump_head:
            raise AssertionError(f"[o3:v45] expected pure leaf pointer param in Counter__bump, got: {bump_head}")
        edge_body = _extract_c_fn_body(v45_c_text, "zc_fn_test_v45_edge_regressions")
        if "const ZcStruct_Counter * restrict" in edge_body:
            raise AssertionError(f"[o3:v45] restrict UB: Counter array hoisted as const restrict:\n{edge_body}")
        _run_compiled_binary(v45_o3, V45_EXPECTED_STDOUT, "o3:v45_features")
        proc_v45_lto = _run_zclang([str(v45_zc), "--opt", "O3", "--flto", "-o", str(v45_lto)])
        if proc_v45_lto.returncode != 0 or proc_v45_lto.stderr.strip():
            raise AssertionError(f"[o3+flto:v45] failed rc={proc_v45_lto.returncode}\nstderr:\n{proc_v45_lto.stderr}")
        _run_compiled_binary(v45_lto, V45_EXPECTED_STDOUT, "o3+flto:v45_features")
        print("  PASS v4.5 features (-O3, -O3 --flto, 0 malloc, stack<=32KB, single-eval +=, break/continue region unwind, Result/?, impl mut self, monomorphized <T, const N>, std/net+time+io)")

        # ZC 1.0 adversarial suite via `bin/zc` (-O3, -O3 --flto, scalar SIMD + Big-Endian -Wpedantic, BCE zero-check)
        zc10_zc = tmp / "zc10_adversarial.zc"
        zc10_zc.write_text(ZC10_ADVERSARIAL_SOURCE.lstrip(), encoding="utf-8")
        zc10_c = tmp / "zc10_adversarial.c"
        zc10_o3 = tmp / "zc10_adversarial_o3"
        zc10_lto = tmp / "zc10_adversarial_lto"
        proc_zc10 = _run_zc([str(zc10_zc), "--opt", "O3", "--emit-c", str(zc10_c), "-o", str(zc10_o3)])
        if proc_zc10.returncode != 0 or proc_zc10.stderr.strip():
            raise AssertionError(f"[o3:zc10] bin/zc failed rc={proc_zc10.returncode}\nstderr:\n{proc_zc10.stderr}")
        _assert_zero_adhoc_alloc(zc10_c)
        _assert_no_double_parens_cond(zc10_c)
        _assert_bounded_stack_usage(zc10_c)
        zc10_c_text = zc10_c.read_text(encoding="utf-8")
        for bce_fn in ("zc_fn_bce_u6_fixed", "zc_fn_bce_u6_slice"):
            fbody = _extract_c_fn_body(zc10_c_text, bce_fn)
            if "zc_rt_check_idx" in fbody:
                raise AssertionError(f"[o3:zc10] expected 0 zc_rt_check_idx in {bce_fn}:\n{fbody}")
        _run_compiled_binary(zc10_o3, (), "o3:zc10_adversarial")
        proc_zc10_lto = _run_zc([str(zc10_zc), "--opt", "O3", "--flto", "-o", str(zc10_lto)])
        if proc_zc10_lto.returncode != 0 or proc_zc10_lto.stderr.strip():
            raise AssertionError(f"[o3+flto:zc10] bin/zc failed rc={proc_zc10_lto.returncode}\nstderr:\n{proc_zc10_lto.stderr}")
        _run_compiled_binary(zc10_lto, (), "o3+flto:zc10_adversarial")
        # Scalar SIMD + Big-Endian -Wpedantic -Werror parity check
        zc10_be_bin = tmp / "zc10_adversarial_be"
        proc_zc10_be = subprocess.run(
            [
                host_cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                "-DZC_RT_FORCE_SCALAR_SIMD", "-DZC_RT_LITTLE_ENDIAN=0",
                f"-I{REPO_ROOT / 'csrc'}", str(zc10_c), str(FFI_HELPERS_C), "-o", str(zc10_be_bin),
            ] + link_libs_for_compiler(host_cc),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        if proc_zc10_be.returncode != 0 or proc_zc10_be.stderr.strip():
            raise AssertionError(f"[o3:zc10-be] scalar+BE compile failed:\n{proc_zc10_be.stderr}")
        _run_compiled_binary(zc10_be_bin, (), "o3:zc10_adversarial_be")

        # Multi-file ZC 1.0 module `pub` visibility + UFCS positive test
        vis_dir = tmp / "zc10_vis_ok"
        vis_dir.mkdir(parents=True, exist_ok=True)
        (vis_dir / "mod_box.zc").write_text(ZC10_VIS_MODULE.lstrip(), encoding="utf-8")
        vis_main = vis_dir / "main.zc"
        vis_main.write_text(
            'import "mod_box.zc"\n'
            "fn main() -> i32 {\n"
            "    b := make_box(10)\n"
            "    b.add_box(32)\n"
            "    cold if b.x != 42 => return 1\n"
            "    0i32\n"
            "}\n",
            encoding="utf-8",
        )
        vis_bin = tmp / "zc10_vis_ok_bin"
        proc_vis = _run_zc([str(vis_main), "--opt", "O3", "-o", str(vis_bin)])
        if proc_vis.returncode != 0 or proc_vis.stderr.strip():
            raise AssertionError(f"[o3:zc10-vis] failed rc={proc_vis.returncode}\nstderr:\n{proc_vis.stderr}")
        _run_compiled_binary(vis_bin, (), "o3:zc10_vis_ok")
        print("  PASS ZC 1.0 adversarial suite (bin/zc, -O3/-flto/scalar+BE, Auto=16/Extern=24/Packed=8, u6 0-BCE, single-eval chained cmp, exact mixed cmp, labeled region/bipolar unwind, pub visibility + UFCS)")

        # ZC 1.0 Pass B suite: CLI prog + `zc run`, `comptime`, `cimport` (synthetic C/Zig ABI + real zcrudp), scalar+BE
        # 1. CLI prog name check (`zc` vs `zclang`)
        h_zc = _run_zc(["--help"])
        h_zcl = _run_zclang(["--help"])
        if h_zc.returncode != 0 or not h_zc.stdout.lstrip().startswith("usage: zc "):
            raise AssertionError(f"[o3:cli] expected `usage: zc ` from bin/zc --help, got:\n{h_zc.stdout}")
        if h_zcl.returncode != 0 or not h_zcl.stdout.lstrip().startswith("usage: zclang "):
            raise AssertionError(f"[o3:cli] expected `usage: zclang ` from bin/zclang --help, got:\n{h_zcl.stdout}")

        # 2. `bin/zc run` & `--run` execution, stdout forwarding, exit code forwarding, temp cleanup
        run_ex10 = _run_zc(["run", str(EXAMPLES_DIR / "10_comptime_cimport.zc")])
        if run_ex10.returncode != 0 or run_ex10.stderr.strip():
            raise AssertionError(
                f"[o3:zc-run] example 10 failed rc={run_ex10.returncode}\nstdout:\n{run_ex10.stdout}\nstderr:\n{run_ex10.stderr}"
            )
        run_exit_zc = tmp / "zc_run_exit42.zc"
        run_exit_zc.write_text(
            'import "std/io"\n'
            'fn main() -> i32 {\n'
            '    print_i64("zc_run_ok", 42)\n'
            '    42i32\n'
            '}\n',
            encoding="utf-8",
        )
        r42 = _run_zc(["run", str(run_exit_zc), "extra_arg1", "--extra2"])
        if r42.returncode != 42 or r42.stdout.strip() != "zc_run_ok: 42":
            raise AssertionError(
                f"[o3:zc-run] expected rc=42 stdout='zc_run_ok: 42', got rc={r42.returncode} stdout={r42.stdout!r} stderr={r42.stderr!r}"
            )
        r42_flag = _run_zc(["--run", str(run_exit_zc)])
        if r42_flag.returncode != 42 or r42_flag.stdout.strip() != "zc_run_ok: 42":
            raise AssertionError(
                f"[o3:zc--run] expected rc=42 stdout='zc_run_ok: 42', got rc={r42_flag.returncode} stdout={r42_flag.stdout!r}"
            )

        # 3. `comptime if` (top-level & in-fn, --target-os windows vs linux, untaken branch pruning) + `comptime { ... }` + `comptime fn`
        ct_src = """
comptime if target.os == "windows" {
    cimport "nonexistent_windows_only_header.h"
    const OS_CODE: i32 := 101i32
    fn bad_win_only() -> i32 { undefined_windows_symbol() }
} else comptime if target.os == "macos" {
    const OS_CODE: i32 := 102i32
} else {
    const OS_CODE: i32 := 103i32
}

comptime fn ct_mix_step(v: u8, idx: i64) -> u8 {
    x := u8(idx)
    w := (v +% x) ^ u8(idx * 3)
    switch (idx & 3) {
        0 => w +| 5u8
        1 => w -| 1u8
        2 => w *% 3u8
        _ => w ^ 0x5Au8
    }
}

const TOP_LUT: u8[16] := comptime {
    out: u8[16] := [0u8; 16]
    acc := 7u8
    i := 0
    while i < 16 {
        acc = ct_mix_step(acc, i)
        out[i] = acc
        i += 1
    }
    out
}

fn main() -> i32 {
    const LOCAL_LUT: u8[16] := comptime {
        arr: u8[16] := [0u8; 16]
        for k in 0..16 {
            arr[k] = TOP_LUT[15 - k]
        }
        arr
    }
    picked := comptime if target.os == "windows" {
        undefined_expr_pruned()
    } else {
        OS_CODE
    }
    comptime if target.arch == "aarch64" {
        arch_tag := 1i32
    } else {
        arch_tag := 2i32
    }
    cold if picked != 103i32 or arch_tag != 2i32 => return 1i32
    cold if TOP_LUT[0] != LOCAL_LUT[15] or TOP_LUT[15] != LOCAL_LUT[0] => return 2i32
    cold if TOP_LUT[0] != 12u8 => return 3i32
    0i32
}
"""
        ct_zc = tmp / "zc10_comptime_suite.zc"
        ct_zc.write_text(ct_src.lstrip(), encoding="utf-8")
        ct_c = tmp / "zc10_comptime_suite.c"
        ct_bin = tmp / "zc10_comptime_suite_bin"
        proc_ct = _run_zc([
            str(ct_zc), "--target-os", "linux", "--target-arch", "x86_64",
            "--opt", "O3", "--emit-c", str(ct_c), "-o", str(ct_bin),
        ])
        if proc_ct.returncode != 0 or proc_ct.stderr.strip():
            raise AssertionError(f"[o3:comptime] failed rc={proc_ct.returncode}\nstderr:\n{proc_ct.stderr}")
        _assert_zero_adhoc_alloc(ct_c)
        ct_c_text = ct_c.read_text(encoding="utf-8")
        if "static const" not in ct_c_text or "zc_const_TOP_LUT" not in ct_c_text:
            raise AssertionError("[o3:comptime] expected `static const` TOP_LUT in emitted C11")
        if ct_c_text.count("static const") < 2:
            raise AssertionError("[o3:comptime] expected both top-level and local `static const` LUTs in emitted C11")
        _run_compiled_binary(ct_bin, (), "o3:zc10_comptime_suite")

        # Verify `--target-os windows` deterministically enters the windows branch (and fails on nonexistent_windows_only_header.h)
        proc_ct_win = _run_zc([str(ct_zc), "--target-os", "windows", "--check-only"])
        if proc_ct_win.returncode != 1 or "[E0002]" not in proc_ct_win.stderr:
            raise AssertionError(
                f"[o3:comptime-win] expected --target-os windows to enter win branch & fail E0002, got rc={proc_ct_win.returncode}\n{proc_ct_win.stderr}"
            )
        # Verify `--target-os macos` + `--target-arch aarch64` deterministically evaluates macos/aarch64 metadata
        ct_cross_zc = tmp / "zc10_comptime_cross.zc"
        ct_cross_zc.write_text(
            'fn main() -> i32 {\n'
            '    os_v := comptime if target.os == "windows" { 1i32 } else comptime if target.os == "macos" { 2i32 } else { 3i32 }\n'
            '    ar_v := comptime if target.arch == "aarch64" { 10i32 } else { 20i32 }\n'
            '    cold if os_v != 2i32 or ar_v != 10i32 => return 1i32\n'
            '    0i32\n'
            '}\n',
            encoding="utf-8",
        )
        ct_cross_bin = tmp / "zc10_comptime_cross_bin"
        proc_cross = _run_zc([
            str(ct_cross_zc), "--target-os", "macos", "--target-arch", "aarch64", "-o", str(ct_cross_bin)
        ])
        if proc_cross.returncode != 0 or proc_cross.stderr.strip():
            raise AssertionError(f"[o3:comptime-cross] failed rc={proc_cross.returncode}\n{proc_cross.stderr}")
        _run_compiled_binary(ct_cross_bin, (), "o3:zc10_comptime_cross")

        # 4. Synthetic C/Zig-ABI `cimport` test (#define, enum, typedef struct, opaque, static inline, variadic/fnptr skip, dedup)
        ci_dir = tmp / "cimport_synth"
        ci_dir.mkdir(parents=True, exist_ok=True)
        (ci_dir / "synth_cabi.h").write_text(
            "#ifndef SYNTH_CABI_H\n"
            "#define SYNTH_CABI_H\n"
            "#include <stdint.h>\n"
            "#include <stdbool.h>\n"
            "#ifdef __cplusplus\n"
            'extern "C" {\n'
            "#endif\n"
            "#define SYNTH_BASE 10U\n"
            "#define SYNTH_SCALE (SYNTH_BASE * 4U + 2U)\n"
            "#define SYNTH_MAX(a, b) ((a) > (b) ? (a) : (b))\n"
            "typedef enum {\n"
            "    SYNTH_MODE_ADD = 1,\n"
            "    SYNTH_MODE_XOR = 2\n"
            "} SynthMode;\n"
            "typedef struct {\n"
            "    uint32_t x;\n"
            "    uint32_t y;\n"
            "    uint8_t tag[4];\n"
            "} SynthVec;\n"
            "typedef struct SynthCtx SynthCtx;\n"
            "SynthCtx *synth_ctx_open(uint32_t seed);\n"
            "uint32_t synth_ctx_step(SynthCtx *ctx, const SynthVec *v, SynthMode mode);\n"
            "void synth_ctx_close(SynthCtx *ctx);\n"
            "int synth_variadic_ignored(const char *fmt, ...);\n"
            "void synth_cb_ignored(void (*cb)(int));\n"
            "static inline uint32_t synth_inline_mix(uint32_t a, uint32_t b) {\n"
            "    return (a ^ b) + SYNTH_SCALE;\n"
            "}\n"
            "#ifdef __cplusplus\n"
            "}\n"
            "#endif\n"
            "#endif\n",
            encoding="utf-8",
        )
        (ci_dir / "synth_cabi.c").write_text(
            '#include "synth_cabi.h"\n'
            "struct SynthCtx { uint32_t acc; };\n"
            "static struct SynthCtx g_ctx_slot;\n"
            "SynthCtx *synth_ctx_open(uint32_t seed) { g_ctx_slot.acc = seed; return &g_ctx_slot; }\n"
            "uint32_t synth_ctx_step(SynthCtx *ctx, const SynthVec *v, SynthMode mode) {\n"
            "    uint32_t s = v->x + v->y + (uint32_t)v->tag[0];\n"
            "    ctx->acc = (mode == SYNTH_MODE_XOR) ? (ctx->acc ^ s) : (ctx->acc + s);\n"
            "    return ctx->acc;\n"
            "}\n"
            "void synth_ctx_close(SynthCtx *ctx) { if (ctx) ctx->acc = 0U; }\n",
            encoding="utf-8",
        )
        (ci_dir / "main.zc").write_text(
            'cimport "synth_cabi.h"\n'
            'cimport "synth_cabi.h"\n'
            "fn main() -> i32 {\n"
            "    cold if SYNTH_BASE != 10u32 or SYNTH_SCALE != 42u32 => return 1i32\n"
            "    cold if synth_inline_mix(5u32, 3u32) != 48u32 => return 2i32\n"
            "    v := zeroed[SynthVec]()\n"
            "    v.x = 10u32\n"
            "    v.y = 20u32\n"
            "    ctx := synth_ctx_open(100u32)\n"
            "    r1 := synth_ctx_step(ctx, as_ptr(v), SYNTH_MODE_ADD)\n"
            "    r2 := synth_ctx_step(ctx, as_ptr(v), SYNTH_MODE_XOR)\n"
            "    synth_ctx_close(ctx)\n"
            "    cold if r1 != 130u32 or r2 != (130u32 ^ 30u32) => return 3i32\n"
            "    0i32\n"
            "}\n",
            encoding="utf-8",
        )
        ci_c = ci_dir / "main.c"
        ci_bin = ci_dir / "main_bin"
        proc_ci = _run_zc([
            str(ci_dir / "main.zc"), str(ci_dir / "synth_cabi.c"),
            "--opt", "O3", "--emit-c", str(ci_c), "-o", str(ci_bin),
        ])
        if proc_ci.returncode != 0 or proc_ci.stderr.strip():
            raise AssertionError(f"[o3:cimport-synth] failed rc={proc_ci.returncode}\nstderr:\n{proc_ci.stderr}")
        _assert_zero_adhoc_alloc(ci_c)
        ci_c_text = ci_c.read_text(encoding="utf-8")
        if ci_c_text.count('#include "synth_cabi.h"') != 1:
            raise AssertionError("[o3:cimport-synth] expected deduplicated single #include \"synth_cabi.h\"")
        if "extern uint32_t synth_inline_mix" in ci_c_text:
            raise AssertionError("[o3:cimport-synth] must NOT emit conflicting extern proto for cimport static inline")
        _run_compiled_binary(ci_bin, (), "o3:cimport_synth")

        # 5. Advanced Pass B edge cases: cimport raw 1D/2D arrays (assign/compound/subslice/copy/SIMD/as_ptr),
        #    #if 0 dead blocks, self-ref struct ptrs, trailing const, C casts/~0U defines, dup defines,
        #    ../ relative cimport, 2D static-const comptime LUT, comptime fn stmt-if, generic comptime-if,
        #    and --emit-lib + cimport opaque/struct C11 consumer!
        adv_dir = tmp / "pass_b_adv"
        (adv_dir / "common").mkdir(parents=True, exist_ok=True)
        (adv_dir / "sub").mkdir(parents=True, exist_ok=True)
        (adv_dir / "common" / "rel.h").write_text(
            "#include <stdint.h>\n"
            "#define SHARED_MAGIC 42\n"
            "#define REL_CAST ((uint32_t)99U)\n"
            "#define REL_MASK (~0U)\n"
            "static inline uint32_t rel_mul2(uint32_t x) { return x * 2U; }\n",
            encoding="utf-8",
        )
        (adv_dir / "sub" / "adv_cabi.h").write_text(
            "#ifndef ADV_CABI_H\n"
            "#define ADV_CABI_H\n"
            "#include <stdint.h>\n"
            "#define SHARED_MAGIC 42\n"
            "#if 0\n"
            "#define ADV_PICK 999\n"
            "typedef struct { int dead_field; } DeadStruct;\n"
            "#else\n"
            "#define ADV_PICK 7\n"
            "#endif\n"
            "typedef struct PtTag { uint32_t x; uint32_t y; } Pt;\n"
            "typedef struct { uint8_t buf[16]; Pt pts[2]; uint8_t mat[2][2]; } AdvRec;\n"
            "typedef struct NodeTag { struct NodeTag *next; uint32_t val; } Node;\n"
            "typedef struct OpCtx OpCtx;\n"
            "extern uint32_t adv_op_get(OpCtx *h);\n"
            "static inline uint32_t adv_pt_x(struct PtTag const *p) { return p->x; }\n"
            "static inline uint32_t adv_node_val(const Node *n) { return n->val; }\n"
            "#endif\n",
            encoding="utf-8",
        )
        (adv_dir / "sub" / "adv_main.zc").write_text(
            'cimport "../common/rel.h"\n'
            'cimport "adv_cabi.h"\n'
            "comptime fn pick_bits() -> u32 {\n"
            "    comptime if target.ptr_bits == 64 {\n"
            "        bits := 64u32\n"
            "    } else {\n"
            "        bits := 32u32\n"
            "    }\n"
            "    bits\n"
            "}\n"
            "const LUT2D: [[u8; 4]; 2] := comptime {\n"
            "    t: [[u8; 4]; 2] := [[0u8; 4]; 2]\n"
            "    for r in 0..2 {\n"
            "        for c in 0..4 {\n"
            "            t[r][c] = u8(r * 10 + c)\n"
            "        }\n"
            "    }\n"
            "    t\n"
            "}\n"
            "fn gen_id[T](x: T) -> T {\n"
            "    comptime if target.os == \"windows\" { x } else { x }\n"
            "}\n"
            "fn main() -> i32 {\n"
            "    cold if SHARED_MAGIC != 42i32 or ADV_PICK != 7i32 => return 1i32\n"
            "    cold if REL_CAST != 99u32 or REL_MASK != 0xFFFFFFFFu32 or rel_mul2(5u32) != 10u32 => return 2i32\n"
            "    cold if pick_bits() != 64u32 or LUT2D[1][3] != 13u8 or gen_id[u32](9u32) != 9u32 => return 3i32\n"
            "    r := zeroed[AdvRec]()\n"
            "    r.buf[0] = 5u8\n"
            "    r.buf[1] += 11u8\n"
            "    r.buf[15] = 99u8\n"
            "    r.pts[1].x = 77u32\n"
            "    r.mat[0][1] = 8u8\n"
            "    r.mat[1][0] = 3u8\n"
            "    s := r.buf[0..16]\n"
            "    cp := r.buf\n"
            "    row1 := r.mat[1]\n"
            "    vec := u8x16_load(r.buf, 0)\n"
            "    out := [0u8; 16]\n"
            "    u8x16_store(out, 0, vec)\n"
            "    cold if s[0] != 5u8 or r.buf[1] != 11u8 or cp[15] != 99u8 or out[15] != 99u8 => return 4i32\n"
            "    cold if r.mat[0][1] != 8u8 or row1[0] != 3u8 or adv_pt_x(as_ptr(r.pts[1])) != 77u32 => return 5i32\n"
            "    n := zeroed[Node]()\n"
            "    n.val = 55u32\n"
            "    cold if adv_node_val(as_ptr(n)) != 55u32 => return 6i32\n"
            "    0i32\n"
            "}\n",
            encoding="utf-8",
        )
        adv_c = adv_dir / "adv_main.c"
        adv_bin = adv_dir / "adv_bin"
        proc_adv = _run_zc([str(adv_dir / "sub" / "adv_main.zc"), "--opt", "O3", "--emit-c", str(adv_c), "-o", str(adv_bin)])
        if proc_adv.returncode != 0 or proc_adv.stderr.strip():
            raise AssertionError(f"[o3:pass-b-adv] failed rc={proc_adv.returncode}\nstderr:\n{proc_adv.stderr}")
        adv_c_text = adv_c.read_text(encoding="utf-8")
        if "static const" not in adv_c_text or "zc_const_LUT2D" not in adv_c_text:
            raise AssertionError("[o3:pass-b-adv] expected 2D comptime LUT2D lowered to static const")
        _assert_zero_adhoc_alloc(adv_c)
        _run_compiled_binary(adv_bin, (), "o3:pass_b_adv")

        # --emit-lib + cimport (opaque forward typedef struct OpCtx OpCtx; + struct by value)
        (adv_dir / "sub" / "adv_lib.zc").write_text(
            'cimport "adv_cabi.h"\n'
            'pub extern "C" fn zc_wrap_op(h: OpCtx, p: Pt) -> u32 {\n'
            "    adv_op_get(h) + p.x + p.y\n"
            "}\n",
            encoding="utf-8",
        )
        adv_lib_a = adv_dir / "libadv.a"
        proc_adv_lib = _run_zc([str(adv_dir / "sub" / "adv_lib.zc"), "--emit-lib", "--opt", "O3", "-o", str(adv_lib_a)])
        if proc_adv_lib.returncode != 0 or proc_adv_lib.stderr.strip():
            raise AssertionError(f"[o3:pass-b-emit-lib] failed:\n{proc_adv_lib.stderr}")
        adv_cons_c = adv_dir / "consumer.c"
        adv_cons_c.write_text(
            '#include "libadv.h"\n'
            "struct OpCtx { uint32_t v; };\n"
            "uint32_t adv_op_get(OpCtx *h) { return h ? h->v : 0U; }\n"
            "int main(void) {\n"
            "    struct OpCtx c = { 100U };\n"
            "    Pt p = { 20U, 3U };\n"
            "    return (zc_wrap_op(&c, p) == 123U) ? 0 : 1;\n"
            "}\n",
            encoding="utf-8",
        )
        adv_cons_bin = adv_dir / "consumer_bin"
        proc_adv_cons = subprocess.run(
            [
                host_cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                f"-I{adv_dir}", f"-I{adv_dir / 'sub'}", str(adv_cons_c), str(adv_lib_a),
                "-o", str(adv_cons_bin),
            ] + link_libs_for_compiler(host_cc),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        if proc_adv_cons.returncode != 0 or proc_adv_cons.stderr.strip():
            raise AssertionError(f"[o3:pass-b-emit-lib-consumer] failed:\n{proc_adv_cons.stderr}")
        _run_compiled_binary(adv_cons_bin, (), "o3:pass_b_emit_lib_cimport")

        # 6. Example 10 scalar SIMD + Big-Endian -Wpedantic -Werror parity check
        ex10_c = tmp / "ex10_be.c"
        ex10_be_bin = tmp / "ex10_be_bin"
        proc_ex10_c = _run_zc([str(EXAMPLES_DIR / "10_comptime_cimport.zc"), "--emit-c", str(ex10_c)])
        if proc_ex10_c.returncode != 0 or proc_ex10_c.stderr.strip():
            raise AssertionError(f"[o3:ex10-emit] failed:\n{proc_ex10_c.stderr}")
        std_shim_c = REPO_ROOT / "csrc" / "zclang_std_shim.c"
        proc_ex10_be = subprocess.run(
            [
                host_cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wno-psabi", "-UNDEBUG",
                "-DZC_RT_FORCE_SCALAR_SIMD", "-DZC_RT_LITTLE_ENDIAN=0",
                f"-I{REPO_ROOT / 'csrc'}", str(ex10_c), str(std_shim_c), "-o", str(ex10_be_bin),
            ] + link_libs_for_compiler(host_cc),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        if proc_ex10_be.returncode != 0 or proc_ex10_be.stderr.strip():
            raise AssertionError(f"[o3:ex10-be] scalar+BE compile failed:\n{proc_ex10_be.stderr}")
        _run_compiled_binary(ex10_be_bin, (), "o3:ex10_scalar_be")
        print("  PASS ZC 1.0 Pass B suite (zc prog/run/--run, comptime if/block/fn/static-const/cross-target, synthetic & zcrudp cimport, ex10 scalar+BE)")

        # Runtime OOB trap tests (hoisted loops & fixed arrays MUST trap cleanly on OOB)
        for trap_name, trap_src in OOB_TRAP_CASES:
            t_zc = tmp / f"{trap_name}.zc"
            t_zc.write_text(trap_src.lstrip(), encoding="utf-8")
            t_bin = tmp / f"{trap_name}_bin"
            proc_t = _run_zclang([str(t_zc), "--opt", "O3", "-o", str(t_bin)])
            if proc_t.returncode != 0 and "error[E2050]" in proc_t.stderr:
                print(f"  PASS {trap_name} (caught statically at compile time via E2050)")
                continue
            # Synthetic OOB trap fixtures may intentionally leave shadowed/dummy locals unread (W2002)
            non_w2002_err = (
                proc_t.stderr.strip() != ""
                and "warning[W2002]" not in proc_t.stderr
            )
            if proc_t.returncode != 0 or non_w2002_err:
                raise AssertionError(
                    f"[o3:{trap_name}] compile failed rc={proc_t.returncode}\nstderr:\n{proc_t.stderr}"
                )
            run_t = subprocess.run(
                [str(t_bin)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            if run_t.returncode == 0 or "zclang runtime trap" not in run_t.stderr:
                raise AssertionError(
                    f"[o3:{trap_name}] expected runtime OOB trap, got rc={run_t.returncode}\n"
                    f"stdout:\n{run_t.stdout}\nstderr:\n{run_t.stderr}"
                )
            print(f"  PASS {trap_name} (trapped cleanly on OOB)")


def run_sanitizers_mode() -> None:
    print("[mode=sanitizers] Probing UBSan+ASan (-Wpedantic) and TSan on host toolchain...")
    cc = detect_c_compiler("auto")
    with tempfile.TemporaryDirectory(prefix="zclang_e2e_san_") as td:
        tmp = Path(td)
        if not probe_ubasan_supported(cc):
            print("  SKIPPED: UBSan+ASan not available on this toolchain")
        else:
            for ex in EXAMPLES:
                src_zc = EXAMPLES_DIR / ex.filename
                bin_san = tmp / f"{src_zc.stem}_ubasan"
                proc = _run_zclang([
                    str(src_zc),
                    str(FFI_HELPERS_C),
                    "--sanitize", "ubasan",
                    "-o", str(bin_san),
                ])
                if proc.returncode != 0 or proc.stderr.strip():
                    raise AssertionError(
                        f"[ubasan] {ex.filename} compile failed rc={proc.returncode}\n"
                        f"stderr:\n{proc.stderr}"
                    )
                _run_compiled_binary(bin_san, ex.expected_stdout, f"ubasan:{ex.filename}")
                print(f"  PASS {ex.filename} (UBSan+ASan -Wpedantic)")

            g2_zc = tmp / "gate2_regressions.zc"
            g2_zc.write_text(GATE2_POS_REGRESSION_SOURCE.lstrip(), encoding="utf-8")
            g2_san = tmp / "gate2_regressions_ubasan"
            proc_g2_san = _run_zclang([
                str(g2_zc),
                str(FFI_HELPERS_C),
                "--sanitize", "ubasan",
                "-o", str(g2_san),
            ])
            if proc_g2_san.returncode != 0 or proc_g2_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan] gate2_regressions.zc compile failed rc={proc_g2_san.returncode}\n"
                    f"stderr:\n{proc_g2_san.stderr}"
                )
            _run_compiled_binary(g2_san, GATE2_EXPECTED_STDOUT, "ubasan:gate2_regressions")
            print("  PASS gate2_regressions.zc (UBSan+ASan -Wpedantic)")

            v2_zc = tmp / "v2_perf_and_types.zc"
            v2_zc.write_text(V2_PERF_AND_TYPES_SOURCE.lstrip(), encoding="utf-8")
            v2_san = tmp / "v2_perf_and_types_ubasan"
            proc_v2_san = _run_zclang([
                str(v2_zc),
                str(FFI_HELPERS_C),
                "--sanitize", "ubasan",
                "-o", str(v2_san),
            ])
            if proc_v2_san.returncode != 0 or proc_v2_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan] v2_perf_and_types.zc compile failed rc={proc_v2_san.returncode}\n"
                    f"stderr:\n{proc_v2_san.stderr}"
                )
            _run_compiled_binary(v2_san, V2_EXPECTED_STDOUT, "ubasan:v2_perf_and_types")
            print("  PASS v2_perf_and_types.zc (UBSan+ASan -Wpedantic)")

            v2h_zc = tmp / "v2_hardening.zc"
            v2h_zc.write_text(V2_HARDENING_REGRESSION_SOURCE.lstrip(), encoding="utf-8")
            v2h_san = tmp / "v2_hardening_ubasan"
            proc_v2h_san = _run_zclang([
                str(v2h_zc),
                str(FFI_HELPERS_C),
                "--sanitize", "ubasan",
                "-o", str(v2h_san),
            ])
            if proc_v2h_san.returncode != 0 or proc_v2h_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan] v2_hardening.zc compile failed rc={proc_v2h_san.returncode}\n"
                    f"stderr:\n{proc_v2h_san.stderr}"
                )
            _run_compiled_binary(v2h_san, V2_HARDENING_EXPECTED_STDOUT, "ubasan:v2_hardening")
            print("  PASS v2_hardening.zc (UBSan+ASan -Wpedantic)")

            v3_zc = tmp / "v3_features.zc"
            v3_zc.write_text(V3_FEATURES_SOURCE.lstrip(), encoding="utf-8")
            v3_san = tmp / "v3_features_ubasan"
            proc_v3_san = _run_zclang([
                str(v3_zc),
                str(FFI_HELPERS_C),
                "--sanitize", "ubasan",
                "-o", str(v3_san),
            ])
            if proc_v3_san.returncode != 0 or proc_v3_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan] v3_features.zc compile failed rc={proc_v3_san.returncode}\n"
                    f"stderr:\n{proc_v3_san.stderr}"
                )
            _run_compiled_binary(v3_san, V3_EXPECTED_STDOUT, "ubasan:v3_features")
            print("  PASS v3_features.zc (UBSan+ASan -Wpedantic)")

            v35_zc = tmp / "v35_features.zc"
            v35_zc.write_text(V35_FEATURES_SOURCE.lstrip(), encoding="utf-8")
            v35_san = tmp / "v35_features_ubasan"
            proc_v35_san = _run_zclang([
                str(v35_zc),
                str(FFI_HELPERS_C),
                "--sanitize", "ubasan",
                "-o", str(v35_san),
            ])
            if proc_v35_san.returncode != 0 or proc_v35_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan] v35_features.zc compile failed rc={proc_v35_san.returncode}\n"
                    f"stderr:\n{proc_v35_san.stderr}"
                )
            _run_compiled_binary(v35_san, V35_EXPECTED_STDOUT, "ubasan:v35_features")
            print("  PASS v35_features.zc (UBSan+ASan -Wpedantic)")

            imp_main = _write_import_tree(tmp / "imp_san", V35_IMPORT_FILES)
            imp_san = tmp / "imp_main_ubasan"
            proc_imp_san = _run_zclang([
                str(imp_main),
                str(FFI_HELPERS_C),
                "--sanitize", "ubasan",
                "-o", str(imp_san),
            ])
            if proc_imp_san.returncode != 0 or proc_imp_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan] multi-file import test compile failed rc={proc_imp_san.returncode}\n"
                    f"stderr:\n{proc_imp_san.stderr}"
                )
            _run_compiled_binary(imp_san, V35_IMPORT_EXPECTED_STDOUT, "ubasan:v35_imports")
            print("  PASS multi-file .zc diamond imports (UBSan+ASan -Wpedantic)")

            # v4 features under UBSan+ASan (explicit 32B alignment + 256b SIMD + BE wire + sub-slice + BCE)
            v4_zc = tmp / "v4_features.zc"
            v4_zc.write_text(V4_FEATURES_SOURCE.lstrip(), encoding="utf-8")
            v4_san = tmp / "v4_features_ubasan"
            proc_v4_san = _run_zclang([
                str(v4_zc),
                str(FFI_HELPERS_C),
                "--sanitize", "ubasan",
                "-o", str(v4_san),
            ])
            if proc_v4_san.returncode != 0 or proc_v4_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan] v4_features.zc compile failed rc={proc_v4_san.returncode}\n"
                    f"stderr:\n{proc_v4_san.stderr}"
                )
            run_v4_san = subprocess.run(
                [str(v4_san)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
            )
            if run_v4_san.returncode != 0:
                raise AssertionError(
                    f"[ubasan:v4_features] runtime failed rc={run_v4_san.returncode}\n"
                    f"stdout:\n{run_v4_san.stdout}\nstderr:\n{run_v4_san.stderr}"
                )
            v4_san_lines = tuple(ln.strip() for ln in run_v4_san.stdout.splitlines() if ln.strip())
            if len(v4_san_lines) != 4 or v4_san_lines[0] != "v4_align32: 246" or v4_san_lines[2] != "v4_wire_be: 71130":
                raise AssertionError(f"[ubasan:v4_features] unexpected stdout: {v4_san_lines}")
            print("  PASS v4_features.zc (UBSan+ASan -Wpedantic; 32B alignment + 256b SIMD + BE wire + buf[a..b])")

            # v4 Library Mode under UBSan+ASan with pure C11 consumer
            lib_zc = tmp / "zcmylib.zc"
            lib_zc.write_text(V4_LIB_ZC_SOURCE.lstrip(), encoding="utf-8")
            lib_san_obj = tmp / "zcmylib_san.o"
            lib_san_hdr = tmp / "zcmylib.h"
            proc_lib_san = _run_zclang([
                str(lib_zc),
                "--emit-lib",
                "--emit-header", str(lib_san_hdr),
                "--sanitize", "ubasan",
                "-o", str(lib_san_obj),
            ])
            if proc_lib_san.returncode != 0 or proc_lib_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan:emit-lib] compile failed rc={proc_lib_san.returncode}\nstderr:\n{proc_lib_san.stderr}"
                )
            consumer_c = tmp / "v4_lib_consumer.c"
            consumer_c.write_text(V4_LIB_CONSUMER_C.lstrip(), encoding="utf-8")
            consumer_san = tmp / "v4_lib_consumer_ubasan"
            cc_san_cmd = [
                cc,
                "-std=c11",
                "-O1",
                "-g",
                "-fsanitize=undefined,address",
                "-fno-sanitize-recover=all",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                f"-I{tmp}",
                str(consumer_c),
                str(lib_san_obj),
                "-o",
                str(consumer_san),
            ] + link_libs_for_compiler(cc)
            proc_cons_san = subprocess.run(cc_san_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if proc_cons_san.returncode != 0 or proc_cons_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan:lib-consumer] C11 consumer compile/link failed rc={proc_cons_san.returncode}\n"
                    f"stderr:\n{proc_cons_san.stderr}"
                )
            _run_compiled_binary(consumer_san, ("v4_lib_ok: 435200",), "ubasan:v4_lib_consumer")
            print("  PASS v4 library mode + pure C11 consumer (UBSan+ASan -Wpedantic, 4-thread TLS)")

            v45_zc = tmp / "v45_features_san.zc"
            v45_zc.write_text(V45_FEATURES_SOURCE.lstrip(), encoding="utf-8")
            v45_san = tmp / "v45_features_ubasan"
            proc_v45_san = _run_zclang([str(v45_zc), "--sanitize", "ubasan", "-o", str(v45_san)])
            if proc_v45_san.returncode != 0 or proc_v45_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan:v45] failed rc={proc_v45_san.returncode}\nstderr:\n{proc_v45_san.stderr}"
                )
            _run_compiled_binary(v45_san, V45_EXPECTED_STDOUT, "ubasan:v45_features")
            print("  PASS v4.5 features (UBSan+ASan -Wpedantic: inference, += single-eval, break/continue regions, Result/?, impl, generics, UDP+error paths)")

            zc10_zc = tmp / "zc10_adversarial_san.zc"
            zc10_zc.write_text(ZC10_ADVERSARIAL_SOURCE.lstrip(), encoding="utf-8")
            zc10_san = tmp / "zc10_adversarial_ubasan"
            proc_zc10_san = _run_zc([str(zc10_zc), "--sanitize", "ubasan", "-o", str(zc10_san)])
            if proc_zc10_san.returncode != 0 or proc_zc10_san.stderr.strip():
                raise AssertionError(
                    f"[ubasan:zc10] failed rc={proc_zc10_san.returncode}\nstderr:\n{proc_zc10_san.stderr}"
                )
            _run_compiled_binary(zc10_san, (), "ubasan:zc10_adversarial")
            print("  PASS ZC 1.0 adversarial suite (UBSan+ASan -Wpedantic)")

            # Synthetic C/Zig-ABI cimport under UBSan+ASan -Wpedantic
            ci_san_dir = tmp / "cimport_synth_san"
            ci_san_dir.mkdir(parents=True, exist_ok=True)
            (ci_san_dir / "synth_san.h").write_text(
                "#ifndef SYNTH_SAN_H\n#define SYNTH_SAN_H\n#include <stdint.h>\n"
                "#define SYNTH_K 7U\n"
                "typedef struct { uint32_t a; uint32_t b; } SynthPair;\n"
                "static inline uint32_t synth_pair_sum(const SynthPair *p) { return p->a + p->b + SYNTH_K; }\n"
                "#endif\n",
                encoding="utf-8",
            )
            (ci_san_dir / "main.zc").write_text(
                'cimport "synth_san.h"\n'
                "fn main() -> i32 {\n"
                "    p := zeroed[SynthPair]()\n"
                "    p.a = 10u32\n"
                "    p.b = 25u32\n"
                "    cold if synth_pair_sum(as_ptr(p)) != 42u32 => return 1i32\n"
                "    0i32\n"
                "}\n",
                encoding="utf-8",
            )
            ci_san_bin = ci_san_dir / "main_ubasan"
            proc_ci_san = _run_zc([str(ci_san_dir / "main.zc"), "--sanitize", "ubasan", "-o", str(ci_san_bin)])
            if proc_ci_san.returncode != 0 or proc_ci_san.stderr.strip():
                raise AssertionError(f"[ubasan:cimport] failed rc={proc_ci_san.returncode}\n{proc_ci_san.stderr}")
            _run_compiled_binary(ci_san_bin, (), "ubasan:cimport_synth")
            print("  PASS ZC 1.0 Pass B cimport + example 10 (UBSan+ASan -Wpedantic)")

        if probe_tsan_supported(cc):
            par_zc = EXAMPLES_DIR / "04_parallel_chan.zc"
            bin_tsan = tmp / "04_parallel_chan_tsan"
            proc_tsan = _run_zclang([
                str(par_zc),
                str(FFI_HELPERS_C),
                "--sanitize", "tsan",
                "-o", str(bin_tsan),
            ])
            if proc_tsan.returncode != 0 or proc_tsan.stderr.strip():
                raise AssertionError(
                    f"[tsan] 04_parallel_chan.zc failed rc={proc_tsan.returncode}\n"
                    f"stderr:\n{proc_tsan.stderr}"
                )
            _run_compiled_binary(
                bin_tsan,
                EXAMPLES[3].expected_stdout,
                "tsan:04_parallel_chan.zc",
            )
            print("  PASS 04_parallel_chan.zc (TSan)")
        else:
            print("  SKIPPED: TSan (libtsan not installed on host)")


def _dump_analysis(zc_path: Path) -> Dict[str, object]:
    proc = _run_zclang([str(zc_path), "--check-only", "--dump-analysis"])
    if proc.returncode != 0:
        raise AssertionError(
            f"[analysis] {zc_path.name} failed rc={proc.returncode}\nstderr:\n{proc.stderr}"
        )
    return json.loads(proc.stdout)


def run_analysis_mode() -> None:
    print("[mode=analysis] Verifying storage-coloring, FBIP reuse vs shared non-reuse, and AARA LP certificates...")
    reports: Dict[str, Dict[str, object]] = {}
    for ex in EXAMPLES:
        rep = _dump_analysis(EXAMPLES_DIR / ex.filename)
        reports[ex.filename] = rep
        # Verify all functions have OPTIMAL + dual_verified AARA certificates
        aara_fns = rep["aara"]["functions"]  # type: ignore[index]
        for fn_name, fn_cert in aara_fns.items():
            if fn_cert["lp_status"] != "OPTIMAL" or not fn_cert["dual_verified"]:
                raise AssertionError(
                    f"[analysis] {ex.filename}:{fn_name} invalid AARA certificate: {fn_cert}"
                )

    # 1. Check 02_vararray_coloring.zc storage classifications
    st02 = reports["02_vararray_coloring.zc"]["storage"]["functions"]  # type: ignore[index]
    expected_02 = {
        "test_lifo_laminar": {"outer": "LIFO", "inner": "LIFO"},
        "test_bipolar_2color": {"a": "BIPOLAR", "b": "BIPOLAR"},
        "test_ring_fifo": {"q": "RING"},
        "test_packed_compact_k3": {
            "x": "BIPOLAR_LANE",
            "y": "BIPOLAR_LANE",
            "z": "BIPOLAR_LANE",
        },
    }
    for fn_name, var_map in expected_02.items():
        decs = st02[fn_name]["decisions"]
        for var_name, exp_cls in var_map.items():
            got_cls = decs[var_name]["storage_class"]
            if got_cls != exp_cls:
                raise AssertionError(
                    f"[analysis] 02:{fn_name}.{var_name} expected {exp_cls}, got {got_cls}"
                )

    # 2. Check 03_vm_lane_large.zc
    st03 = reports["03_vm_lane_large.zc"]["storage"]["functions"]  # type: ignore[index]
    if st03["run_vm_lane"]["decisions"]["big"]["storage_class"] != "VM_LANE":
        raise AssertionError("[analysis] 03:run_vm_lane.big expected VM_LANE")

    # 3. Check 04_parallel_chan.zc
    st04 = reports["04_parallel_chan.zc"]["storage"]["functions"]["main"]["decisions"]  # type: ignore[index]
    for ch_name in ("ch_i64", "ch_pair", "ch_nb"):
        if st04[ch_name]["storage_class"] != "CHANNEL":
            raise AssertionError(f"[analysis] 04:main.{ch_name} expected CHANNEL")
    if st04["ro_arr"]["storage_class"] != "LIFO":
        raise AssertionError("[analysis] 04:main.ro_arr expected LIFO")

    # 4. Check 01_enum_fbip_shape.zc FBIP reuse vs shared non-reuse
    st01 = reports["01_enum_fbip_shape.zc"]["storage"]["functions"]  # type: ignore[index]
    for fn_name in ("list_map_double_fbip", "tree_transform_fbip"):
        fbip_map = st01[fn_name]["fbip_decisions"]
        if not fbip_map:
            raise AssertionError(f"[analysis] 01:{fn_name} missing fbip_decisions")
        for arms in fbip_map.values():
            for arm in arms:
                if not arm["is_reuse"] or arm["is_shared_fallback"]:
                    raise AssertionError(
                        f"[analysis] 01:{fn_name} expected is_reuse=True, got {arm}"
                    )

    shared_fbip_map = st01["list_map_add_shared"]["fbip_decisions"]
    if not shared_fbip_map:
        raise AssertionError("[analysis] 01:list_map_add_shared missing fbip_decisions")
    for arms in shared_fbip_map.values():
        for arm in arms:
            if arm["is_reuse"] or not arm["is_shared_fallback"]:
                raise AssertionError(
                    f"[analysis] 01:list_map_add_shared expected shared non-reuse, got {arm}"
                )

    # Verify emitted C11 uses zc_rt_fbip_drop_or_reuse / zc_rt_fbip_reuse_write and zc_rt_fbip_inc_rc
    with tempfile.TemporaryDirectory(prefix="zclang_e2e_fbip_") as td:
        c01 = Path(td) / "01.c"
        proc = _run_zclang([str(EXAMPLES_DIR / "01_enum_fbip_shape.zc"), "--emit-c", str(c01)])
        if proc.returncode != 0:
            raise AssertionError(f"[analysis] emit-c 01 failed: {proc.stderr}")
        c01_txt = c01.read_text(encoding="utf-8")
        for sym in ("zc_rt_fbip_drop_or_reuse", "zc_rt_fbip_reuse_write", "zc_rt_fbip_inc_rc"):
            if sym not in c01_txt:
                raise AssertionError(f"[analysis] 01 emitted C11 missing `{sym}`")

    # 5. Check 06_closures_regions.zc
    st06 = reports["06_closures_regions.zc"]["storage"]["functions"]  # type: ignore[index]
    for clo_name in ("affine", "combine"):
        if st06["main"]["decisions"][clo_name]["storage_class"] != "CLOSURE_ARENA":
            raise AssertionError(f"[analysis] 06:main.{clo_name} expected CLOSURE_ARENA")
    if not st06["make_hoisted_array"]["decisions"]["out"]["hoisted_to_caller"]:
        raise AssertionError("[analysis] 06:make_hoisted_array.out expected hoisted_to_caller=True")

    # 6. Check Gate 2 regressions: #[storage(bipolar)] with pop() stays BIPOLAR, MultiTree/FiveList FBIP reuse, if/else hoisting
    with tempfile.TemporaryDirectory(prefix="zclang_e2e_g2_ana_") as td:
        g2_zc = Path(td) / "gate2_regressions.zc"
        g2_zc.write_text(GATE2_POS_REGRESSION_SOURCE.lstrip(), encoding="utf-8")
        g2_rep = _dump_analysis(g2_zc)
        st_g2 = g2_rep["storage"]["functions"]  # type: ignore[index]
        for bvar in ("b1", "b2"):
            got_b = st_g2["test_bipolar_pop_coloring"]["decisions"][bvar]["storage_class"]
            if got_b != "BIPOLAR":
                raise AssertionError(
                    f"[analysis] gate2:test_bipolar_pop_coloring.{bvar} expected BIPOLAR (not RING), got {got_b}"
                )
        for fb_fn in ("multitree_fbip", "fivelist_fbip"):
            fb_map = st_g2[fb_fn]["fbip_decisions"]
            if not fb_map:
                raise AssertionError(f"[analysis] gate2:{fb_fn} missing fbip_decisions")
            for arms in fb_map.values():
                for arm in arms:
                    if not arm["is_reuse"]:
                        raise AssertionError(
                            f"[analysis] gate2:{fb_fn} expected is_reuse=True, got {arm}"
                        )
        if not st_g2["make_if"]["decisions"]["a"]["hoisted_to_caller"] or not st_g2["make_if"]["decisions"]["b"]["hoisted_to_caller"]:
            raise AssertionError("[analysis] gate2:make_if branches expected hoisted_to_caller=True")

        v2_zc = Path(td) / "v2_perf_and_types.zc"
        v2_zc.write_text(V2_PERF_AND_TYPES_SOURCE.lstrip(), encoding="utf-8")
        v2_rep = _dump_analysis(v2_zc)
        v2_aara_fns = v2_rep["aara"]["functions"]  # type: ignore[index]
        for fn_name, fn_cert in v2_aara_fns.items():
            if fn_cert["lp_status"] != "OPTIMAL" or not fn_cert["dual_verified"]:
                raise AssertionError(
                    f"[analysis] v2_perf_and_types:{fn_name} invalid AARA certificate: {fn_cert}"
                )

        # 7. Check v4.5 monomorphized specializations & impl methods all get OPTIMAL AARA certificates
        v45_zc = Path(td) / "v45_features_ana.zc"
        v45_zc.write_text(V45_FEATURES_SOURCE.lstrip(), encoding="utf-8")
        v45_rep = _dump_analysis(v45_zc)
        v45_aara_fns = v45_rep["aara"]["functions"]  # type: ignore[index]
        for expected_mono in (
            "xor_block__4",
            "clamp_val__i32",
            "sum_fixed__4",
            "swap_pair__u64",
            "gen_fact__i64",
            "Counter__new",
            "Counter__bump",
            "Counter__add_block__4",
            "outer_gen__3",
            "inner_gen__3",
        ):
            if expected_mono not in v45_aara_fns:
                raise AssertionError(
                    f"[analysis] v45 missing monomorphized/impl AARA cert for `{expected_mono}`"
                )
        for fn_name, fn_cert in v45_aara_fns.items():
            if fn_cert["lp_status"] != "OPTIMAL" or not fn_cert["dual_verified"]:
                raise AssertionError(
                    f"[analysis] v45:{fn_name} invalid AARA certificate: {fn_cert}"
                )

    print("  PASS all 6 analysis checks + Gate 2 + v2 + v4.5 monomorphized AARA checks (LIFO/Bipolar/Ring/PackedCompact/VM_LANE/Channel/FBIP/Closure/AARA)")


@dataclass(frozen=True)
class NegativeCase:
    name: str
    source: str
    expected_exit: int
    expected_codes: Tuple[str, ...]
    required_substring: str = ""


NEGATIVE_CASES: Tuple[NegativeCase, ...] = (
    NegativeCase(
        name="syntax_missing_semicolon",
        source="fn main() -> i64 { let x: i64 = 1 x }",
        expected_exit=2,
        expected_codes=("E1005",),
    ),
    NegativeCase(
        name="non_exhaustive_match_enum",
        source="""
enum Color { Red, Green, Blue }
fn main() -> i64 {
    let c: Color = Color::Red;
    match c {
        Color::Red => 1,
        Color::Green => 2,
    }
}
""",
        expected_exit=3,
        expected_codes=("E2003",),
    ),
    NegativeCase(
        name="non_exhaustive_match_option",
        source="""
fn main() -> i64 {
    let ch: chan<i64> = chan<i64>(4);
    match try_recv(ch) {
        Some(v) => v,
    }
}
""",
        expected_exit=3,
        expected_codes=("E2003",),
    ),
    NegativeCase(
        name="non_exhaustive_match_bool",
        source="""
fn main() -> i64 {
    let b: bool = true;
    match b {
        true => 1,
    }
}
""",
        expected_exit=3,
        expected_codes=("E2003",),
    ),
    NegativeCase(
        name="non_exhaustive_match_i64",
        source="""
fn main() -> i64 {
    let x: i64 = 3;
    match x {
        1 => 10,
        2 => 20,
    }
}
""",
        expected_exit=3,
        expected_codes=("E2003",),
    ),
    NegativeCase(
        name="extern_c_invalid_vararray_sig",
        source="""
extern "C" {
    fn bad_ffi(a: VarArray<i64>) -> i64;
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2005",),
    ),
    NegativeCase(
        name="ptr_inside_struct_forbidden",
        source="""
struct BadBox {
    p: ptr<i64>,
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="as_ptr_escape_outside_extern_c",
        source="""
fn id_ptr(p: ptr<i64>) -> ptr<i64> { p }
fn main() -> i64 {
    let a: VarArray<i64> = vararray<i64>[1, 2];
    let p: ptr<i64> = id_ptr(as_ptr(a));
    0
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="qtt_linear_double_use",
        source="""
enum Box { Val(i64) }
fn consume(own b: Box) -> i64 {
    match b { Box::Val(v) => v }
}
fn main() -> i64 {
    let own x: Box = Box::Val(7);
    consume(x) + consume(x)
}
""",
        expected_exit=4,
        expected_codes=("E3001",),
    ),
    NegativeCase(
        name="qtt_linear_drop_without_consumption",
        source="""
enum Box { Val(i64) }
fn main() -> i64 {
    let own x: Box = Box::Val(7);
    0
}
""",
        expected_exit=4,
        expected_codes=("E3002",),
    ),
    NegativeCase(
        name="qtt_linear_promote_to_shared",
        source="""
enum Box { Val(i64) }
fn main() -> i64 {
    let own x: Box = Box::Val(7);
    let shared y: Box = x;
    match y { Box::Val(v) => v }
}
""",
        expected_exit=4,
        expected_codes=("E3003",),
    ),
    NegativeCase(
        name="qtt_erased_runtime_use",
        source="""
fn main() -> i64 {
    let erased gval: i64 = 42;
    gval + 1
}
""",
        expected_exit=4,
        expected_codes=("E3004",),
    ),
    NegativeCase(
        name="qtt_branch_consumption_mismatch",
        source="""
enum Box { Val(i64) }
fn consume(own b: Box) -> i64 {
    match b { Box::Val(v) => v }
}
fn main() -> i64 {
    let own x: Box = Box::Val(9);
    let flag: bool = true;
    let mut r: i64 = 0;
    if flag {
        r = consume(x);
    } else {
        r = 0;
    };
    r
}
""",
        expected_exit=4,
        expected_codes=("E3005",),
    ),
    NegativeCase(
        name="qtt_loop_outer_linear_consumption",
        source="""
enum Box { Val(i64) }
fn consume(own b: Box) -> i64 {
    match b { Box::Val(v) => v }
}
fn main() -> i64 {
    let own x: Box = Box::Val(5);
    let mut acc: i64 = 0;
    for i in 0..3 {
        acc = acc + consume(x);
    }
    acc
}
""",
        expected_exit=4,
        expected_codes=("E3001", "E3005"),
    ),
    NegativeCase(
        name="region_escape_inner_block",
        source="""
fn main() -> i64 {
    let leaked: VarArray<i64> = region {
        let a: VarArray<i64> = vararray<i64>[1, 2, 3];
        a
    };
    leaked[0]
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="outlives_outer_container_inner_value",
        source="""
enum List { Nil, Cons(i64, List) }
fn main() -> i64 {
    let mut outer: List = List::Nil;
    region {
        let inner: List = List::Cons(42, List::Nil);
        outer = inner;
    };
    match outer {
        List::Nil => 0,
        List::Cons(h, _) => h,
    }
}
""",
        expected_exit=4,
        expected_codes=("E3007",),
    ),
    NegativeCase(
        name="parallel_outer_mut_mutation",
        source="""
fn main() -> i64 {
    let mut x: i64 = 0;
    let (a, b): (i64, i64) = parallel(
        { x = 1; x },
        { 2 },
        ()
    );
    a + b
}
""",
        expected_exit=4,
        expected_codes=("E3008",),
    ),
    NegativeCase(
        name="parallel_unsafe_mut_in_shared",
        source="""
fn main() -> i64 {
    let mut arr: VarArray<i64> = vararray<i64>[1, 2];
    let (a, b): (i64, i64) = parallel(
        { arr[0] },
        { arr[1] },
        arr
    );
    a + b
}
""",
        expected_exit=4,
        expected_codes=("E3009",),
    ),
    NegativeCase(
        name="parallel_linear_used_in_both_branches",
        source="""
enum Box { Val(i64) }
fn consume(own b: Box) -> i64 {
    match b { Box::Val(v) => v }
}
fn main() -> i64 {
    let own bx: Box = Box::Val(10);
    let (a, b): (i64, i64) = parallel(
        { consume(bx) },
        { consume(bx) },
        ()
    );
    a + b
}
""",
        expected_exit=4,
        expected_codes=("E3009",),
    ),
    NegativeCase(
        name="parallel_spsc_dual_sender",
        source="""
fn main() -> i64 {
    let ch: chan<i64> = chan<i64>(8);
    let (a, b): (i64, i64) = parallel(
        { send(ch, 1); 1 },
        { send(ch, 2); 2 },
        ()
    );
    a + b
}
""",
        expected_exit=4,
        expected_codes=("E3010",),
    ),
    NegativeCase(
        name="chan_payload_exceeds_4096_bytes",
        source=(
            "struct Big513 {\n    "
            + ", ".join(f"f{i}: i64" for i in range(513))
            + "\n}\nfn main() -> i64 {\n    let ch: chan<Big513> = chan<Big513>(4);\n    0\n}\n"
        ),
        expected_exit=4,
        expected_codes=("E3011",),
    ),
    NegativeCase(
        name="chan_nested_struct_payload_exceeds_4096_bytes",
        source="""
struct Huge {
    a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64, a6: i64, a7: i64,
    b0: i64, b1: i64, b2: i64, b3: i64, b4: i64, b5: i64, b6: i64, b7: i64,
}
struct Giant {
    h0: Huge, h1: Huge, h2: Huge, h3: Huge, h4: Huge, h5: Huge, h6: Huge, h7: Huge,
    h8: Huge, h9: Huge, h10: Huge, h11: Huge, h12: Huge, h13: Huge, h14: Huge, h15: Huge,
    h16: Huge, h17: Huge, h18: Huge, h19: Huge, h20: Huge, h21: Huge, h22: Huge, h23: Huge,
    h24: Huge, h25: Huge, h26: Huge, h27: Huge, h28: Huge, h29: Huge, h30: Huge, h31: Huge,
    extra: i64,
}
fn main() -> i64 {
    let ch: chan<Giant> = chan<Giant>(4);
    0
}
""",
        expected_exit=4,
        expected_codes=("E3011",),
    ),
    NegativeCase(
        name="parallel_blocking_recv_deadlock_order",
        source="""
fn main() -> i64 {
    let ch: chan<i64> = chan<i64>(8);
    let (a, b): (i64, i64) = parallel(
        {
            match recv(ch) {
                Some(v) => v,
                None => 0,
            }
        },
        {
            send(ch, 42);
            1
        },
        ()
    );
    a + b
}
""",
        expected_exit=4,
        expected_codes=("E3012",),
    ),
    NegativeCase(
        name="forced_bipolar_k3_not_2_colorable",
        source="""
fn main() -> i64 {
    #[storage(bipolar)]
    let mut x: VarArray<i64> = vararray<i64>(4);
    #[storage(bipolar)]
    let mut y: VarArray<i64> = vararray<i64>(4);
    #[storage(bipolar)]
    let mut z: VarArray<i64> = vararray<i64>(4);
    push(x, 1);
    push(y, 2);
    push(z, 3);
    let sx: i64 = x[0];
    let sy: i64 = y[0];
    let sz: i64 = z[0];
    sx + sy + sz
}
""",
        expected_exit=5,
        expected_codes=("E4001",),
    ),
    NegativeCase(
        name="aara_budget_too_small_farkas",
        source="""
#[aara(deg = 2, n = n, budget = 16)]
fn alloc_too_much(n: i64) -> i64 {
    let mut a: VarArray<i64> = vararray<i64>(n);
    for i in 0..n {
        push(a, i);
    }
    len(a)
}
fn main() -> i64 { alloc_too_much(10) }
""",
        expected_exit=6,
        expected_codes=("E5001",),
        required_substring="Farkas",
    ),
    NegativeCase(
        name="aara_unbounded_while_alloc",
        source="""
fn bad_while(n: i64) -> i64 {
    let mut i: i64 = n;
    let mut acc: i64 = 0;
    while i > 0 {
        let tmp: VarArray<i64> = vararray<i64>[i, n];
        acc = acc + tmp[0];
        i = i + 1;
    }
    acc
}
fn main() -> i64 { bad_while(5) }
""",
        expected_exit=6,
        expected_codes=("E5001", "E5002"),
    ),
    NegativeCase(
        name="aara_non_decreasing_recursion",
        source="""
fn bad_rec(n: i64) -> i64 {
    if n <= 0 {
        return 0;
    };
    let tmp: VarArray<i64> = vararray<i64>[n, 1];
    tmp[0] + bad_rec(n)
}
fn main() -> i64 { bad_rec(5) }
""",
        expected_exit=6,
        expected_codes=("E5001", "E5002"),
    ),
    NegativeCase(
        name="as_ptr_on_ring_storage_forbidden",
        source="""
extern "C" {
    fn zc_ffi_sum_i64(arr: ptr<i64>, len: i64) -> i64;
}
fn main() -> i64 {
    #[storage(ring)]
    let mut q: VarArray<i64> = vararray<i64>[1, 2];
    zc_ffi_sum_i64(as_ptr(q), len(q))
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="unused_local_chan_dropped",
        source="""
fn main() -> i64 {
    let ch: chan<i64> = chan<i64>(4);
    0
}
""",
        expected_exit=4,
        expected_codes=("E3002",),
    ),
    NegativeCase(
        name="spsc_send_arity_mismatch_outside_parallel",
        source="""
fn main() -> i64 {
    let ch: chan<i64> = chan<i64>(4);
    send(ch, 0, 42);
    0
}
""",
        expected_exit=4,
        expected_codes=("E3010",),
    ),
    NegativeCase(
        name="tuple_bind_linear_promotion",
        source="""
enum Box { Val(i64) }
fn main() -> i64 {
    let own own_x: Box = Box::Val(7);
    let (shared a, b) = (own_x, 2);
    match a {
        Box::Val(v) => v + b,
    }
}
""",
        expected_exit=4,
        expected_codes=("E3003",),
    ),
    NegativeCase(
        name="tuple_bind_linear_double_use",
        source="""
enum Box { Val(i64) }
fn main() -> i64 {
    let own own_x: Box = Box::Val(7);
    let (a, b) = (own_x, 2);
    let r1: i64 = match a { Box::Val(v) => v };
    let r2: i64 = match a { Box::Val(v) => v };
    r1 + r2 + b
}
""",
        expected_exit=4,
        expected_codes=("E3001",),
    ),
    NegativeCase(
        name="unannotated_vararray_moved_inside_loop",
        source="""
fn consume_arr(a: VarArray<i64>) -> i64 {
    let n: i64 = len(a);
    n
}
fn main() -> i64 {
    let arr: VarArray<i64> = vararray<i64>[1, 2];
    let mut s: i64 = 0;
    for i in 0..3 {
        s = s + consume_arr(arr);
    }
    s
}
""",
        expected_exit=4,
        expected_codes=("E3001",),
    ),
    NegativeCase(
        name="aara_nonlinear_for_loop_bound_deg2",
        source="""
#[aara(deg = 2, n = n)]
fn bad_quad_loop(n: i64) -> i64 {
    let mut acc: i64 = 0;
    for i in 0..(n * n) {
        let tmp: VarArray<i64> = vararray<i64>(i);
        acc = acc + cap(tmp);
    }
    acc
}
fn main() -> i64 { bad_quad_loop(4) }
""",
        expected_exit=6,
        expected_codes=("E5001",),
    ),
    NegativeCase(
        name="aara_one_armed_non_returning_if_missing_base_case",
        source="""
fn bad_one_arm(n: i64) -> i64 {
    if n <= 0 {
        let z: i64 = 0;
    };
    let tmp: VarArray<i64> = vararray<i64>[n, 1];
    tmp[0] + bad_one_arm(n - 1)
}
fn main() -> i64 { bad_one_arm(4) }
""",
        expected_exit=6,
        expected_codes=("E5001",),
    ),
    NegativeCase(
        name="fixed_array_lit_len_mismatch",
        source="""
fn main() -> i64 {
    let a: [u8; 3] = [1u8, 2u8];
    a[0] as i64
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="fixed_array_repeat_len_mismatch",
        source="""
fn main() -> i64 {
    let a: [u8; 4] = [0u8; 8];
    a[0] as i64
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="fixed_array_of_ptr_rejected",
        source="""
fn bad(p: ptr<i64>) -> i64 {
    let a: [ptr<i64>; 2] = [p, p];
    0
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="unsigned_u8_negative_lit_rejected",
        source="""
fn main() -> i64 {
    let x: u8 = -1;
    x as i64
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="bitwise_on_f32_rejected",
        source="""
fn main() -> i64 {
    let x: f32 = 1.0f32 & 2.0f32;
    x as i64
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="mutate_shared_fixed_array_param_rejected",
        source="""
fn bad(shared a: [u8; 4]) -> u8 {
    a[0] = 9u8;
    a[0]
}
fn main() -> i64 {
    let x: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    bad(x) as i64
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="fixed_array_eq_rejected",
        source="""
fn main() -> i64 {
    let a: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let b: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    if a == b { 0 } else { 1 }
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="u8_lit_overflow_rejected",
        source="""
fn main() -> i64 {
    let x: u8 = 300;
    x as i64
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="opaque_inside_struct_forbidden",
        source="""
opaque D3DDevice;
struct Bad {
    dev: D3DDevice,
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="opaque_inside_chan_forbidden",
        source="""
opaque WinsockH;
fn main() -> i64 {
    let ch: chan<WinsockH> = chan<WinsockH>(4);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="opaque_inside_fixed_array_forbidden",
        source="""
opaque NvencCtx;
fn bad(h: NvencCtx) -> i64 {
    let a: [NvencCtx; 2] = [h, h];
    0
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="opaque_inside_vararray_forbidden",
        source="""
opaque WasapiCtx;
fn main() -> i64 {
    let a: VarArray<WasapiCtx> = vararray<WasapiCtx>(4);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="opaque_pointer_arith_forbidden",
        source="""
opaque DevH;
extern "C" { fn mk() -> DevH; }
fn main() -> i64 {
    let h: DevH = mk();
    let _bad: DevH = h + 1;
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="opaque_cast_to_i64_forbidden",
        source="""
opaque DevH;
extern "C" { fn mk() -> DevH; }
fn main() -> i64 {
    let h: DevH = mk();
    h as i64
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="opaque_nominal_mismatch_forbidden",
        source="""
opaque DevA;
opaque DevB;
extern "C" {
    fn mk_a() -> DevA;
    fn use_b(h: DevB) -> i64;
}
fn main() -> i64 {
    let a: DevA = mk_a();
    use_b(a)
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="as_bytes_ptr_escape_outside_extern_c",
        source="""
fn id_p(p: ptr<u8>) -> ptr<u8> { p }
fn main() -> i64 {
    let buf: [u8; 16] = [0u8; 16];
    let _p: ptr<u8> = id_p(as_bytes_ptr(buf));
    0
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="as_mut_bytes_ptr_on_immutable_buf_forbidden",
        source="""
extern "C" { fn f(p: ptr<u8>); }
fn main() -> i64 {
    let buf: [u8; 16] = [0u8; 16];
    f(as_mut_bytes_ptr(buf));
    0
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="as_bytes_ptr_on_non_u8_array_forbidden",
        source="""
extern "C" { fn f(p: ptr<u8>); }
fn main() -> i64 {
    let buf: [i32; 4] = [0i32; 4];
    f(as_bytes_ptr(buf));
    0
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="as_bytes_ptr_on_ring_storage_forbidden",
        source="""
extern "C" { fn f(p: ptr<u8>); }
fn main() -> i64 {
    #[storage(ring)]
    let mut q: VarArray<u8> = vararray<u8>(16);
    push(q, 1u8);
    f(as_bytes_ptr(q));
    0
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="simd_store_on_immutable_buf_forbidden",
        source="""
fn main() -> i64 {
    let buf: [u8; 16] = [0u8; 16];
    u8x16_store(buf, 0, u8x16_splat(1u8));
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="wire_write_on_immutable_buf_forbidden",
        source="""
fn main() -> i64 {
    let buf: [u8; 16] = [0u8; 16];
    write_u32_le(buf, 0, 123u32);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="simd_load_wrong_elem_type_forbidden",
        source="""
fn main() -> i64 {
    let buf: [u8; 16] = [0u8; 16];
    let _v: i32x4 = i32x4_load(buf, 0);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    # --- ZcLang v3.5 negative static-analysis tests ---
    NegativeCase(
        name="slice_escape_region_rejected",
        source="""
fn main() -> i64 {
    let s: Slice<u8> = region {
        let a: VarArray<u8> = vararray<u8>[1u8, 2u8, 3u8];
        slice(a, 0u32, 2u32)
    };
    s[0u32] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="slice_escape_local_return_rejected",
        source="""
fn leak_local() -> Slice<u8> {
    let buf: [u8; 8] = [1u8; 8];
    slice(buf, 0u32, 4u32)
}
fn main() -> i64 {
    let s: Slice<u8> = leak_local();
    s[0u32] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="slice_escape_via_helper_return_rejected",
        source="""
fn id_slice(s: Slice<u8>) -> Slice<u8> { s }
fn leak_via_helper() -> Slice<u8> {
    let buf: [u8; 8] = [1u8; 8];
    id_slice(slice(buf, 0u32, 4u32))
}
fn main() -> i64 {
    let s: Slice<u8> = leak_via_helper();
    s[0u32] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="slice_outlives_region_assign_rejected",
        source="""
fn main() -> i64 {
    let outer_buf: [u8; 8] = [0u8; 8];
    let mut s: Slice<u8> = outer_buf;
    region {
        let inner: VarArray<u8> = vararray<u8>[1u8, 2u8];
        s = slice(inner, 0u32, 2u32);
    };
    s[0u32] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3007",),
    ),
    NegativeCase(
        name="slice_outlives_lexical_block_assign_rejected",
        source="""
fn main() -> i64 {
    let outer_buf: [u8; 8] = [0u8; 8];
    let mut s: Slice<u8> = outer_buf;
    if true {
        let inner: [u8; 4] = [9u8; 4];
        s = slice(inner, 0u32, 4u32);
    };
    s[0u32] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3007",),
    ),
    NegativeCase(
        name="slice_immutable_index_write_rejected",
        source="""
fn bad(s: Slice<u8>) {
    s[0u32] = 1u8;
}
fn main() -> i64 {
    let buf: [u8; 4] = [0u8; 4];
    bad(buf);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="slice_immutable_wire_write_rejected",
        source="""
fn bad(s: Slice<u8>) {
    write_u32_le(s, 0u32, 1u32);
}
fn main() -> i64 {
    let buf: [u8; 8] = [0u8; 8];
    bad(buf);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="slice_immutable_simd_store_rejected",
        source="""
fn bad(s: Slice<u8>) {
    u8x16_store(s, 0u32, u8x16_splat(1u8));
}
fn main() -> i64 {
    let buf: [u8; 16] = [0u8; 16];
    bad(buf);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="slice_immutable_to_mut_slice_rejected",
        source="""
fn bad(s: Slice<u8>) -> i64 {
    let m: MutSlice<u8> = mut_slice(s, 0u32, 4u32);
    m.len()
}
fn main() -> i64 {
    let buf: [u8; 8] = [0u8; 8];
    bad(buf)
}
""",
        expected_exit=3,
        expected_codes=("E2001", "E2006"),
    ),
    NegativeCase(
        name="slice_immutable_as_mut_bytes_ptr_rejected",
        source="""
extern "C" { fn f(p: ptr<u8>); }
fn bad(s: Slice<u8>) {
    f(as_mut_bytes_ptr(s));
}
fn main() -> i64 {
    let buf: [u8; 8] = [0u8; 8];
    bad(buf);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="slice_passed_to_mut_slice_param_rejected",
        source="""
fn needs_mut(m: MutSlice<u8>) { m[0u32] = 1u8; }
fn bad(s: Slice<u8>) { needs_mut(s); }
fn main() -> i64 {
    let buf: [u8; 4] = [0u8; 4];
    bad(buf);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="mut_slice_in_parallel_shared_rejected",
        source="""
fn main() -> i64 {
    let mut buf: [u8; 8] = [0u8; 8];
    let ms: MutSlice<u8> = mut_slice(buf, 0u32, 8u32);
    let (a, b): (i64, i64) = parallel(ms[0u32] as i64, ms[1u32] as i64, ms);
    a + b
}
""",
        expected_exit=4,
        expected_codes=("E3009",),
    ),
    NegativeCase(
        name="mut_slice_mutated_in_parallel_rejected",
        source="""
fn main() -> i64 {
    let mut buf: [u8; 8] = [0u8; 8];
    let ms: MutSlice<u8> = mut_slice(buf, 0u32, 8u32);
    let (a, b): (i64, i64) = parallel({ ms[0u32] = 1u8; 1 }, { 2 }, ());
    a + b
}
""",
        expected_exit=4,
        expected_codes=("E3008",),
    ),
    NegativeCase(
        name="slice_of_ring_vararray_rejected",
        source="""
fn main() -> i64 {
    #[storage(ring)]
    let mut q: VarArray<u8> = vararray<u8>(16);
    push(q, 1u8);
    let s: Slice<u8> = slice(q, 0u32, 1u32);
    s[0u32] as i64
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="slice_inside_struct_rejected",
        source="""
struct Bad {
    s: Slice<u8>,
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="slice_in_extern_c_rejected",
        source="""
extern "C" {
    fn bad(s: Slice<u8>) -> i64;
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2005",),
    ),
    NegativeCase(
        name="slice_escape_mut_local_reassign_rejected",
        source="""
fn leak(p: Slice<u8>) -> Slice<u8> {
    let mut s: Slice<u8> = p;
    let local: [u8; 8] = [1u8; 8];
    s = slice(local, 0u32, 4u32);
    s
}
fn main() -> i64 {
    let outer: [u8; 8] = [2u8; 8];
    let r: Slice<u8> = leak(outer);
    r[0u8] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="slice_escape_option_some_rejected",
        source="""
fn leak_opt() -> Option<Slice<u8>> {
    let local: [u8; 8] = [1u8; 8];
    Some(slice(local, 0u32, 4u32))
}
fn main() -> i64 {
    match leak_opt() {
        Some(s) => s[0u8] as i64,
        None => 0,
    }
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="slice_escape_parallel_rejected",
        source="""
fn leak_par() -> (Slice<u8>, i64) {
    let local: [u8; 8] = [1u8; 8];
    parallel(slice(local, 0u32, 4u32), 1, ())
}
fn main() -> i64 {
    let (s, _): (Slice<u8>, i64) = leak_par();
    s[0u8] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="slice_escape_closure_value_capture_rejected",
        source="""
fn leak_clo() -> Slice<u8> {
    let local: [u8; 8] = [5u8; 8];
    let f = |x: i64| -> Slice<u8> { slice(local, x, 4) };
    f(0)
}
fn main() -> i64 {
    let s: Slice<u8> = leak_clo();
    s[0u8] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="slice_escape_tuple_destructure_rejected",
        source="""
fn make_pair(s: Slice<u8>) -> (Slice<u8>, i64) {
    (s, s.len())
}
fn leak_tup() -> Slice<u8> {
    let local: [u8; 8] = [5u8; 8];
    let (s, _): (Slice<u8>, i64) = make_pair(local);
    s
}
fn main() -> i64 {
    let s: Slice<u8> = leak_tup();
    s[0u8] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="slice_of_packed_vararray_rejected",
        source="""
fn main() -> i64 {
    #[storage(packed)]
    let mut a: VarArray<u8> = vararray<u8>(8);
    push(a, 1u8);
    let s: Slice<u8> = slice(a, 0u32, 1u32);
    s[0u8] as i64
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="brique8_soa_struct_nonscalar_field_rejected",
        source="""
soa struct BadSoa {
    x: f32
    bad: [u8; 4]
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="brique8_soa_struct_bool_field_rejected",
        source="""
soa struct BadSoaBool {
    x: f32
    flag: bool
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="brique8_soa_aos_slice_rejected",
        source="""
soa struct Pt { x: f32, y: f32 }
fn main() -> i32 {
    pts := [Pt { x: 0.0f32, y: 0.0f32 }; 8]
    s := pts[0..4]
    i32(s.len)
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    # --- ZcLang v4 negative tests ---
    NegativeCase(
        name="v4_subslice_escape_region_rejected",
        source="""
fn main() -> i64 {
    let s: Slice<u8> = region {
        let buf: [u8; 8] = [1u8; 8];
        buf[0..4]
    };
    s[0u8] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="v4_subslice_escape_local_return_rejected",
        source="""
fn leak() -> Slice<u8> {
    let buf: [u8; 8] = [1u8; 8];
    buf[1..5]
}
fn main() -> i64 {
    let s: Slice<u8> = leak();
    s[0u8] as i64
}
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="v4_subslice_mut_of_immutable_buf_rejected",
        source="""
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    let m: MutSlice<u8> = mut buf[0..4];
    m[0u8] = 2u8;
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v4_subslice_mut_of_ro_slice_rejected",
        source="""
fn bad(s: Slice<u8>) -> i64 {
    let m: MutSlice<u8> = mut s[0..2];
    m[0u8] = 1u8;
    0
}
fn main() -> i64 {
    let buf: [u8; 8] = [1u8; 8];
    bad(buf[0..8])
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v4_subslice_of_ring_rejected",
        source="""
fn main() -> i64 {
    let mut q: VarArray<u8> = vararray<u8>(8);
    push(q, 1u8);
    push(q, 2u8);
    let _x: u8 = pop(q);
    let s: Slice<u8> = q[0..1];
    s[0u8] as i64
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="v4_subslice_of_packed_rejected",
        source="""
fn main() -> i64 {
    #[storage(packed)]
    let mut a: VarArray<u8> = vararray<u8>(8);
    push(a, 1u8);
    let s: Slice<u8> = a[0..1];
    s[0u8] as i64
}
""",
        expected_exit=3,
        expected_codes=("E2006",),
    ),
    NegativeCase(
        name="v4_pub_extern_c_vararray_param_rejected",
        source="""
pub extern "C" fn bad_api(v: VarArray<i64>) -> i64 {
    len(v)
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2005",),
    ),
    NegativeCase(
        name="v4_pub_extern_c_chan_param_rejected",
        source="""
pub extern "C" fn bad_chan(ch: chan<i64>) -> i64 {
    match try_recv(ch) {
        Some(v) => v,
        None => 0,
    }
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2005",),
    ),
    # --- ZcLang v4.5 Negative Static-Analysis Tests ---
    NegativeCase(
        name="v45_compound_assign_immutable_local",
        source="""
fn main() -> i64 {
    let x = 10;
    x += 1;
    x
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_compound_assign_ro_slice",
        source="""
fn bad(s: Slice<u8>) {
    s[0] += 1u8;
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_compound_assign_u8_range_overflow",
        source="""
fn main() -> i64 {
    let mut b = 1u8;
    b += 300;
    b as i64
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_break_outside_loop",
        source="""
fn main() -> i64 {
    break;
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_continue_outside_loop",
        source="""
fn main() -> i64 {
    continue;
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_break_inside_closure_in_loop",
        source="""
fn main() -> i64 {
    for i in 0..4 {
        let f: fn(i64) -> i64 = |x: i64| -> i64 {
            break;
            x
        };
        let _y = f(i);
    }
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_named_struct_missing_field",
        source="""
struct Pt { x: i64, y: i64 }
fn main() -> i64 {
    let p = Pt { x: 1 };
    p.x
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_named_struct_duplicate_field",
        source="""
struct Pt { x: i64, y: i64 }
fn main() -> i64 {
    let p = Pt { x: 1, x: 2, y: 3 };
    p.x
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_named_struct_unknown_field",
        source="""
struct Pt { x: i64, y: i64 }
fn main() -> i64 {
    let p = Pt { x: 1, y: 2, z: 3 };
    p.x
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_result_match_non_exhaustive",
        source="""
fn f(r: Result<i64, i32>) -> i64 {
    match r {
        Ok(v) => v,
    }
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2003",),
    ),
    NegativeCase(
        name="v45_try_on_result_in_non_result_fn",
        source="""
fn mk() -> Result<i64, i32> { Ok(1) }
fn main() -> i64 {
    let v = mk()?;
    v
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_try_on_result_err_type_mismatch",
        source="""
fn mk() -> Result<i64, i32> { Err(-1i32) }
fn wrap() -> Result<i64, u32> {
    let v = mk()?;
    Ok(v)
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_try_on_option_in_result_fn",
        source="""
fn mk() -> Option<i64> { Some(1) }
fn wrap() -> Result<i64, i32> {
    let v = mk()?;
    Ok(v)
}
fn main() -> i64 { 0 }
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_result_ok_slice_escape_rejected",
        source="""
fn leak() -> Result<Slice<u8>, i32> {
    let local = [1u8; 8];
    Ok(slice(local, 0, 4))
}
fn main() -> i64 { 0 }
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="v45_result_err_slice_escape_rejected",
        source="""
fn leak() -> Result<i32, Slice<u8>> {
    let local = [1u8; 8];
    Err(slice(local, 0, 4))
}
fn main() -> i64 { 0 }
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="v45_try_err_slice_escape_rejected",
        source="""
fn leak() -> Result<i32, Slice<u8>> {
    let local = [1u8; 8];
    let r: Result<i32, Slice<u8>> = Err(slice(local, 0, 4));
    let v = r?;
    Ok(v)
}
fn main() -> i64 { 0 }
""",
        expected_exit=4,
        expected_codes=("E3006",),
    ),
    NegativeCase(
        name="v45_mut_self_on_immutable_receiver",
        source="""
struct C { v: u32 }
impl C {
    fn bump(mut self, d: u32) { self.v += d; }
}
fn main() -> i64 {
    let c = C { v: 1u32 };
    c.bump(1u32);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_mut_self_on_temporary_rvalue",
        source="""
struct C { v: u32 }
impl C {
    fn new(v: u32) -> C { C { v: v } }
    fn bump(mut self, d: u32) { self.v += d; }
}
fn main() -> i64 {
    C::new(1u32).bump(1u32);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_mut_self_inside_parallel_outer_rejected",
        source="""
struct C { v: u32 }
impl C {
    fn bump(mut self, d: u32) { self.v += d; }
}
fn main() -> i64 {
    let mut c = C { v: 1u32 };
    let (_, _) = parallel(
        { c.bump(1u32); 0 },
        { 0 },
        (),
    );
    0
}
""",
        expected_exit=4,
        expected_codes=("E3008",),
    ),
    NegativeCase(
        name="v45_generic_polymorphic_recursion_guard",
        source="""
fn boom<T>(x: T) -> i64 {
    boom((x, x))
}
fn main() -> i64 {
    boom(1i64)
}
""",
        expected_exit=3,
        expected_codes=("E2008",),
    ),
    NegativeCase(
        name="v45_generic_conflicting_const_n",
        source="""
fn xor_block<const N: usize>(mut dst: [u8; N], src: [u8; N]) -> [u8; N] {
    for i in 0..N { dst[i] ^= src[i]; }
    dst
}
fn main() -> i64 {
    let a = [0u8; 16];
    let b = [1u8; 8];
    let _c = xor_block(a, b);
    0
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="v45_aara_continue_before_increment_rejected",
        source="""
fn bad_loop(n: i64) -> i64 {
    let mut i = 0;
    while i < n {
        let mut a = vararray<i64>(8);
        push(a, i);
        if i == 2 {
            continue;
        }
        i += 1;
    }
    i
}
fn main() -> i64 { bad_loop(10) }
""",
        expected_exit=6,
        expected_codes=("E5001",),
    ),
    NegativeCase(
        name="v45_aara_continue_in_region_before_inc_rejected",
        source="""
fn bad_loop(n: i64, flag: bool) -> i64 {
    let mut i = 0;
    while i < n {
        region {
            if flag {
                continue;
            }
        }
        i += 1;
    }
    i
}
fn main() -> i64 { bad_loop(10, false) }
""",
        expected_exit=6,
        expected_codes=("E5001",),
    ),
    NegativeCase(
        name="v45_aara_inner_for_resets_while_var_rejected",
        source="""
fn bad_loop(n: i64) -> i64 {
    let mut i = 0;
    while i < n {
        for j in 0..2 {
            i = 0;
        }
        i += 1;
    }
    i
}
fn main() -> i64 { bad_loop(10) }
""",
        expected_exit=6,
        expected_codes=("E5001",),
    ),
    NegativeCase(
        name="zc10_leading_zero_octal_rejected",
        source="""
fn main() -> i32 {
    x := 010
    i32(x)
}
""",
        expected_exit=2,
        expected_codes=("E1003",),
        required_substring="0o10",
    ),
    NegativeCase(
        name="zc10_unparen_bitwise_cmp_and_rejected",
        source="""
fn main() -> i32 {
    a := 3u32
    b := 1u32
    if a & b == 1u32 { return 1i32 }
    0i32
}
""",
        expected_exit=2,
        expected_codes=("E1005",),
    ),
    NegativeCase(
        name="zc10_unparen_bitwise_cmp_shl_rejected",
        source="""
fn main() -> i32 {
    a := 1u32
    if a << 2u32 == 4u32 { return 1i32 }
    0i32
}
""",
        expected_exit=2,
        expected_codes=("E1005",),
    ),
    NegativeCase(
        name="zc10_unparen_bitwise_cmp_or_rejected",
        source="""
fn main() -> i32 {
    a := 1u32
    if a | 2u32 < 10u32 { return 1i32 }
    0i32
}
""",
        expected_exit=2,
        expected_codes=("E1005",),
    ),
    NegativeCase(
        name="zc10_bare_if_assign_rejected",
        source="""
fn main() -> i32 {
    x := 1
    if x = 0 { return 1i32 }
    0i32
}
""",
        expected_exit=2,
        expected_codes=("E1005",),
    ),
    NegativeCase(
        name="zc10_multiline_arrow_if_rejected",
        source="""
fn main() -> i32 {
    x := 1
    if x == 1 =>
        x = 2
    0i32
}
""",
        expected_exit=2,
        expected_codes=("E1005",),
    ),
    NegativeCase(
        name="zc10_ufcs_mut_immutable_struct_rejected",
        source="""
struct Box { v: i64 }
fn inc_box(mut b: Box) { b.v += 1 }
fn use_immut(b: Box) -> i64 {
    b.inc_box()
    b.v
}
fn main() -> i32 {
    b := Box { v: 1 }
    i32(use_immut(b))
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="zc10_raw_read_outside_raw_rejected",
        source="""
fn bad(p: *u32) -> u32 {
    raw_read(p)
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2008",),
    ),
    NegativeCase(
        name="zc10_raw_write_outside_raw_rejected",
        source="""
fn bad(p: *u32) {
    raw_write(p, 1u32)
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2008",),
    ),
    NegativeCase(
        name="zc10_ptr_add_outside_raw_rejected",
        source="""
fn bad(p: *u32) -> *u32 {
    ptr_add(p, 1)
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2008",),
    ),
    NegativeCase(
        name="zc10_raw_write_const_ptr_rejected",
        source="""
fn bad(p: const *u32) {
    raw {
        raw_write(p, 1u32)
    }
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="zc10_unknown_loop_label_rejected",
        source="""
fn main() -> i32 {
    for i in 0..4 {
        stop ghost
    }
    0i32
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="zc10_aara_labeled_next_before_inc_rejected",
        source="""
fn bad_loop(n: i64) -> i64 {
    i := 0
    outer: while i < n {
        for j in 0..2 {
            next outer
        }
        i += 1
    }
    i
}
fn main() -> i32 { i32(bad_loop(10)) }
""",
        expected_exit=6,
        expected_codes=("E5001",),
    ),
    NegativeCase(
        name="zc10_packed_struct_float_rejected",
        source="""
packed struct BadPacked {
    x: f64
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="zc10_short_circuit_cond_init_rejected",
        source="""
fn f() -> i32 { 0i32 }
fn g() -> i32 { 1i32 }
fn main() -> i32 {
    if (a := f()) > 0i32 and (b := g()) > 0i32 {
        return a + b
    }
    0i32
}
""",
        expected_exit=2,
        expected_codes=("E1005",),
    ),
    NegativeCase(
        name="zc10_ptr_cast_outside_raw_rejected",
        source="""
fn bad(p: *u8) -> *void {
    p as *void
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2008",),
    ),
    NegativeCase(
        name="zc10_raw_cast_drop_const_rejected",
        source="""
fn bad(p: const *u8) -> u8 {
    raw {
        m := p as *u8
        raw_read(m)
    }
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="zc10_raw_read_void_ptr_rejected",
        source="""
fn main() -> i32 {
    arr: u8[4] := [1u8; 4]
    raw {
        p: *void := as_mut_bytes_ptr(arr) as *void
        _ := raw_read(p)
    }
    0i32
}
""",
        expected_exit=3,
        expected_codes=("E2001",),
    ),
    NegativeCase(
        name="zc10_comptime_nonconst_if_rejected",
        source="""
fn main() -> i32 {
    x := 1
    comptime if x == 1 {
        return 0i32
    }
    0i32
}
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_nonconst_block_rejected",
        source="""
fn main() -> i32 {
    x := 5
    y := comptime { x + 1 }
    i32(y)
}
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_runtime_call_rejected",
        source="""
fn runtime_val() -> i64 { 42 }
fn main() -> i32 {
    y := comptime { runtime_val() }
    i32(y)
}
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_fn_runtime_arg_rejected",
        source="""
comptime fn ct_double(n: i64) -> i64 { n * 2 }
fn main() -> i32 {
    x := 5
    y := ct_double(x)
    i32(y)
}
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_infinite_loop_rejected",
        source="""
const BAD := comptime {
    i := 0
    while true {
        i += 1
    }
    i
}
fn main() -> i32 { i32(BAD) }
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_infinite_recursion_rejected",
        source="""
comptime fn inf_rec(n: i64) -> i64 { inf_rec(n + 1) }
const BAD := comptime { inf_rec(0) }
fn main() -> i32 { i32(BAD) }
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_div_zero_rejected",
        source="""
const BAD := comptime { 10 / 0 }
fn main() -> i32 { i32(BAD) }
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_oob_array_rejected",
        source="""
const BAD := comptime {
    a := [1, 2, 3]
    a[9]
}
fn main() -> i32 { i32(BAD) }
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_nonbool_cond_rejected",
        source="""
comptime if 42 {
    const X := 1
}
fn main() -> i32 { 0i32 }
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_cimport_missing_header_rejected",
        source="""
cimport "nonexistent_header_xyz.h"
fn main() -> i32 { 0i32 }
""",
        expected_exit=1,
        expected_codes=("E0002",),
    ),
    NegativeCase(
        name="zc10_comptime_for_shadow_const_rejected",
        source="""
const i: i64 := 99
fn main() -> i32 {
    acc := 0
    for i in 0..3 {
        acc += comptime { i }
    }
    i32(acc)
}
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_match_shadow_const_rejected",
        source="""
const x: i32 := 10i32
fn main() -> i32 {
    v := 5i32
    switch v {
        x => comptime { x }
    }
}
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
    NegativeCase(
        name="zc10_comptime_mutate_local_const_rejected",
        source="""
const BAD: u32 := comptime {
    const a: u32 := 10u32
    a = 20u32
    a
}
fn main() -> i32 { i32(BAD) }
""",
        expected_exit=3,
        expected_codes=("E2010",),
    ),
)


def run_negative_mode() -> None:
    print(f"[mode=negative] Running {len(NEGATIVE_CASES)} negative static-analysis rejection tests + import error tests...")
    with tempfile.TemporaryDirectory(prefix="zclang_e2e_neg_") as td:
        tmp = Path(td)
        for case in NEGATIVE_CASES:
            zc_path = tmp / f"{case.name}.zc"
            zc_path.write_text(case.source.lstrip(), encoding="utf-8")
            proc = _run_zclang([str(zc_path), "--check-only"])
            if proc.returncode != case.expected_exit:
                raise AssertionError(
                    f"[negative:{case.name}] expected exit {case.expected_exit}, "
                    f"got {proc.returncode}\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
                )
            if not any(f"[{code}]" in proc.stderr for code in case.expected_codes):
                raise AssertionError(
                    f"[negative:{case.name}] expected one of {case.expected_codes} in stderr, "
                    f"got:\n{proc.stderr}"
                )
            if case.required_substring and case.required_substring not in proc.stderr:
                raise AssertionError(
                    f"[negative:{case.name}] expected `{case.required_substring}` in stderr, "
                    f"got:\n{proc.stderr}"
                )
            print(f"  PASS {case.name} (exit={proc.returncode}, codes={case.expected_codes})")

        # Multi-file import negative test 1: circular import -> E1009 (exit 2)
        cyc_dir = tmp / "cyc_imp"
        cyc_dir.mkdir(parents=True, exist_ok=True)
        (cyc_dir / "a.zc").write_text('import "b.zc";\nfn main() -> i64 { 0 }\n', encoding="utf-8")
        (cyc_dir / "b.zc").write_text('import "a.zc";\nfn f() -> i64 { 1 }\n', encoding="utf-8")
        proc_cyc = _run_zclang([str(cyc_dir / "a.zc"), "--check-only"])
        if proc_cyc.returncode != 2 or "[E1009]" not in proc_cyc.stderr:
            raise AssertionError(
                f"[negative:import_cycle] expected exit 2 + [E1009], got rc={proc_cyc.returncode}\n{proc_cyc.stderr}"
            )
        print("  PASS import_cycle (exit=2, codes=('E1009',))")

        # Multi-file import negative test 2: missing import -> E0002 (exit 1)
        miss_zc = tmp / "missing_imp.zc"
        miss_zc.write_text('import "does_not_exist.zc";\nfn main() -> i64 { 0 }\n', encoding="utf-8")
        proc_miss = _run_zclang([str(miss_zc), "--check-only"])
        if proc_miss.returncode != 1 or "[E0002]" not in proc_miss.stderr:
            raise AssertionError(
                f"[negative:import_missing] expected exit 1 + [E0002], got rc={proc_miss.returncode}\n{proc_miss.stderr}"
            )
        print("  PASS import_missing (exit=1, codes=('E0002',))")

        # Multi-file ZC 1.0 module `pub` visibility negative tests -> E2009 (exit 3)
        vis_neg_cases = (
            ("zc10_priv_fn_direct", 'import "mod_box.zc"\nfn main() -> i32 {\n    b := make_box(5)\n    i32(secret_helper(b))\n}\n'),
            ("zc10_priv_fn_ufcs", 'import "mod_box.zc"\nfn main() -> i32 {\n    b := make_box(5)\n    i32(b.secret_helper())\n}\n'),
            ("zc10_priv_field_read", 'import "mod_box.zc"\nfn main() -> i32 {\n    b := make_box(5)\n    i32(b.secret)\n}\n'),
            ("zc10_priv_struct_ctor", 'import "mod_box.zc"\nfn main() -> i32 {\n    p := PrivBox { v: 1 }\n    i32(p.v)\n}\n'),
            ("zc10_priv_enum_ctor", 'import "mod_box.zc"\nfn main() -> i32 {\n    k := PrivKind.A\n    switch k { PrivKind.A => 0i32, PrivKind.B => 1i32 }\n}\n'),
            ("zc10_priv_const_array_dim", 'import "mod_box.zc"\nfn main() -> i32 {\n    a: u8[PRIV_DIM] := [0u8; 8]\n    i32(a[0])\n}\n'),
            ("zc10_priv_const_repeat", 'import "mod_box.zc"\nfn main() -> i32 {\n    a := [0u8; PRIV_DIM]\n    i32(a[0])\n}\n'),
        )
        for vname, vsrc in vis_neg_cases:
            vdir = tmp / vname
            vdir.mkdir(parents=True, exist_ok=True)
            (vdir / "mod_box.zc").write_text(ZC10_VIS_MODULE.lstrip(), encoding="utf-8")
            vm = vdir / "main.zc"
            vm.write_text(vsrc, encoding="utf-8")
            proc_v = _run_zc([str(vm), "--check-only"])
            if proc_v.returncode != 3 or "[E2009]" not in proc_v.stderr:
                raise AssertionError(
                    f"[negative:{vname}] expected exit 3 + [E2009], got rc={proc_v.returncode}\n{proc_v.stderr}"
                )
            print(f"  PASS {vname} (exit=3, codes=('E2009',))")


def run_briques_8_to_11_tests() -> None:
    """Comprehensive positive, adversarial OOB, proof-carrying cert, and runtime-trap tests for Briques 8-11."""
    print("[mode=o3] Running Briques 8-11 beyond-C breakthrough verification suite...")
    cc = detect_c_compiler()
    with tempfile.TemporaryDirectory(prefix="zclang_briques8_11_") as td:
        tmp = Path(td)

        # 1. Brique 9: --emit-proof-cert + independent python/verify_farkas_cert.py on Example 11
        ex11 = EXAMPLES_DIR / "11_soa_simd_magic_div.zc"
        cert_json = tmp / "ex11_cert.json"
        ex11_c = tmp / "ex11.c"
        proc_cert = _run_zc(["--emit-proof-cert", str(cert_json), "--check-only", str(ex11)])
        if proc_cert.returncode != 0 or not cert_json.is_file():
            raise AssertionError(
                f"[brique9] --emit-proof-cert --check-only failed (rc={proc_cert.returncode}):\n{proc_cert.stderr}"
            )
        proc_ver = subprocess.run(
            [sys.executable, "-B", str(REPO_ROOT / "python" / "verify_farkas_cert.py"), str(cert_json)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc_ver.returncode != 0 or "VALID" not in proc_ver.stdout:
            raise AssertionError(
                f"[brique9] verify_farkas_cert.py failed (rc={proc_ver.returncode}):\n{proc_ver.stdout}\n{proc_ver.stderr}"
            )
        bundle = json.loads(cert_json.read_text(encoding="utf-8"))
        kinds = {c["kind"] for c in bundle["certificates"]}
        for req_k in ("bce", "2d_stencil", "disjoint"):
            if req_k not in kinds:
                raise AssertionError(f"[brique9] missing required certificate kind `{req_k}` in {kinds}")

        # Adversarial tampered certificate MUST be rejected by verify_farkas_cert.py!
        tampered = json.loads(cert_json.read_text(encoding="utf-8"))
        for c in tampered["certificates"]:
            if c["kind"] == "bce":
                c["cert_lo"]["p"][0] = -1
                break
        bad_json = tmp / "ex11_cert_tampered.json"
        bad_json.write_text(json.dumps(tampered), encoding="utf-8")
        proc_bad = subprocess.run(
            [sys.executable, "-B", str(REPO_ROOT / "python" / "verify_farkas_cert.py"), str(bad_json)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc_bad.returncode == 0:
            raise AssertionError("[brique9] tampered Farkas certificate was NOT rejected!")

        # Emit C11 and audit zero heap + zero zc_rt_check_idx / zc_rt_disjoint_ranges in Farkas-proved functions
        proc_c = _run_zc(["--emit-c", str(ex11_c), str(ex11)])
        if proc_c.returncode != 0:
            raise AssertionError(f"[brique9] --emit-c on ex11 failed:\n{proc_c.stderr}")
        c_text = ex11_c.read_text(encoding="utf-8")
        for forbidden in ("malloc(", "calloc(", "realloc("):
            if forbidden in c_text:
                raise AssertionError(f"[briques8-11] forbidden heap call `{forbidden}` in emitted C11!")
        for fn_sym in ("zc_fn_stencil_2d_blur", "zc_fn_affine_strided_sum", "zc_fn_split_slice_accumulate"):
            p0 = c_text.find(fn_sym + "(")
            p1 = c_text.find(fn_sym + "(", p0 + 1)
            body = c_text[p1 : c_text.find("\n}\n", p1)]
            if "zc_rt_check_idx" in body or "zc_rt_check_subslice" in body or "zc_rt_disjoint_ranges" in body:
                raise AssertionError(f"[brique9] expected zero runtime bounds/overlap guards in {fn_sym}!")

        # 2. Brique 9 Adversarial OOB Stencil: missing `< H - 1` MUST retain `zc_rt_check_idx` AND trap at runtime!
        oob_stencil_src = """
fn bad_stencil(img: const i64[], H: i64, W: i64) -> i64 {
    cold if H < 2 or W < 2 or img.len < H * W => return -1
    acc := 0
    for y in 0..H {
        for x in 0..W {
            acc += img[(y + 1) * W + x]
        }
    }
    acc
}
fn main() -> i32 {
    img := [1i64; 16]
    i32(bad_stencil(img, 4, 4))
}
"""
        oob_zc = tmp / "oob_stencil.zc"
        oob_c = tmp / "oob_stencil.c"
        oob_bin = tmp / "oob_stencil"
        oob_zc.write_text(oob_stencil_src.lstrip(), encoding="utf-8")
        p_oob = _run_zc([str(oob_zc), "--emit-c", str(oob_c), "-o", str(oob_bin)])
        if p_oob.returncode != 0:
            raise AssertionError(f"[brique9-oob] compile failed:\n{p_oob.stderr}")
        oob_c_text = oob_c.read_text(encoding="utf-8")
        if "zc_rt_check_idx" not in oob_c_text:
            raise AssertionError("[brique9-oob] adversarial OOB stencil MUST retain zc_rt_check_idx!")
        r_oob = subprocess.run([str(oob_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_oob.returncode == 0:
            raise AssertionError("[brique9-oob] adversarial OOB stencil failed to trap at runtime!")

        # 3. Brique 10: Auto K_3 / K_4 promotes to BIPOLAR_LANE, allows Slice & MutSlice, preserves pointers across push
        k3_slice_src = """
fn main() -> i32 {
    a := u64[..64]
    b := u64[..64]
    c := u64[..64]
    a.push(11u64)
    b.push(22u64)
    c.push(33u64)
    sa := a[0..1]
    mb := mut b[0..1]
    pa0 := raw { as_ptr(a) }
    pb0 := raw { as_ptr(b) }
    pc0 := raw { as_ptr(c) }
    for i in 1..40 {
        u := u64(i)
        a.push(11u64 + u)
        b.push(22u64 + u)
        c.push(33u64 + u)
    }
    mb[0] = 222u64
    ok_ptr := raw { (as_ptr(a) == pa0) and (as_ptr(b) == pb0) and (as_ptr(c) == pc0) }
    cold if not ok_ptr => return 1
    // K_3 crossing death order: a, then b, then c
    va := sa[0] + a[39]
    vb := b[0] + b[39]
    vc := c[0] + c[39]
    cold if va != 61u64 or vb != 283u64 or vc != 105u64 => return 2
    0i32
}
"""
        k3_zc = tmp / "k3_bipolar_lane.zc"
        k3_bin = tmp / "k3_bipolar_lane"
        k3_zc.write_text(k3_slice_src.lstrip(), encoding="utf-8")
        p_k3_an = _run_zc([str(k3_zc), "--check-only", "--dump-analysis"])
        if p_k3_an.returncode != 0:
            raise AssertionError(f"[brique10] K_3 analysis failed:\n{p_k3_an.stderr}")
        k3_rep = json.loads(p_k3_an.stdout)
        k3_decs = k3_rep["storage"]["functions"]["main"]["decisions"]
        for vn in ("a", "b", "c"):
            if k3_decs[vn]["storage_class"] != "BIPOLAR_LANE":
                raise AssertionError(f"[brique10] K_3 var `{vn}` expected BIPOLAR_LANE, got {k3_decs[vn]['storage_class']}")
        p_k3 = _run_zc([str(k3_zc), "-o", str(k3_bin)])
        if p_k3.returncode != 0:
            raise AssertionError(f"[brique10] K_3 compile failed:\n{p_k3.stderr}")
        r_k3 = subprocess.run([str(k3_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_k3.returncode != 0:
            raise AssertionError(f"[brique10] K_3 runtime failed (rc={r_k3.returncode}):\n{r_k3.stderr}")

        # 4. Brique 8: Non-multiple-of-8 SoA tail (N = 13) bit-exact IEEE-754 parity native SIMD vs --simd scalar
        soa_tail_src = """
extern "C" {
    fn zc_ffi_print_i64(label: cstr, val: i64);
}
soa struct Particle { x: f32, vx: f32 }
fn step13(mut p: Particle[13], ax: f32, dt: f32) {
    for i in 0..13 {
        p[i].vx += ax * dt
        p[i].x += p[i].vx * dt
    }
}
fn main() -> i32 {
    p := [Particle { x: 0.0f32, vx: 0.0f32 }; 13]
    for i in 0..13 {
        p[i].x = f32(i) * 0.3f32 + 0.1f32
        p[i].vx = f32(i) * 0.7f32 - 1.3f32
    }
    for s in 0..10 {
        step13(p, 0.37f32, 0.013f32)
    }
    acc := 0i64
    for i in 0..13 {
        acc = acc *% 31 +% i64(p[i].x * 100000.0f32) +% i64(p[i].vx * 100000.0f32)
    }
    zc_ffi_print_i64("soa13", acc)
    0i32
}
"""
        soa13_zc = tmp / "soa13.zc"
        soa13_zc.write_text(soa_tail_src.lstrip(), encoding="utf-8")
        outs_soa = []
        for mode_s in ("auto", "scalar"):
            b_p = tmp / f"soa13_{mode_s}"
            p_s = _run_zc([str(soa13_zc), str(FFI_HELPERS_C), "--simd", mode_s, "-o", str(b_p)])
            if p_s.returncode != 0:
                raise AssertionError(f"[brique8] soa13 {mode_s} compile failed:\n{p_s.stderr}")
            r_s = subprocess.run([str(b_p)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_s.returncode != 0:
                raise AssertionError(f"[brique8] soa13 {mode_s} failed:\n{r_s.stderr}")
            outs_soa.append(r_s.stdout.strip())
        if outs_soa[0] != outs_soa[1]:
            raise AssertionError(f"[brique8] native SIMD vs scalar mismatch: {outs_soa[0]} != {outs_soa[1]}")

        # 5. Brique 11: Magic div by 0 MUST trap at runtime, and slice/VarArray magic_div_u32_buf works bit-exact
        div0_src = """
fn main() -> i32 {
    src := [10u32; 8]
    dst := [0u32; 8]
    magic_div_u32_buf(dst, src, 0u32)
    i32(dst[0])
}
"""
        div0_zc = tmp / "div0.zc"
        div0_bin = tmp / "div0"
        div0_zc.write_text(div0_src.lstrip(), encoding="utf-8")
        p_d0 = _run_zc([str(div0_zc), "-o", str(div0_bin)])
        if p_d0.returncode != 0:
            raise AssertionError(f"[brique11-div0] compile failed:\n{p_d0.stderr}")
        r_d0 = subprocess.run([str(div0_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_d0.returncode == 0:
            raise AssertionError("[brique11-div0] magic_div_u32_buf(..., 0) failed to trap!")

        # 6. Adversarial Brique 9 unsigned-wraparound soundness tests (MUST retain zc_rt_check_idx & trap!)
        wrap_cases = [
            (
                "u8_wrap_guard",
                """
fn bad(arr: const i64[], a: u8, b: u8) -> i64 {
    if a + b < 10u8 and arr.len >= 10 {
        return arr[i64(a)]
    }
    0
}
fn main() -> i32 {
    arr := [1i64, 2i64, 3i64, 4i64, 5i64, 6i64, 7i64, 8i64, 9i64, 10i64]
    i32(bad(arr, 200u8, 60u8))
}
""",
            ),
            (
                "u32_wrap_infeasible",
                """
fn bad(arr: const i64[], x: u32) -> i64 {
    if x > 100u32 and x + 1u32 < 10u32 {
        return arr[999999]
    }
    0
}
fn main() -> i32 {
    arr := [1i64, 2i64, 3i64, 4i64]
    i32(bad(arr, 0xFFFF_FFFFu32))
}
""",
            ),
            (
                "stencil_u32_hw_wrap",
                """
fn bad_stencil(img: const i64[], H: u32, W: u32) -> i64 {
    if H < 3u32 or W < 3u32 or img.len < i64(H * W) { return -1 }
    acc := 0
    for y in 1u32..2u32 {
        for x in 1u32..2u32 {
            acc += img[i64(y * W + x)]
        }
    }
    acc
}
fn main() -> i32 {
    img := [1i64, 2i64, 3i64, 4i64]
    i32(bad_stencil(img, 65536u32, 65536u32))
}
""",
            ),
        ]
        for wname, wsrc in wrap_cases:
            w_zc = tmp / f"{wname}.zc"
            w_c = tmp / f"{wname}.c"
            w_bin = tmp / wname
            w_zc.write_text(wsrc.lstrip(), encoding="utf-8")
            p_w = _run_zc([str(w_zc), "--emit-c", str(w_c), "-o", str(w_bin)])
            if p_w.returncode != 0:
                raise AssertionError(f"[brique9-{wname}] compile failed:\n{p_w.stderr}")
            if "zc_rt_check_idx" not in w_c.read_text(encoding="utf-8"):
                raise AssertionError(f"[brique9-{wname}] unsigned-wraparound OOB MUST retain zc_rt_check_idx!")
            r_w = subprocess.run([str(w_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_w.returncode == 0:
                raise AssertionError(f"[brique9-{wname}] unsigned-wraparound OOB failed to trap at runtime!")

        # 7. Brique 8 edge cases: aliased SoA params, IEEE-754 neg(+0.0f) sign bit, mixed non-f32 fields & parallel capture
        soa_edge_src = """
soa struct S2 { x: f32, y: f32 }
soa struct Mixed { a: f64, b: i64, c: u64, d: i32, e: u32, f: u16, g: u8 }

fn step_alias(mut a: S2[16], b: S2[16]) {
    for i in 0..16 {
        a[i].y = b[i].x + 1.0f32
        a[i].x = a[i].x + 10.0f32
        a[i].y = a[i].y + b[i].x
    }
}

fn neg_all(mut s: S2[9]) {
    for i in 0..9 {
        s[i].x = -s[i].x
    }
}

fn par_read(ro: S2[16]) -> (f32, f32) {
    parallel({ ro[0].y }, { ro[15].x }, ro)
}

fn main() -> i32 {
    s := [S2 { x: 2.0f32, y: 0.0f32 }; 16]
    step_alias(s, s)
    cold if s[0].y != 15.0f32 or s[15].y != 15.0f32 => return 10

    z := [S2 { x: 0.0f32, y: 0.0f32 }; 9]
    neg_all(z)
    a0 := 1.0f32 / z[0].x
    a8 := 1.0f32 / z[8].x
    cold if (a0 < 0.0f32) != (a8 < 0.0f32) or not (a0 < 0.0f32) => return 11

    m := [Mixed { a: 1.5f64, b: 0i64, c: 2u64, d: -3i32, e: 4u32, f: 5u16, g: 6u8 }; 7]
    acc := 0i64
    for i in 0..7 {
        m[i].b = i * 10
        m[i].g = u8(i)
        acc += m[i].b + i64(m[i].g)
    }
    cold if acc != 231i64 or m[3].f != 5u16 => return 12
    el := m[3]
    m[4] = el
    cold if m[4].b != 30i64 or m[4].g != 3u8 => return 13

    pair := par_read(s)
    cold if pair.0 != 15.0f32 or pair.1 != 12.0f32 => return 14
    0i32
}
"""
        soa_edge_zc = tmp / "soa_edges.zc"
        soa_edge_bin = tmp / "soa_edges"
        soa_edge_zc.write_text(soa_edge_src.lstrip(), encoding="utf-8")
        p_se = _run_zc([str(soa_edge_zc), "-o", str(soa_edge_bin)])
        if p_se.returncode != 0:
            raise AssertionError(f"[brique8-edges] compile failed:\n{p_se.stderr}")
        r_se = subprocess.run([str(soa_edge_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_se.returncode != 0:
            raise AssertionError(f"[brique8-edges] runtime failed (rc={r_se.returncode}):\n{r_se.stderr}")

        # 8. Brique 10 edge cases: K_17 fallback to PACKED_COMPACT (+ E2006 on slice), looped K_4 + early return unwind
        k17_decls = "\n".join(f"    v{i} := u64[..8]" for i in range(17))
        k17_pushes = "\n".join(f"    v{i}.push({i}u64)" for i in range(17))
        k17_uses = "\n".join(f"    s += v{i}[0]" for i in range(17))
        k17_src = f"""
fn main() -> i32 {{
{k17_decls}
{k17_pushes}
    s := 0u64
{k17_uses}
    cold if s != 136u64 => return 1
    0i32
}}
"""
        k17_zc = tmp / "k17_fallback.zc"
        k17_bin = tmp / "k17_fallback"
        k17_zc.write_text(k17_src.lstrip(), encoding="utf-8")
        p_k17_an = _run_zc([str(k17_zc), "--check-only", "--dump-analysis"])
        if p_k17_an.returncode != 0:
            raise AssertionError(f"[brique10-k17] analysis failed:\n{p_k17_an.stderr}")
        k17_decs = json.loads(p_k17_an.stdout)["storage"]["functions"]["main"]["decisions"]
        if k17_decs["v0"]["storage_class"] != "PACKED_COMPACT":
            raise AssertionError(f"[brique10-k17] expected PACKED_COMPACT fallback, got {k17_decs['v0']['storage_class']}")
        p_k17 = _run_zc([str(k17_zc), "-o", str(k17_bin)])
        if p_k17.returncode != 0:
            raise AssertionError(f"[brique10-k17] compile failed:\n{p_k17.stderr}")
        r_k17 = subprocess.run([str(k17_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_k17.returncode != 0:
            raise AssertionError(f"[brique10-k17] runtime failed (rc={r_k17.returncode}):\n{r_k17.stderr}")

        k17_slice_src = f"""
fn main() -> i32 {{
{k17_decls}
{k17_pushes}
    sl := v0[0..1]
    s := sl[0]
{k17_uses}
    cold if s == 0u64 => return 1
    0i32
}}
"""
        k17_sl_zc = tmp / "k17_slice_err.zc"
        k17_sl_zc.write_text(k17_slice_src.lstrip(), encoding="utf-8")
        p_k17_sl = _run_zc([str(k17_sl_zc), "--check-only"])
        if p_k17_sl.returncode == 0 or "E2006" not in p_k17_sl.stderr:
            raise AssertionError(f"[brique10-k17-slice] expected E2006, got rc={p_k17_sl.returncode}:\n{p_k17_sl.stderr}")

        k4_unwind_src = """
fn helper(flag: bool) -> u64 {
    a := u64[..64]
    b := u64[..64]
    c := u64[..64]
    d := u64[..64]
    a.push(1u64)
    b.push(2u64)
    c.push(3u64)
    d.push(4u64)
    if flag {
        return a[0] + b[0] + c[0] + d[0]
    }
    x := a[0]
    y := b[0]
    z := c[0]
    w := d[0]
    x + y + z + w + 10u64
}
fn main() -> i32 {
    acc := 0u64
    for i in 0..500 {
        acc += helper((i % 2) == 0)
    }
    cold if acc != 7500u64 => return 1
    0i32
}
"""
        k4_unw_zc = tmp / "k4_unwind.zc"
        k4_unw_bin = tmp / "k4_unwind"
        k4_unw_zc.write_text(k4_unwind_src.lstrip(), encoding="utf-8")
        p_unw = _run_zc([str(k4_unw_zc), "-o", str(k4_unw_bin)])
        if p_unw.returncode != 0:
            raise AssertionError(f"[brique10-unwind] compile failed:\n{p_unw.stderr}")
        r_unw = subprocess.run([str(k4_unw_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_unw.returncode != 0:
            raise AssertionError(f"[brique10-unwind] runtime failed (rc={r_unw.returncode}):\n{r_unw.stderr}")

        # 9. Brique 11 edge cases: dst.len < src.len trap, slice/in-place/empty/extreme divisors, u32x4 div0 trap
        dst_small_src = """
fn main() -> i32 {
    src := [100u32; 16]
    dst := [0u32; 8]
    magic_div_u32_buf(dst, src, 7u32)
    0i32
}
"""
        ds_zc = tmp / "dst_small.zc"
        ds_bin = tmp / "dst_small"
        ds_zc.write_text(dst_small_src.lstrip(), encoding="utf-8")
        p_ds = _run_zc([str(ds_zc), "-o", str(ds_bin)])
        if p_ds.returncode != 0:
            raise AssertionError(f"[brique11-dstsmall] compile failed:\n{p_ds.stderr}")
        r_ds = subprocess.run([str(ds_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_ds.returncode == 0:
            raise AssertionError("[brique11-dstsmall] dst.len < src.len failed to trap!")

        b11_edges_src = """
fn run_slices(mut dst: u32[], src: const u32[], d: u32) {
    magic_div_u32_buf(dst, src, d)
}
fn main() -> i32 {
    src := [0u32, 1u32, 2u32, 0x7FFF_FFFFu32, 0x8000_0000u32, 0xFFFF_FFFEu32, 0xFFFF_FFFFu32, 1404u32]
    dst := [0u32; 8]
    divs := [1u32, 2u32, 3u32, 7u32, 60u32, 1200u32, 1404u32, 0x8000_0000u32, 0x8000_0001u32, 0xFFFF_FFFFu32]
    for k in 0..10 {
        d := divs[k]
        run_slices(dst, src, d)
        for i in 0..8 {
            cold if dst[i] != src[i] / d => return 10 + i32(k)
        }
    }
    // Empty slice (len == 0)
    empty_s := src[0..0]
    empty_d := mut dst[0..0]
    magic_div_u32_buf(empty_d, empty_s, 1200u32)
    // In-place aliasing magic_div_u32_buf(a, a, 1200)
    a := [0u32; 16]
    for i in 0..16 {
        a[i] = u32(i) * 1200u32 + 9u32
    }
    magic_div_u32_buf(a, a, 1200u32)
    for i in 0..16 {
        cold if a[i] != u32(i) => return 30
    }
    0i32
}
"""
        b11_zc = tmp / "b11_edges.zc"
        b11_bin = tmp / "b11_edges"
        b11_zc.write_text(b11_edges_src.lstrip(), encoding="utf-8")
        p_b11 = _run_zc([str(b11_zc), "-o", str(b11_bin)])
        if p_b11.returncode != 0:
            raise AssertionError(f"[brique11-edges] compile failed:\n{p_b11.stderr}")
        r_b11 = subprocess.run([str(b11_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_b11.returncode != 0:
            raise AssertionError(f"[brique11-edges] runtime failed (rc={r_b11.returncode}):\n{r_b11.stderr}")

        # 10. Example 11 under scalar SIMD + Big-Endian + UBSan+ASan + -Wpedantic -Werror
        ex11_sbe = tmp / "ex11_sbe"
        cmd_sbe = [
            cc, "-std=c11", "-O2", "-g", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
            "-DZC_RT_FORCE_SCALAR_SIMD", "-DZC_RT_LITTLE_ENDIAN=0",
            f"-I{REPO_ROOT / 'csrc'}", str(ex11_c), "-o", str(ex11_sbe),
        ] + link_libs_for_compiler(cc)
        if probe_ubasan_supported(cc):
            cmd_sbe.extend(["-fsanitize=undefined,address", "-fno-sanitize-recover=all"])
        p_sbe = subprocess.run(cmd_sbe, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if p_sbe.returncode != 0:
            raise AssertionError(f"[briques8-11] ex11 scalar+BE UBSan compile failed:\n{p_sbe.stderr}")
        r_sbe = subprocess.run([str(ex11_sbe)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_sbe.returncode != 0:
            raise AssertionError(f"[briques8-11] ex11 scalar+BE UBSan run failed (rc={r_sbe.returncode}):\n{r_sbe.stderr}")

        print(
            f"  PASS Briques 8-11 suite (SoA 128B+FMA+alias+neg0+mixed+par, Farkas {len(bundle['certificates'])} certs VALID + OOB & wraparound traps, "
            "K_3/K_4 BIPOLAR_LANE + K_17 fallback + unwind, Magic-Div SIMD + edge/div0/dstsmall traps, scalar+BE UBSan+ASan)"
        )


def run_production_dx_polish_tests() -> None:
    """Verify Production DX polish: human-readable AARA/Farkas diagnostics, W4001 warning, std/stream & batched UDP."""
    cc = detect_c_compiler("auto")
    with tempfile.TemporaryDirectory(prefix="zclang_dx_polish_") as td:
        tmp = Path(td)

        # 1. Human-readable AARA / Farkas diagnostics on unbounded network-byte loop `for i in 0..count`
        unbounded_net_src = """
fn parse_records(const pkt: u8[]) -> i64 {
    cold if pkt.len < 1 => return 0
    count := i64(pkt[0])
    acc := 0i64
    for i in 0..count {
        tmp := u64[..8]
        tmp.push(u64(i))
        acc += i64(tmp[0])
    }
    acc
}
fn main() -> i32 {
    pkt := [4u8, 1u8, 2u8, 3u8]
    i32(parse_records(pkt))
}
"""
        ub_zc = tmp / "aara_unbounded_net.zc"
        ub_zc.write_text(unbounded_net_src.lstrip(), encoding="utf-8")
        p_ub = _run_zc([str(ub_zc), "--check-only"])
        if p_ub.returncode != 6:
            raise AssertionError(
                f"[dx-aara] expected exit 6 (E5001) on unbounded loop, got rc={p_ub.returncode}:\n{p_ub.stderr}"
            )
        for req in ("E5001", "count", "Farkas", "Fix:", "min(count, MAX_CAP)", "if count <= MAX_CAP"):
            if req not in p_ub.stderr:
                raise AssertionError(
                    f"[dx-aara] diagnostic missing `{req}`:\n{p_ub.stderr}"
                )

        # Confirm BOTH suggested fixes (`0..min(count, 16)` and `if count <= 16 { ... }`) plus
        # compound `and`/`or`/`not` guards pass AARA & run cleanly!
        fixed_min_src = """
fn parse_min(const pkt: u8[]) -> i64 {
    cold if pkt.len < 1 => return 0
    count := i64(pkt[0])
    acc := 0i64
    for i in 0..min(count, 16) {
        tmp := u64[..8]
        tmp.push(u64(i))
        acc += i64(tmp[0])
    }
    acc
}
fn parse_guarded(const pkt: u8[]) -> i64 {
    cold if pkt.len < 1 => return 0
    count := i64(pkt[0])
    acc := 0i64
    if count <= 16 {
        for i in 0..count {
            tmp := u64[..8]
            tmp.push(u64(i))
            acc += i64(tmp[0])
        }
    }
    acc
}
fn parse_and_or_guards(const pkt: u8[]) -> i64 {
    cold if pkt.len < 1 => return 0
    count := i64(pkt[0])
    cold if count < 0 or count > 16 => return 0
    acc := 0i64
    if count >= 0 and count <= 16 {
        for i in 0..count {
            tmp := u64[..8]
            tmp.push(u64(i))
            acc += i64(tmp[0])
        }
    }
    acc
}
fn main() -> i32 {
    pkt := [5u8, 0u8]
    a := parse_min(pkt)
    b := parse_guarded(pkt)
    c := parse_and_or_guards(pkt)
    cold if a != 10i64 or b != 10i64 or c != 10i64 => return 1i32
    0i32
}
"""
        fx_zc = tmp / "aara_fixed_net.zc"
        fx_bin = tmp / "aara_fixed_net"
        fx_zc.write_text(fixed_min_src.lstrip(), encoding="utf-8")
        p_fx = _run_zc([str(fx_zc), "-o", str(fx_bin)])
        if p_fx.returncode != 0:
            raise AssertionError(f"[dx-aara-fixed] compile failed:\n{p_fx.stderr}")
        r_fx = subprocess.run([str(fx_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_fx.returncode != 0:
            raise AssertionError(f"[dx-aara-fixed] runtime failed (rc={r_fx.returncode}):\n{r_fx.stderr}")

        # Negative AARA soundness: upper-bound guards MUST NOT act as lower bounds or survive sub-block mutation!
        aara_soundness_rejects = [
            (
                "sub_min",
                """
fn f(count: i64) -> i64 {
    acc := 0i64
    y := 20 - min(count, 16)
    for i in 0..y { tmp := u64[..8]; tmp.push(u64(i)); acc += i64(tmp[0]) }
    acc
}
fn main() -> i32 { i32(f(-100)) }
""",
            ),
            (
                "start_upper_only",
                """
fn f(count: i64) -> i64 {
    acc := 0i64
    if count <= 16 {
        for i in count..20 { tmp := u64[..8]; tmp.push(u64(i)); acc += i64(tmp[0]) }
    }
    acc
}
fn main() -> i32 { i32(f(-100)) }
""",
            ),
            (
                "mut_in_sub_if",
                """
fn f(const pkt: u8[], flag: bool) -> i64 {
    cold if pkt.len < 1 => return 0
    count := i64(pkt[0])
    cold if count > 16 => return 0
    if flag { count = 999999 }
    acc := 0i64
    for i in 0..count { tmp := u64[..8]; tmp.push(u64(i)); acc += i64(tmp[0]) }
    acc
}
fn main() -> i32 { p := [4u8]; i32(f(p, true)) }
""",
            ),
            (
                "mul_two_signed_ubs",
                """
fn f(a: i64, b: i64) -> i64 {
    acc := 0i64
    if a <= 4 and b <= 4 {
        for i in 0..(a * b) { tmp := u64[..8]; tmp.push(u64(i)); acc += i64(tmp[0]) }
    }
    acc
}
fn main() -> i32 { i32(f(-100, -100)) }
""",
            ),
        ]
        for sname, ssrc in aara_soundness_rejects:
            s_zc = tmp / f"aara_sound_{sname}.zc"
            s_zc.write_text(ssrc.lstrip(), encoding="utf-8")
            p_s = _run_zc([str(s_zc), "--check-only"])
            if p_s.returncode != 6 or "E5001" not in p_s.stderr:
                raise AssertionError(
                    f"[dx-aara-sound:{sname}] expected exit 6 (E5001), got rc={p_s.returncode}:\n{p_s.stderr}"
                )

        # 2. Explicit W4001 warning on silent auto-K_17 PACKED_COMPACT fallback, NOT on explicit #[storage(packed)]
        k17_decls = "\n".join(f"    v{i} := u64[..8]" for i in range(17))
        k17_pushes = "\n".join(f"    v{i}.push({i}u64)" for i in range(17))
        k17_uses = "\n".join(f"    s += v{i}[0]" for i in range(17))
        k17_auto_src = f"""
fn main() -> i32 {{
{k17_decls}
{k17_pushes}
    s := 0u64
{k17_uses}
    cold if s != 136u64 => return 1i32
    0i32
}}
"""
        k17_auto_zc = tmp / "w4001_auto_k17.zc"
        k17_auto_zc.write_text(k17_auto_src.lstrip(), encoding="utf-8")
        p_w = _run_zc([str(k17_auto_zc), "--check-only"])
        if p_w.returncode != 0:
            raise AssertionError(f"[dx-w4001] auto-K_17 warning must be non-fatal, got rc={p_w.returncode}:\n{p_w.stderr}")
        for req in ("warning[W4001]", "main", "v0", "chi(O(I)) = 17", "#[storage(packed)]", "region"):
            if req not in p_w.stderr:
                raise AssertionError(f"[dx-w4001] auto-K_17 stderr missing `{req}`:\n{p_w.stderr}")

        # Explicit #[storage(packed)] MUST NOT emit W4001
        k17_explicit_decls = "\n".join(f"    #[storage(packed)]\n    let mut v{i}: VarArray<u64> = vararray<u64>(8);" for i in range(17))
        k17_explicit_src = f"""
fn main() -> i32 {{
{k17_explicit_decls}
{k17_pushes}
    s := 0u64
{k17_uses}
    cold if s != 136u64 => return 1i32
    0i32
}}
"""
        k17_exp_zc = tmp / "w4001_explicit_packed.zc"
        k17_exp_bin = tmp / "w4001_explicit_packed"
        k17_exp_zc.write_text(k17_explicit_src.lstrip(), encoding="utf-8")
        p_exp = _run_zc([str(k17_exp_zc), "-o", str(k17_exp_bin)])
        if p_exp.returncode != 0:
            raise AssertionError(f"[dx-w4001-explicit] compile failed:\n{p_exp.stderr}")
        if "W4001" in p_exp.stderr:
            raise AssertionError(f"[dx-w4001-explicit] W4001 MUST NOT be emitted on explicit #[storage(packed)]:\n{p_exp.stderr}")
        r_exp = subprocess.run([str(k17_exp_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_exp.returncode != 0:
            raise AssertionError(f"[dx-w4001-explicit] runtime failed (rc={r_exp.returncode}):\n{r_exp.stderr}")

        # 3. std/stream (StreamCursor) + Batched UDP (udp_send_batch_loopback + udp_recv_batch) under -O3 AND UBSan+ASan
        stream_net_src = """
import "std/stream"
import "std/net"

fn parse_one_pkt(const pkt: u8[], expected_seq: u32) -> u64 ! i32 {
    cur := cursor_new(pkt)
    cold if cur.remaining() != 24i64 => return Err(-101i32)

    ver := cur.read_u8(pkt)?
    port := cur.read_u16_be_cur(pkt)?
    seq := cur.read_u32_be_cur(pkt)?
    ts := cur.read_u64_be_cur(pkt)?
    payload := cur.read_slice(pkt, 4i64)?
    _ := cur.skip(4i64)?
    tag := cur.read_u8(pkt)?

    cold if not cur.is_eof() or cur.remaining() != 0i64 => return Err(-102i32)
    cold if ver != 2u8 => return Err(-103i32)
    cold if port != 9000u16 + u16(expected_seq) => return Err(-104i32)
    cold if seq != expected_seq => return Err(-105i32)
    cold if ts != 0x0102_0304_0506_0000u64 + u64(expected_seq) => return Err(-106i32)
    cold if payload.len != 4i64 or payload[0] != 0xAAu8 or payload[3] != u8(expected_seq) => return Err(-107i32)
    cold if tag != (0x55u8 ^ u8(expected_seq)) => return Err(-108i32)

    // Verify clean EOF error when reading past end
    eof_rc := match cur.read_u8(pkt) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    cold if eof_rc != STREAM_ERR_EOF => return Err(-109i32)

    // Verify clean EINVAL on negative skip and overflow-safe INT64_MAX skip/read_slice
    neg_rc := match cur.skip(-1i64) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    cold if neg_rc != STREAM_ERR_INVAL => return Err(-110i32)

    ov_cur := StreamCursor { pos: 1i64, limit: 24i64 }
    ov_skip := match ov_cur.skip(0x7FFF_FFFF_FFFF_FFFFi64) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    ov_slice := match ov_cur.read_slice(pkt, 0x7FFF_FFFF_FFFF_FFFFi64) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    cold if ov_skip != STREAM_ERR_EOF or ov_slice != STREAM_ERR_EOF => return Err(-111i32)

    // Exercise LE helpers & shorter-slice clamping without advancing pos on error
    le_buf := [0u8; 14]
    write_u16_le(le_buf, 0, 0x1234u16)
    write_u32_le(le_buf, 2, 0x89AB_CDEFu32)
    write_u64_le(le_buf, 6, 0x0123_4567_89AB_CDEFu64)
    le_cur := cursor_new(le_buf)
    le16 := le_cur.read_u16_le_cur(le_buf)?
    le32 := le_cur.read_u32_le_cur(le_buf)?
    le64 := le_cur.read_u64_le_cur(le_buf)?
    cold if le16 != 0x1234u16 or le32 != 0x89AB_CDEFu32 or le64 != 0x0123_4567_89AB_CDEFu64 => return Err(-112i32)
    short_s := le_buf[0..4]
    bad_cur := StreamCursor { pos: 2i64, limit: 100i64 }
    short_rc := match bad_cur.read_u32_be_cur(short_s) { Ok(_) => 0i32, Err(e) => e }
    cold if short_rc != STREAM_ERR_EOF or bad_cur.pos != 2i64 => return Err(-113i32)

    Ok(u64(seq) + u64(port) + u64(payload[0]))
}

fn run_batch_roundtrip() -> i32 ! i32 {
    rx := udp_bind_loopback(0u16)?
    tx := udp_bind_loopback(0u16)?
    rx_port := udp_local_port(rx)

    // Pack 16 contiguous 24-byte big-endian packets (384 bytes total, zero malloc)
    tx_buf := [0u8; 384]
    for k in 0..16 {
        off := k * 24
        tx_buf[off + 0] = 2u8
        write_u16_be(tx_buf, off + 1, 9000u16 + u16(k))
        write_u32_be(tx_buf, off + 3, u32(k))
        write_u64_be(tx_buf, off + 7, 0x0102_0304_0506_0000u64 + u64(k))
        tx_buf[off + 15] = 0xAAu8
        tx_buf[off + 16] = 0xBBu8
        tx_buf[off + 17] = 0xCCu8
        tx_buf[off + 18] = u8(k)
        tx_buf[off + 19] = 0xDEu8
        tx_buf[off + 20] = 0xADu8
        tx_buf[off + 21] = 0xBEu8
        tx_buf[off + 22] = 0xEFu8
        tx_buf[off + 23] = 0x55u8 ^ u8(k)
    }

    // Error path: count * pkt_len > flat_buf.len must return Err(-22)
    oob_rc := match udp_send_batch_loopback(tx, rx_port, tx_buf, 24u32, 17u32) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    cold if oob_rc != -22i32 {
        udp_close(tx)
        udp_close(rx)
        return Err(-201i32)
    }

    sent := udp_send_batch_loopback(tx, rx_port, tx_buf, 24u32, 16u32)?
    cold if sent != 16u32 {
        udp_close(tx)
        udp_close(rx)
        return Err(-202i32)
    }

    rx_buf := [0u8; 384]
    // Edge case: max_count == 0 returns Ok(0)
    zgot := udp_recv_batch(rx, rx_buf, 24u32, 0u32)?
    cold if zgot != 0u32 {
        udp_close(tx)
        udp_close(rx)
        return Err(-203i32)
    }

    got := 0u32
    for _attempt in 0..4000 {
        if got == 16u32 => stop
        off_b := i64(got) * 24
        rem := 16u32 - got
        n := udp_recv_batch(rx, mut rx_buf[off_b..384], 24u32, rem)?
        got = got + n
    }
    cold if got != 16u32 {
        udp_close(tx)
        udp_close(rx)
        return Err(-204i32)
    }

    acc := 0u64
    for k in 0..16 {
        off := k * 24
        pkt := rx_buf[off..off + 24]
        v := parse_one_pkt(pkt, u32(k))?
        acc += v
    }

    // Exercise chunking > 64 packets (80 packets) + pkt_stride > pkt_len zero-padding + pkt_len > 1500 rejection
    tx80 := [0u8; 640]
    for k in 0..80 {
        write_u32_be(tx80, k * 8, u32(k))
        write_u32_be(tx80, k * 8 + 4, 0xBEEF_0000u32 + u32(k))
    }
    e_mtu := match udp_send_batch_loopback(tx, rx_port, tx80, 1501u32, 1u32) { Ok(_) => 0i32, Err(e) => e }
    cold if e_mtu != -22i32 {
        udp_close(tx)
        udp_close(rx)
        return Err(-206i32)
    }
    sent80 := udp_send_batch_loopback(tx, rx_port, tx80, 8u32, 80u32)?
    cold if sent80 != 80u32 {
        udp_close(tx)
        udp_close(rx)
        return Err(-207i32)
    }
    rx80 := [0xFFu8; 1280]
    got80 := 0u32
    for _attempt in 0..4000 {
        if got80 == 80u32 => stop
        off_b := i64(got80) * 16
        rem := 80u32 - got80
        n := udp_recv_batch(rx, mut rx80[off_b..1280], 16u32, rem)?
        got80 = got80 + n
    }
    cold if got80 != 80u32 {
        udp_close(tx)
        udp_close(rx)
        return Err(-208i32)
    }
    for k in 0..80 {
        off := k * 16
        pkt80 := rx80[off..off + 16]
        c80 := cursor_new(pkt80)
        s80 := c80.read_u32_be_cur(pkt80)?
        t80 := c80.read_u32_be_cur(pkt80)?
        p80 := c80.read_u64_be_cur(pkt80)?
        cold if s80 != u32(k) or t80 != 0xBEEF_0000u32 + u32(k) or p80 != 0u64 {
            udp_close(tx)
            udp_close(rx)
            return Err(-209i32)
        }
    }

    udp_close(tx)
    udp_close(rx)

    // Expected: sum_{k=0}^{15} (k + 9000 + k + 170) = 16 * 9170 + 2 * 120 = 146960
    cold if acc != 146960u64 => return Err(-205i32)
    Ok(0i32)
}

fn main() -> i32 {
    match run_batch_roundtrip() {
        Ok(rc) => rc,
        Err(e) => {
            if e < 0i32 { -e } else { 1i32 }
        },
    }
}
"""
        sn_zc = tmp / "stream_udp_batch.zc"
        sn_c = tmp / "stream_udp_batch.c"
        sn_bin = tmp / "stream_udp_batch_o3"
        sn_zc.write_text(stream_net_src.lstrip(), encoding="utf-8")

        p_o3 = _run_zc([str(sn_zc), "--emit-c", str(sn_c), "-o", str(sn_bin)])
        if p_o3.returncode != 0:
            raise AssertionError(f"[dx-stream-udp-o3] compile failed:\n{p_o3.stderr}")
        emitted_c = sn_c.read_text(encoding="utf-8")
        for forbidden in ("malloc(", "calloc(", "realloc(", "free("):
            if forbidden in emitted_c:
                raise AssertionError(f"[dx-stream-udp] emitted C contains forbidden `{forbidden}`!")
        r_o3 = subprocess.run([str(sn_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_o3.returncode != 0:
            raise AssertionError(f"[dx-stream-udp-o3] runtime failed (rc={r_o3.returncode}):\n{r_o3.stderr}")

        if probe_ubasan_supported(cc):
            sn_san = tmp / "stream_udp_batch_ubasan"
            p_san = _run_zc([str(sn_zc), "--opt", "O1", "--sanitize", "ubasan", "-o", str(sn_san)])
            if p_san.returncode != 0:
                raise AssertionError(f"[dx-stream-udp-ubasan] compile failed:\n{p_san.stderr}")
            r_san = subprocess.run([str(sn_san)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_san.returncode != 0:
                raise AssertionError(f"[dx-stream-udp-ubasan] runtime failed (rc={r_san.returncode}):\n{r_san.stderr}")

            # Also verify non-mmsg POSIX fallback compilation & execution under UBSan+ASan + -Wpedantic -Werror
            sn_posix = tmp / "stream_udp_batch_posix"
            p_posix = subprocess.run(
                [
                    cc, "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                    "-DZC_IO_FORCE_POSIX_FALLBACK",
                    f"-I{REPO_ROOT / 'csrc'}", str(sn_c), str(REPO_ROOT / "csrc" / "zclang_std_shim.c"),
                    "-o", str(sn_posix),
                ] + link_libs_for_compiler(cc),
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            if p_posix.returncode != 0:
                raise AssertionError(f"[dx-stream-udp-posix] compile failed:\n{p_posix.stderr}")
            r_posix = subprocess.run([str(sn_posix)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_posix.returncode != 0:
                raise AssertionError(f"[dx-stream-udp-posix] runtime failed (rc={r_posix.returncode}):\n{r_posix.stderr}")

        print(
            "  PASS Production DX polish suite (AARA human-readable E5001 + min/and/or guards + soundness rejects, "
            "W4001 auto-K_17 warning vs explicit #[storage(packed)], std/stream BE+LE+INT64_MAX + 16/80-pkt batched UDP -O3, UBSan+ASan & POSIX fallback)"
        )


def run_six_fixes_regression_tests() -> None:
    """Comprehensive E2E regression tests for all 6 concrete compiler/runtime/stdlib fixes."""
    cc = detect_c_compiler("auto")
    has_ubasan = probe_ubasan_supported(cc)

    with tempfile.TemporaryDirectory(prefix="zc_six_fixes_") as td:
        tmp = Path(td)

        # -----------------------------------------------------------------
        # 1. Thread-Safe `parallel(...)` Worker Scratch Arenas for BIPOLAR & BIPOLAR_LANE
        # -----------------------------------------------------------------
        par_mb_src = """
fn alloc_bip_and_k4(seed: u64) -> u64 {
    // 2-colorable overlapping pair (BIPOLAR)
    b0 := u64[..8]
    b0.push(seed + 1u64)
    b1 := u64[..8]
    b1.push(seed + 2u64)
    s_bip := b0[0]
    b1.push(seed + 3u64)
    s_bip += b1[0] + b1[1]

    // K_4 mutually overlapping dynamic arrays (BIPOLAR_LANE)
    k0 := u64[..8]
    k1 := u64[..8]
    k2 := u64[..8]
    k3 := u64[..8]
    k0.push(seed + 10u64)
    k1.push(seed + 20u64)
    k2.push(seed + 30u64)
    k3.push(seed + 40u64)
    k0.push(seed + 11u64)
    k1.push(seed + 21u64)
    k2.push(seed + 31u64)
    k3.push(seed + 41u64)
    s_k4 := k0[0] + k0[1] + k1[0] + k1[1] + k2[0] + k2[1] + k3[0] + k3[1]
    s_bip + s_k4
}

fn main() -> i32 {
    acc := 0u64
    for i in 0..64 {
        base := u64(i) * 10u64
        pair := parallel(alloc_bip_and_k4(base + 1u64), alloc_bip_and_k4(base + 2u64), ())
        exp_l := (base + 1u64) * 11u64 + 210u64
        exp_r := (base + 2u64) * 11u64 + 210u64
        cold if pair.0 != exp_l or pair.1 != exp_r => return 1i32
        acc += pair.0 + pair.1
    }
    cold if acc == 0u64 => return 2i32
    0i32
}
"""
        par_zc = tmp / "par_bip_k4.zc"
        par_c = tmp / "par_bip_k4.c"
        par_bin = tmp / "par_bip_k4_o3"
        par_zc.write_text(par_mb_src.lstrip(), encoding="utf-8")

        p_par_ana = _run_zc([str(par_zc), "--check-only", "--dump-analysis"])
        if p_par_ana.returncode != 0:
            raise AssertionError(f"[fix1-par-analysis] failed:\n{p_par_ana.stderr}")
        ana_par = json.loads(p_par_ana.stdout)
        decs_par = ana_par["storage"]["functions"]["alloc_bip_and_k4"]["decisions"]
        if decs_par["b0"]["storage_class"] != "BIPOLAR" or decs_par["k0"]["storage_class"] != "BIPOLAR_LANE":
            raise AssertionError(f"[fix1-par-analysis] expected BIPOLAR + BIPOLAR_LANE, got:\n{decs_par}")

        p_par = _run_zc([str(par_zc), "--emit-c", str(par_c), "-o", str(par_bin)])
        if p_par.returncode != 0 or p_par.stderr.strip():
            raise AssertionError(f"[fix1-par-o3] compile failed:\n{p_par.stderr}")
        _assert_zero_adhoc_alloc(par_c)
        _assert_bounded_stack_usage(par_c)
        r_par = subprocess.run([str(par_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_par.returncode != 0:
            raise AssertionError(f"[fix1-par-o3] runtime failed (rc={r_par.returncode}):\n{r_par.stderr}")

        if has_ubasan:
            par_san = tmp / "par_bip_k4_ubasan"
            p_par_san = _run_zc([str(par_zc), "--opt", "O1", "--sanitize", "ubasan", "-o", str(par_san)])
            if p_par_san.returncode != 0:
                raise AssertionError(f"[fix1-par-ubasan] compile failed:\n{p_par_san.stderr}")
            r_par_san = subprocess.run([str(par_san)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_par_san.returncode != 0:
                raise AssertionError(f"[fix1-par-ubasan] runtime failed (rc={r_par_san.returncode}):\n{r_par_san.stderr}")

        # -----------------------------------------------------------------
        # 2. UDP Recv Timeout, Close-Safety & Concurrent Batched UDP Pool
        # -----------------------------------------------------------------
        udp_conc_src = """
import "std/net.zc"

fn run_batch_lane(tx: UdpSocket, rx: UdpSocket, tag: u32) -> i32 ! i32 {
    rx_port := udp_local_port(rx)
    udp_set_recv_timeout_ms(rx, 500u32)?

    tx_buf := [0u8; 256]
    rx_buf := [0u8; 256]
    for round in 0..8 {
        for k in 0..16 {
            off := k * 16
            write_u32_be(tx_buf, off, tag + u32(round * 100 + k))
            write_u32_be(tx_buf, off + 4, 0xCAFE_0000u32 + u32(k))
            write_u64_be(tx_buf, off + 8, u64(tag) * 1000u64 + u64(k))
        }
        sent := udp_send_batch_loopback(tx, rx_port, tx_buf, 16u32, 16u32)?
        cold if sent != 16u32 => return Err(-10i32)
        got_total := 0u32
        for _attempt in 0..4000 {
            if got_total == 16u32 => stop
            off_b := i64(got_total) * 16
            rem := 16u32 - got_total
            n := udp_recv_batch(rx, mut rx_buf[off_b..256], 16u32, rem)?
            got_total = got_total + n
        }
        cold if got_total != 16u32 => return Err(-11i32)
        for k in 0..16 {
            off := k * 16
            v0 := read_u32_be(rx_buf, off)
            v1 := read_u32_be(rx_buf, off + 4)
            v2 := read_u64_be(rx_buf, off + 8)
            cold if v0 != tag + u32(round * 100 + k) or v1 != 0xCAFE_0000u32 + u32(k) or v2 != u64(tag) * 1000u64 + u64(k) {
                return Err(-12i32)
            }
        }
    }
    Ok(1i32)
}

fn test_all_udp() -> i32 ! i32 {
    // 2a. Timeout on empty socket returns Err(...) cleanly without blocking forever
    empty_rx := udp_bind_loopback(0u16)?
    udp_set_recv_timeout_ms(empty_rx, 25u32)?
    tmp_buf := [0u8; 64]
    to_err := match udp_recv(empty_rx, tmp_buf) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    udp_close(empty_rx)
    // Double close is safe; using closed socket returns -EBADF (-9)
    udp_close(empty_rx)
    closed_err := match udp_set_recv_timeout_ms(empty_rx, 10u32) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    cold if to_err >= 0i32 => return Err(-20i32)
    cold if closed_err != -9i32 => return Err(-21i32)

    // 2b. Concurrent multi-threaded parallel batched UDP across disjoint sockets (8-slot ring pool)
    tx1 := udp_bind_loopback(0u16)?
    rx1 := udp_bind_loopback(0u16)?
    tx2 := udp_bind_loopback(0u16)?
    rx2 := udp_bind_loopback(0u16)?

    pair := parallel(
        run_batch_lane(tx1, rx1, 1000u32),
        run_batch_lane(tx2, rx2, 2000u32),
        ()
    )
    udp_close(tx1)
    udp_close(rx1)
    udp_close(tx2)
    udp_close(rx2)

    r1 := pair.0?
    r2 := pair.1?
    cold if r1 + r2 != 2i32 => return Err(-22i32)
    Ok(0i32)
}

fn main() -> i32 {
    match test_all_udp() {
        Ok(rc) => rc,
        Err(e) => if e < 0i32 { -e } else { 1i32 },
    }
}
"""
        udp_zc = tmp / "udp_conc_timeout.zc"
        udp_c = tmp / "udp_conc_timeout.c"
        udp_bin = tmp / "udp_conc_timeout_o3"
        udp_zc.write_text(udp_conc_src.lstrip(), encoding="utf-8")

        p_udp = _run_zc([str(udp_zc), "--emit-c", str(udp_c), "-o", str(udp_bin)])
        if p_udp.returncode != 0 or p_udp.stderr.strip():
            raise AssertionError(f"[fix2-udp-o3] compile failed:\n{p_udp.stderr}")
        _assert_zero_adhoc_alloc(udp_c)
        r_udp = subprocess.run([str(udp_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=15)
        if r_udp.returncode != 0:
            raise AssertionError(f"[fix2-udp-o3] runtime failed (rc={r_udp.returncode}):\n{r_udp.stderr}")

        if has_ubasan:
            udp_san = tmp / "udp_conc_timeout_ubasan"
            p_udp_san = _run_zc([str(udp_zc), "--opt", "O1", "--sanitize", "ubasan", "-o", str(udp_san)])
            if p_udp_san.returncode != 0:
                raise AssertionError(f"[fix2-udp-ubasan] compile failed:\n{p_udp_san.stderr}")
            r_udp_san = subprocess.run([str(udp_san)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=15)
            if r_udp_san.returncode != 0:
                raise AssertionError(f"[fix2-udp-ubasan] runtime failed (rc={r_udp_san.returncode}):\n{r_udp_san.stderr}")

        # 2c. Concurrent close-unblocks-blocked-recv race test (refcnt + shutdown drain)
        close_race_c = tmp / "udp_close_race.c"
        close_race_bin = tmp / "udp_close_race"
        close_race_c.write_text(
            "#define _POSIX_C_SOURCE 200809L\n"
            "#include <pthread.h>\n"
            "#include <stdbool.h>\n"
            "#include <stdint.h>\n"
            "#include <time.h>\n"
            "extern void *zc_std_udp_bind_loopback(uint16_t port, int32_t *out_err);\n"
            "extern int64_t zc_std_udp_recv(void *sock, uint8_t *buf, int64_t cap);\n"
            "extern void zc_std_udp_close(void *sock);\n"
            "extern bool zc_std_udp_is_valid(void *sock);\n"
            "static void *closer_fn(void *arg) {\n"
            "    struct timespec ts = {0, 30000000L};\n"
            "    nanosleep(&ts, NULL);\n"
            "    zc_std_udp_close(arg);\n"
            "    return NULL;\n"
            "}\n"
            "int main(void) {\n"
            "    int32_t err = 0;\n"
            "    void *s = zc_std_udp_bind_loopback(0u, &err);\n"
            "    if (!s) return 1;\n"
            "    pthread_t th;\n"
            "    if (pthread_create(&th, NULL, closer_fn, s) != 0) return 2;\n"
            "    uint8_t buf[64];\n"
            "    (void)zc_std_udp_recv(s, buf, 64);\n"
            "    pthread_join(th, NULL);\n"
            "    return zc_std_udp_is_valid(s) ? 3 : 0;\n"
            "}\n",
            encoding="utf-8",
        )
        cr_flags = [
            cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
            f"-I{REPO_ROOT / 'csrc'}",
            str(close_race_c),
            str(REPO_ROOT / "csrc" / "zclang_std_shim.c"),
            "-o", str(close_race_bin),
        ] + link_libs_for_compiler(cc)
        if has_ubasan:
            cr_flags.insert(3, "-fsanitize=undefined,address")
            cr_flags.insert(4, "-fno-sanitize-recover=all")
        p_cr_c = subprocess.run(cr_flags, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if p_cr_c.returncode != 0:
            raise AssertionError(f"[fix2-close-race] compile failed:\n{p_cr_c.stderr}")
        r_cr = subprocess.run([str(close_race_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=5)
        if r_cr.returncode != 0:
            raise AssertionError(f"[fix2-close-race] runtime failed rc={r_cr.returncode}:\n{r_cr.stderr}")

        # -----------------------------------------------------------------
        # 3. Backward-Tiling Overlap Safety in magic_{div,mod}_u32_buf
        # -----------------------------------------------------------------
        overlap_src = """
fn main() -> i32 {
    let mut a: [u32; 65] = [0u32; 65];
    let mut b: [u32; 65] = [0u32; 65];
    let mut orig64: [u32; 64] = [0u32; 64];
    for i in 0..64 {
        let v: u32 = (u32(i) * 1000003u32) + 12345u32;
        a[i] = v;
        b[i] = v;
        orig64[i] = v;
    }
    magic_div_u32_buf(mut a[1..65], a[0..64], 1200u32);
    magic_mod_u32_buf(mut b[1..65], b[0..64], 1404u32);
    for i in 0..64 {
        cold if a[i + 1] != orig64[i] / 1200u32 => return 1i32;
        cold if b[i + 1] != orig64[i] % 1404u32 => return 2i32;
    }

    // Multi-tile (> 64 elements, 3 tiles) forward-shifted overlap
    let mut c: [u32; 131] = [0u32; 131];
    let mut d: [u32; 131] = [0u32; 131];
    let mut orig130: [u32; 130] = [0u32; 130];
    for i in 0..130 {
        let v: u32 = (u32(i) * 7654321u32) ^ 0xA5A55A5Au32;
        c[i] = v;
        d[i] = v;
        orig130[i] = v;
    }
    magic_div_u32_buf(mut c[1..131], c[0..130], 1200u32);
    magic_mod_u32_buf(mut d[1..131], d[0..130], 1404u32);
    for i in 0..130 {
        cold if c[i + 1] != orig130[i] / 1200u32 => return 3i32;
        cold if d[i + 1] != orig130[i] % 1404u32 => return 4i32;
    }
    0i32
}
"""
        ov_zc = tmp / "magic_overlap.zc"
        ov_c = tmp / "magic_overlap.c"
        ov_bin = tmp / "magic_overlap_o3"
        ov_zc.write_text(overlap_src.lstrip(), encoding="utf-8")

        p_ov = _run_zc([str(ov_zc), "--emit-c", str(ov_c), "-o", str(ov_bin)])
        if p_ov.returncode != 0 or p_ov.stderr.strip():
            raise AssertionError(f"[fix3-overlap-o3] compile failed:\n{p_ov.stderr}")
        r_ov = subprocess.run([str(ov_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_ov.returncode != 0:
            raise AssertionError(f"[fix3-overlap-o3] runtime failed (rc={r_ov.returncode}):\n{r_ov.stderr}")

        if has_ubasan:
            ov_san = tmp / "magic_overlap_ubasan"
            p_ov_san = _run_zc([str(ov_zc), "--opt", "O1", "--sanitize", "ubasan", "-o", str(ov_san)])
            if p_ov_san.returncode != 0:
                raise AssertionError(f"[fix3-overlap-ubasan] compile failed:\n{p_ov_san.stderr}")
            r_ov_san = subprocess.run([str(ov_san)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_ov_san.returncode != 0:
                raise AssertionError(f"[fix3-overlap-ubasan] runtime failed (rc={r_ov_san.returncode}):\n{r_ov_san.stderr}")

        ov_be = tmp / "magic_overlap_be"
        p_ov_be = subprocess.run(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                "-DZC_RT_FORCE_SCALAR_SIMD", "-DZC_RT_LITTLE_ENDIAN=0",
                f"-I{REPO_ROOT / 'csrc'}", str(ov_c), "-o", str(ov_be),
            ] + link_libs_for_compiler(cc),
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        if p_ov_be.returncode != 0:
            raise AssertionError(f"[fix3-overlap-scalar-be] compile failed:\n{p_ov_be.stderr}")
        r_ov_be = subprocess.run([str(ov_be)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_ov_be.returncode != 0:
            raise AssertionError(f"[fix3-overlap-scalar-be] runtime failed (rc={r_ov_be.returncode}):\n{r_ov_be.stderr}")

        # -----------------------------------------------------------------
        # 4. Slice-vs-pop E3007 + Returning Option<VarArray<T>> / Result<VarArray<T>, E>
        # -----------------------------------------------------------------
        neg_pop_cases = [
            (
                "slice_used_after_pop_lifo",
                """
fn main() -> i32 {
    #[storage(lifo)]
    let mut a: VarArray<u32> = vararray<u32>(8);
    push(a, 10u32);
    push(a, 20u32);
    let s: Slice<u32> = a[0..2];
    let _p: u32 = pop(a);
    i32(s[1])
}
""",
            ),
            (
                "mut_slice_written_after_pop_bipolar",
                """
fn main() -> i32 {
    #[storage(bipolar)]
    let mut a: VarArray<u32> = vararray<u32>(8);
    push(a, 10u32);
    push(a, 20u32);
    let mut s: MutSlice<u32> = mut a[0..2];
    let _p: u32 = pop(a);
    s[0] = 99u32;
    0i32
}
""",
            ),
            (
                "slice_loop_backedge_pop",
                """
fn main() -> i32 {
    #[storage(lifo)]
    let mut a: VarArray<u32> = vararray<u32>(8);
    push(a, 10u32);
    push(a, 20u32);
    let s: Slice<u32> = a[0..2];
    let mut acc: u32 = 0u32;
    for _i in 0..2 {
        acc += s[0];
        let _p: u32 = pop(a);
    }
    i32(acc)
}
""",
            ),
            (
                "slice_if_else_inplace_pop",
                """
fn check(cond: bool) -> u32 {
    #[storage(lifo)]
    let mut a: VarArray<u32> = vararray<u32>(8);
    push(a, 10u32);
    push(a, 20u32);
    let mut s: Slice<u32> = a[0..2];
    if cond {
        let _p: u32 = pop(a);
        s = a[0..1];
    } else {
        let _p: u32 = pop(a);
        return s[1];
    }
    s[0]
}
fn main() -> i32 { i32(check(false)) }
""",
            ),
            (
                "slice_match_some_destructure_pop",
                """
fn main() -> i32 {
    #[storage(lifo)]
    let mut a: VarArray<u32> = vararray<u32>(8);
    push(a, 10u32);
    push(a, 20u32);
    match Some(a[0..2]) {
        Some(s) => {
            let _p: u32 = pop(a);
            i32(s[1])
        },
        None => 0i32,
    }
}
""",
            ),
            (
                "slice_tuple_destructure_pop",
                """
fn main() -> i32 {
    #[storage(lifo)]
    let mut a: VarArray<u32> = vararray<u32>(8);
    push(a, 10u32);
    push(a, 20u32);
    let (s, _n) = (a[0..2], 1u32);
    let _p: u32 = pop(a);
    i32(s[1])
}
""",
            ),
        ]
        for cname, csrc in neg_pop_cases:
            p_neg_f = tmp / f"{cname}.zc"
            p_neg_f.write_text(csrc.lstrip(), encoding="utf-8")
            p_neg = _run_zc([str(p_neg_f), "--check-only"])
            if p_neg.returncode != 4 or "E3007" not in p_neg.stderr:
                raise AssertionError(
                    f"[fix4-neg:{cname}] expected exit=4 E3007, got rc={p_neg.returncode}:\n{p_neg.stderr}"
                )

        pos_fix4_src = """
fn make_opt_arr(ok: bool, seed: u32) -> ?u32[..8] {
    let mut a: u32[..8] = vararray<u32>(8);
    let mut tmp: u32[..8] = vararray<u32>(8);
    push(tmp, seed + 100u32);
    push(a, seed);
    push(a, tmp[0]);
    if !ok {
        return None;
    }
    Some(a)
}

fn make_res_arr(ok: bool, seed: u32) -> u32[..8] ! i32 {
    let mut a: u32[..8] = vararray<u32>(8);
    push(a, seed + 1u32);
    push(a, seed + 2u32);
    push(a, seed + 3u32);
    if !ok {
        return Err(-42i32);
    }
    Ok(a)
}

fn use_try_res(ok: bool, seed: u32) -> u32 ! i32 {
    a := make_res_arr(ok, seed)?
    Ok(a[0] + a[1] + a[2])
}

fn clobber_region() -> u32 {
    let mut b: u32[..16] = vararray<u32>(16);
    for i in 0..16 {
        push(b, 999u32 + u32(i));
    }
    b[0]
}

fn wrap_opt_arr(ok: bool, seed: u32) -> ?u32[..8] {
    return make_opt_arr(ok, seed);
}

fn wrap_try_ok_arr(ok: bool, seed: u32) -> u32[..8] ! i32 {
    let mut local: u32[..8] = vararray<u32>(8);
    push(local, 50u32);
    let mut a: u32[..8] = make_res_arr(ok, seed)?;
    push(a, local[0]);
    return Ok(a);
}

fn make_err_arr(flag: bool, seed: u32) -> i32 ! u32[..8] {
    if flag {
        let mut e: u32[..8] = vararray<u32>(8);
        push(e, seed + 77u32);
        return Err(e);
    }
    Ok(1i32)
}

fn wrap_try_err_arr(flag: bool, seed: u32) -> i32 ! u32[..8] {
    let mut local: u32[..8] = vararray<u32>(8);
    push(local, 5u32);
    let v: i32 = make_err_arr(flag, seed)?;
    Ok(v + i32(local[0]))
}

fn match_wildcard_early_ret(seed: u32) -> i32 {
    match make_opt_arr(true, seed) {
        None => return 1i32,
        _ => return 0i32,
    }
}

fn test_pop_after_last_slice_use(cond: bool) -> i32 {
    #[storage(lifo)]
    let mut a: VarArray<u32> = vararray<u32>(8);
    push(a, 10u32);
    push(a, 20u32);
    push(a, 30u32);
    let s: Slice<u32> = a[0..3];
    let sum1: u32 = s[0] + s[1] + s[2];
    // Last use of `s` is BEFORE `pop(a)` -> allowed!
    let p: u32 = pop(a);
    let s2: Slice<u32> = a[0..2];
    let sum2: u32 = s2[0] + s2[1];
    // Fresh slice after pop in one branch of if/else must NOT trigger false-positive E3007!
    let s3: Slice<u32> = if cond {
        let _p2: u32 = pop(a);
        a[0..1]
    } else {
        a[0..2]
    };
    cold if sum1 != 60u32 or p != 30u32 or sum2 != 30u32 or s3[0] != 10u32 => return 1i32;
    0i32
}

fn main() -> i32 {
    cold if test_pop_after_last_slice_use(true) != 0i32 => return 10i32;
    cold if test_pop_after_last_slice_use(false) != 0i32 => return 10i32;

    // Repeatedly call Option<VarArray> and Result<VarArray> (direct, wrapped, ?-propagated, wildcard, discarded)
    for i in 0..64 {
        seed := u32(i)
        v_some := match wrap_opt_arr(true, seed) {
            Some(arr) => {
                let _cl: u32 = clobber_region();
                arr[0] + arr[1]
            },
            None => 0u32,
        }
        cold if v_some != seed * 2u32 + 100u32 => return 11i32;

        v_none := match wrap_opt_arr(false, seed) {
            Some(_) => 1i32,
            None => 0i32,
        }
        cold if v_none != 0i32 => return 12i32;

        v_ok := match use_try_res(true, seed) {
            Ok(s) => s,
            Err(_) => 0u32,
        }
        cold if v_ok != seed * 3u32 + 6u32 => return 13i32;

        v_err := match use_try_res(false, seed) {
            Ok(_) => 0i32,
            Err(e) => e,
        }
        cold if v_err != -42i32 => return 14i32;

        v_wrap_ok := match wrap_try_ok_arr(true, seed) {
            Ok(arr) => {
                let _cl: u32 = clobber_region();
                arr[0] + arr[3]
            },
            Err(_) => 0u32,
        }
        cold if v_wrap_ok != seed + 51u32 => return 15i32;

        v_wrap_err := match wrap_try_err_arr(true, seed) {
            Ok(_) => 0u32,
            Err(earr) => {
                let _cl: u32 = clobber_region();
                earr[0]
            },
        }
        cold if v_wrap_err != seed + 77u32 => return 16i32;

        cold if match_wildcard_early_ret(seed) != 0i32 => return 17i32;
        make_opt_arr(true, seed);
    }
    0i32
}
"""
        fix4_zc = tmp / "opt_res_vararray.zc"
        fix4_c = tmp / "opt_res_vararray.c"
        fix4_bin = tmp / "opt_res_vararray_o3"
        fix4_zc.write_text(pos_fix4_src.lstrip(), encoding="utf-8")

        p_f4 = _run_zc([str(fix4_zc), "--emit-c", str(fix4_c), "-o", str(fix4_bin)])
        if p_f4.returncode != 0 or p_f4.stderr.strip():
            raise AssertionError(f"[fix4-pos-o3] compile failed:\n{p_f4.stderr}")
        _assert_zero_adhoc_alloc(fix4_c)
        r_f4 = subprocess.run([str(fix4_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_f4.returncode != 0:
            raise AssertionError(f"[fix4-pos-o3] runtime failed (rc={r_f4.returncode}):\n{r_f4.stderr}")

        if has_ubasan:
            fix4_san = tmp / "opt_res_vararray_ubasan"
            p_f4_san = _run_zc([str(fix4_zc), "--opt", "O1", "--sanitize", "ubasan", "-o", str(fix4_san)])
            if p_f4_san.returncode != 0:
                raise AssertionError(f"[fix4-pos-ubasan] compile failed:\n{p_f4_san.stderr}")
            r_f4_san = subprocess.run([str(fix4_san)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_f4_san.returncode != 0:
                raise AssertionError(f"[fix4-pos-ubasan] runtime failed (rc={r_f4_san.returncode}):\n{r_f4_san.stderr}")

        # -----------------------------------------------------------------
        # 5a. Nested `packed struct` (exact bit-flattening, zero padding, >64b)
        # -----------------------------------------------------------------
        nested_pk_src = """
// Forward-declared outer referencing inner declared below
packed struct Outer16 {
    tag: u4,
    inner: Inner9,
    tail: u3,
}

packed struct Inner9 {
    a: u3,
    b: u5,
    flag: bool,
}

packed struct BigInner80 {
    lo: u40,
    hi: u40,
}

packed struct BigOuter88 {
    pre: u5,
    big: BigInner80,
    post: u3,
}

fn main() -> i32 {
    cold if sizeof(Inner9) != 2u64 => return 1i32;
    cold if sizeof(Outer16) != 2u64 => return 2i32;
    cold if sizeof(BigInner80) != 10u64 => return 3i32;
    cold if sizeof(BigOuter88) != 11u64 => return 4i32;

    let mut o: Outer16 = Outer16 {
        tag: 0xBu4,
        inner: Inner9 { a: 5u3, b: 19u5, flag: true },
        tail: 6u3,
    };
    cold if o.tag != 0xBu4 or o.inner.a != 5u3 or o.inner.b != 19u5 or !o.inner.flag or o.tail != 6u3 => return 5i32;

    o.inner.b = 27u5;
    o.inner.a += 2u3;
    o.inner.flag = false;
    cold if o.tag != 0xBu4 or o.inner.a != 7u3 or o.inner.b != 27u5 or o.inner.flag or o.tail != 6u3 => return 6i32;

    let mut bo: BigOuter88 = BigOuter88 {
        pre: 21u5,
        big: BigInner80 { lo: 0x0012_3456_789Au40, hi: 0x00AB_CDEF_0123u40 },
        post: 5u3,
    };
    cold if bo.pre != 21u5 or bo.post != 5u3 => return 7i32;
    cold if bo.big.lo != 0x0012_3456_789Au40 or bo.big.hi != 0x00AB_CDEF_0123u40 => return 8i32;
    bo.big.hi = 0x0055_AA33_CC77u40;
    cold if bo.pre != 21u5 or bo.big.lo != 0x0012_3456_789Au40 or bo.big.hi != 0x0055_AA33_CC77u40 or bo.post != 5u3 => return 9i32;
    0i32
}
"""
        npk_zc = tmp / "nested_packed.zc"
        npk_c = tmp / "nested_packed.c"
        npk_bin = tmp / "nested_packed_o3"
        npk_zc.write_text(nested_pk_src.lstrip(), encoding="utf-8")

        p_npk = _run_zc([str(npk_zc), "--emit-c", str(npk_c), "-o", str(npk_bin)])
        if p_npk.returncode != 0 or p_npk.stderr.strip():
            raise AssertionError(f"[fix5a-packed-o3] compile failed:\n{p_npk.stderr}")
        r_npk = subprocess.run([str(npk_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_npk.returncode != 0:
            raise AssertionError(f"[fix5a-packed-o3] runtime failed (rc={r_npk.returncode}):\n{r_npk.stderr}")

        if has_ubasan:
            npk_san = tmp / "nested_packed_ubasan"
            p_npk_san = _run_zc([str(npk_zc), "--opt", "O1", "--sanitize", "ubasan", "-o", str(npk_san)])
            if p_npk_san.returncode != 0:
                raise AssertionError(f"[fix5a-packed-ubasan] compile failed:\n{p_npk_san.stderr}")
            r_npk_san = subprocess.run([str(npk_san)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_npk_san.returncode != 0:
                raise AssertionError(f"[fix5a-packed-ubasan] runtime failed (rc={r_npk_san.returncode}):\n{r_npk_san.stderr}")

        cyc_pk = tmp / "cyclic_packed.zc"
        cyc_pk.write_text("packed struct A { b: B }\npacked struct B { a: A }\nfn main() -> i32 { 0i32 }\n", encoding="utf-8")
        p_cyc = _run_zc([str(cyc_pk), "--check-only"])
        if p_cyc.returncode != 3 or "E2001" not in p_cyc.stderr:
            raise AssertionError(f"[fix5a-cyclic-packed] expected E2001, got rc={p_cyc.returncode}:\n{p_cyc.stderr}")

        # -----------------------------------------------------------------
        # 5b. `--cimport-preprocess` with `#ifdef ZC_TEST_FLAG`, `#undef`/redef, and path containing `" 3 "`
        # -----------------------------------------------------------------
        ci_dir = tmp / "cimport 3 pp"
        ci_dir.mkdir(parents=True, exist_ok=True)
        (ci_dir / "sub_defs.h").write_text("#define ZC_SUB_VAL 10\n", encoding="utf-8")
        (ci_dir / "cond_api.h").write_text(
            "#include <stdint.h>\n"
            '#include "sub_defs.h"\n'
            "#define ZC_REDEF 1\n"
            "#undef ZC_REDEF\n"
            "#define ZC_REDEF 5\n"
            "#ifdef ZC_TEST_FLAG\n"
            "#define ZC_COND_VAL 42\n"
            "typedef struct { uint32_t v; } CondBox;\n"
            "uint32_t cond_compute(CondBox b, uint32_t k);\n"
            "#else\n"
            "#define ZC_COND_VAL 7\n"
            "uint32_t cond_compute_alt(uint32_t k);\n"
            "#endif\n",
            encoding="utf-8",
        )
        (ci_dir / "cond_api.c").write_text(
            '#include "cond_api.h"\n'
            "#ifdef ZC_TEST_FLAG\n"
            "uint32_t cond_compute(CondBox b, uint32_t k) { return b.v + k + (uint32_t)ZC_COND_VAL + (uint32_t)ZC_REDEF + (uint32_t)ZC_SUB_VAL; }\n"
            "#else\n"
            "uint32_t cond_compute_alt(uint32_t k) { return k + (uint32_t)ZC_COND_VAL; }\n"
            "#endif\n",
            encoding="utf-8",
        )
        (ci_dir / "use_flag.zc").write_text(
            'cimport "cond_api.h"\n'
            "fn main() -> i32 {\n"
            "    b := CondBox { v: 10u32 }\n"
            "    r := cond_compute(b, 8u32)\n"
            "    cold if ZC_COND_VAL != 42 or ZC_REDEF != 5 or ZC_SUB_VAL != 10 or r != 75u32 => return 1i32\n"
            "    0i32\n"
            "}\n",
            encoding="utf-8",
        )
        (ci_dir / "use_noflag.zc").write_text(
            'cimport "cond_api.h"\n'
            "fn main() -> i32 {\n"
            "    r := cond_compute_alt(5u32)\n"
            "    cold if ZC_COND_VAL != 7 or r != 12u32 => return 1i32\n"
            "    0i32\n"
            "}\n",
            encoding="utf-8",
        )
        ci_bin1 = ci_dir / "use_flag_bin"
        p_ci1 = _run_zc([
            str(ci_dir / "use_flag.zc"),
            str(ci_dir / "cond_api.c"),
            "--cimport-preprocess",
            "-DZC_TEST_FLAG",
            "-o", str(ci_bin1),
        ])
        if p_ci1.returncode != 0 or p_ci1.stderr.strip():
            raise AssertionError(f"[fix5b-cimport-pp-on] failed:\n{p_ci1.stderr}")
        r_ci1 = subprocess.run([str(ci_bin1)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_ci1.returncode != 0:
            raise AssertionError(f"[fix5b-cimport-pp-on] runtime failed rc={r_ci1.returncode}")

        ci_bin2 = ci_dir / "use_noflag_bin"
        p_ci2 = _run_zc([
            str(ci_dir / "use_noflag.zc"),
            str(ci_dir / "cond_api.c"),
            "--cimport-preprocess",
            "-o", str(ci_bin2),
        ])
        if p_ci2.returncode != 0 or p_ci2.stderr.strip():
            raise AssertionError(f"[fix5b-cimport-pp-off] failed:\n{p_ci2.stderr}")
        r_ci2 = subprocess.run([str(ci_bin2)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_ci2.returncode != 0:
            raise AssertionError(f"[fix5b-cimport-pp-off] runtime failed rc={r_ci2.returncode}")

        # -----------------------------------------------------------------
        # 5c. Zero-heap `stdlib/std/env.zc` via `bin/zc run prog.zc -- hello world`
        # -----------------------------------------------------------------
        env_src = """
import "std/env.zc"

fn check_env() -> i32 ! i32 {
    cold if args_count() != 3i32 => return Err(-1i32)

    let mut b1: [u8; 16] = [0u8; 16];
    let n1: u32 = arg_copy(1i32, b1)?;
    cold if n1 != 5u32 => return Err(-2i32)
    // "hello" = 104, 101, 108, 108, 111
    cold if b1[0] != 104u8 or b1[1] != 101u8 or b1[2] != 108u8 or b1[3] != 108u8 or b1[4] != 111u8 => return Err(-3i32)

    let mut b2: [u8; 16] = [0u8; 16];
    let n2: u32 = arg_copy(2i32, b2)?;
    cold if n2 != 5u32 => return Err(-4i32)
    // "world" = 119, 111, 114, 108, 100
    cold if b2[0] != 119u8 or b2[1] != 111u8 or b2[2] != 114u8 or b2[3] != 108u8 or b2[4] != 100u8 => return Err(-5i32)

    // Too-small buffer -> Err(-34) (-ERANGE); OOB index -> Err(-2) (-ENOENT)
    let mut small: [u8; 2] = [0u8; 2];
    e_small := match arg_copy(1i32, small) { Ok(_) => 0i32, Err(e) => e }
    cold if e_small != -34i32 => return Err(-6i32)
    e_oob := match arg_copy(9i32, b1) { Ok(_) => 0i32, Err(e) => e }
    cold if e_oob != -2i32 => return Err(-7i32)

    Ok(0i32)
}

fn main() -> i32 {
    match check_env() {
        Ok(rc) => rc,
        Err(e) => if e < 0i32 { -e } else { 1i32 },
    }
}
"""
        env_zc = tmp / "env_args.zc"
        env_c = tmp / "env_args.c"
        env_zc.write_text(env_src.lstrip(), encoding="utf-8")

        p_env_emit = _run_zc([str(env_zc), "--emit-c", str(env_c)])
        if p_env_emit.returncode != 0:
            raise AssertionError(f"[fix5c-env-emit] failed:\n{p_env_emit.stderr}")
        env_c_text = env_c.read_text(encoding="utf-8")
        if "int main(int argc, char **argv)" not in env_c_text or "zc_std_env_init(argc, argv);" not in env_c_text:
            raise AssertionError("[fix5c-env] expected `int main(int argc, char **argv)` + `zc_std_env_init`")
        _assert_zero_adhoc_alloc(env_c)

        # Verify programs NOT importing std/env keep `int main(void)`
        noenv_c_text = npk_c.read_text(encoding="utf-8")
        if "int main(void)" not in noenv_c_text:
            raise AssertionError("[fix5c-noenv] expected `int main(void)` when std/env is not imported")

        p_env_run = _run_zc(["run", str(env_zc), "--", "hello", "world"])
        if p_env_run.returncode != 0:
            raise AssertionError(
                f"[fix5c-env-run] `zc run env_args.zc -- hello world` failed rc={p_env_run.returncode}:\n{p_env_run.stderr}"
            )

        # -----------------------------------------------------------------
        # 5d. `ZC_LIB_EXPORT` in `--emit-lib`
        # -----------------------------------------------------------------
        exlib_zc = tmp / "export_lib.zc"
        exlib_c = tmp / "export_lib.c"
        exlib_h = tmp / "export_lib.h"
        exlib_o = tmp / "export_lib.o"
        exlib_zc.write_text('pub extern "C" fn zc_export_add(a: i32, b: i32) -> i32 { a + b }\n', encoding="utf-8")
        p_exl = _run_zc([
            str(exlib_zc), "--emit-lib",
            "--emit-c", str(exlib_c),
            "--emit-header", str(exlib_h),
            "-o", str(exlib_o),
        ])
        if p_exl.returncode != 0 or p_exl.stderr.strip():
            raise AssertionError(f"[fix5d-export-lib] failed:\n{p_exl.stderr}")
        exl_c_text = exlib_c.read_text(encoding="utf-8")
        exl_h_text = exlib_h.read_text(encoding="utf-8")
        for label, txt in (("C", exl_c_text), ("H", exl_h_text)):
            for tok in ("ZC_LIB_EXPORT", "__declspec(dllexport)", "ZC_LIB_EXPORT int32_t zc_export_add("):
                if tok not in txt:
                    raise AssertionError(f"[fix5d-export-lib:{label}] missing `{tok}`")

        # -----------------------------------------------------------------
        # 6. Sub-Slice + Wire I/O Static Length Propagation (0 checks) & OOB Trap Soundness
        # -----------------------------------------------------------------
        subwire_src = """
fn parse_const_subslice(buf: Slice<u8>, off: i64) -> u64 {
    let sub1: Slice<u8> = buf[off..(off + 16)];
    let sub2: Slice<u8> = slice(buf, off, 16);
    let a: u32 = read_u32_be(sub1, 0);
    let b: u16 = read_u16_be(sub1, 4);
    let c: u64 = read_u64_be(sub1, 8);
    let d: u32 = read_u32_be(sub2, 12);
    let e: u32 = read_u32_be(buf[off..(off + 16)], 0);
    u64(a) + u64(b) + c + u64(d) + u64(e)
}

fn main() -> i32 {
    let mut frame: [u8; 64] = [0u8; 64];
    let dst: MutSlice<u8> = mut frame[16..32];
    write_u32_be(dst, 0, 0x11223344u32);
    write_u16_be(dst, 4, 0x5566u16);
    write_u64_be(dst, 8, 0x0102030405060708u64);
    let got: u64 = parse_const_subslice(frame, 16);
    let exp: u64 = 0x11223344u64 + 0x5566u64 + 0x0102030405060708u64 + 0x05060708u64 + 0x11223344u64;
    cold if got != exp => return 1i32;
    0i32
}
"""
        sw_zc = tmp / "subslice_wire_bce.zc"
        sw_c = tmp / "subslice_wire_bce.c"
        sw_bin = tmp / "subslice_wire_bce_o3"
        sw_zc.write_text(subwire_src.lstrip(), encoding="utf-8")

        p_sw = _run_zc([str(sw_zc), "--emit-c", str(sw_c), "-o", str(sw_bin)])
        if p_sw.returncode != 0 or p_sw.stderr.strip():
            raise AssertionError(f"[fix6-subwire-o3] compile failed:\n{p_sw.stderr}")
        sw_body = _extract_c_fn_body(sw_c.read_text(encoding="utf-8"), "zc_fn_parse_const_subslice")
        if "zc_rt_check_slice(" in sw_body and sw_body.count("zc_rt_check_slice(") > 1:
            # At most 1 zc_rt_check_slice from `slice(buf, off, 16)` creation itself; 0 on read_u*_be!
            raise AssertionError(f"[fix6-subwire-bce] redundant wire read check not eliminated:\n{sw_body}")
        if '"slice read OOB"' in sw_body:
            raise AssertionError(f"[fix6-subwire-bce] read_u*_be kept bounds check:\n{sw_body}")
        r_sw = subprocess.run([str(sw_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_sw.returncode != 0:
            raise AssertionError(f"[fix6-subwire-o3] runtime failed (rc={r_sw.returncode}):\n{r_sw.stderr}")

        # OOB sub-slice wire read MUST still trap!
        oob_subwire_src = """
fn main() -> i32 {
    let frame: [u8; 32] = [1u8; 32];
    let sub: Slice<u8> = frame[4..10];
    let v: u64 = read_u64_be(sub, 0);
    i32(v & 1u64)
}
"""
        oob_sw_zc = tmp / "oob_subwire.zc"
        oob_sw_bin = tmp / "oob_subwire"
        oob_sw_zc.write_text(oob_subwire_src.lstrip(), encoding="utf-8")
        p_oob_sw = _run_zc([str(oob_sw_zc), "-o", str(oob_sw_bin)])
        if p_oob_sw.returncode != 0:
            raise AssertionError(f"[fix6-oob-subwire] compile failed:\n{p_oob_sw.stderr}")
        r_oob_sw = subprocess.run([str(oob_sw_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_oob_sw.returncode == 0:
            raise AssertionError("[fix6-oob-subwire] expected runtime OOB trap on read_u64_be(frame[4..10], 0)")

        print(
            "  PASS 6-fix regression suite (parallel BIPOLAR/K4 TLS arenas, 8-slot UDP ring pool + recv timeout + close-safety, "
            "backward-tiling magic_{div,mod} overlap, E3007 slice-vs-pop + Option/Result<VarArray>, nested packed struct + "
            "--cimport-preprocess + std/env + ZC_LIB_EXPORT, sub-slice wire BCE 0 checks + OOB trap)"
        )


def run_buildsys_e2e_tests() -> None:
    """Zero-CMake Build System (`zc init/build/run/test/clean`), `csource`/`link`, SHA-256 cache & linker hardening."""
    print("[mode=buildsys] Verifying Zero-CMake build system, `csource`/`link`, SHA-256 cache, lib mode & negatives...")
    cc = detect_c_compiler("auto")
    has_ubasan = probe_ubasan_supported(cc)

    import shutil
    from zclang.buildsys import _parse_toml_fallback, parse_toml
    from zclang.driver import build_linker_tail_args, dedupe_link_libs_last

    # 0. Unit checks on linker-order helpers & pure-Python TOML fallback
    assert dedupe_link_libs_last(["m", "z", "-lpthread", "-lm"]) == ["z", "pthread", "m"]
    tail_linux = build_linker_tail_args(
        static_archives=["liba.a", "libb.a"],
        shared_libs=["libfoo.so"],
        lib_dirs=["/tmp/lib", "/tmp/lib"],
        libs=["m", "z", "-lm"],
        compiler="gcc",
        platform_name="linux",
    )
    assert tail_linux == [
        "-Wl,--start-group",
        "liba.a",
        "libb.a",
        "-Wl,--end-group",
        "libfoo.so",
        "-L",
        "/tmp/lib",
        "-lz",
        "-lm",
    ], f"unexpected Linux linker tail: {tail_linux}"

    sample_toml = """
# Comment
[package]
name = "sample"
version = "0.2.0"
kind = "bin"

[build]
opt = "O3"
flto = false
libs = [
    "m", # math
    "pthread",
]
include_dirs = ["src", 'inc']

[links]
linux = ["rt"]
windows = ["ws2_32"]
"""
    assert _parse_toml_fallback(sample_toml) == parse_toml(sample_toml)
    for bad_fb_toml in (
        '[package]\nname = "foo\nbar"\n',
        '[package]\nname = "a"\n[package]\nversion = "1.0"\n',
        '[package]\nname = { a = 1,\nb = 2 }\n',
    ):
        for parser_fn in (parse_toml, _parse_toml_fallback):
            try:
                parser_fn(bad_fb_toml)
                raise AssertionError(f"[buildsys-0] expected TOML error for: {bad_fb_toml!r}")
            except ValueError:
                pass

    with tempfile.TemporaryDirectory(prefix="zclang_buildsys_e2e_") as td:
        tmp = Path(td)

        # -----------------------------------------------------------------
        # 1. Full project lifecycle: `zc init` -> `zc build` -> `zc run` -> `zc test` -> `zc clean`
        # -----------------------------------------------------------------
        proj1 = tmp / "lifecycle_app"
        p_init = _run_zc(["init", str(proj1)], cwd=tmp)
        if p_init.returncode != 0:
            raise AssertionError(f"[buildsys-1:init] failed:\n{p_init.stderr}")
        for rel in ("zc.toml", "src/main.zc", "tests/basic_test.zc"):
            if not (proj1 / rel).is_file():
                raise AssertionError(f"[buildsys-1:init] missing `{rel}`")

        # Refuses overwrite without --force
        p_init_dup = _run_zc(["init", str(proj1)], cwd=tmp)
        if p_init_dup.returncode == 0 or "Traceback" in p_init_dup.stderr:
            raise AssertionError(
                f"[buildsys-1:init-no-force] expected clean failure, rc={p_init_dup.returncode}, stderr={p_init_dup.stderr}"
            )
        p_init_force = _run_zc(["init", str(proj1), "--force"], cwd=tmp)
        if p_init_force.returncode != 0:
            raise AssertionError(f"[buildsys-1:init-force] failed:\n{p_init_force.stderr}")

        p_b1 = _run_zc(["build"], cwd=proj1)
        if p_b1.returncode != 0:
            raise AssertionError(f"[buildsys-1:build] failed:\n{p_b1.stderr}")
        if "[zc]" not in p_b1.stdout or "[link]" not in p_b1.stdout:
            raise AssertionError(f"[buildsys-1:build] expected [zc] and [link] in stdout:\n{p_b1.stdout}")
        exe_suf = ".exe" if os.name == "nt" else ""
        if not (proj1 / "out" / f"lifecycle_app{exe_suf}").is_file():
            raise AssertionError("[buildsys-1:build] expected out/lifecycle_app binary")

        p_run1 = _run_zc(["run"], cwd=proj1)
        if p_run1.returncode != 0:
            raise AssertionError(f"[buildsys-1:run] failed rc={p_run1.returncode}:\n{p_run1.stderr}")

        # Verify `zc run -- args...` forwards args and exit code
        (proj1 / "src" / "main.zc").write_text(
            """
import "std/env"

fn add(a: i32, b: i32) -> i32 { a + b }

fn test_add() -> i32 {
    if add(20i32, 22i32) == 42i32 { 0i32 } else { 1i32 }
}

fn main() -> i32 {
    argc := args_count()
    if argc != 3i32 { return argc }
    buf := [0u8; 16]
    switch arg_copy(1i32, buf[0..16]) {
        Ok(n) => if n == 5u32 and buf[0] == 97u8 { 42i32 } else { 2i32 }
        Err(e) => e
    }
}
""".lstrip(),
            encoding="utf-8",
        )
        p_run_args = _run_zc(["run", "--", "alpha", "beta"], cwd=proj1)
        if p_run_args.returncode != 42:
            raise AssertionError(
                f"[buildsys-1:run-args] expected forwarded exit code 42, got {p_run_args.returncode}\n"
                f"stdout={p_run_args.stdout}\nstderr={p_run_args.stderr}"
            )

        # `zc test` discovers both `src/main.zc::test_add` and `tests/basic_test.zc`
        p_t1 = _run_zc(["test"], cwd=proj1)
        if p_t1.returncode != 0:
            raise AssertionError(f"[buildsys-1:test] failed:\n{p_t1.stdout}\n{p_t1.stderr}")
        if "src/main.zc::test_add" not in p_t1.stdout or "tests/basic_test.zc" not in p_t1.stdout:
            raise AssertionError(f"[buildsys-1:test] missing discovered tests:\n{p_t1.stdout}")
        if "PASS" not in p_t1.stdout or "AARA: OK" not in p_t1.stdout:
            raise AssertionError(f"[buildsys-1:test] missing PASS / AARA status:\n{p_t1.stdout}")

        # `zc test --filter` runs only matching subset
        p_tf = _run_zc(["test", "--filter", "basic_test"], cwd=proj1)
        if p_tf.returncode != 0 or "1 passed; 0 failed" not in p_tf.stdout:
            raise AssertionError(f"[buildsys-1:test-filter] unexpected output:\n{p_tf.stdout}\n{p_tf.stderr}")

        # `zc test --sanitize ubasan` when host supports UBSan+ASan
        if has_ubasan:
            p_tsan = _run_zc(["test", "--sanitize", "ubasan"], cwd=proj1)
            if p_tsan.returncode != 0:
                raise AssertionError(
                    f"[buildsys-1:test-ubasan] failed:\n{p_tsan.stdout}\n{p_tsan.stderr}"
                )

        # `zc clean` removes `.zc-cache/` and `out/`
        p_cl = _run_zc(["clean"], cwd=proj1)
        if p_cl.returncode != 0:
            raise AssertionError(f"[buildsys-1:clean] failed:\n{p_cl.stderr}")
        if (proj1 / ".zc-cache").exists() or (proj1 / "out").exists():
            raise AssertionError("[buildsys-1:clean] expected .zc-cache/ and out/ to be removed")

        # -----------------------------------------------------------------
        # 2. SHA-256 Incremental Build Cache (`.c` & `.h` invalidation + `.o` mtime stability)
        # -----------------------------------------------------------------
        proj2 = tmp / "cache_proj"
        p_i2 = _run_zc(["init", str(proj2), "--name", "mixed"], cwd=tmp)
        if p_i2.returncode != 0:
            raise AssertionError(f"[buildsys-2:init] failed:\n{p_i2.stderr}")

        helper_h = proj2 / "src" / "helper.h"
        helper_c = proj2 / "src" / "helper.c"
        helper_h.write_text(
            "#ifndef HELPER_H\n"
            "#define HELPER_H\n"
            "#include <stdint.h>\n"
            "#define HELPER_BIAS 5\n"
            "int32_t helper_compute(int32_t x);\n"
            "#endif\n",
            encoding="utf-8",
        )
        helper_c.write_text(
            '#include "helper.h"\n'
            "int32_t helper_compute(int32_t x) {\n"
            "    return x * 2 + HELPER_BIAS;\n"
            "}\n",
            encoding="utf-8",
        )
        (proj2 / "src" / "main.zc").write_text(
            'cimport "helper.h"\n'
            'csource "helper.c"\n'
            'link "m"\n'
            "\n"
            "fn main() -> i32 {\n"
            "    helper_compute(6i32)\n"
            "}\n",
            encoding="utf-8",
        )

        # Build #1: cold compile -> [zc] + [cc] + [link]
        pb_cold = _run_zc(["build"], cwd=proj2)
        if pb_cold.returncode != 0:
            raise AssertionError(f"[buildsys-2:cold] failed:\n{pb_cold.stderr}")
        if "[cc] src/helper.c" not in pb_cold.stdout or "[zc] src/main.zc" not in pb_cold.stdout:
            raise AssertionError(f"[buildsys-2:cold] expected [zc] and [cc]:\n{pb_cold.stdout}")
        for gen_c in (proj2 / ".zc-cache" / "gen").glob("*.c"):
            _assert_zero_adhoc_alloc(gen_c)

        r_cold = subprocess.run([str(proj2 / "out" / f"mixed{exe_suf}")])
        if r_cold.returncode != 17:  # 6 * 2 + 5
            raise AssertionError(f"[buildsys-2:cold-run] expected 17, got {r_cold.returncode}")

        obj_mtimes_before = {
            p.name: p.stat().st_mtime_ns for p in sorted((proj2 / ".zc-cache" / "obj").glob("*.o"))
        }
        if len(obj_mtimes_before) < 2:
            raise AssertionError(f"[buildsys-2] expected >=2 cached .o files, got {obj_mtimes_before}")

        # Build #2: warm cache hit -> [cache hit], zero recompilation, .o mtimes strictly unchanged!
        pb_warm = _run_zc(["build"], cwd=proj2)
        if pb_warm.returncode != 0:
            raise AssertionError(f"[buildsys-2:warm] failed:\n{pb_warm.stderr}")
        if "[cache hit] src/helper.c" not in pb_warm.stdout or "[cache hit] src/main.zc" not in pb_warm.stdout:
            raise AssertionError(f"[buildsys-2:warm] expected [cache hit] for both units:\n{pb_warm.stdout}")
        if "[cc]" in pb_warm.stdout or "[zc]" in pb_warm.stdout or "[link]" in pb_warm.stdout:
            raise AssertionError(f"[buildsys-2:warm] unexpected recompilation on warm build:\n{pb_warm.stdout}")
        obj_mtimes_after = {
            p.name: p.stat().st_mtime_ns for p in sorted((proj2 / ".zc-cache" / "obj").glob("*.o"))
        }
        if obj_mtimes_after != obj_mtimes_before:
            raise AssertionError(
                f"[buildsys-2:warm] cached .o mtime changed! before={obj_mtimes_before}, after={obj_mtimes_after}"
            )

        # Build #3: edit `.c` only -> helper.c recompiles ([cc]), main.zc hits [cache hit]!
        helper_c.write_text(
            '#include "helper.h"\n'
            "int32_t helper_compute(int32_t x) {\n"
            "    return x * 3 + HELPER_BIAS;\n"
            "}\n",
            encoding="utf-8",
        )
        pb_edit_c = _run_zc(["build"], cwd=proj2)
        if pb_edit_c.returncode != 0:
            raise AssertionError(f"[buildsys-2:edit-c] failed:\n{pb_edit_c.stderr}")
        if "[cc] src/helper.c" not in pb_edit_c.stdout or "[cache hit] src/main.zc" not in pb_edit_c.stdout:
            raise AssertionError(
                f"[buildsys-2:edit-c] expected [cc] helper.c + [cache hit] main.zc:\n{pb_edit_c.stdout}"
            )
        r_edit_c = _run_zc(["run"], cwd=proj2)
        if r_edit_c.returncode != 23:  # 6 * 3 + 5
            raise AssertionError(f"[buildsys-2:edit-c-run] expected 23, got {r_edit_c.returncode}")

        # Build #4: edit `.h` header -> invalidates helper.c & main.zc cache and picks up new value!
        helper_h.write_text(
            "#ifndef HELPER_H\n"
            "#define HELPER_H\n"
            "#include <stdint.h>\n"
            "#define HELPER_BIAS 11\n"
            "int32_t helper_compute(int32_t x);\n"
            "#endif\n",
            encoding="utf-8",
        )
        pb_edit_h = _run_zc(["build"], cwd=proj2)
        if pb_edit_h.returncode != 0:
            raise AssertionError(f"[buildsys-2:edit-h] failed:\n{pb_edit_h.stderr}")
        if "[cc] src/helper.c" not in pb_edit_h.stdout or "[zc] src/main.zc" not in pb_edit_h.stdout:
            raise AssertionError(
                f"[buildsys-2:edit-h] expected header edit to invalidate helper.c and main.zc:\n{pb_edit_h.stdout}"
            )
        r_edit_h = _run_zc(["run"], cwd=proj2)
        if r_edit_h.returncode != 29:  # 6 * 3 + 11
            raise AssertionError(f"[buildsys-2:edit-h-run] expected 29, got {r_edit_h.returncode}")

        # Build #5: subdirectory manifest discovery + --debug vs --release cache separation
        pb_sub_dbg = _run_zc(["build", "--debug"], cwd=proj2 / "src")
        if pb_sub_dbg.returncode != 0 or "[cc] src/helper.c" not in pb_sub_dbg.stdout:
            raise AssertionError(f"[buildsys-2:subdir-debug] failed:\n{pb_sub_dbg.stdout}\n{pb_sub_dbg.stderr}")
        pb_sub_rel = _run_zc(["build", "--release"], cwd=proj2 / "src")
        if pb_sub_rel.returncode != 0 or "[cache hit] src/helper.c" not in pb_sub_rel.stdout:
            raise AssertionError(f"[buildsys-2:subdir-release-hit] expected O3 cache hit:\n{pb_sub_rel.stdout}\n{pb_sub_rel.stderr}")
        pb_sub_dbg2 = _run_zc(["build", "--debug"], cwd=proj2 / "src")
        if pb_sub_dbg2.returncode != 0 or "[cache hit] src/helper.c" not in pb_sub_dbg2.stdout:
            raise AssertionError(f"[buildsys-2:subdir-debug-hit] expected O0 cache hit:\n{pb_sub_dbg2.stdout}\n{pb_sub_dbg2.stderr}")

        # -----------------------------------------------------------------
        # 3. Zero-CMake `csource` + `link` + `comptime if target.os` + Circular `.a` Linker Hardening
        # -----------------------------------------------------------------
        sub_dir = tmp / "zero_cmake_mod" / "sub"
        sub_dir.mkdir(parents=True, exist_ok=True)
        (sub_dir / "helper.h").write_text(
            "#ifndef ZERO_HELPER_H\n"
            "#define ZERO_HELPER_H\n"
            "#include <stdint.h>\n"
            "int32_t int_sqrt_scaled(int32_t n);\n"
            "#endif\n",
            encoding="utf-8",
        )
        (sub_dir / "helper.c").write_text(
            '#include "helper.h"\n'
            "#include <math.h>\n"
            "int32_t int_sqrt_scaled(int32_t n) {\n"
            "    double v = sqrt((double)n);\n"
            "    return (int32_t)(v + 0.5);\n"
            "}\n",
            encoding="utf-8",
        )
        (sub_dir / "helper.zc").write_text(
            'cimport "helper.h"\n'
            'csource "helper.c"\n'
            'comptime if target.os == "linux" {\n'
            '    link "m"\n'
            "} else {\n"
            '    comptime if target.os == "windows" {\n'
            '        csource "nonexistent_win_only.c"\n'
            '        link "ws2_32"\n'
            "    }\n"
            "}\n"
            "\n"
            "pub fn compute_root(n: i32) -> i32 {\n"
            "    int_sqrt_scaled(n)\n"
            "}\n",
            encoding="utf-8",
        )
        main_zc = tmp / "zero_cmake_mod" / "main.zc"
        # Also declare duplicate csource + use `link` as local variable name (contextual keyword check!)
        main_zc.write_text(
            'import "sub/helper.zc"\n'
            'csource "sub/helper.c"\n'
            "\n"
            "fn main() -> i32 {\n"
            "    let link: i32 = compute_root(1764i32);\n"
            "    if link == 42i32 { 0i32 } else { link }\n"
            "}\n",
            encoding="utf-8",
        )
        # Run with ZERO `-l` flags and ZERO extra `.c` CLI arguments!
        p_zc_run = _run_zc(["run", str(main_zc)], cwd=tmp)
        if p_zc_run.returncode != 0:
            raise AssertionError(
                f"[buildsys-3:csource-link] `zc run main.zc` failed rc={p_zc_run.returncode}:\n{p_zc_run.stderr}"
            )

        # Circular `.a` archive linking on Linux GNU ld (`-Wl,--start-group ... -Wl,--end-group`)
        if sys.platform.startswith("linux") and shutil.which("ar"):
            circ_dir = tmp / "circ_archives"
            circ_dir.mkdir()
            (circ_dir / "a.c").write_text(
                "#include <stdint.h>\n"
                "int32_t circ_b(int32_t x);\n"
                "int32_t circ_a_base(int32_t x) { return x + 10; }\n"
                "int32_t circ_a(int32_t x) { return circ_b(x) + 1; }\n",
                encoding="utf-8",
            )
            (circ_dir / "b.c").write_text(
                "#include <stdint.h>\n"
                "int32_t circ_a_base(int32_t x);\n"
                "int32_t circ_b(int32_t x) { return circ_a_base(x) * 2; }\n",
                encoding="utf-8",
            )
            for stem in ("a", "b"):
                r_obj = subprocess.run(
                    [cc, "-std=c11", "-O2", "-c", str(circ_dir / f"{stem}.c"), "-o", str(circ_dir / f"{stem}.o")],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                assert r_obj.returncode == 0, r_obj.stderr
                r_ar = subprocess.run(
                    ["ar", "rcs", str(circ_dir / f"libcirc_{stem}.a"), str(circ_dir / f"{stem}.o")],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                assert r_ar.returncode == 0, r_ar.stderr
            circ_zc = circ_dir / "use_circ.zc"
            circ_bin = circ_dir / "use_circ"
            circ_zc.write_text(
                'extern "C" { fn circ_a(x: i32) -> i32; }\n'
                "fn main() -> i32 {\n"
                "    if circ_a(5i32) == 31i32 { 0i32 } else { 1i32 }\n"
                "}\n",
                encoding="utf-8",
            )
            # Deliberately pass archives in reverse order (`libcirc_b.a` before `libcirc_a.a`)!
            p_circ = _run_zc(
                [str(circ_zc), str(circ_dir / "libcirc_b.a"), str(circ_dir / "libcirc_a.a"), "-o", str(circ_bin)],
                cwd=circ_dir,
            )
            if p_circ.returncode != 0:
                raise AssertionError(f"[buildsys-3:circ-archives] link failed:\n{p_circ.stderr}")
            r_circ = subprocess.run([str(circ_bin)])
            if r_circ.returncode != 0:
                raise AssertionError(f"[buildsys-3:circ-archives] runtime rc={r_circ.returncode}")

            # Cross-module `link` dependency order + diamond import (`libmid.a` -> `libbase.a` via `-L`)
            link_ord_dir = tmp / "link_order_mod"
            link_ord_dir.mkdir()
            (link_ord_dir / "base.c").write_text(
                "#include <stdint.h>\nint32_t lo_base_fn(int32_t x) { return x + 7; }\n",
                encoding="utf-8",
            )
            (link_ord_dir / "mid.c").write_text(
                "#include <stdint.h>\nint32_t lo_base_fn(int32_t x);\n"
                "int32_t lo_mid_fn(int32_t x) { return lo_base_fn(x) * 2; }\n",
                encoding="utf-8",
            )
            for stem in ("base", "mid"):
                assert (
                    subprocess.run(
                        [cc, "-std=c11", "-O2", "-c", str(link_ord_dir / f"{stem}.c"), "-o", str(link_ord_dir / f"{stem}.o")],
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        text=True,
                    ).returncode
                    == 0
                )
                assert (
                    subprocess.run(
                        ["ar", "rcs", str(link_ord_dir / f"liblo_{stem}.a"), str(link_ord_dir / f"{stem}.o")],
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        text=True,
                    ).returncode
                    == 0
                )
            (link_ord_dir / "base_mod.zc").write_text(
                'link "lo_base"\npub fn lo_mark() -> i32 { 1i32 }\n',
                encoding="utf-8",
            )
            (link_ord_dir / "mid_mod.zc").write_text(
                'import "base_mod.zc"\n'
                'link "lo_mid"\n'
                'extern "C" { fn lo_mid_fn(x: i32) -> i32; }\n'
                "pub fn call_lo_mid(x: i32) -> i32 { lo_mid_fn(x) }\n",
                encoding="utf-8",
            )
            diamond_zc = link_ord_dir / "main_diamond.zc"
            diamond_bin = link_ord_dir / "main_diamond"
            diamond_zc.write_text(
                'import "base_mod.zc"\n'
                'import "mid_mod.zc"\n'
                "fn main() -> i32 { if call_lo_mid(14i32) + lo_mark() == 43i32 { 0i32 } else { 1i32 } }\n",
                encoding="utf-8",
            )
            p_dia = _run_zc([str(diamond_zc), "-L", str(link_ord_dir), "-o", str(diamond_bin)], cwd=link_ord_dir)
            if p_dia.returncode != 0:
                raise AssertionError(f"[buildsys-3:diamond-link-order] failed:\n{p_dia.stderr}")
            if subprocess.run([str(diamond_bin)]).returncode != 0:
                raise AssertionError("[buildsys-3:diamond-link-order] runtime failed")

        # -----------------------------------------------------------------
        # 4. Library Project Mode (`zc init --lib` + `zc build --lib` + C11 consumer w/ UBSan+ASan)
        # -----------------------------------------------------------------
        lib_proj = tmp / "zclib_demo"
        p_li = _run_zc(["init", str(lib_proj), "--lib"], cwd=tmp)
        if p_li.returncode != 0:
            raise AssertionError(f"[buildsys-4:init-lib] failed:\n{p_li.stderr}")

        lib_build_args = ["build", "--lib"]
        if has_ubasan:
            lib_build_args.extend(["--sanitize", "ubasan"])
        p_lb = _run_zc(lib_build_args, cwd=lib_proj)
        if p_lb.returncode != 0:
            raise AssertionError(f"[buildsys-4:build-lib] failed:\n{p_lb.stderr}")

        lib_a = lib_proj / "out" / "libzclib_demo.a"
        lib_h = lib_proj / "out" / "zclib_demo.h"
        if not lib_a.is_file() or not lib_h.is_file():
            raise AssertionError(f"[buildsys-4:build-lib] missing {lib_a} or {lib_h}")

        # `zc test` on lib project passes
        p_lt = _run_zc(["test"], cwd=lib_proj)
        if p_lt.returncode != 0:
            raise AssertionError(f"[buildsys-4:test-lib] failed:\n{p_lt.stdout}\n{p_lt.stderr}")

        # `zc run` on lib project gives clean error (no traceback)
        p_lr = _run_zc(["run"], cwd=lib_proj)
        if p_lr.returncode == 0 or "Traceback" in p_lr.stderr:
            raise AssertionError(f"[buildsys-4:run-lib] expected clean error, rc={p_lr.returncode}, stderr={p_lr.stderr}")

        # Pure C11 consumer linked against `out/libzclib_demo.a` + `out/zclib_demo.h`
        consumer_c = tmp / "lib_consumer.c"
        consumer_bin = tmp / f"lib_consumer{exe_suf}"
        consumer_c.write_text(
            '#include "zclib_demo.h"\n'
            "int main(void) {\n"
            "    int32_t s = zclib_demo_add(19, 23);\n"
            "    return (s == 42) ? 0 : 1;\n"
            "}\n",
            encoding="utf-8",
        )
        cons_cmd = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-I",
            str(lib_proj / "out"),
            str(consumer_c),
            str(lib_a),
            "-o",
            str(consumer_bin),
        ]
        if has_ubasan:
            cons_cmd.extend(["-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all"])
        cons_cmd.extend(link_libs_for_compiler(cc))
        p_cons = subprocess.run(cons_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if p_cons.returncode != 0:
            raise AssertionError(f"[buildsys-4:c11-consumer] compile/link failed:\n{p_cons.stderr}")
        r_cons = subprocess.run([str(consumer_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_cons.returncode != 0:
            raise AssertionError(f"[buildsys-4:c11-consumer] runtime failed rc={r_cons.returncode}:\n{r_cons.stderr}")

        # -----------------------------------------------------------------
        # 5. Negative Tests (missing `csource`, failing `zc test`, malformed `zc.toml`)
        # -----------------------------------------------------------------
        # 5a. Missing `csource` file -> clean E0002 error, no traceback
        missing_cs_zc = tmp / "missing_csource.zc"
        missing_cs_zc.write_text(
            'csource "does_not_exist_12345.c"\n'
            "fn main() -> i32 { 0i32 }\n",
            encoding="utf-8",
        )
        p_mcs = _run_zc(["run", str(missing_cs_zc)], cwd=tmp)
        if p_mcs.returncode == 0 or "E0002" not in p_mcs.stderr or "Traceback" in p_mcs.stderr:
            raise AssertionError(
                f"[buildsys-5a:missing-csource] expected clean E0002 error, rc={p_mcs.returncode}\nstderr={p_mcs.stderr}"
            )

        # 5b. Failing `zc test` (tests/*.zc, src/main.zc::test_*, 256 exit-code wraparound,
        # broken src/*.zc syntax, and comptime-if test discovery)
        fail_proj = tmp / "fail_test_proj"
        assert _run_zc(["init", str(fail_proj)], cwd=tmp).returncode == 0
        (fail_proj / "tests" / "fail_test.zc").write_text("fn main() -> i32 { 7i32 }\n", encoding="utf-8")
        (fail_proj / "src" / "main.zc").write_text(
            "fn test_failing_unit() -> i32 { 3i32 }\n"
            "fn test_wrap_i32() -> i32 { 256i32 }\n"
            "fn test_wrap_i64() -> i64 { 256i64 }\n"
            'comptime if target.os == "linux" {\n'
            "    fn test_ct_linux() -> i32 { 0i32 }\n"
            "}\n"
            "fn main() -> i32 { 0i32 }\n",
            encoding="utf-8",
        )
        p_ft = _run_zc(["test"], cwd=fail_proj)
        if p_ft.returncode == 0:
            raise AssertionError(f"[buildsys-5b:failing-test] expected non-zero exit code:\n{p_ft.stdout}")
        if (
            "src/main.zc::test_wrap_i32 ... FAIL" not in p_ft.stdout
            or "src/main.zc::test_wrap_i64 ... FAIL" not in p_ft.stdout
            or "4 failed" not in p_ft.stdout
            or "Traceback" in p_ft.stderr
        ):
            raise AssertionError(
                f"[buildsys-5b:failing-test] expected 4 failed (including 256 wraparound):\nstdout={p_ft.stdout}\nstderr={p_ft.stderr}"
            )
        if sys.platform.startswith("linux") and "src/main.zc::test_ct_linux ... PASS" not in p_ft.stdout:
            raise AssertionError(f"[buildsys-5b:comptime-test] expected test_ct_linux PASS:\n{p_ft.stdout}")

        # Broken `src/main.zc` syntax MUST fail `zc test` instead of silently passing!
        broken_src_proj = tmp / "broken_src_proj"
        assert _run_zc(["init", str(broken_src_proj)], cwd=tmp).returncode == 0
        (broken_src_proj / "src" / "main.zc").write_text("fn test_broken( { syntax error\n", encoding="utf-8")
        p_bs = _run_zc(["test"], cwd=broken_src_proj)
        if p_bs.returncode == 0 or "src/main.zc ... FAIL" not in p_bs.stdout or "Traceback" in p_bs.stderr:
            raise AssertionError(
                f"[buildsys-5b:broken-src] expected FAIL for broken src/main.zc:\nstdout={p_bs.stdout}\nstderr={p_bs.stderr}"
            )

        # Top-level `mode = "lib"` + platform `[c_sources]`/`[links]` tables
        top_mode_proj = tmp / "top_mode_lib"
        top_mode_proj.mkdir()
        (top_mode_proj / "src").mkdir()
        (top_mode_proj / "zc.toml").write_text(
            'mode = "lib"\n[package]\nname = "topmode"\n[links]\nlinux = ["m"]\nwindows = ["ws2_32"]\n',
            encoding="utf-8",
        )
        (top_mode_proj / "src" / "lib.zc").write_text(
            'pub extern "C" fn topmode_id(x: i32) -> i32 { x }\n',
            encoding="utf-8",
        )
        p_tm = _run_zc(["build"], cwd=top_mode_proj)
        if p_tm.returncode != 0 or not (top_mode_proj / "out" / "libtopmode.a").is_file():
            raise AssertionError(f"[buildsys-5:top-mode-lib] failed:\n{p_tm.stdout}\n{p_tm.stderr}")

        # Invalid `--name` with quote cleanly rejected
        p_bad_init = _run_zc(["init", str(tmp / "bad_init_dir"), "--name", 'bad"name'], cwd=tmp)
        if p_bad_init.returncode == 0 or "E0001" not in p_bad_init.stderr or "Traceback" in p_bad_init.stderr:
            raise AssertionError(f"[buildsys-5:bad-init-name] expected clean E0001:\n{p_bad_init.stderr}")

        # 5c. Malformed `zc.toml` returns clean error without Python traceback
        for idx_bad, bad_toml in enumerate(
            (
                "[package\nname = 'broken'\n",
                '[build]\nopt = "O3"\n',
                '[package]\nname = "bad_mode"\nkind = "invalid"\n',
                '[package]\nname = "bad_libs"\n[build]\nlibs = 123\n',
                '[package]\nname = "bad_flag_lib"\n[links]\nlinux = ["--evil-flag"]\n',
            )
        ):
            bad_dir = tmp / f"bad_toml_{idx_bad}"
            bad_dir.mkdir()
            (bad_dir / "zc.toml").write_text(bad_toml, encoding="utf-8")
            p_bad = _run_zc(["build"], cwd=bad_dir)
            if p_bad.returncode == 0 or "Traceback" in p_bad.stderr or "E0003" not in p_bad.stderr:
                raise AssertionError(
                    f"[buildsys-5c:bad-toml-{idx_bad}] expected clean E0003 without traceback, "
                    f"rc={p_bad.returncode}\nstderr={p_bad.stderr}"
                )

    print(
        "  PASS buildsys E2E suite (`zc init/build/run/test/clean`, SHA-256 incremental .c/.h cache, "
        "`csource`/`link`/`comptime if` + circular `.a` start-group, `--lib` C11 consumer + UBSan+ASan, negatives)"
    )


def test_zc_3_0_features() -> None:
    """ZC 3.0 E2E suite: zero-cost `contract`, `std/arena`, `std/io_uring`, `projects/zcrudp_node`, and `zc fmt --check`."""
    print("[mode=zc3.0] Verifying ZC 3.0 contracts, std/arena, std/io_uring, projects/zcrudp_node & fmt...")
    cc = detect_c_compiler("auto")
    has_ubasan = probe_ubasan_supported(cc)
    exe_suf = ".exe" if os.name == "nt" else ""

    with tempfile.TemporaryDirectory(prefix="zclang_zc30_e2e_") as td:
        tmp = Path(td)

        # -----------------------------------------------------------------
        # 1. `contract` static zero-cost interfaces (positive UFCS + 0 vtable/contract symbols + negative E2011)
        # -----------------------------------------------------------------
        contract_pos_src = """
pub contract PacketSink[T] {
    fn send_pkt(s: &T, const data: u8[]) -> u32 ! i32
}

struct WireSink {
    total: u32
}

fn send_pkt(s: &WireSink, const data: u8[]) -> u32 ! i32 {
    s.total += u32(data.len)
    Ok(u32(data.len))
}

struct DoubleSink {
    total: u32
}

fn send_pkt(s: &DoubleSink, const data: u8[]) -> u32 ! i32 {
    n := u32(data.len) * 2u32
    s.total += n
    Ok(n)
}

fn forward[T: PacketSink](sink: &T, const pkt: u8[]) -> u32 ! i32 {
    sink.send_pkt(pkt)
}

fn run_contract() -> i32 ! i32 {
    pkt := [1u8, 2u8, 3u8, 4u8, 5u8]
    w := WireSink { total: 0u32 }
    d := DoubleSink { total: 0u32 }
    n1 := forward(w, pkt)?
    n2 := forward(d, pkt)?
    cold if n1 != 5u32 or n2 != 10u32 or w.total != 5u32 or d.total != 10u32 => return Ok(1i32)
    Ok(0i32)
}

fn main() -> i32 {
    switch run_contract() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
""".lstrip()
        cpos_zc = tmp / "contract_pos.zc"
        cpos_c = tmp / "contract_pos.c"
        cpos_bin = tmp / f"contract_pos{exe_suf}"
        cpos_zc.write_text(contract_pos_src, encoding="utf-8")
        p_cpos = _run_zc([str(cpos_zc), "--emit-c", str(cpos_c), "-o", str(cpos_bin), "--opt", "O3"])
        if p_cpos.returncode != 0:
            raise AssertionError(f"[zc3.0:contract-pos] compile failed:\n{p_cpos.stderr}")
        c_text = cpos_c.read_text(encoding="utf-8")
        _assert_zero_adhoc_alloc(cpos_c)
        if "ZC_COLD_NOINLINE" not in c_text:
            raise AssertionError("[zc3.0:contract-pos] expected Mur #2 ZC_COLD_NOINLINE macro in emitted C11!")
        if "PacketSink" in c_text or "vtable" in c_text.lower():
            raise AssertionError("[zc3.0:contract-pos] contract/vtable symbol leaked into emitted C11!")
        r_cpos = subprocess.run([str(cpos_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_cpos.returncode != 0:
            raise AssertionError(f"[zc3.0:contract-pos] runtime failed rc={r_cpos.returncode}:\n{r_cpos.stderr}")

        # Negative E2011: type missing required contract method
        contract_neg_src = """
contract PacketSink[T] {
    fn send_pkt(s: &T, const data: u8[]) -> u32 ! i32
}

struct BrokenSink {
    x: u32
}

fn forward[T: PacketSink](sink: &T, const pkt: u8[]) -> u32 ! i32 {
    sink.send_pkt(pkt)
}

fn main() -> i32 {
    b := BrokenSink { x: 0u32 }
    pkt := [1u8, 2u8]
    switch forward(b, pkt) {
        Ok(_) => 0i32
        Err(_) => 1i32
    }
}
""".lstrip()
        cneg_zc = tmp / "contract_neg.zc"
        cneg_bin = tmp / f"contract_neg{exe_suf}"
        cneg_zc.write_text(contract_neg_src, encoding="utf-8")
        p_cneg = _run_zc([str(cneg_zc), "-o", str(cneg_bin)])
        if p_cneg.returncode == 0 or "E2011" not in p_cneg.stderr or "Traceback" in p_cneg.stderr:
            raise AssertionError(
                f"[zc3.0:contract-neg] expected E2011 diagnostic without traceback, rc={p_cneg.returncode}\n"
                f"stderr={p_cneg.stderr}"
            )

        # -----------------------------------------------------------------
        # 2. `std/arena` under -O3 AND UBSan+ASan
        # -----------------------------------------------------------------
        arena_src = """
import "std/arena"

fn test_arena_all() -> i32 ! i32 {
    // Zero-byte reserve must fail cleanly
    zero_err := switch arena_reserve(0u64) {
        Ok(a) => {
            arena_release(a)
            false
        }
        Err(_) => true
    }
    cold if not zero_err => return Ok(1i32)

    a := arena_reserve(65536u64)?
    off0 := arena_carve_offset(a, 100u64, 64u64)?
    off1 := arena_carve_offset(a, 512u64, 128u64)?
    p := arena_carve_ptr(a, 256u64, 64u64)?
    cold if off0 != 0u64 or off1 < 100u64 or (off1 % 128u64) != 0u64 {
        arena_release(a)
        return Ok(2i32)
    }

    // Write and read back through carved pointer inside gated raw block
    rw_ok := raw {
        p_end := ptr_add(p, 255)
        raw_write(p, 0x5Au8)
        raw_write(p_end, 0xA5u8)
        (raw_read(p) == 0x5Au8) and (raw_read(p_end) == 0xA5u8)
    }
    cold if not rw_ok {
        arena_release(a)
        return Ok(3i32)
    }

    used := arena_used(a)
    rem := arena_remaining(a)
    cold if used == 0u64 or rem >= 65536u64 or arena_is_sealed(a) {
        arena_release(a)
        return Ok(4i32)
    }

    _s := arena_seal(a)?
    cold if not arena_is_sealed(a) {
        arena_release(a)
        return Ok(5i32)
    }

    post_off := switch arena_carve_offset(a, 64u64, 64u64) {
        Ok(_) => false
        Err(_) => true
    }
    post_ptr := switch arena_carve_ptr(a, 64u64, 64u64) {
        Ok(_) => false
        Err(_) => true
    }
    arena_release(a)
    cold if not post_off or not post_ptr => return Ok(6i32)
    Ok(0i32)
}

fn main() -> i32 {
    switch test_arena_all() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
""".lstrip()
        arena_zc = tmp / "std_arena_e2e.zc"
        arena_c = tmp / "std_arena_e2e.c"
        arena_zc.write_text(arena_src, encoding="utf-8")
        arena_modes = [("O3", None)]
        if has_ubasan:
            arena_modes.append(("O1", "ubasan"))
        for opt_lvl, san in arena_modes:
            tag = f"{opt_lvl}_{san or 'none'}"
            abin = tmp / f"std_arena_{tag}{exe_suf}"
            cmd = [str(arena_zc), "-o", str(abin), "--opt", opt_lvl]
            if san is None:
                cmd.extend(["--emit-c", str(arena_c)])
            else:
                cmd.extend(["--sanitize", san])
            p_a = _run_zc(cmd)
            if p_a.returncode != 0:
                raise AssertionError(f"[zc3.0:arena-{tag}] compile failed:\n{p_a.stderr}")
            if san is None:
                _assert_zero_adhoc_alloc(arena_c)
            r_a = subprocess.run([str(abin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_a.returncode != 0:
                raise AssertionError(f"[zc3.0:arena-{tag}] runtime failed rc={r_a.returncode}:\n{r_a.stderr}")

        # -----------------------------------------------------------------
        # 3. `std/io_uring` under -O3 AND UBSan+ASan
        # -----------------------------------------------------------------
        uring_src = """
import "std/net"
import "std/io_uring"

fn test_uring_all() -> i32 ! i32 {
    // 0-entry open must fail cleanly
    zero_err := switch uring_open(0u32, false) {
        Ok(u) => {
            _cl := uring_close(u)
            false
        }
        Err(_) => true
    }
    cold if not zero_err => return Ok(1i32)

    srv := udp_bind_loopback(0u16)?
    cli := udp_bind_loopback(0u16)?
    _to := udp_set_recv_timeout_ms(srv, 1000u32)?
    port := udp_local_port(srv)
    u := uring_open(64u32, false)?

    tx := [0u8; 256]
    rx := [0u8; 256]
    for i in 0..256 {
        tx[i] = u8((i * 17 + 9) & 0xFF)
    }

    sent := uring_send_batch_loopback(u, cli, port, tx[0..256], 64u32, 4u32)?
    got := 0u32
    for _attempt in 0..4000 {
        if got == 4u32 => stop
        off_b := i64(got) * 64
        rem := 4u32 - got
        n := uring_recv_batch(u, srv, rx[off_b..256], 64u32, rem)?
        got = got + n
    }
    in_fl := uring_in_flight(u)
    _cl := uring_close(u)?
    udp_close(cli)
    udp_close(srv)

    cold if sent != 4u32 or got != 4u32 or in_fl != 0u32 => return Ok(2i32)
    for i in 0..256 {
        cold if rx[i] != tx[i] => return Ok(3i32)
    }
    Ok(0i32)
}

fn main() -> i32 {
    switch test_uring_all() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
""".lstrip()
        uring_zc = tmp / "std_uring_e2e.zc"
        uring_c = tmp / "std_uring_e2e.c"
        uring_zc.write_text(uring_src, encoding="utf-8")
        uring_modes = [("O3", None)]
        if has_ubasan:
            uring_modes.append(("O1", "ubasan"))
        for opt_lvl, san in uring_modes:
            tag = f"{opt_lvl}_{san or 'none'}"
            ubin = tmp / f"std_uring_{tag}{exe_suf}"
            cmd = [str(uring_zc), "-o", str(ubin), "--opt", opt_lvl]
            if san is None:
                cmd.extend(["--emit-c", str(uring_c)])
            else:
                cmd.extend(["--sanitize", san])
            p_u = _run_zc(cmd)
            if p_u.returncode != 0:
                raise AssertionError(f"[zc3.0:uring-{tag}] compile failed:\n{p_u.stderr}")
            if san is None:
                _assert_zero_adhoc_alloc(uring_c)
            r_u = subprocess.run([str(ubin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_u.returncode != 0:
                raise AssertionError(f"[zc3.0:uring-{tag}] runtime failed rc={r_u.returncode}:\n{r_u.stderr}")

        # -----------------------------------------------------------------
        # 3b. `std/dataplane` (coprime stride, 0 hot syscalls, -EBUSY guard, batch TX/RX) under -O3 AND UBSan+ASan
        # -----------------------------------------------------------------
        dp_src = """
import "std/dataplane"

fn test_dataplane_all() -> i32 ! i32 {
    // Non-pow2 frame count must fail cleanly
    bad_err := switch umem_open(63u32, 2048u32, true) {
        Ok(ch) => {
            _cl := umem_close(ch)
            false
        }
        Err(_) => true
    }
    cold if not bad_err => return Ok(1i32)

    ch := umem_open(64u32, 2048u32, true)?
    stride := umem_frame_stride(ch)
    cold if stride <= 2048u32 {
        _cl := umem_close(ch)
        return Ok(2i32)
    }

    tx := [0u8; 256]
    rx := [0u8; 256]
    for i in 0..256 {
        tx[i] = u8((i * 23 + 13) & 0xFF)
    }

    sent := umem_send_batch(ch, tx[0..256], 64u32, 4u32)?
    cold if sent != 4u32 or umem_in_flight(ch) != 4u32 {
        return Ok(3i32)
    }

    // Close while in flight MUST return Err(-16) (-EBUSY)
    busy_rc := switch umem_close(ch) {
        Ok(_) => 0i32
        Err(e) => e
    }
    cold if busy_rc != -16i32 {
        return Ok(4i32)
    }

    got := umem_recv_batch(ch, rx[0..256], 64u32, 4u32)?
    hot_sys := umem_hot_syscalls(ch)
    in_fl := umem_in_flight(ch)
    _cl := umem_close(ch)?

    cold if got != 4u32 or hot_sys != 0u64 or in_fl != 0u32 => return Ok(5i32)
    for i in 0..256 {
        cold if rx[i] != tx[i] => return Ok(6i32)
    }
    Ok(0i32)
}

fn main() -> i32 {
    switch test_dataplane_all() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
""".lstrip()
        dp_zc = tmp / "std_dataplane_e2e.zc"
        dp_c = tmp / "std_dataplane_e2e.c"
        dp_zc.write_text(dp_src, encoding="utf-8")
        dp_modes = [("O3", None)]
        if has_ubasan:
            dp_modes.append(("O1", "ubasan"))
        for opt_lvl, san in dp_modes:
            tag = f"{opt_lvl}_{san or 'none'}"
            dpbin = tmp / f"std_dataplane_{tag}{exe_suf}"
            cmd = [str(dp_zc), "-o", str(dpbin), "--opt", opt_lvl]
            if san is None:
                cmd.extend(["--emit-c", str(dp_c)])
            else:
                cmd.extend(["--sanitize", san])
            p_dp = _run_zc(cmd)
            if p_dp.returncode != 0:
                raise AssertionError(f"[zc3.0:dataplane-{tag}] compile failed:\n{p_dp.stderr}")
            if san is None:
                _assert_zero_adhoc_alloc(dp_c)
            r_dp = subprocess.run([str(dpbin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_dp.returncode != 0:
                raise AssertionError(f"[zc3.0:dataplane-{tag}] runtime failed rc={r_dp.returncode}:\n{r_dp.stderr}")

        # -----------------------------------------------------------------
        # 3c. `std/mmap` (open_rw, write, sync, close, open_ro, read, RO reject) under -O3 AND UBSan+ASan
        # -----------------------------------------------------------------
        mmap_src = """
import "std/env"
import "std/mmap"

fn test_mmap_all() -> i32 ! i32 {
    cold if args_count() < 2i32 => return Ok(1i32)
    path_buf := [0u8; 512]
    plen := arg_copy(1i32, path_buf[0..512])?
    path := path_buf[0..i64(plen)]

    mf := mmap_open_rw(path, 4096u64)?
    cold if mmap_len(mf) != 4096u64 {
        mmap_close(mf)
        return Ok(2i32)
    }

    wbuf := [0u8; 64]
    for i in 0..64 {
        wbuf[i] = u8((i * 19 + 7) & 0xFF)
    }
    wn := mmap_write(mf, 256u64, wbuf[0..64])?
    _sy := mmap_sync(mf)?
    mmap_close(mf)
    cold if wn != 64u64 => return Ok(3i32)

    ro := mmap_open_ro(path)?
    cold if mmap_len(ro) != 4096u64 {
        mmap_close(ro)
        return Ok(4i32)
    }
    rbuf := [0u8; 64]
    rn := mmap_read(ro, 256u64, rbuf[0..64])?
    ro_wr_rejected := switch mmap_write(ro, 0u64, wbuf[0..8]) {
        Ok(_) => false
        Err(_) => true
    }
    mmap_close(ro)

    cold if rn != 64u64 or not ro_wr_rejected => return Ok(5i32)
    for i in 0..64 {
        cold if rbuf[i] != wbuf[i] => return Ok(6i32)
    }
    Ok(0i32)
}

fn main() -> i32 {
    switch test_mmap_all() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
""".lstrip()
        mmap_zc = tmp / "std_mmap_e2e.zc"
        mmap_c = tmp / "std_mmap_e2e.c"
        mmap_file = tmp / "std_mmap_backing.bin"
        mmap_zc.write_text(mmap_src, encoding="utf-8")
        mmap_modes = [("O3", None)]
        if has_ubasan:
            mmap_modes.append(("O1", "ubasan"))
        for opt_lvl, san in mmap_modes:
            tag = f"{opt_lvl}_{san or 'none'}"
            mbin = tmp / f"std_mmap_{tag}{exe_suf}"
            cmd = [str(mmap_zc), "-o", str(mbin), "--opt", opt_lvl]
            if san is None:
                cmd.extend(["--emit-c", str(mmap_c)])
            else:
                cmd.extend(["--sanitize", san])
            p_m = _run_zc(cmd)
            if p_m.returncode != 0:
                raise AssertionError(f"[zc3.0:mmap-{tag}] compile failed:\n{p_m.stderr}")
            if san is None:
                _assert_zero_adhoc_alloc(mmap_c)
            try:
                r_m = subprocess.run([str(mbin), str(mmap_file)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                if r_m.returncode != 0:
                    raise AssertionError(f"[zc3.0:mmap-{tag}] runtime failed rc={r_m.returncode}:\n{r_m.stderr}")
            finally:
                if mmap_file.exists():
                    mmap_file.unlink()

    # -----------------------------------------------------------------
    # 4 & 5. `projects/zcrudp_node` zero-CMake dogfooding + `bin/zc fmt --check`
    # -----------------------------------------------------------------
    node_dir = REPO_ROOT / "projects" / "zcrudp_node"
    if not (node_dir / "zc.toml").is_file():
        raise AssertionError(f"[zc3.0:zcrudp_node] missing manifest: {node_dir / 'zc.toml'}")

    node_zc_files = sorted(
        [*(node_dir / "src").glob("*.zc"), *(node_dir / "tests").glob("*.zc")]
    )
    if len(node_zc_files) < 3:
        raise AssertionError(f"[zc3.0:zcrudp_node] expected >= 3 .zc files, found {node_zc_files}")

    p_fmt = _run_zc(["fmt", "--check", *(str(p) for p in node_zc_files)], cwd=REPO_ROOT)
    if p_fmt.returncode != 0:
        raise AssertionError(
            f"[zc3.0:zcrudp_node-fmt] `zc fmt --check` failed:\n{p_fmt.stdout}\n{p_fmt.stderr}"
        )

    try:
        p_nb = _run_zc(["build", "--release"], cwd=node_dir)
        if p_nb.returncode != 0:
            raise AssertionError(f"[zc3.0:zcrudp_node-build] failed:\n{p_nb.stdout}\n{p_nb.stderr}")
        if not (node_dir / "out" / f"zcrudp_node{exe_suf}").is_file():
            raise AssertionError("[zc3.0:zcrudp_node-build] missing out/zcrudp_node binary")

        gen_c_files = list((node_dir / ".zc-cache" / "gen").glob("*.c"))
        if not gen_c_files:
            raise AssertionError("[zc3.0:zcrudp_node-build] missing generated C11 in .zc-cache/gen/")
        for gc in gen_c_files:
            _assert_zero_adhoc_alloc(gc)
            gc_txt = gc.read_text(encoding="utf-8")
            if "PacketTransport" in gc_txt or "vtable" in gc_txt.lower():
                raise AssertionError(f"[zc3.0:zcrudp_node-build] contract/vtable symbol leaked into {gc}")

        p_nr = _run_zc(["run"], cwd=node_dir)
        if p_nr.returncode != 0:
            raise AssertionError(f"[zc3.0:zcrudp_node-run] failed rc={p_nr.returncode}:\n{p_nr.stdout}\n{p_nr.stderr}")
        for expected_line in (
            "zcrudp_node_arena_used: 8448",
            "zcrudp_node_umem_hot_syscalls: 0",
            "zcrudp_node_umem_rx_pkts: 4",
            "zcrudp_node_uring_rx_pkts: 4",
            "zcrudp_node_fec_recovered: 1",
            "zcrudp_node_telemetry_bytes: 296",
        ):
            if expected_line not in p_nr.stdout:
                raise AssertionError(
                    f"[zc3.0:zcrudp_node-run] missing `{expected_line}` in stdout:\n{p_nr.stdout}"
                )

        p_nt = _run_zc(["test"], cwd=node_dir)
        if p_nt.returncode != 0:
            raise AssertionError(f"[zc3.0:zcrudp_node-test] failed:\n{p_nt.stdout}\n{p_nt.stderr}")
        if "7 passed; 0 failed" not in p_nt.stdout or "AARA: OK" not in p_nt.stdout:
            raise AssertionError(f"[zc3.0:zcrudp_node-test] unexpected test summary:\n{p_nt.stdout}")
    finally:
        p_nc = _run_zc(["clean"], cwd=node_dir)
        if p_nc.returncode != 0:
            raise AssertionError(f"[zc3.0:zcrudp_node-clean] failed:\n{p_nc.stdout}\n{p_nc.stderr}")

    if (node_dir / ".zc-cache").exists() or (node_dir / "out").exists():
        raise AssertionError("[zc3.0:zcrudp_node-clean] expected .zc-cache/ and out/ to be removed")

    print(
        "  PASS ZC 3.0 E2E suite (`contract` static UFCS + 0 vtable + E2011 + Mur #2 ZC_COLD_NOINLINE, "
        "`std/arena` -O3+UBSan/ASan, `std/io_uring` -O3+UBSan/ASan, `std/dataplane` -O3+UBSan/ASan, "
        "`std/mmap` -O3+UBSan/ASan, `projects/zcrudp_node` build/run/test/clean, `zc fmt --check`)"
    )


def test_zc_4_0_features() -> None:
    """ZC 4.0 E2E suite: `std/vmem` (-O3 + UBSan/ASan), `#line` debug directives, `ZC_RESTRICT` + `E2012`, `--print-cc-cmd` (`zig cc`, `--target`, CompCert), and `zc fmt --check`."""
    print("[mode=zc4.0] Verifying ZC 4.0 std/vmem, #line, ZC_RESTRICT/E2012, zig/compcert backends & fmt...")
    cc = detect_c_compiler("auto")
    has_ubasan = probe_ubasan_supported(cc)
    exe_suf = ".exe" if os.name == "nt" else ""

    with tempfile.TemporaryDirectory(prefix="zclang_zc40_e2e_") as td:
        tmp = Path(td)

        # -----------------------------------------------------------------
        # 1. `std/vmem` end-to-end (`VmemVec`, `FlatTape`, `SwissMap`, `CsrGraph`)
        #    compiled under both `-O3` and `--sanitize ubasan`
        # -----------------------------------------------------------------
        vmem_src = """
import "std/vmem"

fn test_vmem_all() -> i32 ! i32 {
    // 1. VmemVec: reserve 64 MiB, push 20,000 u64s, verify 100% virtual base stability,
    //    decommit back to 8 KiB (1024 u64s), re-push, verify bit-exact values.
    v := vvec_open(67108864u64, 65536u64)?
    base0 := vvec_base_addr(v)
    cold if base0 == 0u64 {
        vvec_close(v)
        return Ok(1i32)
    }

    for i in 0..20000 {
        val := u64(i) * 17u64 + 3u64
        _p := vvec_push_u64(v, val)?
    }
    base1 := vvec_base_addr(v)
    comm1 := vvec_committed(v)
    cold if base1 != base0 or vvec_len_u64(v) != 20000u64 or comm1 < 160000u64 {
        vvec_close(v)
        return Ok(2i32)
    }
    g0 := vvec_get_u64(v, 0u64)?
    g19999 := vvec_get_u64(v, 19999u64)?
    cold if g0 != 3u64 or g19999 != (19999u64 * 17u64 + 3u64) {
        vvec_close(v)
        return Ok(3i32)
    }

    _dc := vvec_decommit(v, 8192u64)?
    base2 := vvec_base_addr(v)
    comm2 := vvec_committed(v)
    cold if base2 != base0 or comm2 >= comm1 or vvec_len_u64(v) != 1024u64 {
        vvec_close(v)
        return Ok(4i32)
    }
    g1023 := vvec_get_u64(v, 1023u64)?
    cold if g1023 != (1023u64 * 17u64 + 3u64) {
        vvec_close(v)
        return Ok(5i32)
    }
    for j in 0..500 {
        _rp := vvec_push_u64(v, 900000u64 + u64(j))?
    }
    cold if vvec_base_addr(v) != base0 or vvec_len_u64(v) != 1524u64 {
        vvec_close(v)
        return Ok(6i32)
    }
    g1523 := vvec_get_u64(v, 1523u64)?
    vvec_close(v)
    cold if g1523 != 900499u64 => return Ok(7i32)

    // 2. FlatTape: nested containers, O(1) skip_subtree, hardware popcount prefix rank
    t := tape_open(1024u64, 4096u64)?
    root := tape_begin_container(t, TAPE_OBJECT_OPEN)?
    arr := tape_begin_container(t, TAPE_ARRAY_OPEN)?
    _n1 := tape_push_i64(t, 100i64)?
    _n2 := tape_push_i64(t, 200i64)?
    sub := tape_begin_container(t, TAPE_OBJECT_OPEN)?
    _n3 := tape_push_i64(t, 300i64)?
    _ec0 := tape_end_container(t, sub)?
    _ec1 := tape_end_container(t, arr)?
    _n4 := tape_push_i64(t, 400i64)?
    _ec2 := tape_end_container(t, root)?

    tlen := tape_len(t)
    skip_sub := tape_skip_subtree(t, sub)
    skip_arr := tape_skip_subtree(t, arr)
    skip_root := tape_skip_subtree(t, root)
    rank_all := tape_count_containers_prefix(t, tlen)
    rank_before_sub := tape_count_containers_prefix(t, sub)
    tape_close(t)
    cold if tlen != 10u64 or skip_sub != 7u64 or skip_arr != 8u64 or skip_root != 10u64 {
        return Ok(8i32)
    }
    cold if rank_all != 3u64 or rank_before_sub != 2u64 => return Ok(9i32)

    // 3. SwissMap: put / get / del / re-put 1,000 keys
    m := smap_open(32u64)?
    for k in 0..1000 {
        key := u64(k) * 7u64 + 11u64
        _sp := smap_put(m, key, u64(k) * 100u64 + 5u64)?
    }
    cold if smap_len(m) != 1000u64 {
        smap_close(m)
        return Ok(10i32)
    }
    for k in 0..1000 {
        if (k & 1) == 0 {
            key := u64(k) * 7u64 + 11u64
            cold if not smap_del(m, key) {
                smap_close(m)
                return Ok(11i32)
            }
        }
    }
    cold if smap_len(m) != 500u64 {
        smap_close(m)
        return Ok(12i32)
    }
    for k in 0..1000 {
        if (k & 1) == 0 {
            key := u64(k) * 7u64 + 11u64
            _sp2 := smap_put(m, key, u64(k) * 200u64 + 9u64)?
        }
    }
    cold if smap_len(m) != 1000u64 {
        smap_close(m)
        return Ok(13i32)
    }
    v_even := switch smap_get(m, 42u64 * 7u64 + 11u64) {
        Some(x) => x
        None => 0u64
    }
    v_odd := switch smap_get(m, 43u64 * 7u64 + 11u64) {
        Some(x) => x
        None => 0u64
    }
    missing := switch smap_get(m, 9999999u64) {
        Some(_) => false
        None => true
    }
    smap_close(m)
    cold if v_even != (42u64 * 200u64 + 9u64) or v_odd != (43u64 * 100u64 + 5u64) or not missing {
        return Ok(14i32)
    }

    // 4. CsrGraph: 6-vertex weighted directed graph + tropical (min, +) SSSP
    g := csr_open(16u32, 32u32)?
    row_off := [0u32, 2u32, 3u32, 6u32, 8u32, 9u32, 9u32]
    col_tgt := [1u32, 2u32, 3u32, 1u32, 3u32, 4u32, 4u32, 5u32, 5u32]
    weights := [4u64, 2u64, 5u64, 1u64, 8u64, 10u64, 2u64, 6u64, 3u64]
    _cb := csr_build(g, 6u32, row_off[0..7], col_tgt[0..9], weights[0..9])?
    dist := [0u64; 6]
    _ss := csr_tropical_sssp(g, 0u32, dist[0..6])?
    csr_close(g)
    cold if dist[0] != 0u64 or dist[1] != 3u64 or dist[2] != 2u64 {
        return Ok(15i32)
    }
    cold if dist[3] != 8u64 or dist[4] != 10u64 or dist[5] != 13u64 {
        return Ok(16i32)
    }

    Ok(0i32)
}

fn main() -> i32 {
    switch test_vmem_all() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
""".lstrip()
        vmem_zc = tmp / "std_vmem_e2e.zc"
        vmem_c = tmp / "std_vmem_e2e.c"
        vmem_zc.write_text(vmem_src, encoding="utf-8")
        vmem_modes = [("O3", None)]
        if has_ubasan:
            vmem_modes.append(("O1", "ubasan"))
        for opt_lvl, san in vmem_modes:
            tag = f"{opt_lvl}_{san or 'none'}"
            vbin = tmp / f"std_vmem_{tag}{exe_suf}"
            cmd = [str(vmem_zc), "-o", str(vbin), "--opt", opt_lvl]
            if san is None:
                cmd.extend(["--emit-c", str(vmem_c)])
            else:
                cmd.extend(["--sanitize", san])
            p_v = _run_zc(cmd)
            if p_v.returncode != 0:
                raise AssertionError(f"[zc4.0:vmem-{tag}] compile failed:\n{p_v.stderr}")
            if san is None:
                _assert_zero_adhoc_alloc(vmem_c)
            r_v = subprocess.run([str(vbin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if r_v.returncode != 0:
                raise AssertionError(
                    f"[zc4.0:vmem-{tag}] runtime failed rc={r_v.returncode}:\n{r_v.stdout}\n{r_v.stderr}"
                )

        # -----------------------------------------------------------------
        # 2. `#line` debug directives (`-g` / `--debug-lines`), `ZC_RESTRICT` + `E2012`,
        #    and `--print-cc-cmd` (`zig cc`, `--target`, `--backend compcert`)
        # -----------------------------------------------------------------
        restrict_pos_src = """
struct Pair {
    x: i64
    y: i64
}

fn swap_pairs(a: &Pair, b: &Pair) {
    tx := a.x
    a.x = b.x
    b.x = tx
}

fn main() -> i32 {
    p1 := Pair { x: 10i64, y: 1i64 }
    p2 := Pair { x: 20i64, y: 2i64 }
    swap_pairs(p1, p2)
    cold if p1.x != 20i64 or p2.x != 10i64 => return 1i32
    0i32
}
""".lstrip()
        rpos_zc = tmp / "restrict_debug.zc"
        rpos_c_nodebug = tmp / "restrict_nodebug.c"
        rpos_c_g = tmp / "restrict_g.c"
        rpos_c_dl = tmp / "restrict_dl.c"
        rpos_bin = tmp / f"restrict_debug{exe_suf}"
        rpos_zc.write_text(restrict_pos_src, encoding="utf-8")

        p_nd = _run_zc([str(rpos_zc), "--emit-c", str(rpos_c_nodebug), "-o", str(rpos_bin), "--opt", "O3"])
        if p_nd.returncode != 0:
            raise AssertionError(f"[zc4.0:restrict-pos] compile failed:\n{p_nd.stderr}")
        c_nd = rpos_c_nodebug.read_text(encoding="utf-8")
        if "#line " in c_nd:
            raise AssertionError("[zc4.0:#line] default build without -g must not emit `#line` directives")
        if "#  define ZC_RESTRICT restrict" not in c_nd or "ZC_RESTRICT" not in c_nd:
            raise AssertionError("[zc4.0:ZC_RESTRICT] expected ZC_RESTRICT macro & usage in emitted C11")
        r_rp = subprocess.run([str(rpos_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if r_rp.returncode != 0:
            raise AssertionError(f"[zc4.0:restrict-pos] runtime failed rc={r_rp.returncode}")

        for flag, out_c in (("-g", rpos_c_g), ("--debug-lines", rpos_c_dl)):
            p_dbg = _run_zc([str(rpos_zc), flag, "--emit-c", str(out_c), "-o", str(rpos_bin), "--opt", "O1"])
            if p_dbg.returncode != 0:
                raise AssertionError(f"[zc4.0:{flag}] compile failed:\n{p_dbg.stderr}")
            c_dbg = out_c.read_text(encoding="utf-8")
            if "#line " not in c_dbg or "restrict_debug.zc" not in c_dbg:
                raise AssertionError(f"[zc4.0:{flag}] expected `#line` directive referencing source file")

        # Law of Exclusivity E2012 negative test: passing the same `mut` struct twice
        e2012_src = """
struct Pair {
    x: i64
    y: i64
}

fn swap_pairs(a: &Pair, b: &Pair) {
    tx := a.x
    a.x = b.x
    b.x = tx
}

fn main() -> i32 {
    p1 := Pair { x: 10i64, y: 1i64 }
    swap_pairs(p1, p1)
    0i32
}
""".lstrip()
        e2012_zc = tmp / "e2012_neg.zc"
        e2012_zc.write_text(e2012_src, encoding="utf-8")
        p_e2012 = _run_zc([str(e2012_zc), "--check"])
        if p_e2012.returncode == 0 or "E2012" not in (p_e2012.stderr + p_e2012.stdout):
            raise AssertionError(
                f"[zc4.0:E2012] expected E2012 Law of Exclusivity error, got rc={p_e2012.returncode}:\n"
                f"{p_e2012.stdout}\n{p_e2012.stderr}"
            )

        # `--print-cc-cmd` for `zig cc` + `--target` and `--backend compcert`
        p_zig = _run_zc(
            [str(rpos_zc), "--cc", "zig", "--target", "aarch64-linux-musl", "--print-cc-cmd"]
        )
        if p_zig.returncode != 0 or "zig cc" not in p_zig.stdout or "aarch64-linux-musl" not in p_zig.stdout:
            raise AssertionError(
                f"[zc4.0:print-cc-cmd-zig] unexpected result rc={p_zig.returncode}:\n{p_zig.stdout}\n{p_zig.stderr}"
            )

        p_cc = _run_zc([str(rpos_zc), "--backend", "compcert", "--print-cc-cmd"])
        if p_cc.returncode != 0 or "ccomp" not in p_cc.stdout or "-fstruct-passing" not in p_cc.stdout:
            raise AssertionError(
                f"[zc4.0:print-cc-cmd-compcert] unexpected result rc={p_cc.returncode}:\n{p_cc.stdout}\n{p_cc.stderr}"
            )

        # -----------------------------------------------------------------
        # 2b. ZC 4.5 `std/nvme` end-to-end (`NvmeRing`, Little's Law, GPU 32-bank SRAM,
        #     `disk soa` 8x column pruning & zero-materialization `u4` streaming)
        #     compiled under both `-O3` and `--sanitize ubasan`
        # -----------------------------------------------------------------
        nvme_src = """
import "std/env"
import "std/nvme"

fn test_nvme_all() -> i32 ! i32 {
    cold if args_count() < 3i32 => return Ok(1i32)

    soa_buf := [0u8; 512]
    soa_len := arg_copy(1i32, soa_buf[0..512])?
    soa_path := soa_buf[0..i64(soa_len)]

    u4_buf := [0u8; 512]
    u4_len := arg_copy(2i32, u4_buf[0..512])?
    u4_path := u4_buf[0..i64(u4_len)]

    // 1. Little's Law exact queue depth & GPU 32-bank SRAM coprime stride
    ll_exact := nvme_little_law_depth(100000u64, 5000u64)
    ll_ceil := nvme_little_law_depth(100001u64, 5000u64)
    sram32 := nvme_gpu_sram_stride(32u32)
    sram64 := nvme_gpu_sram_stride(64u32)
    cold if ll_exact != 20u32 or ll_ceil != 21u32 or sram32 != 33u32 or sram64 != 65u32 {
        return Ok(2i32)
    }

    // 2. Open Amdahl NVMe ring (QD=16, 64 KiB DMA slots)
    r := nvme_open_ring(16u32, 65536u32)?
    _nat := nvme_is_native_uring(r)
    cold if nvme_in_flight(r) != 0u32 {
        _c := nvme_close_ring(r)?
        return Ok(3i32)
    }

    // 3. `disk soa`: 8 cols x 128 rows u64 -> read 1/8 col vs all 8 cols (exact 8x I/O pruning)
    flat_cols := [0u64; 1024]
    ref_col3 := 0u64
    ref_all := 0u64
    for c in 0..8 {
        for row in 0..128 {
            val := u64(c + 1) * 10000u64 + u64(row) * 9u64 + 5u64
            flat_cols[c * 128 + row] = val
            ref_all = ref_all + val
            if c == 3 {
                ref_col3 = ref_col3 + val
            }
        }
    }
    _ws := nvme_write_disk_soa(soa_path, 8u32, 128u32, flat_cols[0..1024])?

    bytes_1 := [0u64; 1]
    sum_1 := nvme_read_disk_soa_sum(r, soa_path, 8u64, bytes_1[0..1])?
    bytes_all := [0u64; 1]
    sum_all := nvme_read_disk_soa_sum(r, soa_path, 255u64, bytes_all[0..1])?
    cold if sum_1 != ref_col3 or sum_all != ref_all {
        _c := nvme_close_ring(r)?
        return Ok(4i32)
    }
    cold if bytes_1[0] != 1024u64 or bytes_1[0] * 8u64 != bytes_all[0] {
        _c := nvme_close_ring(r)?
        return Ok(5i32)
    }

    // 4. Zero-materialization `u4` bit-packed streaming (2048 weights = 1024 B vs 8192 B u32 = exact 8x smaller)
    nibbles := [0u8; 2048]
    acts := [0u32; 2048]
    ref_dot := 0u64
    for i in 0..2048 {
        w := u8((i * 5 + 3) & 15)
        a := u32((i * 11 + 7) & 1023)
        nibbles[i] = w
        acts[i] = a
        ref_dot = ref_dot + u64(w) * u64(a)
    }
    _wu := nvme_write_u4_file(u4_path, nibbles[0..2048])?

    u4_bytes := [0u64; 1]
    got_dot := nvme_stream_dot_u4(r, u4_path, 2048u64, acts[0..2048], u4_bytes[0..1])?
    _cl := nvme_close_ring(r)?
    cold if got_dot != ref_dot {
        return Ok(6i32)
    }
    cold if u4_bytes[0] != 1024u64 or u4_bytes[0] * 8u64 != (2048u64 * 4u64) {
        return Ok(7i32)
    }

    Ok(0i32)
}

fn main() -> i32 {
    switch test_nvme_all() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
""".lstrip()
        nvme_zc = tmp / "std_nvme_e2e.zc"
        nvme_c = tmp / "std_nvme_e2e.c"
        nvme_zc.write_text(nvme_src, encoding="utf-8")
        nvme_modes = [("O3", None)]
        if has_ubasan:
            nvme_modes.append(("O1", "ubasan"))
        soa_tmp = tmp / "zc45_disk_soa.bin"
        u4_tmp = tmp / "zc45_u4_weights.bin"
        try:
            for opt_lvl, san in nvme_modes:
                tag = f"{opt_lvl}_{san or 'none'}"
                nbin = tmp / f"std_nvme_{tag}{exe_suf}"
                cmd = [str(nvme_zc), "-o", str(nbin), "--opt", opt_lvl]
                if san is None:
                    cmd.extend(["--emit-c", str(nvme_c)])
                else:
                    cmd.extend(["--sanitize", san])
                p_n = _run_zc(cmd)
                if p_n.returncode != 0:
                    raise AssertionError(f"[zc4.5:nvme-{tag}] compile failed:\n{p_n.stderr}")
                if san is None:
                    _assert_zero_adhoc_alloc(nvme_c)
                r_n = subprocess.run(
                    [str(nbin), str(soa_tmp), str(u4_tmp)],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                if r_n.returncode != 0:
                    raise AssertionError(
                        f"[zc4.5:nvme-{tag}] runtime failed rc={r_n.returncode}:\n{r_n.stdout}\n{r_n.stderr}"
                    )
        finally:
            for p_clean in (soa_tmp, u4_tmp):
                try:
                    p_clean.unlink()
                except FileNotFoundError:
                    pass

        # -----------------------------------------------------------------
        # 2c. ZC 4.5 `std/uma` end-to-end (`UmaBuffer` multi-engine RW,
        #     -EBUSY writer/close guards, SGL count, Farkas disjoint slices,
        #     `TripleBuf` wait-free swap, `SeqLock` 0-atomic-store snapshot)
        #     compiled under both `-O3` and `--sanitize ubasan`
        # -----------------------------------------------------------------
        uma_src = """
import "std/uma"

fn test_uma_all() -> i32 ! i32 {
    // 1. UmaBuffer: open, length & sealed check
    b := uma_open(16384u64, UMA_COHERENT_HW)?
    _sealed := uma_is_sealed(b)
    cold if uma_len(b) < 16384u64 {
        _c := uma_close(b)?
        return Ok(1i32)
    }

    // 2. Multi-engine simultaneous read: CPU + GPU + NPU
    _r1 := uma_acquire_read(b, ENGINE_CPU)?
    _r2 := uma_acquire_read(b, ENGINE_GPU)?
    _r3 := uma_acquire_read(b, ENGINE_NPU)?

    // Writer MUST be rejected with -EBUSY (-16) while readers are active
    wr_rc := switch uma_acquire_write(b, ENGINE_DMA) {
        Ok(_) => 0i32
        Err(e) => e
    }
    cold if wr_rc != -16i32 {
        return Ok(2i32)
    }

    // Close MUST be rejected with -EBUSY (-16) while readers are active
    cl_busy_rd := switch uma_close(b) {
        Ok(_) => 0i32
        Err(e) => e
    }
    cold if cl_busy_rd != -16i32 {
        return Ok(3i32)
    }

    _rr3 := uma_release_read(b, ENGINE_NPU)?
    _rr2 := uma_release_read(b, ENGINE_GPU)?
    _rr1 := uma_release_read(b, ENGINE_CPU)?

    // 3. Exclusive write + -EBUSY close guard + read/write byte verification
    _w1 := uma_acquire_write(b, ENGINE_GPU)?
    cl_busy_wr := switch uma_close(b) {
        Ok(_) => 0i32
        Err(e) => e
    }
    cold if cl_busy_wr != -16i32 {
        return Ok(4i32)
    }

    wbuf := [0u8; 64]
    for i in 0..64 {
        wbuf[i] = u8((i * 13 + 7) & 255)
    }
    wn := uma_write_bytes(b, 512u64, wbuf[0..64])?
    cold if wn != 64u64 {
        return Ok(5i32)
    }
    _rw1 := uma_release_write(b, ENGINE_GPU)?

    _rd := uma_acquire_read(b, ENGINE_CPU)?
    rbuf := [0u8; 64]
    rn := uma_read_bytes(b, 512u64, rbuf[0..64])?
    _rrd := uma_release_read(b, ENGINE_CPU)?
    cold if rn != 64u64 {
        return Ok(6i32)
    }
    for i in 0..64 {
        cold if rbuf[i] != wbuf[i] {
            _c := uma_close(b)?
            return Ok(7i32)
        }
    }

    // 4. DMA SGL segment count ([1000, 1000+8192) across 4096B pages -> 3 segments)
    sgl_n := uma_sgl_count(b, 1000u64, 8192u64, 4096u32)?
    cold if sgl_n != 3u32 {
        _c := uma_close(b)?
        return Ok(8i32)
    }

    // 5. Farkas disjoint-slice verification (disjoint accepted, overlap rejected)
    ok_offs := [0u64, 4096u64, 8192u64, 12288u64]
    ok_lens := [4096u64, 4096u64, 4096u64, 4096u64]
    bad_offs := [0u64, 4095u64]
    bad_lens := [4096u64, 4096u64]
    cold if !uma_verify_disjoint_slices(b, ok_offs[0..4], ok_lens[0..4]) {
        _c := uma_close(b)?
        return Ok(9i32)
    }
    cold if uma_verify_disjoint_slices(b, bad_offs[0..2], bad_lens[0..2]) {
        _c := uma_close(b)?
        return Ok(10i32)
    }

    // Clean close
    _cl := uma_close(b)?

    // 6. TripleBuf: wait-free publish + read_latest + close
    tb := tbuf_open(64u64)?
    f1 := [17u8; 64]
    f2 := [0u8; 64]
    for i in 0..64 {
        f2[i] = u8((i * 5 + 99) & 255)
    }
    _p1 := tbuf_publish(tb, f1[0..64])?
    _p2 := tbuf_publish(tb, f2[0..64])?
    tb_out := [0u8; 64]
    got_tb := tbuf_read_latest(tb, tb_out[0..64])?
    tbuf_close(tb)
    cold if got_tb != 64u64 {
        return Ok(11i32)
    }
    for i in 0..64 {
        cold if tb_out[i] != f2[i] {
            return Ok(12i32)
        }
    }

    // 7. SeqLock: wait-free 0-atomic-store consistent snapshot u64x4 + close
    sl := seqlock_open()?
    _sw := seqlock_write_u64x4(sl, 1001u64, 2002u64, 3003u64, 4004u64)?
    q4 := [0u64; 4]
    _sr := seqlock_read_u64x4(sl, q4[0..4])?
    seqlock_close(sl)
    cold if q4[0] != 1001u64 or q4[1] != 2002u64 or q4[2] != 3003u64 or q4[3] != 4004u64 {
        return Ok(13i32)
    }

    Ok(0i32)
}

fn main() -> i32 {
    switch test_uma_all() {
        Ok(rc) => rc
        Err(_) => 99i32
    }
}
""".lstrip()
        uma_zc = tmp / "std_uma_e2e.zc"
        uma_c = tmp / "std_uma_e2e.c"
        uma_zc.write_text(uma_src, encoding="utf-8")
        uma_modes = [("O3", None)]
        if has_ubasan:
            uma_modes.append(("O1", "ubasan"))
        for opt_lvl, san in uma_modes:
            tag = f"{opt_lvl}_{san or 'none'}"
            ubin = tmp / f"std_uma_{tag}{exe_suf}"
            cmd = [str(uma_zc), "-o", str(ubin), "--opt", opt_lvl]
            if san is None:
                cmd.extend(["--emit-c", str(uma_c)])
            else:
                cmd.extend(["--sanitize", san])
            p_u = _run_zc(cmd)
            if p_u.returncode != 0:
                raise AssertionError(f"[zc4.5:uma-{tag}] compile failed:\n{p_u.stderr}")
            if san is None:
                _assert_zero_adhoc_alloc(uma_c)
            r_u = subprocess.run(
                [str(ubin)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            if r_u.returncode != 0:
                raise AssertionError(
                    f"[zc4.5:uma-{tag}] runtime failed rc={r_u.returncode}:\n{r_u.stdout}\n{r_u.stderr}"
                )

    # -----------------------------------------------------------------
    # 3. `bin/zc fmt --check stdlib/std/{vmem,nvme,uma}.zc`
    # -----------------------------------------------------------------
    for std_rel in ("vmem.zc", "nvme.zc", "uma.zc"):
        std_file = REPO_ROOT / "stdlib" / "std" / std_rel
        p_vfmt = _run_zc(["fmt", "--check", str(std_file)], cwd=REPO_ROOT)
        if p_vfmt.returncode != 0:
            raise AssertionError(
                f"[zc4.0:fmt] `zc fmt --check stdlib/std/{std_rel}` failed:\n{p_vfmt.stdout}\n{p_vfmt.stderr}"
            )

    print(
        "  PASS ZC 4.0/4.5 E2E suite (`std/vmem` VmemVec+FlatTape+SwissMap+CsrGraph -O3+UBSan/ASan, "
        "`std/nvme` NvmeRing+disk_soa+u4_stream -O3+UBSan/ASan, "
        "`std/uma` UmaBuffer+TripleBuf+SeqLock -O3+UBSan/ASan, "
        "`#line` -g/--debug-lines, `ZC_RESTRICT` + `E2012`, `--print-cc-cmd` zig/target/compcert, "
        "`zc fmt --check stdlib/std/{vmem,nvme,uma}.zc`)"
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="ZcLang End-to-End Verification Suite")
    parser.add_argument(
        "--mode",
        choices=("all", "o3", "sanitizers", "analysis", "negative"),
        default="all",
        help="Verification subset to execute (default: all)",
    )
    ns = parser.parse_args(list(argv) if argv is not None else None)

    if ns.mode in ("all", "o3"):
        run_o3_mode()
        run_briques_8_to_11_tests()
        run_production_dx_polish_tests()
        run_six_fixes_regression_tests()
        run_buildsys_e2e_tests()
        test_zc_3_0_features()
        test_zc_4_0_features()
    if ns.mode in ("all", "sanitizers"):
        run_sanitizers_mode()
    if ns.mode in ("all", "analysis"):
        run_analysis_mode()
    if ns.mode in ("all", "negative"):
        run_negative_mode()

    print(f"test_zclang_e2e (--mode {ns.mode}): ALL PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
