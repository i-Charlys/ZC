#!/usr/bin/env python3
"""Comprehensive verification suite for ZC AI Revolution #2:
Zero-Malloc `u4` Quantized Transformer / MoE Inference Engine +
Copy-on-Write Forkable Paged KV-Cache + Lean 4.36.0 Formal Proofs.

Stdlib-only Python 3 (zero float decisions). Covers:
  1. Lean 4.36.0 pure Core verification (0 imports, 0 warnings, 0 sorry, standard axioms only) on:
       - lean4/ZcvidAiInferCert.lean (all 5 core theorems + inverse bijection)
  2. Static zero-malloc / zero-<stdlib.h> / zero-POSIX audit on:
       - csrc/zcvid_ai_infer.h
       - csrc/test_ai_infer.c
     plus zero-`mut` audit on stdlib/std/ai_infer.zc.
  3. Strict ISO C11 verification & real hardware benchmarks:
       - `-std=c11 -O3 -march=native -Wall -Wextra -Werror -Wpedantic -UNDEBUG` (+ `--bench`)
       - `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` (base SIMD)
       - `-std=c11 -O3 -DZC_AI_FORCE_SCALAR -Wall -Wextra -Werror -Wpedantic -UNDEBUG` (pure scalar)
       - `-std=c11 -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all -Wall -Wextra -Werror -Wpedantic -UNDEBUG`
  4. Canonical ZC syntax (`--strict-syntax`, `zc fmt --check`) and native E2E execution
     of `stdlib/std/ai_infer.zc`.
"""

from __future__ import annotations

import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
STDLIB_DIR = REPO_ROOT / "stdlib" / "std"
ZC_BIN = REPO_ROOT / "bin" / "zc"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", " ", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", " ", out)
    return out


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_cc() -> str:
    for cand in ("gcc", "clang", "cc"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C11 compiler found on PATH")


def find_lean4() -> str:
    env_lean = os.environ.get("LEAN4_BIN") or os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    elan_cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if elan_cand.is_file():
        return str(elan_cand)
    elan_win = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if elan_win.is_file():
        return str(elan_win)
    path_lean = shutil.which("lean")
    if path_lean:
        return path_lean
    raise RuntimeError("Lean 4.36.0 executable not found")


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, cwd=str(REPO_ROOT))
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        filtered = [
            ln for ln in proc.stderr.splitlines()
            if ln.strip() and "mavx10.1" not in ln
        ]
        if filtered:
            raise AssertionError(f"[{label}] unexpected stderr:\n" + "\n".join(filtered))
    return proc.stdout


# ============================================================================
# Suite 1: Lean 4.36.0 Pure Core Verification (`lean4/ZcvidAiInferCert.lean`)
# ============================================================================

def suite_1_lean4_ai_infer_cert() -> dict[str, set[str]]:
    lean = find_lean4()
    fpath = LEAN_DIR / "ZcvidAiInferCert.lean"
    assert fpath.is_file(), f"Missing Lean module: {fpath}"

    raw_src = fpath.read_text(encoding="utf-8")
    code_src = strip_lean_comments(raw_src)
    assert not re.search(r"^\s*import\s+", code_src, re.MULTILINE), (
        "ZcvidAiInferCert.lean must be standalone pure Lean 4 Core (no imports)"
    )
    assert not re.search(r"\bsorry\b", code_src), "ZcvidAiInferCert.lean contains 'sorry'"

    out = run_checked([lean, str(fpath)], "lean4:ZcvidAiInferCert.lean", require_empty_stderr=True)
    assert "warning:" not in out.lower(), f"Lean emitted warnings:\n{out}"
    assert "sorryAx" not in out, f"Lean depends on sorryAx:\n{out}"

    required_thms = [
        "ZcvidAiInferCert.u4_pack_unpack_roundtrip",
        "ZcvidAiInferCert.u4_unpack_pack_roundtrip",
        "ZcvidAiInferCert.u4_nibble_in_range",
        "ZcvidAiInferCert.kv_fork_cow_isolation",
        "ZcvidAiInferCert.kv_refcnt_conservation",
        "ZcvidAiInferCert.moe_topk_distinct_and_bounded",
    ]

    axiom_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_axiom_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    thm_axioms: dict[str, set[str]] = {}

    for line in out.splitlines():
        line_s = line.strip()
        if not line_s:
            continue
        m1 = axiom_re.match(line_s)
        m2 = no_axiom_re.match(line_s)
        if m1:
            thm = m1.group(1)
            axioms = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            assert not bad, f"{thm} uses disallowed axioms: {bad}"
            thm_axioms[thm] = axioms
        elif m2:
            thm_axioms[m2.group(1)] = set()
        else:
            raise AssertionError(f"Unexpected Lean output: {line_s}")

    for req in required_thms:
        assert req in thm_axioms, f"Missing required audited theorem `{req}`"

    all_used = sorted({ax for s in thm_axioms.values() for ax in s})
    print(
        f"[PASS] Lean 4.36.0 ZcvidAiInferCert.lean: {len(thm_axioms)} audited theorems, "
        f"0 warnings, 0 sorry, axioms={all_used}"
    )
    return thm_axioms


# ============================================================================
# Suite 2: Static Zero-Malloc / Zero-<stdlib.h> / Zero-POSIX / Zero-`mut` Audit
# ============================================================================

def suite_2_static_audit() -> None:
    banned_alloc = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
    }
    banned_headers = (
        r"<\s*stdlib\.h\s*>",
        r"<\s*math\.h\s*>",
        r"<\s*unistd\.h\s*>",
        r"<\s*fcntl\.h\s*>",
        r"<\s*dlfcn\.h\s*>",
        r"<\s*sys/[^>]+>",
    )

    for fname in ("zcvid_ai_infer.h", "test_ai_infer.c"):
        fpath = CSRC_DIR / fname
        assert fpath.is_file(), f"Missing C11 file: {fpath}"
        code = strip_c_comments_and_strings(fpath.read_text(encoding="utf-8"))
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))
        bad_toks = sorted(banned_alloc & tokens)
        assert not bad_toks, f"{fname} contains banned allocator tokens: {bad_toks}"
        for hpat in banned_headers:
            assert not re.search(rf"#\s*include\s*{hpat}", code), (
                f"{fname} includes banned header matching {hpat}"
            )
        print(f"[PASS] Static C11 audit {fname}: 0 malloc, 0 <stdlib.h>, 0 <math.h>, 0 POSIX headers")

    ai_zc = STDLIB_DIR / "ai_infer.zc"
    assert ai_zc.is_file(), f"Missing {ai_zc}"
    zc_code = strip_c_comments_and_strings(ai_zc.read_text(encoding="utf-8"))
    assert not re.search(r"\bmut\b", zc_code), "stdlib/std/ai_infer.zc must be zero-mut"
    print("[PASS] Static ZC audit stdlib/std/ai_infer.zc: zero `mut` keyword")


# ============================================================================
# Suite 3: Strict ISO C11 Tests, Scalar Fallback, UBSan+ASan & Real Benchmarks
# ============================================================================

def suite_3_c11_tests_and_benchmarks() -> list[str]:
    cc = find_cc()
    test_src = CSRC_DIR / "test_ai_infer.c"
    assert test_src.is_file(), f"Missing {test_src}"

    pthread_flag = [] if platform.system() == "Windows" else ["-lpthread"]
    bench_lines: list[str] = []

    with tempfile.TemporaryDirectory(prefix="zc_ai_u4_") as tmpdir:
        tmp = Path(tmpdir)
        bin_native = tmp / "test_ai_native"
        bin_base = tmp / "test_ai_base"
        bin_scalar = tmp / "test_ai_scalar"
        bin_san = tmp / "test_ai_san"

        # 1. Native SIMD (-O3 -march=native) + real hardware benchmarks
        native_flags = ["-march=native"] if platform.system() != "Darwin" else []
        run_checked(
            [
                cc, "-std=c11", "-O3", *native_flags,
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", str(test_src), *pthread_flag, "-o", str(bin_native),
            ],
            "compile:O3+native",
            require_empty_stderr=True,
        )
        out_native = run_checked([str(bin_native), "--bench"], "run:O3+native+bench", require_empty_stderr=True)
        assert "ALL ZC AI Revolution #2 u4 Transformer, MoE & CoW KV-Cache C11 tests PASSED." in out_native
        for tag in ("[BENCH 1]", "[BENCH 2]", "[BENCH 3]", "[BENCH 4a]", "[BENCH 4b]"):
            matches = [ln.strip() for ln in out_native.splitlines() if tag in ln]
            assert matches, f"Missing benchmark output line for {tag}"
            bench_lines.append(matches[0])

        # 2. Base SIMD (-O3 without -march=native)
        run_checked(
            [
                cc, "-std=c11", "-O3",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", str(test_src), *pthread_flag, "-o", str(bin_base),
            ],
            "compile:O3+base",
            require_empty_stderr=True,
        )
        out_base = run_checked([str(bin_base)], "run:O3+base", require_empty_stderr=True)
        assert "ALL ZC AI Revolution #2 u4 Transformer, MoE & CoW KV-Cache C11 tests PASSED." in out_base

        # 3. Pure Scalar Fallback (-DZC_AI_FORCE_SCALAR)
        run_checked(
            [
                cc, "-std=c11", "-O3", "-DZC_AI_FORCE_SCALAR",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", str(test_src), *pthread_flag, "-o", str(bin_scalar),
            ],
            "compile:O3+scalar",
            require_empty_stderr=True,
        )
        out_scalar = run_checked([str(bin_scalar)], "run:O3+scalar", require_empty_stderr=True)
        assert "ALL ZC AI Revolution #2 u4 Transformer, MoE & CoW KV-Cache C11 tests PASSED." in out_scalar

        # 4. UBSan + ASan
        run_checked(
            [
                cc, "-std=c11", "-O1", "-g",
                "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", str(test_src), *pthread_flag, "-o", str(bin_san),
            ],
            "compile:UBSan+ASan",
            require_empty_stderr=True,
        )
        out_san = run_checked([str(bin_san)], "run:UBSan+ASan", require_empty_stderr=True)
        assert "ALL ZC AI Revolution #2 u4 Transformer, MoE & CoW KV-Cache C11 tests PASSED." in out_san

    print("[PASS] C11 -O3 -march=native, base SIMD, -DZC_AI_FORCE_SCALAR & UBSan+ASan ALL PASSED")
    for bl in bench_lines:
        print(f"       {bl}")
    return bench_lines


# ============================================================================
# Suite 4: stdlib/std/ai_infer.zc Canonical Syntax, Formatter, and Native E2E
# ============================================================================

def suite_4_stdlib_ai_infer_zc() -> None:
    ai_zc = STDLIB_DIR / "ai_infer.zc"
    assert ai_zc.is_file(), f"Missing {ai_zc}"
    assert ZC_BIN.is_file(), f"Missing ZC compiler binary {ZC_BIN}"

    run_checked(
        [str(ZC_BIN), "--strict-syntax", "--check-only", "--emit-lib", str(ai_zc)],
        "zc:strict-syntax:ai_infer.zc",
        require_empty_stderr=True,
    )
    run_checked(
        [str(ZC_BIN), "fmt", "--check", str(ai_zc)],
        "zc:fmt:ai_infer.zc",
        require_empty_stderr=True,
    )

    e2e_src = """import "std/ai_infer"

fn run_ai_e2e() -> i32 ! i32 {
    // 1. u4 nibble pack/unpack bijection
    packed := ai_u4_pack_pair(5u8, 13u8)
    if ai_u4_unpack_lo(packed) != 5u8 => return Ok(1i32)
    if ai_u4_unpack_hi(packed) != 13u8 => return Ok(2i32)

    // 2. u4 row quantization + GEMV (1x32)
    w_src := [1.0f32; 32]
    x_vec := [2.0f32; 32]
    w_q4 := [0u8; 16]
    w_sc := [0.0f32; 1]
    w_zp := [0.0f32; 1]
    y_out := [0.0f32; 1]
    ai_u4_quantize_row(w_src, w_q4, w_sc, w_zp)
    ai_u4_gemv(w_q4, w_sc, w_zp, x_vec, y_out, 1u32, 32u32)
    if y_out[0] < 63.0f32 || y_out[0] > 65.0f32 => return Ok(3i32)

    // 3. MoE Top-2 expert routing
    logits := [-1.0f32, 0.5f32, 4.0f32, 2.5f32, 0.0f32, -2.0f32, 1.0f32, 0.2f32]
    route := ai_moe_top2_route(logits) ?
    if route.expert0 != 2u32 || route.expert1 != 3u32 => return Ok(4i32)
    if ai_argmax(logits) != 2u32 => return Ok(5i32)

    // 4. CoW Forkable Paged KV-Cache + Paged GQA attention
    kv_backing := [0u8; 16384]
    pool := zeroed[ZcKvPool]()
    _ := ai_kv_pool_init(pool, 8u32, 8u32, kv_backing) ?
    seq_a := zeroed[ZcKvSeq]()
    seq_b := zeroed[ZcKvSeq]()
    ai_kv_seq_init(seq_a)
    ai_kv_seq_init(seq_b)

    k_tok := [1.0f32; 8]
    v_tok := [3.0f32; 8]
    _ := ai_kv_append(pool, seq_a, k_tok, v_tok) ?
    _ := ai_kv_fork(pool, seq_a, seq_b) ?
    if ai_kv_seq_refcnt(pool, seq_a, 0u32) != 2u32 => return Ok(6i32)
    if ai_kv_pool_used_pages(pool) != 1u32 => return Ok(7i32)

    // Divergent append on seq_b triggers CoW on page 0 -> 2 physical pages used
    q_vec := [1.0f32; 16]
    attn_out := [0.0f32; 16]
    _ := ai_gqa_attention_step(pool, seq_b, q_vec, k_tok, v_tok, attn_out, 2u32, 1u32, 8u32) ?
    if ai_kv_pool_used_pages(pool) != 2u32 => return Ok(8i32)
    if ai_kv_seq_token_len(seq_a) != 1u32 => return Ok(9i32)
    if ai_kv_seq_token_len(seq_b) != 2u32 => return Ok(10i32)
    if attn_out[0] < 2.9f32 || attn_out[0] > 3.1f32 => return Ok(11i32)

    // Release both -> exact 0-page conservation
    _ := ai_kv_release(pool, seq_a) ?
    _ := ai_kv_release(pool, seq_b) ?
    if ai_kv_pool_used_pages(pool) != 0u32 => return Ok(12i32)

    Ok(0i32)
}

pub fn main() -> i32 {
    switch run_ai_e2e() {
        Ok(rc) => rc,
        Err(e) => e,
    }
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_ai_e2e_") as tmpdir:
        tmp = Path(tmpdir)
        prog_zc = tmp / "ai_e2e.zc"
        prog_bin = tmp / "ai_e2e"
        prog_zc.write_text(e2e_src, encoding="utf-8")
        run_checked(
            [str(ZC_BIN), "--strict-syntax", "--opt", "O3", str(prog_zc), "-o", str(prog_bin)],
            "zc:compile:ai_e2e",
        )
        run_checked([str(prog_bin)], "zc:run:ai_e2e")
    print("[PASS] stdlib/std/ai_infer.zc: --strict-syntax, zc fmt --check, and native E2E execution")


def main() -> int:
    suite_1_lean4_ai_infer_cert()
    suite_2_static_audit()
    suite_3_c11_tests_and_benchmarks()
    suite_4_stdlib_ai_infer_zc()
    print("\nALL ZC AI Revolution #2 u4 Inference, MoE, CoW KV-Cache & Lean 4.36.0 suites PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
