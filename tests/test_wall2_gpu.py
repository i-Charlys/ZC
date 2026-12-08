#!/usr/bin/env python3
"""Wall 2 Verification Suite: Multi-GPU / Multi-CPU Runtime, Kernel Emitter & Lean 4 Certs.

Pure Python stdlib-only verification script (zero floats in decisions):
  1. Lean 4.36.0 pure Core check on `lean4/ZcvidMultiGpuCert.lean`
     (0 warnings, 0 sorry/sorryAx, axioms subset of {propext, Classical.choice, Quot.sound})
  2. Static 0-malloc / 0-<stdlib.h> audit on `csrc/zcvid_gpu_runtime.h` and
     0-float / stdlib-only audit on `zclang/codegen_gpu.py`
  3. Strict ISO C11 `-O3 -Wall -Wextra -Werror -Wpedantic`, UBSan+ASan `-Wpedantic`,
     and `-DZC_GPU_DISABLE_DLOPEN` runs of `csrc/test_gpu_runtime.c`
  4. Portable OpenCL C / Apple Metal MSL / WGSL emitter verification + E5105/E5106 gates +
     C11 embedded kernel literal compilation check
  5. `stdlib/std/gpu.zc` canonical `zc fmt --check`, `--strict-syntax`, and native E2E run
"""

from __future__ import annotations

import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import List, Set

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    CallExpr,
    CastExpr,
    ExprStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    ParForStmt,
    ParReduceExpr,
    PrimType,
    RawBlockExpr,
    TernaryExpr,
)
from zclang.codegen_gpu import (
    GPU_DIALECTS,
    GPU_REDUCE_BLOCK_SIZE,
    GPU_SRAM_BUDGET_BYTES,
    GpuCodegenError,
    GpuParam,
    check_gpu_sram_budget,
    emit_c11_embedded_kernels,
    emit_gpu_kernels,
)
from zclang.errors import SourceSpan

ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}


def _find_lean() -> str:
    home = pathlib.Path.home()
    cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if cand.exists():
        return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError("Lean 4.36.0 binary not found")


def _find_cc() -> str:
    for name in ("gcc", "clang", "cc"):
        found = shutil.which(name)
        if found:
            return found
    raise RuntimeError("No C11 compiler (gcc/clang/cc) found")


def _strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    text = re.sub(r"//[^\n]*", "", text)
    return text


def _check_balanced_delimiters(src: str, label: str) -> None:
    stack: List[str] = []
    pairs = {")": "(", "]": "[", "}": "{"}
    in_str = False
    esc = False
    for ch in src:
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
        elif ch in "([{":
            stack.append(ch)
        elif ch in ")]}":
            if not stack or stack[-1] != pairs[ch]:
                raise AssertionError(f"{label}: unbalanced delimiter {ch!r}")
            stack.pop()
    if stack:
        raise AssertionError(f"{label}: unclosed delimiters {stack!r}")


def test_lean4_proofs() -> None:
    lean_bin = _find_lean()
    lean_file = REPO_ROOT / "lean4" / "ZcvidMultiGpuCert.lean"
    assert lean_file.exists(), f"missing {lean_file}"

    src = lean_file.read_text(encoding="utf-8")
    src_no_comments = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src_no_comments = re.sub(r"--[^\n]*", "", src_no_comments)
    assert "import Mathlib" not in src_no_comments, "ZcvidMultiGpuCert.lean must NOT import Mathlib"
    assert "native_decide" not in src_no_comments, "ZcvidMultiGpuCert.lean must NOT use native_decide"
    assert re.search(r"\bsorry\b", src_no_comments) is None, "ZcvidMultiGpuCert.lean must NOT use sorry"

    proc = subprocess.run([lean_bin, str(lean_file)], capture_output=True, text=True)
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    assert proc.returncode == 0, f"Lean 4 failed:\n{combined}"
    assert "warning:" not in combined.lower(), f"Lean 4 emitted warnings:\n{combined}"
    assert "sorryAx" not in combined, f"Lean 4 depends on sorryAx:\n{combined}"

    axiom_lines = [
        line.strip()
        for line in combined.splitlines()
        if "depends on axioms:" in line
    ]
    assert len(axiom_lines) >= 14, f"expected >= 14 audited theorems, got {len(axiom_lines)}"
    for line in axiom_lines:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        assert m is not None, f"unparseable axiom line: {line}"
        raw = [a.strip() for a in m.group(1).split(",") if a.strip()]
        bad = [a for a in raw if a not in ALLOWED_AXIOMS]
        assert not bad, f"forbidden axioms {bad} in: {line}"

    print(f"[PASS] Lean 4.36.0 ZcvidMultiGpuCert.lean ({len(axiom_lines)} theorems, 0 warnings, 0 sorry)")


def test_static_audits() -> None:
    rt_hdr = REPO_ROOT / "csrc" / "zcvid_gpu_runtime.h"
    raw_c = rt_hdr.read_text(encoding="utf-8")
    code_c = _strip_c_comments(raw_c)

    assert "<stdlib.h>" not in code_c, "zcvid_gpu_runtime.h must NOT include <stdlib.h>"
    for forbidden in ("malloc(", "calloc(", "realloc(", "free("):
        assert forbidden not in code_c, f"zcvid_gpu_runtime.h contains forbidden `{forbidden}`"
    assert "zc_dma_os_page_size()" in code_c, "must query dynamic OS page size"
    assert "<dlfcn.h>" in code_c and "<windows.h>" in code_c, "must guard POSIX dlfcn vs Win32"
    assert "return -EBUSY;" in code_c, "must enforce IN_FLIGHT -EBUSY guard"

    cg_py = REPO_ROOT / "zclang" / "codegen_gpu.py"
    raw_py = cg_py.read_text(encoding="utf-8")
    assert "float(" not in raw_py, "codegen_gpu.py must not use Python float() in decisions"
    assert "numpy" not in raw_py, "codegen_gpu.py must be stdlib-only"

    print("[PASS] Static audits (0 malloc, 0 <stdlib.h>, 0 float() in codegen_gpu.py)")


def test_c11_runtime_suite() -> None:
    cc = _find_cc()
    test_c = REPO_ROOT / "csrc" / "test_gpu_runtime.c"
    csrc_dir = REPO_ROOT / "csrc"

    with tempfile.TemporaryDirectory(prefix="zc_wall2_c11_") as td:
        td_path = pathlib.Path(td)

        # 1. Strict ISO C11 -O3 -Wall -Wextra -Werror -Wpedantic
        bin_o3 = td_path / "test_gpu_o3"
        cmd_o3 = [
            cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            "-UNDEBUG", f"-I{csrc_dir}", str(test_c), "-pthread", "-o", str(bin_o3),
        ]
        r = subprocess.run(cmd_o3, capture_output=True, text=True)
        assert r.returncode == 0, f"C11 -O3 compile failed:\n{r.stderr}"
        r_run = subprocess.run([str(bin_o3)], capture_output=True, text=True)
        assert r_run.returncode == 0, f"C11 -O3 run failed:\n{r_run.stdout}\n{r_run.stderr}"
        assert "ALL ZC WALL 2 GPU RUNTIME TESTS PASSED." in r_run.stdout

        # 2. Strict UBSan + ASan + -Wpedantic
        bin_san = td_path / "test_gpu_san"
        cmd_san = [
            cc, "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
            "-UNDEBUG", f"-I{csrc_dir}", str(test_c), "-pthread", "-o", str(bin_san),
        ]
        r2 = subprocess.run(cmd_san, capture_output=True, text=True)
        assert r2.returncode == 0, f"UBSan+ASan compile failed:\n{r2.stderr}"
        r2_run = subprocess.run([str(bin_san)], capture_output=True, text=True)
        assert r2_run.returncode == 0, f"UBSan+ASan run failed:\n{r2_run.stdout}\n{r2_run.stderr}"
        assert "ALL ZC WALL 2 GPU RUNTIME TESTS PASSED." in r2_run.stdout

        # 3. No-dlopen fallback portability build
        bin_nodl = td_path / "test_gpu_nodl"
        cmd_nodl = [
            cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
            "-DZC_GPU_DISABLE_DLOPEN", "-UNDEBUG",
            f"-I{csrc_dir}", str(test_c), "-pthread", "-o", str(bin_nodl),
        ]
        r3 = subprocess.run(cmd_nodl, capture_output=True, text=True)
        assert r3.returncode == 0, f"No-dlopen compile failed:\n{r3.stderr}"
        r3_run = subprocess.run([str(bin_nodl)], capture_output=True, text=True)
        assert r3_run.returncode == 0, f"No-dlopen run failed:\n{r3_run.stdout}\n{r3_run.stderr}"

    print("[PASS] C11 runtime suite (-O3, UBSan+ASan -Wpedantic, no-dlopen fallback)")


def test_codegen_gpu_emitter() -> None:
    sp = SourceSpan("<wall2_test>", 1, 1, 1, 1)

    # 1. Stencil ParForStmt across OpenCL C, Apple Metal MSL, and WGSL
    stencil = ParForStmt(
        var="i",
        start=LitExpr("int", 1, "i64", sp),
        end=IdentExpr("n", sp),
        body=Block(
            stmts=(
                LetStmt(
                    attrs=(),
                    bind=IdentBind(None, False, "center", sp),
                    type_expr=PrimType("f32", sp),
                    init=BinExpr("*", LitExpr("float", "0.5", "f32", sp), IndexExpr(IdentExpr("a", sp), IdentExpr("i", sp), sp), sp),
                    span=sp,
                ),
                AssignStmt(
                    target=IndexExpr(IdentExpr("out", sp), IdentExpr("i", sp), sp),
                    value=BinExpr(
                        "+",
                        BinExpr(
                            "+",
                            BinExpr("*", LitExpr("float", "0.25", "f32", sp), IndexExpr(IdentExpr("a", sp), BinExpr("-", IdentExpr("i", sp), LitExpr("int", 1, "i64", sp), sp), sp), sp),
                            IdentExpr("center", sp),
                            sp,
                        ),
                        BinExpr("*", LitExpr("float", "0.25", "f32", sp), IndexExpr(IdentExpr("a", sp), BinExpr("+", IdentExpr("i", sp), LitExpr("int", 1, "i64", sp), sp), sp), sp),
                        sp,
                    ),
                    span=sp,
                ),
            ),
            tail_expr=None,
            span=sp,
        ),
        span=sp,
    )
    b_for = emit_gpu_kernels(
        stencil,
        "all",
        "zc_stencil1d",
        [GpuParam("a", "f32", True, False), GpuParam("out", "f32", True, True)],
        workgroup_size=256,
        halo=1,
    )
    assert set(b_for.sources.keys()) == set(GPU_DIALECTS)
    assert b_for.sram_stride % 2 == 1, "SRAM stride must be odd for 32-bank conflict freedom"
    assert b_for.workgroup_size == 256
    assert b_for.halo == 1
    assert "#pragma OPENCL FP_CONTRACT OFF" in b_for.sources["opencl"]
    assert "__local float zc_tile_sram[" in b_for.sources["opencl"]
    assert "#pragma clang fp contract(off)" in b_for.sources["msl"]
    assert "threadgroup float zc_tile_sram[" in b_for.sources["msl"]
    assert "[[thread_position_in_grid]]" in b_for.sources["msl"]
    assert "@compute @workgroup_size(256u, 1u, 1u)" in b_for.sources["wgsl"]
    assert "var<workgroup> zc_tile_sram: array<f32," in b_for.sources["wgsl"]
    for lang, src in b_for.sources.items():
        _check_balanced_delimiters(src, f"stencil/{lang}")

    # 2. Bit-exact B=256 ParReduceExpr across OpenCL C, Metal MSL, WGSL
    dot_red = ParReduceExpr(
        op="+",
        var="i",
        start=LitExpr("int", 0, "i64", sp),
        end=IdentExpr("n", sp),
        body=Block(
            stmts=(),
            tail_expr=BinExpr(
                "*",
                IndexExpr(IdentExpr("a", sp), IdentExpr("i", sp), sp),
                IndexExpr(IdentExpr("b", sp), IdentExpr("i", sp), sp),
                sp,
            ),
            span=sp,
        ),
        span=sp,
    )
    b_red = emit_gpu_kernels(
        dot_red,
        "all",
        "zc_dot_f32",
        [GpuParam("a", "f32", True), GpuParam("b", "f32", True)],
        reduce_type="f32",
    )
    assert b_red.workgroup_size == GPU_REDUCE_BLOCK_SIZE
    assert b_red.sram_stride % 2 == 1
    assert b_red.sources["opencl"].count("barrier(CLK_LOCAL_MEM_FENCE);") == 3
    assert b_red.sources["msl"].count("threadgroup_barrier(mem_flags::mem_threadgroup);") == 3
    assert b_red.sources["wgsl"].count("workgroupBarrier();") == 3
    assert "ZC_SRAM_PAD(" in b_red.sources["opencl"]
    assert "zc_sram_pad(" in b_red.sources["msl"]
    assert "zc_sram_pad(" in b_red.sources["wgsl"]
    for lang, src in b_red.sources.items():
        _check_balanced_delimiters(src, f"dot_f32/{lang}")

    # 3. Verify embedded C11 string literals compile cleanly under strict ISO C11
    c11_embed = emit_c11_embedded_kernels(b_red)
    cc = _find_cc()
    with tempfile.TemporaryDirectory(prefix="zc_wall2_embed_") as td:
        c_file = pathlib.Path(td) / "embed_check.c"
        obj_file = pathlib.Path(td) / "embed_check.o"
        c_file.write_text(
            "#include <stddef.h>\n"
            + c11_embed
            + "size_t zc_embed_check(void) {\n"
            + "    return sizeof(zc_gpu_src_zc_dot_f32_opencl) +\n"
            + "           sizeof(zc_gpu_src_zc_dot_f32_msl) +\n"
            + "           sizeof(zc_gpu_src_zc_dot_f32_wgsl);\n"
            + "}\n",
            encoding="utf-8",
        )
        rc = subprocess.run(
            [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-c", str(c_file), "-o", str(obj_file)],
            capture_output=True,
            text=True,
        )
        assert rc.returncode == 0, f"Embedded C11 kernel literals failed to compile:\n{rc.stderr}"

    # 4. E5106: f64 on WGSL/MSL rejected strictly (no silent truncation), OpenCL f64 passes
    for bad_lang in ("wgsl", "msl"):
        try:
            emit_gpu_kernels(
                dot_red,
                (bad_lang,),
                "zc_dot_f64_bad",
                [GpuParam("a", "f64", True), GpuParam("b", "f64", True)],
                reduce_type="f64",
                strict_f64=True,
            )
            raise AssertionError(f"expected E5106 for f64 on {bad_lang}")
        except GpuCodegenError as exc:
            assert exc.code == "E5106", f"expected E5106, got {exc.code}"

    b_f64 = emit_gpu_kernels(
        dot_red,
        "all",
        "zc_dot_f64_ok",
        [GpuParam("a", "f64", True), GpuParam("b", "f64", True)],
        reduce_type="f64",
        strict_f64=False,
    )
    assert list(b_f64.sources.keys()) == ["opencl"]
    assert "#pragma OPENCL EXTENSION cl_khr_fp64 : enable" in b_f64.sources["opencl"]
    assert len(b_f64.warnings) == 2

    # 5. E5106: SRAM budget overflow check
    fits_ok, req_ok, bud_wgsl = check_gpu_sram_budget(256, 4, "wgsl", halo=0)
    assert fits_ok and req_ok <= bud_wgsl and bud_wgsl == GPU_SRAM_BUDGET_BYTES["wgsl"]
    fits_bad, req_bad, _ = check_gpu_sram_budget(1024, 8, "wgsl", halo=1536)
    assert not fits_bad and req_bad > bud_wgsl
    try:
        emit_gpu_kernels(
            stencil,
            ("wgsl",),
            "zc_sram_overflow",
            [GpuParam("a", "i64", True), GpuParam("out", "i64", True, True)],
            workgroup_size=1024,
            halo=1536,
        )
        raise AssertionError("expected E5106 on SRAM budget overflow")
    except GpuCodegenError as exc:
        assert exc.code == "E5106"

    # 6. E5105: Non-GPU-safe calls, outer scalar mutation, and raw blocks rejected
    bad_call = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "i64", sp),
        end=IdentExpr("n", sp),
        body=Block(
            stmts=(ExprStmt(CallExpr(IdentExpr("printf", sp), (), sp), sp),),
            tail_expr=None,
            span=sp,
        ),
        span=sp,
    )
    try:
        emit_gpu_kernels(bad_call, ("opencl",), "zc_bad_call")
        raise AssertionError("expected E5105 for printf call")
    except GpuCodegenError as exc:
        assert exc.code == "E5105"

    bad_scalar_mut = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "i64", sp),
        end=IdentExpr("n", sp),
        body=Block(
            stmts=(AssignStmt(IdentExpr("outer_acc", sp), LitExpr("int", 1, "i64", sp), sp, op="+"),),
            tail_expr=None,
            span=sp,
        ),
        span=sp,
    )
    try:
        emit_gpu_kernels(bad_scalar_mut, ("opencl",), "zc_bad_mut")
        raise AssertionError("expected E5105 for outer scalar mutation")
    except GpuCodegenError as exc:
        assert exc.code == "E5105"

    bad_raw = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "i64", sp),
        end=IdentExpr("n", sp),
        body=Block(
            stmts=(ExprStmt(RawBlockExpr(Block((), None, sp), sp), sp),),
            tail_expr=None,
            span=sp,
        ),
        span=sp,
    )
    try:
        emit_gpu_kernels(bad_raw, ("opencl",), "zc_bad_raw")
        raise AssertionError("expected E5105 for raw block")
    except GpuCodegenError as exc:
        assert exc.code == "E5105"

    # 7. Conditional / Ternary / Cast expression lowering sanity
    cond_for = ParForStmt(
        var="i",
        start=LitExpr("int", 0, "i64", sp),
        end=IdentExpr("n", sp),
        body=Block(
            stmts=(
                ExprStmt(
                    IfExpr(
                        cond=BinExpr(">", IndexExpr(IdentExpr("a", sp), IdentExpr("i", sp), sp), LitExpr("float", "0.0", "f32", sp), sp),
                        then_block=Block(
                            stmts=(
                                AssignStmt(
                                    IndexExpr(IdentExpr("out", sp), IdentExpr("i", sp), sp),
                                    TernaryExpr(
                                        BinExpr("<", IndexExpr(IdentExpr("a", sp), IdentExpr("i", sp), sp), LitExpr("float", "1.0", "f32", sp), sp),
                                        IndexExpr(IdentExpr("a", sp), IdentExpr("i", sp), sp),
                                        CastExpr(LitExpr("int", 1, "i32", sp), PrimType("f32", sp), sp),
                                        sp,
                                    ),
                                    sp,
                                ),
                            ),
                            tail_expr=None,
                            span=sp,
                        ),
                        else_branch=None,
                        span=sp,
                    ),
                    sp,
                ),
            ),
            tail_expr=None,
            span=sp,
        ),
        span=sp,
    )
    b_cond = emit_gpu_kernels(cond_for, "all", "zc_relu_clamp", [("a", "f32", True, False), ("out", "f32", True, True)])
    assert "select(" in b_cond.sources["wgsl"]
    for lang, src in b_cond.sources.items():
        _check_balanced_delimiters(src, f"relu/{lang}")

    print("[PASS] Portable GPU kernel emitter (OpenCL C, Metal MSL, WGSL + E5105/E5106 + C11 embed)")


def test_stdlib_gpu_zc() -> None:
    zc_bin = str(REPO_ROOT / "bin" / "zc")
    zclang_bin = str(REPO_ROOT / "bin" / "zclang")
    gpu_zc = REPO_ROOT / "stdlib" / "std" / "gpu.zc"
    assert gpu_zc.exists(), f"missing {gpu_zc}"

    # 1. Canonical formatting check
    r_fmt = subprocess.run([zc_bin, "fmt", "--check", str(gpu_zc)], capture_output=True, text=True)
    assert r_fmt.returncode == 0, f"zc fmt --check failed:\n{r_fmt.stdout}\n{r_fmt.stderr}"

    # 2. Strict syntax + native E2E compile and run
    with tempfile.TemporaryDirectory(prefix="zc_wall2_e2e_") as td:
        prog = pathlib.Path(td) / "wall2_gpu_e2e.zc"
        exe = pathlib.Path(td) / "wall2_gpu_e2e"
        prog.write_text(
            'import "std/gpu.zc"\n\n'
            "fn run_wall2() -> i32 ! i32 {\n"
            "    topo := zeroed[ZcGpuTopology]()\n"
            "    gpu_discover(topo)?\n"
            "    if gpu_sram_odd_stride(256u64) != 257u64 => return Err(1i32)\n"
            "    if (gpu_sram_padded_slots(256u64, 1u64) & 1u64) != 1u64 => return Err(2i32)\n"
            "    ws := [2u32, 3u32]\n"
            "    sim := zeroed[ZcGpuTopology]()\n"
            "    gpu_topology_simulated(sim, 2u32, ws, 1u32, GPU_MEM_UMA_COHERENT)?\n"
            "    plan := zeroed[ZcGpuShardPlan]()\n"
            "    gpu_plan_shards_1d(sim, GPU_EXEC_ALL, 0u32, 1i64, 999i64, 1i64, 0i64, 1000i64, 4u64, plan)?\n"
            "    if plan.shard_count != 3u32 => return Err(3i32)\n"
            "    gpu_validate_halo(plan, 0i64, 1000i64)?\n"
            "    f0 := zeroed[ZcGpuDyadicFrontierF64]()\n"
            "    f1 := zeroed[ZcGpuDyadicFrontierF64]()\n"
            "    fm := zeroed[ZcGpuDyadicFrontierF64]()\n"
            "    gpu_dyadic_init_f64(f0)\n"
            "    gpu_dyadic_init_f64(f1)\n"
            "    gpu_dyadic_push_f64(f0, GPU_RED_ADD, 1.25f64, 0u8, 1u64)\n"
            "    gpu_dyadic_push_f64(f1, GPU_RED_ADD, 2.75f64, 0u8, 2u64)\n"
            "    gpu_dyadic_merge_f64(fm, GPU_RED_ADD, f0, f1)\n"
            "    if gpu_dyadic_finalize_f64(fm, GPU_RED_ADD) != 4.0f64 => return Err(4i32)\n"
            "    Ok(0i32)\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    switch run_wall2() {\n"
            "        Ok(v) => v\n"
            "        Err(e) => e\n"
            "    }\n"
            "}\n",
            encoding="utf-8",
        )
        r_build = subprocess.run(
            [zclang_bin, "--strict-syntax", str(prog), "-o", str(exe)],
            capture_output=True,
            text=True,
        )
        assert r_build.returncode == 0, f"zclang --strict-syntax build failed:\n{r_build.stdout}\n{r_build.stderr}"
        r_run = subprocess.run([str(exe)], capture_output=True, text=True)
        assert r_run.returncode == 0, f"E2E std/gpu.zc run exited with {r_run.returncode}"

    print("[PASS] stdlib/std/gpu.zc (zc fmt --check + --strict-syntax + native E2E run)")


def main() -> int:
    test_lean4_proofs()
    test_static_audits()
    test_c11_runtime_suite()
    test_codegen_gpu_emitter()
    test_stdlib_gpu_zc()
    print("ALL WALL 2 GPU VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
