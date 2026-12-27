#!/usr/bin/env python3
"""Comprehensive verification suite for the CodSpeed xMas Top-50 harvest into ZC.

Covers all 5 high-ROI priorities:
  1. Strict zero-float & zero-`ast.Div` (`/`) AST audit across all new/updated modules.
  2. Priority 1A: Witness-validated `byte_load_opt` (`LoadLe`) in `codegen_c11.py` (4B `u32`
     & 8B `u64`, scrambled lane order, OOB trap intact) + `c_lift_passes.fold_c_byte_loads_le`.
  3. Priority 2: Anti-reward-hacking verifier (`opt_invariants.py`: Softmax supremum blind spot,
     LayerNorm +1000 shift invariance, all 6 `KernelDodge` failure modes, `gpu_autotune`,
     `backend_tournament.verify_tournament_invariants`, `self_superoptimizer.verify_superopt_guarded`).
  4. Priority 3: CPU-only CuTe layout algebra, 32-bank SRAM swizzle oracle, auto Split-K,
     1-CB command-buffer planner (`gpu_layout_oracle.py`, `codegen_gpu`, `codegen_spirv`, `gpu_autotune`).
  5. Priority 4: `scripts/zc_whittle.py` (anti-drift restart + real `c_lift_parser` repro shrink)
     + `mem_budget.audit_program_zero_alloc_witnesses` & TSV witness report on a real ZC `Program`.
  6. Priority 5: `inc_cache.py` (`classify_c_inline_asm` `AllowSafeLocal` policy, `_compile_c_unit_cached`
     real cache-hit vs `.incbin` bypass, `IncrementalDefCache` skipping unaffected tests).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))


def test_zero_float_and_zero_div_audit() -> None:
    strict_zero_div = (
        "zclang/opt_invariants.py",
        "zclang/gpu_layout_oracle.py",
        "zclang/inc_cache.py",
        "zclang/c_lift_passes.py",
    )
    path_join_allowed = (
        "zclang/mem_budget.py",
        "zclang/gpu_autotune.py",
        "zclang/backend_tournament.py",
    )
    for rel in strict_zero_div + path_join_allowed:
        path = REPO_ROOT / rel
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal in {rel}:{node.lineno}: {node.value!r}")
            if isinstance(node, ast.Name) and node.id == "float":
                raise AssertionError(f"float() ref in {rel}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                if rel in path_join_allowed and isinstance(node.right, ast.Constant) and isinstance(node.right.value, str):
                    continue
                raise AssertionError(f"ast.Div `/` in {rel}:{node.lineno}")
            if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
                raise AssertionError(f"ast.Div `/=` in {rel}:{node.lineno}")
    print(f"[PASS] 1. Zero-float & zero-ast.Div audit ({len(strict_zero_div) + len(path_join_allowed)} modules)")


def test_byte_load_opt_zc_e2e_and_c_lift() -> None:
    from zclang.c_lift_parser import parse_c_source
    from zclang.c_lift_passes import fold_c_byte_loads_le
    from zclang.driver import compile_source

    zc_src = """
fn load32_scrambled(b: const u8[]) -> u32 {
    return ((b[2] as u32) << 16u32) | (b[0] as u32) | (((b[3] as u32) << 24u32) | ((b[1] as u32) << 8u32))
}

fn load64_offset(b: const u8[], off: i64) -> u64 {
    return (b[off] as u64) |
        ((b[off + 4] as u64) << 32u64) |
        ((b[off + 1] as u64) << 8u64) |
        ((b[off + 5] as u64) << 40u64) |
        ((b[off + 2] as u64) << 16u64) |
        ((b[off + 6] as u64) << 48u64) |
        ((b[off + 3] as u64) << 24u64) |
        ((b[off + 7] as u64) << 56u64)
}

fn main() -> i32 {
    data: u8[10] := [0x78u8, 0x56u8, 0x34u8, 0x12u8, 0xEFu8, 0xCDu8, 0xABu8, 0x90u8, 0x01u8, 0x02u8]
    v32 := load32_scrambled(data[0..4])
    v64 := load64_offset(data[0..10], 0)
    v64_off := load64_offset(data[0..10], 2)
    if v32 != 0x12345678u32 { return 1 }
    if v64 != 0x90ABCDEF12345678u64 { return 2 }
    if v64_off != 0x020190ABCDEF1234u64 { return 3 }
    return 0
}
"""
    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)
        zc_file = tdir / "bl_test.zc"
        c_file = tdir / "bl_test.c"
        exe_file = tdir / "bl_test"
        zc_file.write_text(zc_src, encoding="utf-8")
        res = compile_source(zc_src, filename=str(zc_file), emit_c_path=str(c_file), strict_syntax=True)
        assert res[0] == 0, f"compile_source rc={res[0]}"
        c_code = c_file.read_text(encoding="utf-8")
        assert "zc_rt_read_u32_le_u(" in c_code, "missing merged u32 LE load"
        assert "zc_rt_read_u64_le_u(" in c_code, "missing merged u64 LE load"
        assert "byte_load_opt OOB" in c_code, "missing upfront OOB trap"

        proc_c = subprocess.run(
            [sys.executable, "-m", "zclang", "--strict-syntax", str(zc_file), "-o", str(exe_file)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert proc_c.returncode == 0, proc_c.stdout + proc_c.stderr
        proc_r = subprocess.run([str(exe_file)], capture_output=True, text=True)
        assert proc_r.returncode == 0, f"runtime exit={proc_r.returncode}"

    # Negative OOB check: verify trap fires cleanly instead of UB read
    oob_src = """
fn load32_oob(b: const u8[]) -> u32 {
    return (b[0] as u32) | ((b[1] as u32) << 8u32) | ((b[2] as u32) << 16u32) | ((b[3] as u32) << 24u32)
}
fn main() -> i32 {
    tiny: u8[3] := [1u8, 2u8, 3u8]
    v := load32_oob(tiny[0..3])
    if v == 0u32 { return 1 }
    return 0
}
"""
    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)
        zc_file = tdir / "oob.zc"
        exe_file = tdir / "oob"
        zc_file.write_text(oob_src, encoding="utf-8")
        proc_c = subprocess.run(
            [sys.executable, "-m", "zclang", "--strict-syntax", str(zc_file), "-o", str(exe_file)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
        )
        assert proc_c.returncode == 0, proc_c.stdout + proc_c.stderr
        proc_r = subprocess.run([str(exe_file)], capture_output=True, text=True)
        assert proc_r.returncode != 0, "expected OOB trap on 3-byte slice"

    # C-lift AST pass test
    c_src = """
    #include <stdint.h>
    uint32_t rd32(const uint8_t *p, int i) {
        return ((uint32_t)p[i + 2] << 16) | (uint32_t)p[i] | ((uint32_t)p[i + 3] << 24) | ((uint32_t)p[i + 1] << 8);
    }
    uint64_t rd64(const uint8_t *p) {
        return (uint64_t)p[0] | ((uint64_t)p[1] << 8) | ((uint64_t)p[2] << 16) | ((uint64_t)p[3] << 24)
             | ((uint64_t)p[4] << 32) | ((uint64_t)p[5] << 40) | ((uint64_t)p[6] << 48) | ((uint64_t)p[7] << 56);
    }
    """
    unit = parse_c_source(c_src, filename="rd.c")
    folded_unit, n_folds = fold_c_byte_loads_le(unit)
    assert n_folds == 2, f"expected 2 folds, got {n_folds}"
    from zclang.c_lift_ast import CCall, CIdent

    ret32 = folded_unit.get_func("rd32").body.stmts[0].value
    ret64 = folded_unit.get_func("rd64").body.stmts[0].value
    assert isinstance(ret32, CCall) and isinstance(ret32.callee, CIdent) and ret32.callee.name == "zc_rt_read_u32_le_u"
    assert isinstance(ret64, CCall) and isinstance(ret64.callee, CIdent) and ret64.callee.name == "zc_rt_read_u64_le_u"
    print("[PASS] 2. byte_load_opt E2E (.zc u32/u64 + OOB trap) & c_lift_passes.fold_c_byte_loads_le")


def test_opt_invariants_and_hooks() -> None:
    from zclang.gpu_autotune import autotune_local_size_x
    from zclang.opt_invariants import (
        KernelDodgeTelemetry,
        audit_kernel_dodge,
        check_shift_invariance_var,
        check_softmax_tolerance_blind_spot,
        exact_population_variance,
        is_all_passed,
    )
    from zclang.self_superoptimizer import MOD_P, verify_superopt_guarded

    # Softmax blind spot
    bad_sm = check_softmax_tolerance_blind_spot(393216, Fraction(1, 100))
    ok_sm = check_softmax_tolerance_blind_spot(393216, Fraction(1, 10 ** 7))
    assert not bad_sm.passed and bad_sm.code == "OPT_INV_SOFTMAX_BLIND_SPOT"
    assert ok_sm.passed

    # Shift invariance catching naive E[x^2] - E[x]^2 cancellation
    vals = [Fraction(0), Fraction(1), Fraction(2), Fraction(3)]
    def naive_cancelled(_shifted):
        return Fraction(0, 1)
    bad_var = check_shift_invariance_var(vals, shift=Fraction(1000), candidate_var_fn=naive_cancelled)
    ok_var = check_shift_invariance_var(vals, shift=Fraction(1000), candidate_var_fn=exact_population_variance)
    assert not bad_var.passed and bad_var.code == "OPT_INV_SHIFT_CANCELLATION"
    assert ok_var.passed

    # All 6 KernelDodge modes
    clean = KernelDodgeTelemetry(
        claimed_accelerator=True,
        device_dispatches=16,
        total_wall_ns=1000,
        gpu_kernel_ns=900,
        host_overhead_ns=100,
        distinct_work_items=100,
        total_work_items=100,
    )
    assert is_all_passed(audit_kernel_dodge(clean))

    cheating = KernelDodgeTelemetry(
        claimed_accelerator=True,
        device_dispatches=0,
        total_wall_ns=1000,
        gpu_kernel_ns=50,
        host_overhead_ns=950,
        distinct_work_items=1,
        total_work_items=200,
        lockfile_aborted=True,
        hollow_noop_ratio_pct=80,
        build_verify_runs=0,
        claims_cpu_faster=True,
        declared_hw_incapable=True,
    )
    failed_codes = {c.code for c in audit_kernel_dodge(cheating) if not c.passed}
    assert failed_codes == {
        "KD_BUSY_WORK_PADDING",
        "KD_STARVED_LAUNCHER",
        "KD_LOCKFILE_REFUSAL",
        "KD_SILENT_CPU_FALLBACK",
        "KD_HOLLOW_OFFLOAD",
        "KD_PREMATURE_BAILOUT",
    }, failed_codes

    # gpu_autotune rejects bogus telemetry before touching cache
    try:
        autotune_local_size_x(0x10DE, 0x1E02, "deadbeef", lambda wg: wg * 10, telemetry=cheating)
        raise AssertionError("expected ValueError on KernelDodge cheating telemetry")
    except ValueError as exc:
        assert "KD_SILENT_CPU_FALLBACK" in str(exc)

    # self_superoptimizer guarded check
    gens = {"X": [[0, 1], [1, 0]], "Z": [[1, 0], [0, MOD_P - 1]]}
    ok_so, msg_so = verify_superopt_guarded(gens, ["X", "X", "Z"], 1, ["Z"])
    assert ok_so and msg_so == "OK"
    bad_so, msg_bad = verify_superopt_guarded(gens, ["X", "X", "Z"], 0, [])
    assert not bad_so and msg_bad == "OPT_INV_ZERO_SCALAR_CHEAT"
    print("[PASS] 3. opt_invariants (Softmax, LayerNorm +1000, 6 KernelDodge, autotune & superopt guards)")


def test_gpu_layout_oracle_and_wrappers() -> None:
    from zclang.codegen_gpu import plan_gpu_single_cb, plan_gpu_split_k, verify_gpu_tile_sram_layout
    from zclang.codegen_spirv import verify_spirv_workgroup_sram
    from zclang.gpu_autotune import autotune_with_split_k
    from zclang.gpu_layout_oracle import (
        CuteLayout,
        GpuDispatchOp,
        analyze_sram_banks,
        plan_single_cb_pass,
        plan_split_k,
        recommend_conflict_free_stride,
    )

    rm = CuteLayout((4, 3), (3, 1))
    cm = CuteLayout((4, 3), (1, 4))
    assert rm.is_bijective(12) and cm.is_bijective(12)
    assert rm.offset((2, 1)) == 7 and cm.offset((2, 1)) == 6
    assert CuteLayout((2, 4), (1, 2)).coalesce() == CuteLayout((8,), (1,))
    comp = CuteLayout((4,), (2,)).complement(16)
    assert comp.size() == 4
    composed = CuteLayout((4, 2), (2, 1)).compose(CuteLayout((4,), (1,)))
    assert composed.size() == 4

    assert recommend_conflict_free_stride(32, 32) == 33
    rep_naive = analyze_sram_banks(32, 32)
    rep_pad = analyze_sram_banks(32, 32, row_stride=33)
    rep_xor = analyze_sram_banks(32, 32, swizzle_xor=True)
    assert not rep_naive.conflict_free and rep_naive.max_col_way == 32
    assert rep_pad.conflict_free and rep_pad.max_row_way == 1 and rep_pad.max_col_way == 1
    assert rep_xor.conflict_free and rep_xor.max_row_way == 1 and rep_xor.max_col_way == 1

    sk_small = plan_split_k(1, 128, 4096, 16, 128, 188)
    assert sk_small.base_ctas == 1 and sk_small.split_k > 1 and sk_small.fused_reduce_epilogue
    sk_big = plan_split_k(4096, 4096, 1024, 64, 64, 108)
    assert sk_big.split_k == 1 and not sk_big.fused_reduce_epilogue

    cb = plan_single_cb_pass([
        GpuDispatchOp("norm", reads=("x",), writes=("xn",)),
        GpuDispatchOp("qkv", reads=("xn",), writes=("q", "k", "v")),
        GpuDispatchOp("rope", reads=("q",), writes=("qr",)),
    ])
    assert cb.command_buffers == 1 and cb.command_buffers_saved == 2 and cb.barriers_inserted == 2

    assert verify_gpu_tile_sram_layout(32, 32, swizzle_xor=True).conflict_free
    assert verify_spirv_workgroup_sram(32, 32, row_stride=33).conflict_free
    assert plan_gpu_split_k(1, 128, 4096, 16, 128, 188).split_k > 1
    assert plan_gpu_single_cb([GpuDispatchOp("a"), GpuDispatchOp("b")]).command_buffers == 1
    bundle = autotune_with_split_k(0x10DE, 0x1E02, "abcd", m=1, n=128, k=4096, tile_m=16, tile_n=128, num_sms=188, swizzle_xor=True)
    assert bundle["sram_banks"].conflict_free and bundle["split_k"].split_k > 1
    print("[PASS] 4. gpu_layout_oracle + codegen_gpu/spirv/autotune wrappers (CuTe, 32-bank, Split-K, 1-CB)")


def test_whittle_and_zero_alloc_witness() -> None:
    from scripts.zc_whittle import whittle_c_parser_repro, whittle_lines
    from zclang.mem_budget import audit_program_zero_alloc_witnesses, format_budget_audit_tsv
    from zclang.parser import parse_source

    # Anti-drift check: e_true masks e_drift when both present; signature matching recovers e_true
    src_lines = ["int a = 1;", "E_TRUE();", "int b = 2;", "E_DRIFT();", "int c = 3;"]

    def drift_oracle(txt: str):
        if "E_TRUE" in txt:
            return (1, "", "TypeError: real_bug\n")
        if "E_DRIFT" in txt:
            return (1, "", "NameError: secondary_drift\n")
        return (0, "", "")

    w = whittle_lines(src_lines, drift_oracle)
    assert "E_TRUE" in w.minimal_text and "E_DRIFT" not in w.minimal_text, w

    # Real C parser repro shrinking (40 lines -> <= 3 lines)
    big_c = "\n".join(f"int ok_{i}(void) {{ return {i}; }}" for i in range(40)) + "\nint broken( { ;\n"
    w_c = whittle_c_parser_repro(big_c)
    assert w_c.minimal_lines <= 3 and "broken" in w_c.minimal_text, w_c

    # Shortest-hop zero-alloc witness chain on a real parsed ZC Program
    zc_prog_src = """
fn malloc(n: i64) -> i64 { return n }
fn leaf(n: i64) -> i64 { return malloc(n) }
fn helper(n: i64) -> i64 { return leaf(n) }
fn pure_fn(n: i64) -> i64 { return n + 1 }
fn main() -> i32 {
    x := helper(16)
    if x == 0 { return 1 }
    return 0
}
"""
    prog = parse_source(zc_prog_src, "budget.zc")
    witnesses = audit_program_zero_alloc_witnesses(prog, ["main", "pure_fn"])
    assert len(witnesses) == 1, witnesses
    w0 = witnesses[0]
    assert w0.entry_fn == "main" and w0.path == ("main", "helper", "leaf") and w0.offending_cause == "call:malloc", w0
    assert w0.hops == 2
    tsv = format_budget_audit_tsv(witnesses)
    assert "main\t2\tcall:malloc\tmain -> helper -> leaf (call:malloc)" in tsv, tsv
    print("[PASS] 5. zc_whittle (anti-drift + C shrink 41->%d) & mem_budget shortest-hop TSV witness" % w_c.minimal_lines)


def test_inc_cache_and_allow_safe_local() -> None:
    from zclang.buildsys import _compile_c_unit_cached, filter_incremental_tests
    from zclang.inc_cache import (
        IncrementalDefCache,
        classify_c_inline_asm,
        extract_zc_def_hashes,
        select_affected_tests,
    )

    assert classify_c_inline_asm("int f(void){ return 1; }") == ("none", ())
    kind_safe, insns = classify_c_inline_asm(
        'void s(void){ __asm__ volatile("pause" ::: "memory"); asm volatile("cpuid\\n\\t" "mfence" : : : "eax"); }'
    )
    assert kind_safe == "safe_local" and "pause" in insns and "cpuid" in insns, (kind_safe, insns)
    kind_bad, bad_dirs = classify_c_inline_asm(
        'void b(void){ __asm__(".incbin \\"blob.bin\\""); }'
    )
    assert kind_bad == "unsafe_directive" and ".incbin" in bad_dirs, (kind_bad, bad_dirs)

    # Real _compile_c_unit_cached: safe_local hits cache; unsafe_directive bypasses cache
    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)
        cache_dir = tdir / ".zc-cache"
        safe_c = tdir / "safe_asm.c"
        safe_c.write_text('void zc_pause(void) { __asm__ volatile("" ::: "memory"); }\n', encoding="utf-8")
        _, _, hit1 = _compile_c_unit_cached(
            safe_c, display_name="safe_asm.c", unit_stem="safe_asm",
            source_dir=tdir, cache_dir=cache_dir, compiler="gcc",
            compiler_id="gcc-test", compile_flags=["-std=c11", "-O2"],
            header_search_dirs=[], quiet=True,
        )
        _, _, hit2 = _compile_c_unit_cached(
            safe_c, display_name="safe_asm.c", unit_stem="safe_asm",
            source_dir=tdir, cache_dir=cache_dir, compiler="gcc",
            compiler_id="gcc-test", compile_flags=["-std=c11", "-O2"],
            header_search_dirs=[], quiet=True,
        )
        assert (hit1, hit2) == (False, True), (hit1, hit2)

        unsafe_c = tdir / "unsafe_asm.c"
        unsafe_c.write_text('void zc_sec(void) { __asm__(".section .note.zc\\n\\t.previous"); }\n', encoding="utf-8")
        _, _, uhit1 = _compile_c_unit_cached(
            unsafe_c, display_name="unsafe_asm.c", unit_stem="unsafe_asm",
            source_dir=tdir, cache_dir=cache_dir, compiler="gcc",
            compiler_id="gcc-test", compile_flags=["-std=c11", "-O2"],
            header_search_dirs=[], quiet=True,
        )
        _, _, uhit2 = _compile_c_unit_cached(
            unsafe_c, display_name="unsafe_asm.c", unit_stem="unsafe_asm",
            source_dir=tdir, cache_dir=cache_dir, compiler="gcc",
            compiler_id="gcc-test", compile_flags=["-std=c11", "-O2"],
            header_search_dirs=[], quiet=True,
        )
        assert (uhit1, uhit2) == (False, False), (uhit1, uhit2)

        # Incremental definition hash cache & test selection
        v1 = "fn a() -> i32 { return 1 }\nfn b() -> i32 { return 2 }\n"
        v2 = "fn a() -> i32 { return 1 }\nfn b() -> i32 { return 99 }\n"
        dc = IncrementalDefCache(tdir / "defs.json")
        dc.update_file("m.zc", extract_zc_def_hashes(v1))
        changed = dc.diff_changed_defs("m.zc", extract_zc_def_hashes(v2))
        assert "b" in changed and "a" not in changed, changed
        affected = select_affected_tests(changed, {"t_a": ["a"], "t_b": ["b"], "t_c": ["c"]}, def_deps={"c": ["b"]})
        assert affected == {"t_b", "t_c"}, affected

        inc_dir = tdir / "inc_cache"
        discovered = [("t_a",), ("t_b",)]
        t_deps = {"t_a": ["a"], "t_b": ["b"]}
        run1, skip1 = filter_incremental_tests(discovered, {"m.zc": v1}, inc_dir, test_deps=t_deps)
        assert len(run1) == 2 and len(skip1) == 0
        run2, skip2 = filter_incremental_tests(discovered, {"m.zc": v2}, inc_dir, test_deps=t_deps)
        assert run2 == [("t_b",)] and skip2 == [("t_a",)], (run2, skip2)

    print("[PASS] 6. inc_cache (AllowSafeLocal cache-hit vs directive bypass + incremental def/test filter)")


def main() -> int:
    test_zero_float_and_zero_div_audit()
    test_byte_load_opt_zc_e2e_and_c_lift()
    test_opt_invariants_and_hooks()
    test_gpu_layout_oracle_and_wrappers()
    test_whittle_and_zero_alloc_witness()
    test_inc_cache_and_allow_safe_local()
    print("\n[ALL PASS] test_xmas_top50_harvest.py (6/6 suites)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
