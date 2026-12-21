#!/usr/bin/env python3
"""Comprehensive E2E tests for Workstream 2 (`mem-compiler-pack`) of ZC's
0.01% Ultra-Memory Engine:
  1. Zero-Float AST Audit on `zclang/mem_budget.py` & `zclang/pack_kolmogorov.py`
  2. `zc explain E5601`..`E5604` (human + `--diag=ai`)
  3. Phase Memory Overlay disjointness proof, savings & negative-control collision detection
  4. Static `#[ram_budget(...)]` enforcer (exact boundary + 1-byte overflow `E5601`)
  5. All 4 Remat Safety Locks with negative controls (`E5602`, `E5603`, Lock 2, Lock 4)
  6. Exact Griewank-Walther Treeverse Checkpointing (DP cross-check + N=1024 in S=10 slots)
  7. `bitpacked struct` (`u1..u63`, `i2..i63`, `qM.N`) C11 `-O3 -Wpedantic` + UBSan E2E
  8. `.kkrieger` Kolmogorov Compressor (`zc pack`) compressing 256 KiB LUT -> < 2 KiB
     with 100% bit-exact GCC `-O3 -Wpedantic` + UBSan verification & canonical `.zc` output
  9. `zc mem-plan` CLI & `--tiny` cross-OS flags + real native executable size reduction
"""

from __future__ import annotations

import ast as py_ast
import contextlib
import io
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.diag_explain import get_explanation
from zclang.driver import (
    build_cc_command,
    compile_source,
    detect_c_compiler,
    main as driver_main,
    probe_ubasan_supported,
)
from zclang.errors import EXIT_AARA, EXIT_OK
from zclang.formatter import format_source
from zclang.mem_budget import (
    BitFieldSpec,
    BufferPlacement,
    BufferSpec,
    OverlayPlan,
    RematNode,
    binomial_capacity,
    emit_bitpacked_struct_c11,
    find_overlay_conflicts,
    layout_bitpacked_struct,
    plan_phase_overlays,
    plan_remat_guarded,
    plan_treeverse_checkpoints,
    treeverse_min_forward_steps,
    verify_overlay_disjoint,
    verify_ram_budget,
    verify_treeverse_schedule,
)
from zclang.pack_kolmogorov import (
    emit_packed_table_c11,
    emit_packed_table_zc,
    pack_table,
    reconstruct_value,
    verify_packed_table,
)

CC = detect_c_compiler("auto")
HAS_UBASAN = probe_ubasan_supported(CC)


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = driver_main(argv, prog="zc")
    return rc, out_buf.getvalue(), err_buf.getvalue()


def _compile_and_run_c11(c_src: str, tag: str) -> str:
    """Compile and execute strict ISO C11 under `-O3 -Werror -Wpedantic` AND UBSan."""
    with tempfile.TemporaryDirectory(prefix=f"zc_ultramem_{tag}_") as td:
        td_p = Path(td)
        c_file = td_p / f"{tag}.c"
        c_file.write_text(c_src, encoding="utf-8")

        # 1. Release -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
        exe_o3 = td_p / f"{tag}_o3"
        cmd_o3 = [
            CC,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-UNDEBUG",
            str(c_file),
            "-o",
            str(exe_o3),
        ]
        res_o3 = subprocess.run(cmd_o3, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        assert res_o3.returncode == 0, f"[{tag}] -O3 compile failed:\n{res_o3.stderr}\n{c_src}"
        assert not res_o3.stderr.strip(), f"[{tag}] -O3 warnings:\n{res_o3.stderr}"
        run_o3 = subprocess.run([str(exe_o3)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        assert run_o3.returncode == 0, f"[{tag}] -O3 run failed (rc={run_o3.returncode}):\n{run_o3.stderr}"

        # 2. UBSan (-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic)
        exe_ub = td_p / f"{tag}_ubsan"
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
            str(c_file),
            "-o",
            str(exe_ub),
        ]
        res_ub = subprocess.run(cmd_ub, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if res_ub.returncode == 0:
            run_ub = subprocess.run([str(exe_ub)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            assert run_ub.returncode == 0, (
                f"[{tag}] UBSan run failed (rc={run_ub.returncode}):\n{run_ub.stderr}"
            )
            assert run_ub.stdout == run_o3.stdout, f"[{tag}] UBSan stdout mismatch"
        elif HAS_UBASAN:
            raise AssertionError(f"[{tag}] UBSan compile failed:\n{res_ub.stderr}")
        return run_o3.stdout


# ---------------------------------------------------------------------------
# 1. Strict Zero-Float AST Audit on `mem_budget.py` & `pack_kolmogorov.py`
# ---------------------------------------------------------------------------


def test_zero_float_ast_audit() -> None:
    for rel in ("zclang/mem_budget.py", "zclang/pack_kolmogorov.py"):
        mod_path = REPO_ROOT / rel
        tree = py_ast.parse(mod_path.read_text(encoding="utf-8"), filename=str(mod_path))
        violations: list[str] = []
        for node in py_ast.walk(tree):
            if isinstance(node, py_ast.Constant) and isinstance(node.value, float):
                violations.append(f"L{node.lineno}: float literal {node.value!r}")
            elif isinstance(node, py_ast.Name) and node.id == "float":
                violations.append(f"L{node.lineno}: reference to `float`")
            elif isinstance(node, py_ast.BinOp) and isinstance(node.op, py_ast.Div):
                violations.append(f"L{node.lineno}: true-division `/` operator")
        assert not violations, f"Zero-float AST audit failed on {rel}:\n" + "\n".join(violations)
    print("[PASS] Zero-float AST audit on zclang/mem_budget.py & zclang/pack_kolmogorov.py (0 floats, 0 `/`)")


# ---------------------------------------------------------------------------
# 2. `zc explain E5601`..`E5604`
# ---------------------------------------------------------------------------


def test_explain_e5601_to_e5604() -> None:
    for code in ("E5601", "E5602", "E5603", "E5604"):
        exp = get_explanation(code)
        assert exp is not None, f"missing explanation for {code}"
        rc_h, out_h, err_h = _run_cli(["explain", code])
        assert rc_h == EXIT_OK and code in out_h and not err_h
        rc_ai, out_ai, err_ai = _run_cli(["explain", code, "--diag=ai"])
        assert rc_ai == EXIT_OK and not err_ai
        parsed = json.loads(out_ai)
        assert parsed["code"] == code
    print("[PASS] zc explain E5601..E5604 verified (human & --diag=ai)")


# ---------------------------------------------------------------------------
# 3. Phase Memory Overlay Disjointness Proof + Savings + Negative Control
# ---------------------------------------------------------------------------


def test_phase_memory_overlay_and_budget() -> None:
    buffers = [
        # Phase 0..1: parse & decode
        BufferSpec("rx_frame", size_bytes=16384, align=64, birth_phase=0, death_phase=1),
        BufferSpec("hdr_scratch", size_bytes=4096, align=16, birth_phase=0, death_phase=0),
        # Phase 1..2: transform (overlaps rx_frame at phase 1!)
        BufferSpec("fft_stage", size_bytes=12288, align=64, birth_phase=1, death_phase=2),
        # Phase 2..3: filter (disjoint from phase 0..1 buffers!)
        BufferSpec("fir_tmp", size_bytes=16384, align=32, birth_phase=2, death_phase=3),
        # Phase 3..4: encode (disjoint from phases 0..2!)
        BufferSpec("tx_encode", size_bytes=14336, align=64, birth_phase=3, death_phase=4),
        BufferSpec("crc_pad", size_bytes=2048, align=8, birth_phase=4, death_phase=4),
        # Pinned global (lives outside overlay scratchpad)
        BufferSpec("ring_ctrl", size_bytes=1024, align=64, birth_phase=0, death_phase=4, pinned_global=True),
    ]
    plan = plan_phase_overlays(buffers)
    assert verify_overlay_disjoint(plan), f"overlay plan failed verifier: {find_overlay_conflicts(plan)}"
    assert plan.pinned_bytes == 1024
    assert plan.naive_overlay_bytes == 16384 + 4096 + 12288 + 16384 + 14336 + 2048  # 65536 B
    # Peak live phase: phase 1 has rx_frame (16384) + fft_stage (12288) = 28672 B,
    # phase 2 has fft_stage (12288) + fir_tmp (16384) = 28672 B,
    # phase 3 has fir_tmp (16384) + tx_encode (14336) = 30720 B.
    assert plan.overlay_bytes <= 32768, f"expected strong overlay savings <= 32768 B, got {plan.overlay_bytes}"
    assert plan.saved_bytes >= 32768, f"expected >= 32768 B saved, got {plan.saved_bytes}"
    for p in plan.placements:
        assert p.offset % p.align == 0, f"alignment violated for {p.name}"

    # Negative control: deliberately corrupt overlapping-lifetime placement to collide!
    pmap = plan.placement_map()
    bad_placements = []
    for p in plan.placements:
        if p.name == "fft_stage":
            # Force fft_stage (phase 1..2) to offset 0, colliding with rx_frame (phase 0..1) or another at 0!
            target_off = pmap["rx_frame"].offset
            bad_placements.append(
                BufferPlacement(
                    name=p.name,
                    size_bytes=p.size_bytes,
                    align=p.align,
                    birth_phase=p.birth_phase,
                    death_phase=p.death_phase,
                    pinned_global=False,
                    offset=target_off,
                )
            )
        else:
            bad_placements.append(p)
    corrupted = OverlayPlan(
        placements=tuple(bad_placements),
        overlay_bytes=plan.overlay_bytes,
        pinned_bytes=plan.pinned_bytes,
        naive_overlay_bytes=plan.naive_overlay_bytes,
        saved_bytes=plan.saved_bytes,
        max_alignment=plan.max_alignment,
        interference_edges=plan.interference_edges,
        strategy="corrupted",
    )
    assert not verify_overlay_disjoint(corrupted), "verifier must reject colliding overlay placements"
    conflicts = find_overlay_conflicts(corrupted)
    assert any("rx_frame" in c and "fft_stage" in c for c in conflicts), f"unexpected conflicts: {conflicts}"

    # Static RAM budget verification: exact boundary PASS vs 1-byte overflow E5601
    static_globals = 4096
    worst_stack = 2048
    exact_total = static_globals + plan.pinned_bytes + plan.overlay_bytes + worst_stack

    ok_rep = verify_ram_budget(plan, static_globals, worst_stack, budget_bytes=exact_total)
    assert ok_rep.is_ok and ok_rep.headroom_bytes == 0 and ok_rep.overflow_bytes == 0
    assert "PASS" in ok_rep.format_human()
    assert ok_rep.to_dict()["status"] == "ok"

    fail_rep = verify_ram_budget(plan, static_globals, worst_stack, budget_bytes=exact_total - 1)
    assert not fail_rep.is_ok
    assert fail_rep.overflow_bytes == 1
    assert [d.code for d in fail_rep.diagnostics] == ["E5601"]
    assert fail_rep.diagnostics[0].kind == "ram_budget_exceeded"
    assert "E5601" in fail_rep.format_human()

    print(
        f"[PASS] Phase Memory Overlay & #[ram_budget] "
        f"(naive={plan.naive_overlay_bytes} B -> overlay={plan.overlay_bytes} B, "
        f"saved={plan.saved_bytes} B, 1-byte overflow -> E5601)"
    )


# ---------------------------------------------------------------------------
# 4. All 4 Remat Safety Locks + Negative Controls
# ---------------------------------------------------------------------------


def test_remat_four_safety_locks() -> None:
    # Lock 1 negative control A: impure explicit `@virtual` -> E5602
    impure_virtual = RematNode(
        name="rng_noise",
        size_bytes=65536,
        is_deterministic_pure=False,
        inputs_mutated_before_last_use=False,
        fan_out_reads=1,
        recompute_cycles_per_elem=10,
        num_elems=16384,
        dram_miss_cycles_per_elem=120,
        explicit_virtual=True,
    )
    p1a = plan_remat_guarded([impure_virtual], ram_budget_bytes=131072, sram_l1_bytes=32768)
    assert not p1a.is_ok
    assert [d.code for d in p1a.diagnostics] == ["E5602"]
    assert p1a.diagnostics[0].kind == "remat_impure_or_mutated"

    # Lock 1 negative control B: mutated-input explicit `@virtual` -> E5602
    mutated_virtual = RematNode(
        name="stale_view",
        size_bytes=65536,
        is_deterministic_pure=True,
        inputs_mutated_before_last_use=True,
        fan_out_reads=1,
        recompute_cycles_per_elem=5,
        num_elems=16384,
        dram_miss_cycles_per_elem=120,
        explicit_virtual=True,
    )
    p1b = plan_remat_guarded([mutated_virtual], ram_budget_bytes=131072, sram_l1_bytes=32768)
    assert not p1b.is_ok
    assert [d.code for d in p1b.diagnostics] == ["E5602"]

    # Lock 2: NEVER silent! Within RAM budget => 0 auto-remats!
    cheap_node = RematNode(
        name="cheap_pure",
        size_bytes=65536,
        is_deterministic_pure=True,
        inputs_mutated_before_last_use=False,
        fan_out_reads=1,
        recompute_cycles_per_elem=2,
        num_elems=16384,
        dram_miss_cycles_per_elem=120,
        explicit_virtual=False,
    )
    p2 = plan_remat_guarded([cheap_node], ram_budget_bytes=65536, sram_l1_bytes=32768)
    assert p2.is_ok
    assert p2.decision_map()["cheap_pure"].action == "store"
    assert p2.decision_map()["cheap_pure"].reason == "lock2_within_ram_budget"
    assert p2.total_saved_bytes == 0 and p2.total_added_cycles == 0

    # Lock 3 negative control: explicit `@virtual` with fan-out explosion -> E5603
    # fan_out_reads * recompute = 32 * 25 = 800 > 4 * 120 = 480!
    fanout_bomb = RematNode(
        name="o_n2_cliff",
        size_bytes=65536,
        is_deterministic_pure=True,
        inputs_mutated_before_last_use=False,
        fan_out_reads=32,
        recompute_cycles_per_elem=25,
        num_elems=16384,
        dram_miss_cycles_per_elem=120,
        explicit_virtual=True,
    )
    p3 = plan_remat_guarded([fanout_bomb], ram_budget_bytes=131072, sram_l1_bytes=32768)
    assert not p3.is_ok
    assert [d.code for d in p3.diagnostics] == ["E5603"]
    assert p3.diagnostics[0].kind == "remat_fanout_explosion"

    # Lock 4 + Auto Budget Recovery + Lock 1/3 auto-skip combined scenario:
    # Budget = 80 KiB, SRAM L1 = 32 KiB.
    # Nodes:
    #  - `sram_hot` (8 KiB <= 32 KiB): MUST be protected by Lock 4!
    #  - `impure_big` (64 KiB, impure): MUST NOT be auto-rematted (Lock 1)!
    #  - `fanout_big` (64 KiB, fan_out=50*20=1000 > 4*120): MUST be skipped (Lock 3)!
    #  - `dram_spill_pure` (128 KiB > 32 KiB, pure, fan_out=2*8=16 <= 480): MUST be auto-rematted!
    #  - `explicit_virt` (32 KiB, pure, explicit_virtual=True): MUST be rematted!
    nodes = [
        RematNode("sram_hot", 8192, True, False, 1, 2, 2048, 120, False),
        RematNode("impure_big", 32768, False, False, 1, 2, 8192, 120, False),
        RematNode("fanout_big", 32768, True, False, 50, 20, 8192, 120, False),
        RematNode("dram_spill_pure", 131072, True, False, 2, 8, 32768, 120, False),
        RematNode("explicit_virt", 32768, True, False, 1, 4, 8192, 120, True),
    ]
    # Total initial = 237568 B.
    # explicit_virt (-32768) + dram_spill_pure (-131072) => final = 73728 B <= 81920 B!
    p4 = plan_remat_guarded(nodes, ram_budget_bytes=81920, sram_l1_bytes=32768)
    assert p4.is_ok, f"expected budget recovery PASS, got {p4.diagnostics}"
    dm = p4.decision_map()
    assert dm["sram_hot"].action == "store" and dm["sram_hot"].reason == "lock4_fits_in_sram_l1"
    assert dm["impure_big"].action == "store" and dm["impure_big"].reason == "lock1_impure_or_mutated_ineligible"
    assert dm["fanout_big"].action == "store" and dm["fanout_big"].reason == "lock3_fanout_explosion_skipped"
    assert dm["dram_spill_pure"].action == "remat" and dm["dram_spill_pure"].saved_bytes == 131072
    assert dm["explicit_virt"].action == "remat" and dm["explicit_virt"].saved_bytes == 32768
    assert p4.final_ram_bytes == 73728
    assert p4.total_saved_bytes == 163840
    assert p4.total_added_cycles == (2 * 8 * 32768) + (1 * 4 * 8192)
    print(
        f"[PASS] All 4 Remat Safety Locks verified "
        f"(Lock1=E5602, Lock2=never-silent, Lock3=E5603, Lock4=SRAM-protected, "
        f"recovered {p4.initial_ram_bytes} B -> {p4.final_ram_bytes} B)"
    )


# ---------------------------------------------------------------------------
# 5. Exact Griewank-Walther Treeverse Checkpointing
# ---------------------------------------------------------------------------


def test_treeverse_exact_dp_and_1024_in_10_slots() -> None:
    # 1. Cross-check closed-form + schedule against exact O(N^2 * S) DP for all N=1..32, S=1..8
    dp: dict[tuple[int, int], int] = {}
    for s in range(1, 9):
        dp[(1, s)] = 0
    for n in range(2, 33):
        dp[(n, 1)] = (n * (n - 1)) // 2
        for s in range(2, 9):
            dp[(n, s)] = min(k + dp[(n - k, s - 1)] + dp[(k, s)] for k in range(1, n))

    for n in range(1, 33):
        for s in range(1, 9):
            got_f = treeverse_min_forward_steps(n, s)
            assert got_f == dp[(n, s)], f"Treeverse mismatch at N={n}, S={s}: got {got_f} != dp {dp[(n, s)]}"
            plan = plan_treeverse_checkpoints(n, s)
            assert plan.min_forward_steps == dp[(n, s)]
            assert verify_treeverse_schedule(plan), f"schedule failed verification at N={n}, S={s}"

    # 2. Hero benchmark: N = 1024 pipeline stages in S = 10 RAM slots (102x RAM reduction!)
    tv = plan_treeverse_checkpoints(num_steps=1024, max_slots=10)
    assert tv.repetition_count == 5
    assert binomial_capacity(10, 5) == 3003
    assert tv.min_forward_steps == 5 * 1024 - binomial_capacity(11, 4)  # 5120 - 1365 = 3755
    assert tv.min_forward_steps == 3755
    assert tv.max_slots_used == 10
    assert tv.ram_reduction_floor == 102
    assert verify_treeverse_schedule(tv)
    print(
        f"[PASS] Treeverse Checkpointing exact DP (1..32 x 1..8) + "
        f"N=1024 in S=10 slots (102x less RAM, exact min_forward_steps={tv.min_forward_steps}, verified)"
    )


# ---------------------------------------------------------------------------
# 6. `bitpacked struct` C11 Emitter (`u1..u63`, `i2..i63`, `qM.N`) -O3 + UBSan
# ---------------------------------------------------------------------------


def test_bitpacked_struct_c11_o3_and_ubsan() -> None:
    fields = [
        BitFieldSpec("active", "u1"),       # bit 0..0 (1)
        BitFieldSpec("mode", "u3"),         # bit 1..3 (3)
        BitFieldSpec("offset_i7", "i7"),    # bit 4..10 (7, signed -64..63)
        BitFieldSpec("temp_q8_4", "q8.4"),  # bit 11..22 (12, signed fixed-point -2048..2047)
        BitFieldSpec("gain_q12_4", "q12.4"),# bit 23..38 (16, signed fixed-point)
        BitFieldSpec("tag_u19", "u19"),     # bit 39..57 (19)
        BitFieldSpec("wide_u63", "u63"),    # bit 58..120 (63, starts at bit 2 mod 8 -> spans 9 bytes!)
        BitFieldSpec("wide_i63", "i63"),    # bit 121..183 (63, signed 63-bit!)
    ]
    layout = layout_bitpacked_struct("SensorFrame", fields)
    assert layout.total_bits == 1 + 3 + 7 + 12 + 16 + 19 + 63 + 63  # 184 bits
    assert layout.total_bytes == 23  # exact ceil(184 / 8) = 23 bytes, zero padding!

    hdr = emit_bitpacked_struct_c11("SensorFrame", fields)
    assert "_Static_assert(sizeof(SensorFrame) == 23U" in hdr
    assert "#define SENSORFRAME_TEMP_Q8_4_FRAC_BITS 4U" in hdr

    harness = (
        hdr
        + """
#include <stdio.h>
#include <assert.h>

int main(void) {
    SensorFrame f;
    SensorFrame_zero(&f);

    SensorFrame_set_active(&f, 1U);
    SensorFrame_set_mode(&f, 5U);
    SensorFrame_set_offset_i7(&f, -64);
    SensorFrame_set_temp_q8_4(&f, -1234);
    SensorFrame_set_gain_q12_4(&f, -32768);
    SensorFrame_set_tag_u19(&f, 524287U);
    uint64_t u63_max = (1ULL << 63U) - 1ULL;
    int64_t i63_min = -(int64_t)(1ULL << 62U);
    SensorFrame_set_wide_u63(&f, u63_max);
    SensorFrame_set_wide_i63(&f, i63_min);

    assert(SensorFrame_get_active(&f) == 1U);
    assert(SensorFrame_get_mode(&f) == 5U);
    assert(SensorFrame_get_offset_i7(&f) == -64);
    assert(SensorFrame_get_temp_q8_4(&f) == -1234);
    assert(SensorFrame_get_gain_q12_4(&f) == -32768);
    assert(SensorFrame_get_tag_u19(&f) == 524287U);
    assert(SensorFrame_get_wide_u63(&f) == u63_max);
    assert(SensorFrame_get_wide_i63(&f) == i63_min);

    /* Mutate middle field and verify zero bleed into neighboring fields */
    SensorFrame_set_offset_i7(&f, 63);
    SensorFrame_set_temp_q8_4(&f, 2047);
    SensorFrame_set_wide_i63(&f, (int64_t)((1ULL << 62U) - 1ULL));
    assert(SensorFrame_get_active(&f) == 1U);
    assert(SensorFrame_get_mode(&f) == 5U);
    assert(SensorFrame_get_offset_i7(&f) == 63);
    assert(SensorFrame_get_temp_q8_4(&f) == 2047);
    assert(SensorFrame_get_tag_u19(&f) == 524287U);
    assert(SensorFrame_get_wide_u63(&f) == u63_max);
    assert(SensorFrame_get_wide_i63(&f) == (int64_t)((1ULL << 62U) - 1ULL));

    printf("BITPACK_OK_%zu\\n", sizeof(SensorFrame));
    return 0;
}
"""
    )
    out = _compile_and_run_c11(harness, "bitpacked_struct")
    assert out.strip() == "BITPACK_OK_23", f"unexpected output: {out!r}"
    print("[PASS] bitpacked struct C11 codegen (184 bits -> exact 23 B, u1..u63 + i7/i63 + q8.4/q12.4, -O3 + UBSan)")


# ---------------------------------------------------------------------------
# 7. `.kkrieger` Kolmogorov Compressor (`zc pack`): All 6 Families + 256 KiB -> < 2 KiB E2E
# ---------------------------------------------------------------------------


def test_pack_kolmogorov_all_families_and_256kb_lut() -> None:
    # A. Test all 6 individual program families with sparse exceptions
    # 1. Constant + sparse exceptions
    c_vals = [42] * 1024
    c_vals[17] = 999
    c_vals[511] = 0
    p_const = pack_table(c_vals, elem_bits=32, signed=False)
    assert p_const.family == "constant" and len(p_const.exc_indices) == 2
    assert verify_packed_table(p_const, c_vals)

    # 2. Affine + sparse exceptions
    a_vals = [7 * x + 123 for x in range(1024)]
    a_vals[400] += 55
    p_aff = pack_table(a_vals, elem_bits=32, signed=False)
    assert p_aff.family == "affine" and len(p_aff.exc_indices) == 1
    assert verify_packed_table(p_aff, a_vals)

    # 3. Piecewise-linear segments
    pwl_vals = []
    slopes = [3, 11, 5, 19, 2, 17, 7, 13]
    for s_idx, sl in enumerate(slopes):
        base = s_idx * 10000
        for local in range(128):
            pwl_vals.append(base + sl * local)
    p_pwl = pack_table(pwl_vals, elem_bits=32, signed=False)
    assert p_pwl.family == "piecewise_linear" and p_pwl.total_bytes < 256
    assert verify_packed_table(p_pwl, pwl_vals)

    # 4. Exact quadratic shift `(3 * x^2 + 5 * x + 17) >> 4`
    q_vals = [(3 * x * x + 5 * x + 17) >> 4 for x in range(2048)]
    p_quad = pack_table(q_vals, elem_bits=32, signed=False)
    assert p_quad.family == "quadratic_shift" and p_quad.total_bytes < 128
    assert verify_packed_table(p_quad, q_vals)

    # 5. Periodic stride `table[x % 16] + 100 * (x // 16)`
    base_pat = [5, 19, 3, 44, 12, 88, 7, 31, 9, 64, 2, 51, 18, 77, 11, 29]
    ps_vals = [base_pat[x % 16] + 100 * (x // 16) for x in range(2048)]
    p_ps = pack_table(ps_vals, elem_bits=32, signed=False)
    assert p_ps.family == "periodic_stride" and p_ps.total_bytes < 128
    assert verify_packed_table(p_ps, ps_vals)

    # 5b. Quarter-wave piecewise-linear (triangle wave over N=4096)
    tri_vals = []
    q_tri = 1024
    for x in range(4096):
        if x < q_tri:
            tri_vals.append(10000 + 8 * x)
        elif x < 2 * q_tri:
            tri_vals.append(10000 + 8 * (2 * q_tri - x))
        elif x < 3 * q_tri:
            tri_vals.append(10000 - 8 * (x - 2 * q_tri))
        else:
            tri_vals.append(10000 - 8 * (4 * q_tri - x))
    p_tri = pack_table(tri_vals, elem_bits=32, signed=False)
    assert p_tri.family == "quarter_wave_pwl" and p_tri.total_bytes < 64
    assert verify_packed_table(p_tri, tri_vals)

    # B. HERO 256 KiB LUT: 65,536 uint32_t entries (262,144 B) sine LUT via CLI `zc pack`!
    n_lut = 65536
    sine_lut = [int(round(32767.0 * math.sin(2.0 * math.pi * i / n_lut))) + 32768 for i in range(n_lut)]
    assert len(sine_lut) * 4 == 262144  # Exact 256 KiB raw!

    with tempfile.TemporaryDirectory(prefix="zc_pack_256k_") as td:
        td_p = Path(td)
        in_json = td_p / "sine_256k.json"
        out_h = td_p / "sine_lut.h"
        out_zc = td_p / "sine_lut.zc"
        in_json.write_text(
            json.dumps({"name": "sine_lut", "elem_bits": 32, "signed": False, "values": sine_lut}),
            encoding="utf-8",
        )

        rc, out_cli, err_cli = _run_cli(
            ["pack", str(in_json), "--emit-c", str(out_h), "--emit-zc", str(out_zc), "--diag=ai"]
        )
        assert rc == EXIT_OK, f"zc pack failed: rc={rc}, err={err_cli}"
        rep = json.loads(out_cli)
        plan_info = rep["plan"]
        assert plan_info["raw_bytes"] == 262144
        assert plan_info["total_bytes"] < 2048, (
            f"expected 256 KiB LUT compressed to < 2 KiB, got {plan_info['total_bytes']} B "
            f"(family={plan_info['family']}, exc={plan_info['exception_count']})"
        )

        # Verify emitted C11 header is 100% BIT-EXACT across ALL 65,536 indices under GCC -O3 + UBSan!
        hdr_code = out_h.read_text(encoding="utf-8")
        # Write expected binary dump so C test verifies all 65,536 entries exactly!
        exp_bin = td_p / "expected.bin"
        exp_bin.write_bytes(b"".join(v.to_bytes(4, "little") for v in sine_lut))

        c_verify = (
            hdr_code
            + f"""
#include <stdio.h>
#include <stdlib.h>

int main(void) {{
    FILE *fp = fopen("{exp_bin.as_posix()}", "rb");
    if (!fp) return 2;
    uint32_t expected = 0U;
    for (uint32_t i = 0U; i < SINE_LUT_LEN; ++i) {{
        if (fread(&expected, sizeof(uint32_t), 1U, fp) != 1U) {{
            fclose(fp);
            return 3;
        }}
        uint32_t got = sine_lut_get(i);
        if (got != expected) {{
            fprintf(stderr, "MISMATCH at %u: got=%u expected=%u\\n", i, got, expected);
            fclose(fp);
            return 4;
        }}
    }}
    fclose(fp);
    printf("PACK_EXACT_%u_%u\\n", SINE_LUT_RAW_BYTES, SINE_LUT_PACKED_BYTES);
    return 0;
}}
"""
        )
        c_out = _compile_and_run_c11(c_verify, "pack_256k_sine")
        assert c_out.strip() == f"PACK_EXACT_262144_{plan_info['total_bytes']}"

        # Verify emitted `.zc` passes `--strict-syntax`, `zc fmt`, and compiles & runs bit-exact!
        zc_src = out_zc.read_text(encoding="utf-8")
        fmt_zc = format_source(zc_src, filename=str(out_zc))
        assert format_source(fmt_zc, filename=str(out_zc)) == fmt_zc
        zc_driver = (
            zc_src
            + "\nfn main() -> i64 {\n"
            + f"    if i64(sine_lut_get(0)) != {sine_lut[0]} {{ return 1 }}\n"
            + f"    if i64(sine_lut_get(16384)) != {sine_lut[16384]} {{ return 2 }}\n"
            + f"    if i64(sine_lut_get(32768)) != {sine_lut[32768]} {{ return 3 }}\n"
            + f"    if i64(sine_lut_get(49152)) != {sine_lut[49152]} {{ return 4 }}\n"
            + f"    if i64(sine_lut_get(12345)) != {sine_lut[12345]} {{ return 5 }}\n"
            + f"    if i64(sine_lut_get(65535)) != {sine_lut[65535]} {{ return 6 }}\n"
            + "    return 0\n"
            + "}\n"
        )
        zc_exe = td_p / "sine_zc_bin"
        rc_zc, _, _, _ = compile_source(
            zc_driver,
            filename=str(td_p / "sine_check.zc"),
            out_bin=str(zc_exe),
            strict_syntax=True,
        )
        assert rc_zc == EXIT_OK
        run_zc = subprocess.run([str(zc_exe)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert run_zc.returncode == 0, f"ZC packed table binary returned {run_zc.returncode}"

        # Spot-check reconstruct_value on quadratic & affine plans too
        assert reconstruct_value(p_aff, 400) == a_vals[400]
        assert reconstruct_value(p_quad, 1000) == q_vals[1000]

        ratio_x100 = plan_info["compression_ratio_x100"]
        print(
            f"[PASS] zc pack `.kkrieger` compressor: 256 KiB ({plan_info['raw_bytes']} B) -> "
            f"{plan_info['total_bytes']} B ({ratio_x100 // 100}.{ratio_x100 % 100:02d}x, "
            f"family={plan_info['family']}, exc={plan_info['exception_count']}, "
            f"100% bit-exact GCC -O3 + UBSan + canonical ZC)"
        )


# ---------------------------------------------------------------------------
# 8. `zc mem-plan` CLI & `--tiny` Cross-OS Flags + Binary Size Reduction
# ---------------------------------------------------------------------------


def test_cli_mem_plan_and_tiny_mode() -> None:
    # A. `zc mem-plan` CLI (PASS & E5601 FAIL)
    spec = {
        "static_globals_bytes": 2048,
        "worst_call_stack_bytes": 1024,
        "sram_l1_bytes": 32768,
        "buffers": [
            {"name": "p0_buf", "size_bytes": 8192, "align": 64, "birth_phase": 0, "death_phase": 0},
            {"name": "p1_buf", "size_bytes": 8192, "align": 64, "birth_phase": 1, "death_phase": 1},
            {"name": "p2_buf", "size_bytes": 8192, "align": 64, "birth_phase": 2, "death_phase": 2},
        ],
        "treeverse": {"num_steps": 1024, "max_slots": 10},
    }
    with tempfile.TemporaryDirectory(prefix="zc_memplan_cli_") as td:
        td_p = Path(td)
        sp_file = td_p / "spec.json"
        sp_file.write_text(json.dumps(spec), encoding="utf-8")

        # Overlay = 8192 B (vs naive 24576 B), total = 2048 + 8192 + 1024 = 11264 B
        rc_ok, out_ok, err_ok = _run_cli(
            ["mem-plan", str(sp_file), "--ram-budget", "11264", "--diag=ai"]
        )
        assert rc_ok == EXIT_OK and not err_ok
        j_ok = json.loads(out_ok)
        assert j_ok["status"] == "ok"
        assert j_ok["overlay"]["overlay_bytes"] == 8192
        assert j_ok["overlay"]["saved_bytes"] == 16384
        assert j_ok["treeverse"]["min_forward_steps"] == 3755

        # 1 byte too small -> EXIT_AARA + E5601
        rc_fail, out_fail, _ = _run_cli(
            ["mem-plan", str(sp_file), "--ram-budget", "11263", "--diag=ai"]
        )
        assert rc_fail == EXIT_AARA
        j_fail = json.loads(out_fail)
        assert j_fail["status"] == "error"
        assert [d["code"] for d in j_fail["diagnostics"]] == ["E5601"]

        # CLI negative controls for E5602 and E5603 via `remat_nodes`
        bad_remat_spec = {
            "buffers": [],
            "ram_budget_bytes": 262144,
            "sram_l1_bytes": 32768,
            "remat_nodes": [
                {
                    "name": "impure_v",
                    "size_bytes": 4096,
                    "is_deterministic_pure": False,
                    "inputs_mutated_before_last_use": False,
                    "fan_out_reads": 1,
                    "recompute_cycles_per_elem": 4,
                    "num_elems": 1024,
                    "dram_miss_cycles_per_elem": 120,
                    "explicit_virtual": True,
                },
                {
                    "name": "fanout_v",
                    "size_bytes": 4096,
                    "is_deterministic_pure": True,
                    "inputs_mutated_before_last_use": False,
                    "fan_out_reads": 64,
                    "recompute_cycles_per_elem": 20,
                    "num_elems": 1024,
                    "dram_miss_cycles_per_elem": 120,
                    "explicit_virtual": True,
                },
            ],
        }
        bad_rm_file = td_p / "bad_remat.json"
        bad_rm_file.write_text(json.dumps(bad_remat_spec), encoding="utf-8")
        rc_rm, out_rm, _ = _run_cli(["mem-plan", str(bad_rm_file), "--diag=ai"])
        assert rc_rm == EXIT_AARA
        j_rm = json.loads(out_rm)
        assert [d["code"] for d in j_rm["diagnostics"]] == ["E5602", "E5603"]

    # B. `--tiny` cross-OS compiler flag verification (Linux Clang/GCC, macOS Clang, Windows MSVC)
    cmd_linux = build_cc_command(
        ["a.c"], "a.out", cc="clang", tiny=True, target="x86_64-linux-gnu", resolve_in_path=False
    )
    assert "-Os" in cmd_linux and "-ffunction-sections" in cmd_linux and "-fdata-sections" in cmd_linux
    assert "-Wl,--gc-sections" in cmd_linux

    cmd_mingw = build_cc_command(
        ["a.c"], "a.exe", cc="zig", tiny=True, target="x86_64-windows-gnu", resolve_in_path=False
    )
    assert "-Os" in cmd_mingw and "-ffunction-sections" in cmd_mingw and "-Wl,--gc-sections" in cmd_mingw

    cmd_macos = build_cc_command(
        ["a.c"], "a.out", cc="clang", tiny=True, target="aarch64-macos", resolve_in_path=False
    )
    assert "-Os" in cmd_macos and "-Wl,-dead_strip" in cmd_macos
    assert "-Wl,--gc-sections" not in cmd_macos

    cmd_msvc = build_cc_command(
        ["a.c"], "a.exe", cc="cl", tiny=True, target="x86_64-windows-msvc", resolve_in_path=False
    )
    assert "/O1" in cmd_msvc and "/Gw" in cmd_msvc and "/OPT:REF" in cmd_msvc and "/OPT:ICF" in cmd_msvc

    # C. Real native binary size reduction (`--tiny` vs default `-O3`)
    dead_fns = []
    for k in range(40):
        dead_fns.append(
            f"fn unused_helper_{k}(x: i64) -> i64 {{\n"
            f"    acc := x + {k + 1}\n"
            f"    for i in 0..32 {{ acc = (acc * 33 + i + {k}) ^ (acc >> 3) }}\n"
            f"    return acc\n"
            f"}}\n"
        )
    zc_prog = (
        "\n".join(dead_fns)
        + "\nfn main() -> i64 {\n"
        + "    s: i64 := 0\n"
        + "    for i in 0..10 { s += i }\n"
        + "    return s - 45\n"
        + "}\n"
    )
    with tempfile.TemporaryDirectory(prefix="zc_tiny_bin_") as td:
        td_p = Path(td)
        src_p = td_p / "tiny_demo.zc"
        src_p.write_text(zc_prog, encoding="utf-8")
        bin_std = td_p / "demo_std"
        bin_tiny = td_p / "demo_tiny"

        rc1, _, err1 = _run_cli([str(src_p), "-o", str(bin_std)])
        assert rc1 == EXIT_OK, f"standard compile failed: {err1}"
        rc2, _, err2 = _run_cli([str(src_p), "--tiny", "-o", str(bin_tiny)])
        assert rc2 == EXIT_OK, f"--tiny compile failed: {err2}"

        r_std = subprocess.run([str(bin_std)])
        r_tiny = subprocess.run([str(bin_tiny)])
        assert r_std.returncode == 0 and r_tiny.returncode == 0

        sz_std = bin_std.stat().st_size
        sz_tiny = bin_tiny.stat().st_size
        if sys.platform == "darwin":
            # Apple Silicon Mach-O segments are 16 KiB page-quantized (-O3 can fold to 1 page vs -Os 2 pages)
            assert sz_tiny <= max(sz_std, 36864), (
                f"expected --tiny binary ({sz_tiny} B) <= max(standard={sz_std} B, 36864 B)"
            )
        else:
            assert sz_tiny < sz_std, f"expected --tiny binary ({sz_tiny} B) < standard ({sz_std} B)"
        saved = sz_std - sz_tiny
        print(
            f"[PASS] zc mem-plan CLI & --tiny executable mode "
            f"(std={sz_std} B -> --tiny={sz_tiny} B, saved={saved} B, "
            f"Linux/macOS/MSVC flags verified)"
        )


def main() -> int:
    test_zero_float_ast_audit()
    test_explain_e5601_to_e5604()
    test_phase_memory_overlay_and_budget()
    test_remat_four_safety_locks()
    test_treeverse_exact_dp_and_1024_in_10_slots()
    test_bitpacked_struct_c11_o3_and_ubsan()
    test_pack_kolmogorov_all_families_and_256kb_lut()
    test_cli_mem_plan_and_tiny_mode()
    print("\nALL ULTRA-MEMORY COMPILER & PACK TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
