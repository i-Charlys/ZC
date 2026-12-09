#!/usr/bin/env python3
"""Comprehensive E2E tests for Workstream 1 (`wire-compiler-pipeline`):
Compiler Pass Interconnections across `loop_fusion`, `storage_coloring`,
`aara_verifier`, `phase_scheduler`, `contract_verifier`, `mem_budget`,
`pack_kolmogorov`, `buildsys`, `driver`, and `neurosym`.
"""

from __future__ import annotations

import ast as py_ast
import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.aara_verifier import verify_aara_bounds
from zclang.buildsys import build_project, load_manifest, test_project
from zclang.contract_verifier import verify_contract_cert_bundle
from zclang.driver import (
    compile_source,
    detect_c_compiler,
    main as driver_main,
    probe_ubasan_supported,
)
from zclang.errors import EXIT_AARA, EXIT_OK, ZcError
from zclang.loop_fusion import analyze_loop_fusion
from zclang.mem_budget import (
    analyze_program_mem_budget,
    extract_program_ram_budgets,
    verify_overlay_disjoint,
)
from zclang.neurosym import run_agent_loop
from zclang.parser import parse_source
from zclang.phase_scheduler import analyze_phase_schedules
from zclang.qtt_regions import analyze_qtt_regions
from zclang.storage_coloring import StorageClass, analyze_storage_coloring
from zclang.typecheck import check_program

CC = detect_c_compiler("auto")
HAS_UBASAN = probe_ubasan_supported(CC)


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = driver_main(argv, prog="zc")
    return rc, out_buf.getvalue(), err_buf.getvalue()


# ---------------------------------------------------------------------------
# 1. Pass Ordering + Ghost-Buffer Elision (`loop_fusion` -> `storage_coloring` + `aara` + `mem_budget`)
# ---------------------------------------------------------------------------


def test_fusion_eliminates_ghost_buffer_for_aara_storage_and_ram_budget() -> None:
    src = """
#[ram_budget(512)]
#[aara(budget = 512)]
fn fused_vararray_pipeline(a: const i64[], out: i64[], n: i64) -> i64 {
    tmp := i64[..1024]
    for i in 0..n {
        tmp[i] = a[i] * 3 + 7
    }
    for i in 0..n {
        out[i] = tmp[i] * 2
    }
    out[n - 1]
}

fn main() -> i64 {
    a := [0i64; 16]
    out := [0i64; 16]
    for i in 0..16 {
        a[i] = i + 1
    }
    res := fused_vararray_pipeline(a, out, 16)
    // a[15] = 16 -> tmp[15] = 55 -> out[15] = 110
    if res == 110 { 0 } else { 1 }
}
"""
    # 1a. With fusion enabled (default): `tmp := i64[..1024]` (8224 B) is contracted to 0 B!
    rc, c_code, an, _ = compile_source(
        src, filename="fused_va.zc", check_only=True, dump_analysis=True
    )
    assert rc == EXIT_OK
    assert an is not None
    assert an["loop_fusion"]["fused_group_count"] >= 1
    assert an["loop_fusion"]["contracted_temp_count"] == 1
    assert an["aara"]["functions"]["fused_vararray_pipeline"]["hwm_bytes_const"] == 0
    assert "tmp" not in an["storage"]["functions"]["fused_vararray_pipeline"]["decisions"]
    assert an["ram_budget"]["status"] == "ok"
    assert an["ram_budget"]["total_bytes"] <= 512

    # 1b. Compile & execute native C11 binary under -O3 and UBSan
    with tempfile.TemporaryDirectory(prefix="zc_interconnect_fuse_") as td:
        td_p = Path(td)
        exe_o3 = td_p / "fused_o3"
        rc_b, emitted_c, _, _ = compile_source(
            src, filename="fused_va.zc", out_bin=str(exe_o3), opt="O3"
        )
        assert rc_b == EXIT_OK and emitted_c is not None
        assert "[ZC FUSION] contracted dead temp `tmp`" in emitted_c
        run_o3 = subprocess.run([str(exe_o3)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert run_o3.returncode == 0, f"fused binary failed rc={run_o3.returncode}"

        if HAS_UBASAN:
            exe_ub = td_p / "fused_ub"
            rc_ub, _, _, _ = compile_source(
                src,
                filename="fused_va.zc",
                out_bin=str(exe_ub),
                opt="O1",
                sanitize="ubsan",
                extra_cflags=("-Wpedantic",),
            )
            assert rc_ub == EXIT_OK
            run_ub = subprocess.run([str(exe_ub)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            assert run_ub.returncode == 0, f"UBSan fused binary failed rc={run_ub.returncode}"

    # 1c. Negative control: with --no-fusion, the 8224 B VarArray is NOT elided -> AARA rejects with E5001!
    try:
        compile_source(src, filename="fused_va.zc", check_only=True, no_fusion=True)
        raise AssertionError("expected E5001 when fusion is disabled")
    except ZcError as err:
        assert any(d.code == "E5001" for d in err.diagnostics), f"expected E5001, got {err.diagnostics}"

    # 1d. Negative control: without #[aara(budget)], --no-fusion triggers #[ram_budget(512)] E5601!
    src_ram_only = src.replace("#[aara(budget = 512)]\n", "")
    rc_ok, _, _, _ = compile_source(src_ram_only, filename="fused_ram.zc", check_only=True)
    assert rc_ok == EXIT_OK
    try:
        compile_source(src_ram_only, filename="fused_ram.zc", check_only=True, no_fusion=True)
        raise AssertionError("expected E5601 when fusion is disabled on #[ram_budget(512)]")
    except ZcError as err:
        assert any(d.code == "E5601" for d in err.diagnostics), f"expected E5601, got {err.diagnostics}"

    # 1e. Direct API test: elided_let_ids removes dead temp from O(I) overlap graph & AARA!
    src_overlap = """
fn overlap_elision(a: const i64[], out: i64[], n: i64) -> i64 {
    b1 := i64[..16]
    b2 := i64[..16]
    tmp := i64[..1024]
    b1[0] = 10
    b2[0] = 20
    for i in 0..n {
        tmp[i] = a[i] + 1
    }
    for i in 0..n {
        out[i] = tmp[i] * 2
    }
    b1[0] + b2[0] + out[0]
}
"""
    prog_ov = parse_source(src_overlap, filename="ov.zc")
    tc_ov = check_program(prog_ov)
    qr_ov = analyze_qtt_regions(prog_ov, tc_ov)
    fus_ov = analyze_loop_fusion(prog_ov, tc_ov, qr_ov)
    assert len(fus_ov.elided_let_ids) == 1
    sc_without = analyze_storage_coloring(prog_ov, tc_ov, qr_ov, max_bipolar_lanes=1)
    sc_with = analyze_storage_coloring(
        prog_ov, tc_ov, qr_ov, max_bipolar_lanes=1, elided_let_ids=fus_ov.elided_let_ids
    )
    assert "tmp" in sc_without.functions["overlap_elision"].decisions
    assert "tmp" not in sc_with.functions["overlap_elision"].decisions
    aara_without = verify_aara_bounds(prog_ov, tc_ov, qr_ov)
    aara_with = verify_aara_bounds(prog_ov, tc_ov, qr_ov, elided_let_ids=fus_ov.elided_let_ids)
    assert aara_without.functions["overlap_elision"].hwm_bytes_const >= 8224
    assert aara_with.functions["overlap_elision"].hwm_bytes_const < 512

    print("[PASS] Pass ordering + ghost-buffer elision: fused VarArray = 0 B in storage_coloring, AARA, and #[ram_budget]")


# ---------------------------------------------------------------------------
# 2. `requires(n <= 128)` Automatically Tightens AARA Bounds
# ---------------------------------------------------------------------------


def test_requires_tightens_aara_bounds() -> None:
    src_pass = """
#[aara(deg = 0, budget = 2048)]
fn bounded_vararray(n: i64) -> i64
    requires(n >= 0 and n <= 128)
{
    buf := i64[..n]
    0
}

#[aara(deg = 0, budget = 2048)]
fn bounded_loop_alloc(n: i64) -> i64
    requires(n >= 0 and n <= 16)
{
    total := 0i64
    for i in 0..n {
        region {
            scratch := i64[..8]
            total = total + i
        }
    }
    total
}
"""
    rc, _, an, _ = compile_source(
        src_pass, filename="req_aara.zc", check_only=True, dump_analysis=True
    )
    assert rc == EXIT_OK and an is not None
    c1 = an["aara"]["functions"]["bounded_vararray"]
    assert c1["degree"] == 0
    assert c1["dual_verified"] is True
    # 32 B VarArray header + 128 * 8 B = 1056 B exact constant bound!
    assert c1["hwm_bytes_const"] == 1056, f"expected 1056 B, got {c1}"
    c2 = an["aara"]["functions"]["bounded_loop_alloc"]
    assert c2["degree"] == 0
    assert c2["dual_verified"] is True
    assert c2["hwm_bytes_const"] <= 2048

    # Negative control 1: removing `requires(n <= 128)` fails deg=0 budget!
    src_no_req = """
#[aara(deg = 0, budget = 2048)]
fn unbounded_vararray(n: i64) -> i64 {
    buf := i64[..n]
    0
}
"""
    try:
        compile_source(src_no_req, filename="no_req.zc", check_only=True)
        raise AssertionError("expected E5001 without requires(n <= 128)")
    except ZcError as err:
        assert any(d.code == "E5001" for d in err.diagnostics)

    # Negative control 2: `requires(n >= 0 and n <= 512)` needs 4128 B > 2048 B -> E5001!
    src_too_large = """
#[aara(deg = 0, budget = 2048)]
fn too_big_req(n: i64) -> i64
    requires(n >= 0 and n <= 512)
{
    buf := i64[..n]
    0
}
"""
    try:
        compile_source(src_too_large, filename="big_req.zc", check_only=True)
        raise AssertionError("expected E5001 when requires upper bound exceeds budget")
    except ZcError as err:
        assert any(d.code == "E5001" for d in err.diagnostics)

    print("[PASS] requires(n <= 128) tightens AARA to exact 1056 B deg=0 bound (negative controls E5001 verified)")


# ---------------------------------------------------------------------------
# 3. Live `#[ram_budget(...)]` (Positional & Keyed), 1-Byte Overflow `E5601`, & Phase Overlay
# ---------------------------------------------------------------------------


def test_ram_budget_attr_exact_boundary_and_phase_overlay() -> None:
    # 3a. Positional `#[ram_budget(65536)]` and keyed `#[ram_budget(bytes = 65536)]`
    src_pos = """
const LUT: [i64; 128] := [1i64; 128]

#[ram_budget(65536)]
fn main() -> i64 {
    a := [0i64; 128]
    a[0] + LUT[0]
}
"""
    prog_pos = parse_source(src_pos, filename="pos.zc")
    budgets_pos = extract_program_ram_budgets(prog_pos)
    assert len(budgets_pos) == 1 and budgets_pos[0][1] == 65536

    src_keyed = src_pos.replace("#[ram_budget(65536)]", "#[ram_budget(bytes = 65536)]")
    prog_keyed = parse_source(src_keyed, filename="keyed.zc")
    budgets_keyed = extract_program_ram_budgets(prog_keyed)
    assert len(budgets_keyed) == 1 and budgets_keyed[0][1] == 65536

    # Exact total = LUT (1024 B static_globals) + a (1024 B overlay) = 2048 B
    rc, _, an, _ = compile_source(src_pos, filename="pos.zc", check_only=True, dump_analysis=True)
    assert rc == EXIT_OK and an is not None
    exact_total = an["ram_budget"]["total_bytes"]
    assert exact_total == 2048, f"expected exact 2048 B, got {exact_total}"

    # Exact boundary pass (total == budget == 2048)
    src_exact = src_pos.replace("65536", str(exact_total))
    rc_ex, _, _, _ = compile_source(src_exact, filename="exact.zc", check_only=True)
    assert rc_ex == EXIT_OK

    # Exact 1-byte overflow (budget = 2047) -> E5601!
    src_over = src_pos.replace("65536", str(exact_total - 1))
    try:
        compile_source(src_over, filename="over.zc", check_only=True)
        raise AssertionError("expected E5601 on 1-byte RAM budget overflow")
    except ZcError as err:
        assert err.exit_code == EXIT_AARA
        assert any(d.code == "E5601" for d in err.diagnostics)
        assert "1 B" in err.diagnostics[0].message

    # 3b. CLI `--ram-budget` override (pass and 1-byte overflow)
    with tempfile.TemporaryDirectory(prefix="zc_rb_cli_") as td:
        fp = Path(td) / "prog.zc"
        fp.write_text(src_pos, encoding="utf-8")
        rc_p, _, err_p = _run_cli(["--check-only", "--ram-budget", str(exact_total), str(fp)])
        assert rc_p == EXIT_OK, f"CLI --ram-budget exact failed: {err_p}"
        rc_f, _, err_f = _run_cli(["--check-only", "--ram-budget", str(exact_total - 1), str(fp)])
        assert rc_f == EXIT_AARA and "E5601" in err_f

    # 3c. Real `.zc` phase-scheduled table columns get overlaid across disjoint waves!
    src_phases = """
table Buf [cap 256] {
    state Active {
        stage0: i64
        stage1: i64
        out_val: i64
    }
}

phase Init
    writes(Buf.Active.stage0)
{
    for e in Buf.Active {
        e.stage0 = 1
    }
}

phase Bridge
    reads(Buf.Active.stage0)
    writes(Buf.Active.stage1)
{
    for e in Buf.Active {
        e.stage1 = e.stage0 + 2
    }
}

phase Finalize
    reads(Buf.Active.stage1)
    writes(Buf.Active.out_val)
{
    for e in Buf.Active {
        e.out_val = e.stage1 * 3
    }
}

#[ram_budget(4096)]
fn main() -> i64 {
    run_phases(Init, Bridge, Finalize)
    0
}
"""
    # Each column is 256 * 8 = 2048 B. Naive = 6144 B (> 4096 B!).
    # Wave 0: Init (stage0: [0..1]); Wave 1: Bridge (stage0: [0..1], stage1: [1..2]);
    # Wave 2: Finalize (stage1: [1..2], out_val: [2..2]).
    # stage0 [0..1] and out_val [2..2] are DISJOINT -> overlay = 4096 B (saves 2048 B!), passes #[ram_budget(4096)]!
    prog_p = parse_source(src_phases, filename="phases.zc")
    tc_p = check_program(prog_p)
    qr_p = analyze_qtt_regions(prog_p, tc_p)
    sc_p = analyze_storage_coloring(prog_p, tc_p, qr_p)
    aara_p = verify_aara_bounds(prog_p, tc_p, qr_p)
    ph_p = analyze_phase_schedules(prog_p, tc_p)
    rb_p = analyze_program_mem_budget(prog_p, tc_p, sc_p, aara_p, phase_rep=ph_p, enforce=True)
    assert rb_p.is_ok
    assert verify_overlay_disjoint(rb_p.overlay_plan)
    assert rb_p.overlay_plan.naive_overlay_bytes == 6144
    assert rb_p.overlay_bytes == 4096
    assert rb_p.overlay_plan.saved_bytes == 2048

    print("[PASS] Live #[ram_budget] (positional & keyed), 1-byte overflow E5601, --ram-budget, and phase-table overlay (6144 B -> 4096 B)")


# ---------------------------------------------------------------------------
# 4. `zc mem-plan <file.zc>` on Real `.zc` Programs (Human & `--diag=ai`)
# ---------------------------------------------------------------------------


def test_zc_mem_plan_on_zc_file() -> None:
    src = """
const WEIGHTS: [i32; 64] := [7i32; 64]

#[ram_budget(4096)]
fn kernel(a: const i64[], out: i64[], n: i64) -> i64 {
    tmp := i64[..512]
    for i in 0..n {
        tmp[i] = a[i] + 1
    }
    for i in 0..n {
        out[i] = tmp[i] * 2
    }
    out[0] + i64(WEIGHTS[0])
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_mp_zc_") as td:
        fp = Path(td) / "kernel.zc"
        fp.write_text(src, encoding="utf-8")

        # Human byte-by-byte RAM map
        rc_h, out_h, err_h = _run_cli(["mem-plan", str(fp)])
        assert rc_h == EXIT_OK, f"zc mem-plan human failed: {err_h}"
        assert "Static RAM Budget Report: PASS" in out_h
        assert "Memory Map:" in out_h
        assert "fusion_elided" in out_h

        # `--diag=ai` JSON output
        rc_ai, out_ai, err_ai = _run_cli(["mem-plan", str(fp), "--diag=ai"])
        assert rc_ai == EXIT_OK and not err_ai
        parsed = json.loads(out_ai)
        assert parsed["status"] == "ok"
        assert parsed["overlay_disjoint_verified"] is True
        assert parsed["ram_budget"]["static_globals_bytes"] == 256  # 64 * 4 B
        assert parsed["ram_budget"]["total_bytes"] == 256  # tmp was fused & elided!
        assert parsed["fusion"]["contracted_temp_count"] == 1

        # `--ram-budget 255` -> 1-byte overflow E5601
        rc_fail, out_fail, _ = _run_cli(["mem-plan", str(fp), "--ram-budget", "255", "--diag=ai"])
        assert rc_fail == EXIT_AARA
        pf = json.loads(out_fail)
        assert pf["status"] == "error"
        assert any(d["code"] == "E5601" for d in pf["diagnostics"])

    print("[PASS] zc mem-plan <file.zc> verified (human RAM map, --diag=ai JSON, 1-byte overflow E5601)")


# ---------------------------------------------------------------------------
# 5. Upgraded `zc verify --emit-proof-cert` (Farkas BCE/par_for + Contracts + AARA)
# ---------------------------------------------------------------------------


def test_zc_verify_emits_farkas_bce_and_aara_certs() -> None:
    src = """
fn scale_and_sum(out: i64[], k: i64) -> i64
    requires(k >= 0)
    ensures(result >= 0)
{
    for i in 0..len(out) {
        out[i] = out[i] * 2
    }
    k
}

fn par_fill_pairs(out: i64[], n: i64) -> i64
    requires(n >= 0 and n <= 128)
    ensures(result == n)
{
    par for i in 0..n {
        out[2 * i] = i * 3
        out[2 * i + 1] = i * 3 + 1
    }
    n
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_ver_cert_") as td:
        td_p = Path(td)
        fp = td_p / "verified.zc"
        cert_p = td_p / "cert.json"
        fp.write_text(src, encoding="utf-8")

        rc, out_s, err_s = _run_cli(
            ["verify", str(fp), "--emit-proof-cert", str(cert_p), "--diag=ai"]
        )
        assert rc == EXIT_OK, f"zc verify failed: {err_s}\n{out_s}"
        assert cert_p.is_file()
        bundle = json.loads(cert_p.read_text(encoding="utf-8"))
        assert bundle["kind"] == "bundle"
        assert bundle["farkas_bce_par_count"] >= 1, f"expected BCE/par_for certs: {bundle}"
        assert bundle["contract_cert_count"] >= 1, f"expected contract certs: {bundle}"
        assert len(bundle["certificates"]) == (
            bundle["farkas_bce_par_count"] + bundle["contract_cert_count"]
        )
        assert bundle["aara"]["all_dual_verified"] is True
        assert "scale_and_sum" in bundle["aara"]["functions"]
        assert "par_fill_pairs" in bundle["aara"]["functions"]

        # Independent exact-integer certificate audit via `zc verify --check-cert`
        assert verify_contract_cert_bundle(bundle) is True
        rc_chk, out_chk, err_chk = _run_cli(["verify", "--check-cert", str(cert_p), "--diag=ai"])
        assert rc_chk == EXIT_OK and not err_chk
        assert json.loads(out_chk)["valid"] is True

    print("[PASS] zc verify --emit-proof-cert includes BCE/par_for Farkas + contract + AARA certs (independently audited)")


# ---------------------------------------------------------------------------
# 6. Unified `zc audit <file.zc>` + `pack_kolmogorov` Const-LUT Advisor
# ---------------------------------------------------------------------------


def test_zc_audit_unified_pipeline_and_kolmogorov_lut_advisor() -> None:
    # Build a 128-element exact quadratic integer LUT (512 B raw -> compressed dramatically!)
    lut_elems = ", ".join(str((i * i + 3 * i + 5) >> 2) for i in range(128))
    src = f"""
const QUAD_LUT: [i32; 128] := [{lut_elems}]

table Work [cap 128] {{
    state Ready {{
        in_v: i64
        out_v: i64
    }}
}}

phase Load
    writes(Work.Ready.in_v)
{{
    for e in Work.Ready {{
        e.in_v = 1
    }}
}}

phase Process
    reads(Work.Ready.in_v)
    writes(Work.Ready.out_v)
{{
    for e in Work.Ready {{
        e.out_v = e.in_v * 2
    }}
}}

fn clamp_pos(x: i64) -> i64
    requires(x >= 0)
    ensures(result >= 0)
{{
    if x > 100 {{ 100 }} else {{ x }}
}}

fn fused_step(a: const i64[], out: i64[], n: i64) -> i64
    requires(n >= 1 and n <= 128)
{{
    tmp := i64[..128]
    for i in 0..n {{
        tmp[i] = a[i] + 5
    }}
    for i in 0..n {{
        out[i] = tmp[i] * 2
    }}
    out[0] + i64(QUAD_LUT[0])
}}

#[ram_budget(65536)]
fn main() -> i64 {{
    run_phases(Load, Process)
    clamp_pos(42)
}}
"""
    with tempfile.TemporaryDirectory(prefix="zc_audit_") as td:
        td_p = Path(td)
        fp = td_p / "audit_app.zc"
        cert_p = td_p / "audit_cert.json"
        fp.write_text(src, encoding="utf-8")

        # AI JSON mode
        rc_ai, out_ai, err_ai = _run_cli(
            ["audit", str(fp), "--emit-cert", str(cert_p), "--diag=ai"]
        )
        assert rc_ai == EXIT_OK, f"zc audit --diag=ai failed: {err_ai}\n{out_ai}"
        data = json.loads(out_ai)
        assert data["status"] == "ok"
        assert data["typecheck"]["fn_count"] >= 3
        assert data["loop_fusion"]["fused_group_count"] >= 1
        assert data["loop_fusion"]["contracted_temp_count"] == 1
        assert data["contracts"]["proved_count"] >= 1
        assert data["aara"]["all_dual_verified"] is True
        assert data["phases"] is not None and data["phases"]["phase_count"] == 2
        assert data["mem_budget"]["status"] == "ok"
        assert data["farkas_certs"]["total_count"] >= 1

        # Kolmogorov LUT advisor checks
        kluts = data["kolmogorov_luts"]
        assert kluts["candidate_count"] == 1
        cand = kluts["candidates"][0]
        assert cand["const_name"] == "QUAD_LUT"
        assert cand["length"] == 128
        assert cand["raw_bytes"] == 512  # 128 * 4 B
        assert cand["packed_bytes"] < cand["raw_bytes"]
        assert cand["saved_bytes"] == cand["raw_bytes"] - cand["packed_bytes"]
        assert cand["saved_bytes"] > 400
        assert cand["worth_packing"] is True

        # Emitted cert bundle passes independent exact-integer verifier
        cert_bundle = json.loads(cert_p.read_text(encoding="utf-8"))
        assert verify_contract_cert_bundle(cert_bundle) is True
        assert cert_bundle["kolmogorov_luts"]["candidate_count"] == 1

        # Human output mode
        rc_h, out_h, err_h = _run_cli(["audit", str(fp)])
        assert rc_h == EXIT_OK and not err_h
        assert "ZC Unified Audit" in out_h
        assert "QUAD_LUT[128]" in out_h

        # Tight --ram-budget override triggers E5601
        rc_tight, out_tight, _ = _run_cli(["audit", str(fp), "--ram-budget", "64", "--diag=ai"])
        assert rc_tight == EXIT_AARA
        d_tight = json.loads(out_tight)
        assert d_tight["status"] == "error"
        assert any(d["code"] == "E5601" for d in d_tight["diagnostics"])

    print(
        f"[PASS] zc audit unified pipeline + Kolmogorov LUT advisor "
        f"(QUAD_LUT: {cand['raw_bytes']} B -> {cand['packed_bytes']} B, family={cand['family']}, saved={cand['saved_bytes']} B)"
    )


# ---------------------------------------------------------------------------
# 7. `buildsys` (`zc build` & `zc test`) 100% Parity with `zc <file.zc>`
# ---------------------------------------------------------------------------


def test_buildsys_fusion_contracts_and_ram_budget_parity() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_bs_parity_") as td:
        proj = Path(td) / "demo_proj"
        (proj / "src").mkdir(parents=True)
        (proj / "tests").mkdir(parents=True)
        (proj / "zc.toml").write_text(
            '[package]\nname = "demo_proj"\nversion = "0.1.0"\n\n[build]\nopt = "O2"\n',
            encoding="utf-8",
        )
        main_src = """
#[ram_budget(512)]
#[aara(budget = 512)]
fn fused_work(a: const i64[], out: i64[], n: i64) -> i64
    requires(n >= 1 and n <= 16)
    ensures(result >= 0)
{
    tmp := i64[..1024]
    for i in 0..n {
        tmp[i] = a[i] * 2 + 1
    }
    for i in 0..n {
        out[i] = tmp[i] + 3
    }
    n
}

fn main() -> i64 {
    a := [0i64; 16]
    out := [0i64; 16]
    for i in 0..16 {
        a[i] = i
    }
    _ := fused_work(a, out, 16)
    // a[5] = 5 -> tmp[5] = 11 -> out[5] = 14
    if out[5] == 14 { 0 } else { 1 }
}
"""
        (proj / "src" / "main.zc").write_text(main_src, encoding="utf-8")

        test_src = """
#[ram_budget(512)]
#[aara(budget = 512)]
fn test_fused_parity() -> i64 {
    a := [0i64; 8]
    out := [0i64; 8]
    for i in 0..8 {
        a[i] = i + 1
    }
    tmp := i64[..1024]
    for i in 0..8 {
        tmp[i] = a[i] * 4
    }
    for i in 0..8 {
        out[i] = tmp[i] + 2
    }
    if out[7] == 34 { 0 } else { 1 }
}
"""
        (proj / "tests" / "test_parity.zc").write_text(test_src, encoding="utf-8")

        # `zc build` succeeds because fusion elides `tmp := i64[..1024]` BEFORE storage/AARA/ram_budget!
        manifest = load_manifest(proj / "zc.toml")
        res = build_project(manifest, quiet=True)
        assert res.output_path.is_file()
        run_p = subprocess.run([str(res.output_path)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert run_p.returncode == 0, f"built binary failed rc={run_p.returncode}"

        # `zc test` succeeds with identical parity!
        tr_rc, outcomes = test_project(manifest, stream=io.StringIO())
        assert tr_rc == EXIT_OK and len(outcomes) >= 1 and all(o.passed for o in outcomes), (
            f"zc test failed: rc={tr_rc}, outcomes={outcomes}"
        )

        # Negative control: `zc build` rejects #[ram_budget(16)] overflow with E5601
        bad_src = main_src.replace("#[ram_budget(512)]", "#[ram_budget(16)]")
        (proj / "src" / "main.zc").write_text(bad_src, encoding="utf-8")
        try:
            build_project(manifest, quiet=True)
            raise AssertionError("expected zc build to reject #[ram_budget(16)] with E5601")
        except ZcError as err:
            assert any(d.code == "E5601" for d in err.diagnostics)

    print("[PASS] buildsys (zc build & zc test) 100% parity with zc <file.zc> (fusion, contracts, AARA, #[ram_budget])")


# ---------------------------------------------------------------------------
# 8. Enriched `neurosym.run_agent_loop` & `zc agent-loop --diag=ai`
# ---------------------------------------------------------------------------


def test_enriched_agent_loop() -> None:
    ok_src = """
#[ram_budget(4096)]
fn fused_agent(a: const i64[], out: i64[], n: i64) -> i64
    requires(n >= 1 and n <= 64)
    ensures(result >= 1)
{
    tmp := i64[..512]
    for i in 0..n {
        tmp[i] = a[i] + 2
    }
    for i in 0..n {
        out[i] = tmp[i] * 3
    }
    n
}
"""
    rep = run_agent_loop(ok_src, filename="agent_ok.zc")
    # Preserve every existing JSON key
    for key in (
        "status",
        "file",
        "exit_code",
        "diagnostics",
        "holes",
        "synthesized_fixes",
        "contracts",
        "proof_cert_ready",
        "elapsed_ms",
    ):
        assert key in rep, f"missing legacy key `{key}` in run_agent_loop"

    assert rep["status"] == "ok"
    assert rep["proof_cert_ready"] is True
    assert rep["aara"]["status"] == "ok"
    assert rep["aara"]["max_hwm_bytes"] == 0
    assert rep["aara"]["all_dual_verified"] is True
    assert rep["fusion"]["fused_group_count"] == 1
    assert rep["fusion"]["elided_temp_count"] == 1
    assert rep["fusion"]["contracted_temps"] == ["tmp"]
    assert rep["ram_budget"] is not None
    assert rep["ram_budget"]["status"] == "ok"
    assert rep["diag_explain"] == {}

    # Error case: verify `diag_explain` populated for active error code (E2001 & E5601)
    type_err_src = "fn bad(x: i64) -> bool { x + 1 }"
    rep_err = run_agent_loop(type_err_src, filename="agent_err.zc")
    assert rep_err["status"] == "error"
    assert "E2001" in rep_err["diag_explain"]
    assert "fix" in rep_err["diag_explain"]["E2001"]

    # RAM budget overflow via `ram_budget` arg -> E5601 + diag_explain["E5601"]
    big_const_src = "const BIG: [i64; 64] := [1i64; 64]\nfn main() -> i64 { BIG[0] }\n"
    rep_rb = run_agent_loop(big_const_src, filename="agent_rb.zc", ram_budget=128)
    assert rep_rb["status"] == "error"
    assert rep_rb["exit_code"] == EXIT_AARA
    assert rep_rb["proof_cert_ready"] is False
    assert rep_rb["ram_budget"]["status"] == "error"
    assert "E5601" in rep_rb["diag_explain"]

    # CLI `zc agent-loop --ram-budget 128 --diag=ai`
    with tempfile.TemporaryDirectory(prefix="zc_al_cli_") as td:
        fp = Path(td) / "ok.zc"
        fp.write_text(ok_src, encoding="utf-8")
        rc, out_s, err_s = _run_cli(["agent-loop", str(fp), "--diag=ai"])
        assert rc == EXIT_OK and not err_s
        cli_j = json.loads(out_s)
        assert cli_j["aara"]["status"] == "ok"
        assert cli_j["fusion"]["elided_temp_count"] == 1
        assert cli_j["ram_budget"]["status"] == "ok"

    print("[PASS] Enriched neurosym.run_agent_loop & zc agent-loop (aara, fusion, ram_budget, diag_explain)")


# ---------------------------------------------------------------------------
# 9. Zero-Float AST Audit on `mem_budget.py` & `neurosym.py`
# ---------------------------------------------------------------------------


def test_zero_float_ast_audit() -> None:
    for rel in ("zclang/mem_budget.py", "zclang/neurosym.py"):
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
    print("[PASS] Zero-float AST audit passed on zclang/mem_budget.py & zclang/neurosym.py")


def main() -> None:
    test_fusion_eliminates_ghost_buffer_for_aara_storage_and_ram_budget()
    test_requires_tightens_aara_bounds()
    test_ram_budget_attr_exact_boundary_and_phase_overlay()
    test_zc_mem_plan_on_zc_file()
    test_zc_verify_emits_farkas_bce_and_aara_certs()
    test_zc_audit_unified_pipeline_and_kolmogorov_lut_advisor()
    test_buildsys_fusion_contracts_and_ram_budget_parity()
    test_enriched_agent_loop()
    test_zero_float_ast_audit()
    print("\nALL COMPILER INTERCONNECT TESTS PASSED!")


if __name__ == "__main__":
    main()
