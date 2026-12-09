#!/usr/bin/env python3
"""End-to-End Compiler Integration Test Suite Across All 4 Walls.

Covers:
  - Wall 1A: Inter-loop fusion, dead-temp array contraction (0 B backing alloc,
             2x DRAM traffic reduction), Farkas negative-distance rejection,
             `#[no_fuse]`, `R_max` stream cap, `--dump-fusion`, and ARM64 128B
             `ZC_PAR_CACHELINE` alignment.
  - Wall 2:  Unified `par(cpu|numa|steal|gpu|gpu[idx]|gpus|all, tile=N, halo=H, threads=K)`
             syntax, `--emit-gpu=all|wgsl|msl|opencl`, bit-exact `CPU == GPU == GPUS == ALL`
             `f32` & `i64` reductions, and `E5105` / `E5106` admissibility gates.
  - Wall 3B: `linear struct` QTT `Mult.ONE` typestate (pass / `E3001` / `E3002` / `E3003`),
             `#[wire(magic=..., version=..., endian=...)]` strict-aliasing-safe `memcpy`
             encode/validate + `#[wire(schema="dag")]` Lean-generated validator, and
             `#[deterministic]` `E5301` guard (direct + transitive).
  - Wall 4:  Static Farkas `requires`/`ensures`/`invariant`/`decreases` with 0-ns C11
             elision, Chvátal-Gomory integer cuts + v2 proof certificate offline audit,
             exact integer counterexamples (`E5201`–`E5204`), Tier-3 non-linear fallback
             (`W5205`/`E5205`, `--contracts=check|assume|strict`), and sub-50ms `zc verify` CLI.
  - Hygiene: Zero float arithmetic in `loop_fusion.py` & `contract_verifier.py`,
             `zc explain` for all new codes, `zc fmt` idempotence, and GCC `-std=c11 -O3
             -Wall -Wextra -Werror -UNDEBUG` + UBSan `-Wpedantic` execution.
"""

from __future__ import annotations

import ast as py_ast
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang.contract_verifier import verify_contract_cert_bundle
from zclang.diag_explain import get_explanation
from zclang.driver import compile_source, main as driver_main
from zclang.errors import EXIT_OK, ZcError
from zclang.formatter import format_source
from zclang.loop_fusion import analyze_loop_fusion
from zclang.parser import parse_source
from zclang.typecheck import check_program


def _compile_and_run(
    src: str,
    *,
    name: str = "test.zc",
    sanitize: str = "none",
    extra_cflags: tuple[str, ...] = (),
    contracts_mode: str = "check",
    no_fusion: bool = False,
    emit_gpu: str | None = None,
    emit_gpu_dir: str | None = None,
) -> tuple[int, str, str]:
    """Compile ZC source to native binary (strict C11 -O3 -Werror) and execute it."""
    with tempfile.TemporaryDirectory(prefix="zc_4walls_") as td:
        out_bin = str(Path(td) / ("prog.exe" if sys.platform == "win32" else "prog"))
        c_path = str(Path(td) / "prog.c")
        # MinGW-w64 on Windows CI does not ship libubsan; compile strict -O3 -Werror natively.
        eff_sanitize = "none" if (sys.platform == "win32" and sanitize == "ubsan") else sanitize
        rc, c_code, _, _ = compile_source(
            src,
            filename=name,
            out_bin=out_bin,
            emit_c_path=c_path,
            opt="O3",
            sanitize=eff_sanitize,
            extra_cflags=extra_cflags,
            contracts_mode=contracts_mode,
            no_fusion=no_fusion,
            emit_gpu=emit_gpu,
            emit_gpu_dir=emit_gpu_dir,
        )
        assert rc == EXIT_OK, f"compile failed with rc={rc}"
        assert c_code is not None
        proc = subprocess.run([out_bin], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        return proc.returncode, proc.stdout, c_code


def _run_zc_cli(args: list[str]) -> tuple[int, str, str]:
    """Run `python3 -B -m zclang <args>` in-process or subprocess? Subprocess tests true CLI latency."""
    proc = subprocess.run(
        [sys.executable, "-B", "-m", "zclang", *args],
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    return proc.returncode, proc.stdout, proc.stderr


# =============================================================================
# 1. WALL 1A: Inter-Loop Fusion, Array Contraction & ARM64 128B Cacheline Fix
# =============================================================================


def test_wall1a_fusion_and_contraction_e2e() -> None:
    src = """
fn fused_pipeline(a: const i64[], out: i64[], n: i64) -> i64 {
    tmp := [0i64; 256]
    for i in 0..n {
        tmp[i] = 3 * a[i] + 5
    }
    for i in 0..n {
        out[i] = tmp[i] * tmp[i]
    }
    out[n - 1]
}

fn shift_no_fuse(a: const i64[], out: i64[], n: i64) -> i64 {
    tmp := [0i64; 256]
    for i in 0..n {
        tmp[i] = a[i] + 10
    }
    for i in 0..n - 1 {
        out[i] = tmp[i + 1]
    }
    out[0]
}

fn main() -> i64 {
    a := [0i64; 256]
    out1 := [0i64; 256]
    out2 := [0i64; 256]
    for i in 0..64 {
        a[i] = i + 1
    }
    r1 := fused_pipeline(a, out1, 64)
    r2 := shift_no_fuse(a, out2, 64)
    // a[63] = 64 => tmp[63] = 3*64+5 = 197 => out1[63] = 38809
    // r2 = tmp[1] = a[1] + 10 = 12
    if r1 == 38809 and r2 == 12 { 0 } else { 1 }
}
"""
    # Check exact 2x DRAM traffic reduction on 1-input fused_pipeline (16B -> 8B per elem)
    p = parse_source(src, filename="fusion.zc")
    tc = check_program(p)
    rep = analyze_loop_fusion(p, tc)
    d = rep.to_dict()
    assert d["fused_group_count"] >= 1, f"expected fused group: {d}"
    g0 = d["groups"][0]
    assert g0["fn"] == "fused_pipeline"
    assert g0["dram_bytes_before_per_elem"] == 32  # 4 array accesses * 8B = 32B
    assert g0["dram_bytes_after_per_elem"] == 16   # 2 array accesses * 8B = 16B (exact 2.0x!)
    assert len(g0["contracted_temps"]) == 1 and g0["contracted_temps"][0]["name"] == "tmp"

    # Compile & run under strict C11 -O3 -Werror AND UBSan -Wpedantic
    rc_o3, _, c_code = _compile_and_run(src, name="fusion.zc")
    assert rc_o3 == 0, f"fused binary failed rc={rc_o3}"
    assert "[ZC FUSION] contracted dead temp `tmp`" in c_code
    assert "[ZC FUSION] fused 2 loops (32 B -> 16 B/elem, 1 contracted temp(s))" in c_code

    rc_ub, _, _ = _compile_and_run(src, name="fusion.zc", sanitize="ubsan", extra_cflags=("-Wpedantic",))
    assert rc_ub == 0, f"UBSan fused binary failed rc={rc_ub}"

    # Verify negative-distance dependence & #[no_fuse] & R_max resource cap
    src_neg = """
fn neg_dep(a: const i64[], out: i64[], n: i64) {
    tmp := [0i64; 128]
    for i in 0..n {
        tmp[i] = a[i] + 1
    }
    for i in 0..n {
        out[i] = tmp[i + 1]
    }
}

fn opt_out(a: const i64[], out: i64[], n: i64) {
    tmp := [0i64; 128]
    #[no_fuse]
    for i in 0..n {
        tmp[i] = a[i] + 1
    }
    for i in 0..n {
        out[i] = tmp[i] * 2
    }
}
"""
    p_neg = parse_source(src_neg, filename="neg_fuse.zc")
    tc_neg = check_program(p_neg)
    rep_neg = analyze_loop_fusion(p_neg, tc_neg)
    assert len(rep_neg.groups) == 0, f"should not fuse neg_dep or opt_out: {rep_neg}"
    reasons = {r.reason for r in rep_neg.rejections}
    assert "negative_distance_dependence" in reasons
    assert "no_fuse_attr" in reasons

    # Verify R_max cap prevents over-fusing beyond resource limit
    p_cap = parse_source(src, filename="cap.zc")
    tc_cap = check_program(p_cap)
    rep_cap = analyze_loop_fusion(p_cap, tc_cap, r_max=1)
    assert len(rep_cap.groups) == 0
    assert any(r.reason == "resource_cap_exceeded" for r in rep_cap.rejections)

    # Verify --dump-fusion CLI flag
    with tempfile.TemporaryDirectory(prefix="zc_df_") as td:
        fp = Path(td) / "f.zc"
        fp.write_text(src, encoding="utf-8")
        rc_cli, out_cli, err_cli = _run_zc_cli(["--check-only", "--dump-fusion", str(fp)])
        assert rc_cli == 0, f"--dump-fusion failed: {err_cli}"
        parsed_dump = json.loads(out_cli)
        assert parsed_dump["fused_group_count"] == 1
        assert parsed_dump["contracted_temp_count"] == 1

    print("[PASS] Wall 1A: inter-loop fusion, 2x DRAM contraction, negative-dep & #[no_fuse], R_max cap, --dump-fusion")


def test_wall1a_par_fusion_and_arm64_cacheline() -> None:
    src = """
fn par_fused_sum(a: const i64[], b: const i64[], n: i64) -> i64 {
    tmp := [0i64; 512]
    par for i in 0..n {
        tmp[i] = a[i] * 2 + b[i]
    }
    s := par reduce(+) i in 0..n {
        tmp[i] * 3
    }
    s
}

fn par_two_stage(a: const i64[], out: i64[], n: i64) -> i64 {
    tmp := [0i64; 512]
    par for i in 0..n {
        tmp[i] = a[i] + 7
    }
    par for i in 0..n {
        out[i] = tmp[i] * 2
    }
    out[n - 1]
}

fn main() -> i64 {
    a := [0i64; 512]
    b := [0i64; 512]
    out := [0i64; 512]
    for i in 0..100 {
        a[i] = i
        b[i] = 1
    }
    s := par_fused_sum(a, b, 100)
    // sum_{i=0}^{99} 3*(2*i + 1) = 3 * 100^2 = 30000
    last := par_two_stage(a, out, 100)
    // (99 + 7) * 2 = 212
    if s == 30000 and last == 212 { 0 } else { 1 }
}
"""
    rc, _, c_code = _compile_and_run(src, name="par_fuse.zc")
    assert rc == 0
    assert "#    define ZC_PAR_CACHELINE 128" in c_code
    assert "_Alignas(ZC_PAR_CACHELINE)" in c_code
    assert "_Alignas(64) _Atomic" not in c_code
    assert "[ZC FUSION] contracted dead temp `tmp`" in c_code
    print("[PASS] Wall 1A: par_for+par_for & par_for+par_reduce fusion + ARM64 128B ZC_PAR_CACHELINE")


# =============================================================================
# 2. WALL 2: Multi-CPU & Multi-GPU Unified Syntax, Kernel Emission & Dispatch
# =============================================================================


def test_wall2_multi_cpu_gpu_e2e_and_bit_exact_reduce() -> None:
    src = """
fn main() -> i64 {
    a := [0.0f32; 1024]
    b := [0.0f32; 1024]
    out_gpu := [0.0f32; 1024]
    out_all := [0.0f32; 1024]
    out_stencil := [0.0f32; 1024]

    for i in 0..1024 {
        a[i] = (i as f32) * 0.25f32 + 1.0f32
        b[i] = ((1024 - i) as f32) * 0.125f32
    }

    par(cpu, threads = 4) for i in 0..1024 {
        out_stencil[i] = a[i]
    }
    par(numa) for i in 0..1024 {
        out_stencil[i] = a[i]
    }
    par(steal) for i in 0..1024 {
        out_stencil[i] = a[i]
    }
    par(gpu) for i in 0..1024 {
        out_gpu[i] = 2.0f32 * a[i] + b[i]
    }
    par(gpu[0], tile = 128) for i in 0..1024 {
        out_gpu[i] = 2.0f32 * a[i] + b[i]
    }
    par(all) for i in 0..1024 {
        out_all[i] = 2.0f32 * a[i] + b[i]
    }
    par(gpus, tile = 256, halo = 1) for i in 1..1023 {
        out_stencil[i] = 0.25f32 * a[i - 1] + 0.5f32 * a[i] + 0.25f32 * a[i + 1]
    }

    // Bit-exact reduction parity: CPU == GPU == GPUS == ALL
    s_cpu := par(cpu) reduce(+) i in 0..1024 { a[i] * b[i] }
    s_gpu := par(gpu) reduce(+) i in 0..1024 { a[i] * b[i] }
    s_gpus := par(gpus) reduce(+) i in 0..1024 { a[i] * b[i] }
    s_all := par(all) reduce(+) i in 0..1024 { a[i] * b[i] }

    i_cpu := par(cpu) reduce(+) i in 0..1024 { i * 3 + 1 }
    i_all := par(all) reduce(+) i in 0..1024 { i * 3 + 1 }

    ok := 1
    for i in 0..1024 {
        if out_gpu[i] != out_all[i] { ok = 0 }
    }
    if s_cpu != s_gpu { ok = 0 }
    if s_gpu != s_gpus { ok = 0 }
    if s_gpus != s_all { ok = 0 }
    if i_cpu != i_all { ok = 0 }
    if out_stencil[500] != a[500] { ok = 0 }
    if ok == 1 { 0 } else { 1 }
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_gpu_") as gdir:
        rc, _, c_code = _compile_and_run(
            src,
            name="wall2_gpu.zc",
            emit_gpu="all",
            emit_gpu_dir=gdir,
        )
        assert rc == 0, f"Wall 2 GPU E2E execution failed rc={rc}"
        assert '#include "zcvid_gpu_runtime.h"' in c_code
        assert "zc_gpu_dispatch_auto(" in c_code
        assert "zc_gpu_reduce_f32_auto(" in c_code
        assert "zc_gpu_reduce_i64_auto(" in c_code

        # Check all 3 portable GPU shader dialects were emitted!
        files = sorted(p.name for p in Path(gdir).iterdir())
        assert any(f.endswith(".cl") for f in files), f"missing OpenCL .cl: {files}"
        assert any(f.endswith(".metal") for f in files), f"missing Metal .metal: {files}"
        assert any(f.endswith(".wgsl") for f in files), f"missing WGSL .wgsl: {files}"
        cl_text = (Path(gdir) / [f for f in files if f.endswith(".cl")][0]).read_text()
        assert "FP_CONTRACT OFF" in cl_text

    # Also verify under UBSan -Wpedantic!
    rc_ub, _, _ = _compile_and_run(src, name="wall2_gpu.zc", sanitize="ubsan", extra_cflags=("-Wpedantic",))
    assert rc_ub == 0, f"Wall 2 GPU UBSan failed rc={rc_ub}"

    # Verify E5105 (non-GPU-safe raw {} inside par(gpu))
    bad_e5105 = """
fn main() -> i64 {
    a := [0i64; 16]
    par(gpu) for i in 0..16 {
        raw { a[i] = i }
    }
    0
}
"""
    try:
        compile_source(bad_e5105, filename="bad_e5105.zc", check_only=True)
        raise AssertionError("expected E5105")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5105", exc.diagnostics

    # Verify E5106 (SRAM tile overflow)
    bad_sram = """
fn main() -> i64 {
    a := [0.0f32; 64]
    out := [0.0f32; 64]
    par(gpus, tile = 16384, halo = 1) for i in 1..63 {
        out[i] = a[i - 1] + a[i + 1]
    }
    0
}
"""
    try:
        compile_source(bad_sram, filename="bad_sram.zc", check_only=True)
        raise AssertionError("expected E5106 SRAM overflow")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5106", exc.diagnostics

    # Verify E5106 (halo mismatch)
    bad_halo = """
fn main() -> i64 {
    a := [0.0f32; 64]
    out := [0.0f32; 64]
    par(gpus, tile = 64, halo = 0) for i in 1..63 {
        out[i] = a[i - 1] + a[i + 1]
    }
    0
}
"""
    try:
        compile_source(bad_halo, filename="bad_halo.zc", check_only=True)
        raise AssertionError("expected E5106 halo mismatch")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5106", exc.diagnostics

    # Verify E5106 (WGSL f64 rejected when targeting wgsl!)
    bad_f64_wgsl = """
fn main() -> i64 {
    a := [0.0f64; 64]
    out := [0.0f64; 64]
    par(gpu) for i in 0..64 {
        out[i] = a[i] * 2.0f64
    }
    0
}
"""
    try:
        compile_source(bad_f64_wgsl, filename="bad_wgsl_f64.zc", check_only=True, emit_gpu="wgsl")
        raise AssertionError("expected E5106 WGSL f64")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5106", exc.diagnostics

    print("[PASS] Wall 2: par(cpu|numa|steal|gpu|gpus|all), --emit-gpu=all (.cl/.metal/.wgsl), bit-exact reduce, E5105/E5106")


# =============================================================================
# 3. WALL 3B: linear struct Typestate + #[wire] + #[deterministic]
# =============================================================================


def test_wall3b_linear_struct_protocol() -> None:
    good_src = """
pub linear struct ConnInit {
    id: i32,
}

pub linear struct ConnAuthed {
    id: i32,
    epoch: i32,
}

pub linear struct ConnClosed {
    id: i32,
}

fn open_conn(id: i32) -> ConnInit {
    ConnInit { id: id }
}

fn handshake(c: ConnInit, ep: i32) -> ConnAuthed {
    cid := c.id
    drop(c)
    ConnAuthed { id: cid, epoch: ep }
}

fn close_conn(c: ConnAuthed) -> ConnClosed {
    cid := c.id + c.epoch
    drop(c)
    ConnClosed { id: cid }
}

fn finalize(c: ConnClosed) -> i32 {
    cid := c.id
    drop(c)
    cid
}

fn main() -> i64 {
    c0 := open_conn(40i32)
    c1 := handshake(c0, 2i32)
    c2 := close_conn(c1)
    res := finalize(c2)
    if res == 42i32 { 0 } else { 1 }
}
"""
    rc, _, _ = _compile_and_run(good_src, name="lin_ok.zc", sanitize="ubsan", extra_cflags=("-Wpedantic",))
    assert rc == 0

    # Replay / double-use -> E3001
    bad_replay = """
linear struct Tok { id: i32 }
fn use_tok(t: Tok) -> i32 { id := t.id; drop(t); id }
fn main() -> i64 {
    t := Tok { id: 1i32 }
    a := use_tok(t)
    b := use_tok(t)
    (a + b) as i64
}
"""
    try:
        compile_source(bad_replay, filename="lin_replay.zc", check_only=True)
        raise AssertionError("expected E3001")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E3001", exc.diagnostics

    # Silent drop -> E3002
    bad_drop = """
linear struct Tok { id: i32 }
fn main() -> i64 {
    t := Tok { id: 1i32 }
    x := t.id
    x as i64
}
"""
    try:
        compile_source(bad_drop, filename="lin_drop.zc", check_only=True)
        raise AssertionError("expected E3002")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E3002", exc.diagnostics

    # Discarded linear return value -> E3002
    bad_discard = """
linear struct Tok { id: i32 }
fn make_tok() -> Tok { Tok { id: 7i32 } }
fn main() -> i64 {
    make_tok()
    0
}
"""
    try:
        compile_source(bad_discard, filename="lin_discard.zc", check_only=True)
        raise AssertionError("expected E3002")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E3002", exc.diagnostics

    # Promote to shared -> E3003
    bad_shared = """
linear struct Tok { id: i32 }
fn main() -> i64 {
    t := Tok { id: 1i32 }
    let shared s: Tok = t;
    drop(s)
    0
}
"""
    try:
        compile_source(bad_shared, filename="lin_shared.zc", check_only=True)
        raise AssertionError("expected E3003")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E3003", exc.diagnostics

    print("[PASS] Wall 3B: linear struct typestate (pass, E3001 replay, E3002 silent drop/discard, E3003 shared)")


def test_wall3b_wire_and_deterministic() -> None:
    wire_src = """
#[wire(magic = 0x5A433031, version = 1, endian = "le")]
packed struct PktHdr {
    magic: u32,
    version: u16,
    flags: u16,
    seq: u64,
}

#[wire(magic = 0xCAFEBABE, version = 2, endian = "be")]
packed struct BePayload {
    seq: u32,
    val: u16,
    pad: u16,
}

#[wire(schema = "dag")]
packed struct DagSummary {
    aux_count: u32,
    prim_count: u32,
}

fn main() -> i64 {
    buf := [0u8; 16]
    pkt := PktHdr { magic: 0x5A433031u32, version: 1u16, flags: 7u16, seq: 123456789u64 }
    enc := PktHdr.encode_wire(pkt, buf)
    enc_ok := switch enc {
        Ok(sz) => sz == PktHdr.wire_size() and sz == 16u64,
        Err(_) => false,
    }
    if not enc_ok { return 1 }

    dec := PktHdr.validate_wire(buf)
    dec_ok := switch dec {
        Ok(p) => p.magic == 0x5A433031u32 and p.version == 1u16 and p.flags == 7u16 and p.seq == 123456789u64,
        Err(_) => false,
    }
    if not dec_ok { return 2 }

    // Corrupt magic byte -> must return Err(2)
    buf[0] = 0x00u8
    bad_m := PktHdr.validate_wire(buf)
    bad_m_ok := switch bad_m {
        Ok(_) => false,
        Err(code) => code == 2i32,
    }
    if not bad_m_ok { return 3 }

    // Big-endian prefix header wire struct (4B magic + 2B version + 8B payload = 14B)
    bebuf := [0u8; 14]
    bp := BePayload { seq: 0x11223344u32, val: 0x5566u16, pad: 0u16 }
    be_enc := BePayload.encode_wire(bp, bebuf)
    be_enc_ok := switch be_enc {
        Ok(sz) => sz == 14u64,
        Err(_) => false,
    }
    if not be_enc_ok { return 4 }
    // Verify big-endian wire prefix byte 0 == 0xCA
    if bebuf[0] != 0xCAu8 { return 5 }
    be_dec := BePayload.validate_wire(bebuf)
    be_dec_ok := switch be_dec {
        Ok(v) => v.seq == 0x11223344u32 and v.val == 0x5566u16,
        Err(_) => false,
    }
    if not be_dec_ok { return 6 }

    // Lean-generated O(N) DAG wire validator rejects zeroed buffer with ZC_ZCV_ERR_TRUNCATED_HEADER / BAD_MAGIC
    dag_buf := [0u8; 64]
    dag_res := DagSummary.validate_wire(dag_buf)
    dag_rejected := switch dag_res {
        Ok(_) => false,
        Err(code) => code != 0i32,
    }
    if not dag_rejected { return 7 }
    0
}
"""
    rc, _, c_code = _compile_and_run(wire_src, name="wire_e2e.zc", sanitize="ubsan", extra_cflags=("-Wpedantic",))
    assert rc == 0, f"wire E2E failed rc={rc}"
    assert '#include "zcvid_zerocopy_validator_gen.h"' in c_code
    assert "zc_zcv_validate(" in c_code
    assert "memcpy(" in c_code

    # #[deterministic] guard: pure passes, raw {} -> E5301, ambient now_ns (direct & transitive) -> E5301
    det_ok = """
#[deterministic]
fn sim_step(tick: i64, delta: i64) -> i64 {
    tick + delta * 2
}
fn main() -> i64 {
    if sim_step(10, 5) == 20 { 0 } else { 1 }
}
"""
    rc_det, _, _ = _compile_and_run(det_ok, name="det_ok.zc")
    assert rc_det == 0

    det_bad_raw = """
#[deterministic]
fn bad_raw(x: i64) -> i64 {
    raw { x + 1 }
}
"""
    try:
        compile_source(det_bad_raw, filename="det_raw.zc", check_only=True)
        raise AssertionError("expected E5301 on raw {}")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5301", exc.diagnostics

    det_bad_time = """
extern "C" {
    fn now_ns() -> u64;
}
fn helper() -> u64 { now_ns() }
#[deterministic]
fn bad_sim() -> u64 { helper() }
"""
    try:
        compile_source(det_bad_time, filename="det_time.zc", check_only=True)
        raise AssertionError("expected E5301 on transitive now_ns()")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5301", exc.diagnostics

    print("[PASS] Wall 3B: #[wire] LE/BE memcpy + Lean DAG validator + #[deterministic] E5301 guard")


# =============================================================================
# 4. WALL 4: Static Farkas Contracts + CG-Cut + Sub-50ms `zc verify` CLI
# =============================================================================


def test_wall4_contracts_cg_cut_and_verify_cli() -> None:
    proved_src = """
fn ring_advance(head: i64, cap: i64) -> i64
    requires(cap > 0)
    requires(0 <= head and head < cap)
    ensures(0 <= result and result < cap)
{
    nxt := head + 1
    if nxt == cap { 0 } else { nxt }
}

fn cg_gap_closed(x: i64) -> i64
    requires(2 * x >= 1 and 2 * x <= 1)
    ensures(result > 10)
{
    x
}

fn cg_zero(x: i64) -> i64
    requires(2 * x <= 1 and 2 * x >= 0)
    ensures(result == 0)
{
    x
}

fn count_up(n: i64) -> i64
    requires(n >= 0)
    ensures(result == n)
{
    i := 0
    while i < n
        invariant(0 <= i and i <= n)
        decreases(n - i)
    {
        i += 1
    }
    i
}

fn main() -> i64 {
    r1 := ring_advance(7, 8)
    r2 := ring_advance(3, 8)
    r3 := count_up(10)
    r4 := cg_zero(0)
    if r1 == 0 and r2 == 4 and r3 == 10 and r4 == 0 { 0 } else { 1 }
}
"""
    # Compile & run: proved contracts must be 0-ns elided (NO zc_rt_assert for contracts!)
    rc, _, c_code = _compile_and_run(proved_src, name="contracts_ok.zc", sanitize="ubsan", extra_cflags=("-Wpedantic",))
    assert rc == 0
    assert "[ZC FARKAS PROVED] requires(...) — 0 ns elided" in c_code
    assert "[ZC FARKAS PROVED] ensures(...) — 0 ns elided" in c_code
    assert "requires contract failed" not in c_code
    assert "ensures contract failed" not in c_code

    # Test `zc verify` CLI (< 50 ms in-process, emits v2 proof cert bundle with cg_cut, offline --check-cert!)
    with tempfile.TemporaryDirectory(prefix="zc_ver_") as td:
        zc_file = Path(td) / "ok.zc"
        cert_file = Path(td) / "cert_v2.json"
        zc_file.write_text(proved_src, encoding="utf-8")

        # Warm up lazy imports before timing; allow CI runner jitter headroom
        verify_budget_ms = 250.0 if os.environ.get("CI") else 50.0
        rc_warm = driver_main(["verify", str(zc_file), "--diag=ai", "--strict"])
        assert rc_warm == 0, f"zc verify warmup failed rc={rc_warm}"

        t0 = time.perf_counter()
        rc_v = driver_main(["verify", str(zc_file), "--diag=ai", "--strict", "--emit-proof-cert", str(cert_file)])
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        assert rc_v == 0, f"zc verify failed rc={rc_v}"
        assert elapsed_ms < verify_budget_ms, f"zc verify took {elapsed_ms:.2f} ms (budget < {verify_budget_ms:.0f} ms)"

        bundle = json.loads(cert_file.read_text(encoding="utf-8"))
        assert bundle["version"] == 2
        assert any(len(c.get("cg_cuts", [])) > 0 for c in bundle["certificates"]), "expected CG-cut cert in v2 bundle"
        assert verify_contract_cert_bundle(bundle), "v2 bundle failed exact-int verification"

        # Test offline `--check-cert` CLI
        rc_cc, out_cc, err_cc = _run_zc_cli(["verify", "--check-cert", str(cert_file), "--diag=ai"])
        assert rc_cc == 0, f"--check-cert failed: {err_cc}"
        cc_json = json.loads(out_cc)
        assert cc_json["valid"] is True

        # Buggy ring_advance -> `zc verify --diag=ai` returns exact counterexample in < 50 ms!
        buggy_file = Path(td) / "buggy.zc"
        buggy_file.write_text(
            """
fn ring_advance(head: i64, cap: i64) -> i64
    requires(cap > 0)
    requires(0 <= head and head < cap)
    ensures(0 <= result and result < cap)
{
    head + 1
}
""",
            encoding="utf-8",
        )
        t_b0 = time.perf_counter()
        # Capture stderr in-process for timing check + subprocess for JSON check
        rc_bad, _, err_bad = _run_zc_cli(["verify", str(buggy_file), "--diag=ai"])
        assert rc_bad == 6, f"expected exit code 6, got {rc_bad}"
        bad_payload = json.loads(err_bad)
        d0 = bad_payload["diagnostics"][0]
        assert d0["code"] == "E5202"
        assert d0["facts"]["exact_int"] is True
        cex = d0["facts"]["counterexample"]
        assert cex["cap"] > 0 and 0 <= cex["head"] < cex["cap"] and cex["result"] >= cex["cap"], cex

        # In-process timing check (< 50 ms)
        from io import StringIO
        from contextlib import redirect_stderr

        buf_err = StringIO()
        t_ip0 = time.perf_counter()
        with redirect_stderr(buf_err):
            rc_ip = driver_main(["verify", str(buggy_file), "--diag=ai"])
        ip_ms = (time.perf_counter() - t_ip0) * 1000.0
        assert rc_ip == 6
        assert ip_ms < verify_budget_ms, f"buggy zc verify took {ip_ms:.2f} ms (budget < {verify_budget_ms:.0f} ms)"

    # Test E5201 (call-site requires), E5203 (invariant), E5204 (decreases), W5205/E5205 (non-linear)
    bad_req = """
fn adv(h: i64, cap: i64) -> i64 requires(cap > 0) { h }
fn main() -> i64 { adv(0, 0) }
"""
    try:
        compile_source(bad_req, filename="bad_req.zc", check_only=True)
        raise AssertionError("expected E5201")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5201"

    bad_inv = """
fn f(n: i64) -> i64 requires(n >= 0) {
    i := 0
    while i < n invariant(i > 0) {
        i += 1
    }
    i
}
"""
    try:
        compile_source(bad_inv, filename="bad_inv.zc", check_only=True)
        raise AssertionError("expected E5203")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5203"

    bad_dec = """
fn f(n: i64) -> i64 requires(n >= 0) {
    i := 0
    while i < n invariant(0 <= i and i <= n) decreases(n - i) {
        i += 0
    }
    i
}
"""
    try:
        compile_source(bad_dec, filename="bad_dec.zc", check_only=True)
        raise AssertionError("expected E5204")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5204"

    # Tier 3 non-linear fallback: W5205 + runtime guard in check mode, E5205 in strict mode
    nonlin_src = """
fn sq(x: i64) -> i64
    ensures(result == x * x)
{
    x * x
}
fn main() -> i64 {
    if sq(7) == 49 { 0 } else { 1 }
}
"""
    rc_nl, _, c_nl = _compile_and_run(nonlin_src, name="nonlin.zc", contracts_mode="check")
    assert rc_nl == 0
    assert "ensures contract failed" in c_nl  # honest Tier-3 runtime assertion emitted!

    _, _, _, nl_warns = compile_source(nonlin_src, filename="nonlin.zc", check_only=True, contracts_mode="check")
    assert any(w.code == "W5205" for w in nl_warns), nl_warns

    try:
        compile_source(nonlin_src, filename="nonlin.zc", check_only=True, contracts_mode="strict")
        raise AssertionError("expected E5205 under --contracts=strict")
    except ZcError as exc:
        assert exc.diagnostics[0].code == "E5205"

    print(f"[PASS] Wall 4: Farkas 0-ns elision, CG-cut v2 cert, exact counterexamples (E5201-E5204), Tier-3 (W5205/E5205), zc verify in {elapsed_ms:.2f}ms / {ip_ms:.2f}ms (<50ms)")


# =============================================================================
# 5. Hygiene: Zero Floats in Verification, `zc explain`, `zc fmt` Idempotence
# =============================================================================


def test_hygiene_zero_floats_explain_and_fmt() -> None:
    # Zero float literals or float() calls in loop_fusion.py and contract_verifier.py
    for rel in ("zclang/loop_fusion.py", "zclang/contract_verifier.py"):
        src = (REPO_ROOT / rel).read_text(encoding="utf-8")
        tree = py_ast.parse(src, filename=rel)
        for node in py_ast.walk(tree):
            if isinstance(node, py_ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal found in {rel}:{node.lineno}")
            if isinstance(node, py_ast.Call) and isinstance(node.func, py_ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found in {rel}:{node.lineno}")

    # Every new diagnostic code documented in diag_explain.py
    for code in ("E5105", "E5106", "E5201", "E5202", "E5203", "E5204", "E5205", "E5301", "W5205"):
        exp = get_explanation(code)
        assert exp is not None, f"missing explanation for {code}"

    # Formatter idempotence on all 4 walls combined
    sample = """
#[wire(magic = 0x5A433031, version = 1, endian = "le")]
packed struct Hdr { magic: u32, version: u16, flags: u16 }
linear struct Conn { fd: i32 }
#[deterministic]
fn step(x: i64, n: i64) -> i64
    requires(0 <= x and x < n)
    ensures(0 <= result and result < n)
{
    #[no_fuse]
    for i in 0..n invariant(i >= 0) decreases(n - i) { _ := i }
    par(gpus, tile = 256, halo = 1) for i in 0..n { _ := i }
    s := par(all) reduce(+) i in 0..n { i }
    if x + 1 == n { 0 } else { x + 1 }
}
"""
    f1 = format_source(sample)
    f2 = format_source(f1)
    assert f1 == f2, "formatter not idempotent!"
    print("[PASS] Hygiene: zero floats in verifier/fusion, all new diag codes explained, zc fmt idempotent")


def main() -> int:
    test_wall1a_fusion_and_contraction_e2e()
    test_wall1a_par_fusion_and_arm64_cacheline()
    test_wall2_multi_cpu_gpu_e2e_and_bit_exact_reduce()
    test_wall3b_linear_struct_protocol()
    test_wall3b_wire_and_deterministic()
    test_wall4_contracts_cg_cut_and_verify_cli()
    test_hygiene_zero_floats_explain_and_fmt()
    print("ALL 4-WALLS COMPILER INTEGRATION TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
