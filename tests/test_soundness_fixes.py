#!/usr/bin/env python3
"""Adversarial Red-Team Soundness Regression Suite for Wave 1 Workstream 2.

Tests all 4 soundness fixes in `zclang/contract_verifier.py` AND honest `#[ram_budget]`
with real C11 `ZcPhaseOverlayArena` `union` + `_Static_assert` emission in `zclang/codegen_c11.py`:
  1. CastExpr narrowing / sign-change erasure (`u8(x)` at `x=256`, `u8(-1)` vs widening `u8 -> i64`
     and Farkas-proved narrowing `0 <= x <= 255 -> u8(x)`).
  2. Wrapping arithmetic (`+%`, `-%`, `*%`) over finite bitwidths (`u8` wrap at `a == 255` fails closed
     to `RUNTIME_CHECKED`, while `requires(a < 255u8)` proves `PROVED_FARKAS`).
  3. Path truncation above `MAX_DNF_BRANCHES = 16` (5 sequential `if`s = 32 paths with a bug on
     branch #29 -> MUST fail-closed to `RUNTIME_CHECKED` with `"path_limit_exceeded"`, NEVER
     `PROVED_FARKAS`, and compiled C11 binary catches the runtime assertion!).
  4. Ignored mutations (`switch` / `MatchExpr` arms, `&x` mutable reference calls, `s.field = ...`,
     `a[i] = ...`) -> stale pre-mutation equalities MUST be invalidated!
  5. Honest `#[ram_budget]` + real C11 `ZcPhaseOverlayArena` `union` & `_Static_assert`:
     - `overlays_emitted=False` charges full un-overlaid RAM (ZERO fake PASS, E5601!).
     - `overlays_emitted=True` wired through `emit_c11` emits strict ISO C11 `union ZcPhaseOverlayArena`
       + `_Static_assert(sizeof(ZcPhaseOverlayArena) == ...)` + `_Static_assert(... <= ZC_RAM_BUDGET_BYTES)`
       and compiles cleanly under `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic` + UBSan!
"""

from __future__ import annotations

import ast as py_ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Dict, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.aara_verifier import verify_aara_bounds
from zclang.codegen_c11 import emit_c11
from zclang.contract_verifier import (
    TIER_PROVED,
    TIER_RUNTIME,
    verify_contracts,
)
from zclang.driver import compile_source
from zclang.errors import EXIT_AARA, EXIT_OK, ZcError
from zclang.loop_fusion import analyze_loop_fusion
from zclang.mem_budget import analyze_program_mem_budget, verify_overlay_disjoint
from zclang.parser import parse_source
from zclang.phase_scheduler import analyze_phase_schedules
from zclang.qtt_regions import analyze_qtt_regions
from zclang.storage_coloring import analyze_storage_coloring
from zclang.typecheck import check_program


def _verify_src(source: str, *, filename: str = "test.zc", strict: bool = False):
    prog = parse_source(source, filename=filename)
    tc = check_program(prog)
    return verify_contracts(prog, tc, strict=strict)


def _compile_and_run(
    source: str,
    *,
    name: str = "soundness.zc",
    contracts_mode: str = "check",
    sanitize: Optional[str] = "ubsan",
    extra_cflags: Tuple[str, ...] = ("-Wpedantic",),
    ram_budget: Optional[int] = None,
) -> Tuple[int, str, str, str]:
    with tempfile.TemporaryDirectory(prefix="zc_snd_") as td:
        out_bin = Path(td) / ("prog_bin.exe" if sys.platform == "win32" else "prog_bin")
        emit_c = Path(td) / "prog.c"
        # MinGW-w64 on Windows CI does not ship libubsan; run strict -O3 -Werror natively.
        eff_sanitize = "none" if (sys.platform == "win32" and sanitize == "ubsan") else sanitize
        rc, _, _, _ = compile_source(
            source,
            filename=name,
            out_bin=str(out_bin),
            emit_c_path=str(emit_c),
            contracts_mode=contracts_mode,
            sanitize=eff_sanitize,
            extra_cflags=extra_cflags,
            ram_budget=ram_budget,
        )
        assert rc == EXIT_OK, f"compile_source failed rc={rc}"
        c_code = emit_c.read_text(encoding="utf-8")
        proc = subprocess.run(
            [str(out_bin)],
            capture_output=True,
            text=True,
            timeout=15,
        )
        return proc.returncode, proc.stdout, proc.stderr, c_code


# =============================================================================
# Test 1: CastExpr Narrowing / Sign Erasure vs Safe Widening & Proved Narrowing
# =============================================================================


def test_1_cast_narrowing_and_widening() -> None:
    # 1a. Adversarial narrowing cast: x == 256, returns i64(u8(x)) == 0, claims ensures(result == 256)
    # MUST NOT be PROVED_FARKAS! Must fail-closed to RUNTIME_CHECKED (or VIOLATED) and trap at runtime!
    bad_narrow_src = """
fn bad_narrow(x: i64) -> i64
    requires(x == 256)
    ensures(result == 256)
{
    i64(u8(x))
}

fn main() -> i64 {
    bad_narrow(256)
}
"""
    rep = _verify_src(bad_narrow_src, filename="bad_narrow.zc")
    ens_recs = [r for r in rep.records if r.fn_name == "bad_narrow" and r.kind == "contract_ensures"]
    assert len(ens_recs) == 1, ens_recs
    assert ens_recs[0].status != TIER_PROVED, (
        f"SOUNDNESS BUG: narrowing cast u8(256) falsely proved `result == 256`: {ens_recs[0]}"
    )
    assert ens_recs[0].status == TIER_RUNTIME, ens_recs[0]
    assert any(w.code == "W5205" for w in rep.warnings), rep.warnings

    # Under --strict, unproved narrowing cast MUST fail with E5205
    try:
        _verify_src(bad_narrow_src, filename="bad_narrow_strict.zc", strict=True)
        raise AssertionError("expected E5205 under --strict for unproved narrowing cast")
    except ZcError as exc:
        assert any(d.code == "E5205" for d in exc.diagnostics), exc.diagnostics

    # Compiled C11 binary MUST keep runtime ensures assertion and trap at runtime (0 != 256)!
    rc, _, err, c_code = _compile_and_run(bad_narrow_src, name="bad_narrow_run.zc")
    assert "ensures contract failed" in c_code
    assert rc != 0, f"expected runtime contract failure on u8(256) != 256, got rc=0 (stderr={err})"

    # 1b. Sign-changing cast: negative i64 -> u8 MUST NOT falsely prove `result == x`
    bad_sign_src = """
fn bad_sign(x: i64) -> i64
    requires(x == -1)
    ensures(result == -1)
{
    i64(u8(x))
}
"""
    rep_s = _verify_src(bad_sign_src, filename="bad_sign.zc")
    ens_s = [r for r in rep_s.records if r.fn_name == "bad_sign" and r.kind == "contract_ensures"]
    assert len(ens_s) == 1 and ens_s[0].status != TIER_PROVED, ens_s

    # 1c. Safe widening (`u8 -> i64`) AND Farkas-proved narrowing (`0 <= x <= 255` -> `u8(x)`) MUST STILL PROVE!
    good_casts_src = """
fn widen_u8_i64(a: u8) -> i64
    ensures(0 <= result and result <= 255)
{
    i64(a)
}

fn narrow_proved(x: i64) -> i64
    requires(0 <= x and x <= 255)
    ensures(result == x)
{
    i64(u8(x))
}

fn main() -> i64 {
    r1 := widen_u8_i64(200u8)
    r2 := narrow_proved(42)
    if r1 == 200 and r2 == 42 { 0 } else { 1 }
}
"""
    rep_ok = _verify_src(good_casts_src, filename="good_casts.zc", strict=True)
    assert all(r.status == TIER_PROVED for r in rep_ok.records), rep_ok.records
    rc_ok, _, _, c_ok = _compile_and_run(good_casts_src, name="good_casts_run.zc", contracts_mode="strict")
    assert rc_ok == 0
    assert "[ZC FARKAS PROVED] ensures(...) — 0 ns elided" in c_ok
    print("[PASS] Test 1: CastExpr narrowing/sign-change fail-closed (u8(256) trapped), widening & proved narrowing PROVED_FARKAS")


# =============================================================================
# Test 2: Wrapping Arithmetic (`+%`, `-%`, `*%`) over Finite Bitwidths
# =============================================================================


def test_2_wrapping_arithmetic_soundness() -> None:
    # 2a. Wrapping `a +% 1u8` on `u8` where `a == 255u8` is possible -> MUST NOT falsely prove `result > a`!
    bad_wrap_add = """
fn bad_wrap_add(a: u8) -> u8
    ensures(result > a)
{
    a +% 1u8
}

fn main() -> i64 {
    r := bad_wrap_add(255u8)
    i64(r)
}
"""
    rep = _verify_src(bad_wrap_add, filename="bad_wrap_add.zc")
    ens_r = [r for r in rep.records if r.fn_name == "bad_wrap_add" and r.kind == "contract_ensures"]
    assert len(ens_r) == 1 and ens_r[0].status == TIER_RUNTIME, (
        f"SOUNDNESS BUG: wrapping u8 +% 1 falsely proved `result > a`: {ens_r}"
    )
    rc, _, _, c_code = _compile_and_run(bad_wrap_add, name="bad_wrap_add_run.zc")
    assert "ensures contract failed" in c_code
    assert rc != 0, "expected runtime ensures abort on bad_wrap_add(255u8)"

    # 2b. Wrapping underflow `a -% 1u8` and overflow `a *% 2u8` -> MUST NOT falsely prove!
    bad_wrap_sub_mul = """
fn bad_sub(a: u8) -> u8
    ensures(result < a)
{
    a -% 1u8
}

fn bad_mul(a: u8) -> u8
    ensures(result >= a)
{
    a *% 2u8
}
"""
    rep_sm = _verify_src(bad_wrap_sub_mul, filename="bad_wrap_sm.zc")
    for r in rep_sm.records:
        if r.kind == "contract_ensures":
            assert r.status != TIER_PROVED, f"SOUNDNESS BUG on {r.fn_name}: {r}"

    # 2c. Guarded wrapping ops: `requires(a < 255u8)`, `requires(a > 0u8)`, `requires(a <= 127u8)` -> PROVED_FARKAS!
    safe_wrap_src = """
fn safe_wrap_add(a: u8) -> u8
    requires(a < 255u8)
    ensures(result > a)
{
    a +% 1u8
}

fn safe_wrap_sub(a: u8) -> u8
    requires(a > 0u8)
    ensures(result < a)
{
    a -% 1u8
}

fn safe_wrap_mul(a: u8) -> u8
    requires(a <= 127u8)
    ensures(result >= a)
{
    a *% 2u8
}

fn main() -> i64 {
    x := safe_wrap_add(10u8)
    y := safe_wrap_sub(10u8)
    z := safe_wrap_mul(50u8)
    if x == 11u8 and y == 9u8 and z == 100u8 { 0 } else { 1 }
}
"""
    rep_ok = _verify_src(safe_wrap_src, filename="safe_wrap.zc", strict=True)
    assert all(r.status == TIER_PROVED for r in rep_ok.records), rep_ok.records
    rc_ok, _, _, c_ok = _compile_and_run(safe_wrap_src, name="safe_wrap_run.zc", contracts_mode="strict")
    assert rc_ok == 0
    assert "ensures contract failed" not in c_ok
    print("[PASS] Test 2: Wrapping +%, -%, *% fail-closed when wrap possible (255u8 +% 1 trapped), PROVED_FARKAS when guarded")


# =============================================================================
# Test 3: Path Truncation (> MAX_DNF_BRANCHES = 16) Fail-Closed
# =============================================================================


def test_3_path_truncation_fail_closed() -> None:
    # 5 sequential `if`s produce 2^5 = 32 > 16 paths.
    # Branches 0..15 have bit4 == 0 (safe); branch #29 (b0=1, b1=0, b2=1, b3=1, b4=1 -> sum=29)
    # violates `ensures(result != 29)` ONLY when acc == 29!
    # The truncated verifier explores only the first 16 paths (where b0=1.. or b4=0..),
    # so previously it SILENTLY DROPPED branch #29 and returned PROVED_FARKAS!
    # Now it MUST fail-closed to RUNTIME_CHECKED with reason == "path_limit_exceeded",
    # keep the C11 runtime check, and catch branch #29 at runtime!
    src_32_paths = """
fn branch_bomb(b0: i64, b1: i64, b2: i64, b3: i64, b4: i64) -> i64
    ensures(result >= 0)
{
    acc := 0
    if b0 == 0 { acc += 0 } else { acc += 1 }
    if b1 == 0 { acc += 0 } else { acc += 2 }
    if b2 == 0 { acc += 0 } else { acc += 4 }
    if b3 == 0 { acc += 0 } else { acc += 8 }
    if b4 == 0 { acc += 0 } else { acc += 16 }
    if acc == 29 {
        return -1
    }
    acc
}

fn main() -> i64 {
    // Inputs hitting branch #29: 1 + 0 + 4 + 8 + 16 = 29 -> returns -1 -> MUST abort on ensures!
    branch_bomb(1, 0, 1, 1, 1)
}
"""
    rep = _verify_src(src_32_paths, filename="branch_bomb.zc")
    ens_recs = [r for r in rep.records if r.fn_name == "branch_bomb" and r.kind == "contract_ensures"]
    assert len(ens_recs) == 1, ens_recs
    assert ens_recs[0].status == TIER_RUNTIME, (
        f"SOUNDNESS BUG: 32-path function with buggy branch #29 was NOT RUNTIME_CHECKED: {ens_recs[0]}"
    )
    assert ens_recs[0].reason == "path_limit_exceeded", f"expected path_limit_exceeded, got {ens_recs[0]}"
    assert any(
        w.code == "W5205" and w.facts.get("reason") == "path_limit_exceeded"
        for w in rep.warnings
    ), rep.warnings

    # Under --strict, truncated path MUST be rejected with E5205!
    try:
        _verify_src(src_32_paths, filename="branch_bomb_strict.zc", strict=True)
        raise AssertionError("expected E5205 under --strict on path truncation")
    except ZcError as exc:
        assert any(d.code == "E5205" for d in exc.diagnostics), exc.diagnostics

    # Compiled C11 binary MUST keep runtime ensures assertion and catch branch #29!
    rc, _, _, c_code = _compile_and_run(src_32_paths, name="branch_bomb_run.zc")
    assert "ensures contract failed" in c_code
    assert rc != 0, "expected runtime ensures abort on buggy branch #29!"
    print("[PASS] Test 3: 32-path truncation (> MAX_DNF_BRANCHES=16) fail-closed to RUNTIME_CHECKED (`path_limit_exceeded`) & C11 trapped branch #29")


# =============================================================================
# Test 4: Ignored Mutations (`switch` / `MatchExpr`, `&x` Calls, Field/Index Writes)
# =============================================================================


def test_4_mutations_switch_and_mut_ref() -> None:
    # 4a. Mutation inside `switch` arm -> stale `x == 5` MUST be invalidated (detects E5202 violation!)
    bad_switch_src = """
fn bad_switch_mut(k: i64) -> i64
    ensures(result == 5)
{
    x := 5
    switch k {
        0 => { x = 10 },
        _ => {},
    }
    x
}
"""
    try:
        rep_sw = _verify_src(bad_switch_src, filename="bad_switch.zc")
        # If not raised as E5202, it STILL must never be PROVED_FARKAS!
        for r in rep_sw.records:
            assert r.status != TIER_PROVED, f"SOUNDNESS BUG: switch mutation ignored: {r}"
        raise AssertionError("expected E5202 violation on switch arm setting x = 10")
    except ZcError as exc:
        assert any(d.code == "E5202" for d in exc.diagnostics), exc.diagnostics

    # 4b. Call-site `requires` inside `switch` arm MUST be checked!
    bad_switch_call = """
fn need_pos(v: i64) -> i64
    requires(v > 0)
{
    v
}

fn caller_switch(k: i64) -> i64 {
    switch k {
        0 => need_pos(0),
        _ => need_pos(1),
    }
}
"""
    try:
        _verify_src(bad_switch_call, filename="bad_switch_call.zc")
        raise AssertionError("expected E5201 for bad call inside switch arm")
    except ZcError as exc:
        assert any(d.code == "E5201" for d in exc.diagnostics), exc.diagnostics

    # 4c. Mutation via `&x` call -> stale `x == 5` MUST be invalidated (NOT PROVED_FARKAS) & trapped at runtime!
    bad_ref_src = """
fn bump(p: &i64) {
    p += 1
}

fn bad_mut_ref() -> i64
    ensures(result == 5)
{
    x := 5
    bump(&x)
    x
}

fn main() -> i64 {
    bad_mut_ref()
}
"""
    rep_ref = _verify_src(bad_ref_src, filename="bad_mut_ref.zc")
    ens_ref = [r for r in rep_ref.records if r.fn_name == "bad_mut_ref" and r.kind == "contract_ensures"]
    assert len(ens_ref) == 1 and ens_ref[0].status == TIER_RUNTIME, (
        f"SOUNDNESS BUG: &x mutation was ignored and falsely proved: {ens_ref}"
    )
    rc_ref, _, _, c_ref = _compile_and_run(bad_ref_src, name="bad_mut_ref_run.zc")
    assert "ensures contract failed" in c_ref
    assert rc_ref != 0, "expected runtime ensures abort after bump(&x) mutated x from 5 to 6"

    # 4d. Mutation via `&x` inside `switch` arm -> stale `x == 5` invalidated!
    bad_switch_ref = """
fn bump(p: &i64) {
    p += 1
}

fn bad_switch_ref(k: i64) -> i64
    ensures(result == 5)
{
    x := 5
    switch k {
        0 => { bump(&x) },
        _ => {},
    }
    x
}
"""
    rep_sr = _verify_src(bad_switch_ref, filename="bad_switch_ref.zc")
    ens_sr = [r for r in rep_sr.records if r.fn_name == "bad_switch_ref" and r.kind == "contract_ensures"]
    assert len(ens_sr) == 1 and ens_sr[0].status == TIER_RUNTIME, ens_sr

    # 4e. Non-ident assignment `s.val = ...` / `a[0] = ...` inside function doesn't preserve stale facts
    bad_field_idx = """
struct Boxed { val: i64 }

fn mut_field_and_arr() -> i64
    ensures(result == 1)
{
    b := Boxed { val: 1 }
    arr := [1i64; 4]
    b.val = 99
    arr[0] = 99
    b.val + arr[0]
}
"""
    rep_fi = _verify_src(bad_field_idx, filename="bad_field_idx.zc")
    ens_fi = [r for r in rep_fi.records if r.fn_name == "mut_field_and_arr" and r.kind == "contract_ensures"]
    assert len(ens_fi) == 1 and ens_fi[0].status != TIER_PROVED, ens_fi

    print("[PASS] Test 4: switch/MatchExpr arms (E5202/E5201), &x mut-ref havoc (runtime trap), and field/index mutations verified")


# =============================================================================
# Test 5: Honest `#[ram_budget]` + Real C11 `ZcPhaseOverlayArena` Union & `_Static_assert`
# =============================================================================


def test_5_honest_ram_budget_and_c11_phase_overlay() -> None:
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
    prog = parse_source(src_phases, filename="honest_phases.zc")
    tc = check_program(prog)
    qr = analyze_qtt_regions(prog, tc)
    sc = analyze_storage_coloring(prog, tc, qr)
    aara = verify_aara_bounds(prog, tc, qr)
    ph = analyze_phase_schedules(prog, tc)

    # 5a. Honesty check: when `overlays_emitted=False`, MUST charge full 6144 B un-overlaid RAM -> FAIL E5601!
    rb_no_emit = analyze_program_mem_budget(
        prog, tc, sc, aara, phase_rep=ph, enforce=False, overlays_emitted=False
    )
    assert not rb_no_emit.is_ok, "HONESTY BUG: overlays_emitted=False falsely passed 4096 B budget on 6144 B buffers!"
    assert rb_no_emit.actual_emitted_bytes == 6144
    assert rb_no_emit.emitted_ram_bytes == 6144
    assert rb_no_emit.theoretical_overlay_bytes == 4096
    assert rb_no_emit.overlay_saved_bytes == 0
    assert rb_no_emit.overflow_bytes == 2048
    assert rb_no_emit.diagnostics[0].code == "E5601"
    d_no = rb_no_emit.to_dict()
    assert d_no["overlays_emitted"] is False
    assert d_no["actual_emitted_bytes"] == 6144
    assert d_no["overlay_saved_bytes"] == 0
    assert d_no["theoretical_overlay_bytes"] == 4096
    assert "actual_emitted" in rb_no_emit.format_human()
    assert "overlays NOT emitted" in rb_no_emit.format_human()

    # With enforce=True and overlays_emitted=False, MUST raise ZcError(E5601)!
    try:
        analyze_program_mem_budget(
            prog, tc, sc, aara, phase_rep=ph, enforce=True, overlays_emitted=False
        )
        raise AssertionError("expected E5601 when overlays_emitted=False exceeds #[ram_budget(4096)]")
    except ZcError as exc:
        assert exc.exit_code == EXIT_AARA
        assert any(d.code == "E5601" for d in exc.diagnostics)

    # 5b. When `overlays_emitted=True` (real C11 union emitted), 6144 B -> 4096 B PASSES cleanly!
    rb_yes = analyze_program_mem_budget(
        prog, tc, sc, aara, phase_rep=ph, enforce=True, overlays_emitted=True
    )
    assert rb_yes.is_ok
    assert verify_overlay_disjoint(rb_yes.overlay_plan)
    assert rb_yes.actual_emitted_bytes == 4096
    assert rb_yes.emitted_ram_bytes == 4096
    assert rb_yes.theoretical_overlay_bytes == 4096
    assert rb_yes.overlay_saved_bytes == 2048
    d_yes = rb_yes.to_dict()
    assert d_yes["overlays_emitted"] is True
    assert d_yes["actual_emitted_bytes"] == 4096
    assert d_yes["overlay_saved_bytes"] == 2048

    # 5c. End-to-end compile & run under `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic` + UBSan!
    # Verify real `union ZcPhaseOverlayArena` AND compile-time `_Static_assert`s are in emitted C11!
    rc, _, err, c_code = _compile_and_run(
        src_phases,
        name="honest_phases_e2e.zc",
        sanitize="ubsan",
        extra_cflags=("-Wpedantic",),
    )
    assert rc == 0, f"phase overlay binary failed rc={rc} stderr={err}"
    assert "typedef union ZcPhaseOverlayArena" in c_code, "missing real C11 ZcPhaseOverlayArena union!"
    assert "_Static_assert(sizeof(ZcPhaseOverlayArena) == 4096u" in c_code, "missing sizeof _Static_assert!"
    assert '_Static_assert(ZC_RAM_TOTAL_EMITTED_BYTES <= ZC_RAM_BUDGET_BYTES, "zc #[ram_budget] exceeded");' in c_code

    # 5d. Local stack buffers NOT in phase overlay MUST NOT claim fake overlay savings!
    local_two_bufs = """
#[ram_budget(1500)]
fn main() -> i64 {
    a := [1i64; 128]
    s1 := a[0]
    b := [2i64; 128]
    s1 + b[0]
}
"""
    # a = 1024 B, b = 1024 B -> 2048 B total (NOT overlaid on stack!) -> MUST fail #[ram_budget(1500)]!
    try:
        compile_source(local_two_bufs, filename="local_two_bufs.zc", check_only=True)
        raise AssertionError("HONESTY BUG: two un-overlaid local arrays (2048 B) falsely passed #[ram_budget(1500)]!")
    except ZcError as exc:
        assert exc.exit_code == EXIT_AARA
        assert any(d.code == "E5601" for d in exc.diagnostics)

    # 5e. Zero-float audit on both edited verification modules!
    for rel in ("zclang/contract_verifier.py", "zclang/mem_budget.py"):
        src_py = (REPO_ROOT / rel).read_text(encoding="utf-8")
        tree = py_ast.parse(src_py, filename=rel)
        for node in py_ast.walk(tree):
            if isinstance(node, py_ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal in {rel}:{node.lineno}")
            if isinstance(node, py_ast.Call) and isinstance(node.func, py_ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call in {rel}:{node.lineno}")
            if rel.endswith("mem_budget.py") and isinstance(node, py_ast.Div):
                raise AssertionError(f"float division `/` in {rel}:{node.lineno}")

    print("[PASS] Test 5: Honest #[ram_budget] (overlays_emitted=False -> E5601; real C11 ZcPhaseOverlayArena union + _Static_asserts -Wpedantic + UBSan clean)")


def main() -> int:
    test_1_cast_narrowing_and_widening()
    test_2_wrapping_arithmetic_soundness()
    test_3_path_truncation_fail_closed()
    test_4_mutations_switch_and_mut_ref()
    test_5_honest_ram_budget_and_c11_phase_overlay()
    print("\nALL WAVE 1 COMPILER SOUNDNESS & HONEST RAM BUDGET TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
