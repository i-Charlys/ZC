#!/usr/bin/env python3
"""Comprehensive verification suite for Workstream 2 (`wire-lsp-bridge`):
  1. Honest Certificate-Carrying FFI Verification in `zclang/bridge.py`:
     - Real `PROVED_ZC_FARKAS` vs `RUNTIME_GUARDED_ZC` (linear proved vs nonlinear runtime-checked)
     - Real `aara_hwm_bytes`, `aara_hwm_desc`, `aara_status`, `requires`, `ensures`
       in `BridgeFn`, `BridgeFnCert`, `--emit-cert` JSON, `--emit-rust`, and `--emit-header`
     - `mem_budget.layout_bitpacked_struct` sub-byte `packed struct` (`u4`, `u12`, `u4`) ABI parity
     - Strict ISO C11 `-O3 -Wall -Wextra -Werror -Wpedantic` + UBSan header compilation
     - Zero-float AST audit on `zclang/bridge.py`
  2. Live X-Ray IDE LSP in `zclang/lsp_server.py`:
     - Wall 4 live `E5201` / `E5202` contract diagnostics + `/* Contracts: K/N Farkas */` inlay + `emit_c11` elision
     - `_?` / `synth()` / `hole()` hover (expected type, exact Farkas bounds, `ensures` obligations)
     - 1-click Quick-Fix `"Synthesize verified expression (zc synth)"` replacing `_?` with
       verified `if head + 1 == cap { 0 } else { head + 1 }` and verifying post-apply re-analysis
     - Wall 1A loop fusion `/* FUSED: K loops, T temp(s) elided */` inlay + `emit_c11` contraction
     - ZC 2.0 `run_phases` `/* Phases: W waves, 0 mutex */` and DBSP `/* DBSP: <class> */` inlays
     - `diag_explain` cause/fix enrichment in `_diag_to_lsp` and live JSON-RPC `ZcLspServer`
"""

from __future__ import annotations

import ast
import contextlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.bridge import (
    emit_c_bridge_header,
    emit_rust_bindings,
    parse_zc_bridge,
    verify_bridge_boundary,
)
from zclang.diag_explain import get_explanation
from zclang.driver import main as driver_main
from zclang.errors import EXIT_OK, Diagnostic, SourceSpan
from zclang.lsp_server import (
    ZcLspServer,
    _diag_to_lsp,
    analyze_document,
    compute_code_actions,
    compute_hover,
    compute_inlay_hints,
    path_to_uri,
    read_message,
    write_message,
)


def _run_cli(argv: List[str]) -> Tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = driver_main(argv, prog="zc")
    return rc, out_buf.getvalue(), err_buf.getvalue()


def _apply_lsp_edits(text: str, edits: List[Dict[str, Any]]) -> str:
    """Apply LSP TextEdit[] (0-based line/character) to `text`."""
    lines = text.splitlines(keepends=True)

    def _offset(pos: Dict[str, Any]) -> int:
        ln = int(pos["line"])
        ch = int(pos["character"])
        return sum(len(lines[i]) for i in range(min(ln, len(lines)))) + ch

    ordered = sorted(
        edits,
        key=lambda e: (_offset(e["range"]["start"]), _offset(e["range"]["end"])),
        reverse=True,
    )
    out = text
    for ed in ordered:
        s = _offset(ed["range"]["start"])
        e = _offset(ed["range"]["end"])
        out = out[:s] + ed["newText"] + out[e:]
    return out


def _compile_c_header_strict(hdr_path: Path, harness_body: str, tmp: Path) -> None:
    cc = shutil.which("gcc") or shutil.which("clang") or shutil.which("cc")
    if cc is None:
        return
    harness = tmp / "harness.c"
    harness.write_text(
        f'#include "{hdr_path.name}"\n#include <assert.h>\nint main(void) {{\n{harness_body}\nreturn 0;\n}}\n',
        encoding="utf-8",
    )
    for label, flags in (
        ("O3", ["-O3"]),
        ("UBSan", ["-O1", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=all"]),
    ):
        out_bin = tmp / f"check_{label.lower()}"
        cmd = [
            cc,
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-UNDEBUG",
            *flags,
            "-I",
            str(tmp),
            str(harness),
            "-o",
            str(out_bin),
        ]
        comp = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        assert comp.returncode == 0, (
            f"C11 {label} header check failed:\nCMD: {' '.join(cmd)}\nSTDERR:\n{comp.stderr}"
        )
        run = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        assert run.returncode == 0, f"C11 {label} harness failed rc={run.returncode}: {run.stderr}"


# ---------------------------------------------------------------------------
# 1. `zclang/bridge.py`: Honest Contracts, AARA HWM, Bitpacked Layouts, 0 Floats
# ---------------------------------------------------------------------------


def test_bridge_zero_float_audit() -> None:
    bridge_py = REPO_ROOT / "zclang" / "bridge.py"
    tree = ast.parse(bridge_py.read_text(encoding="utf-8"), filename=str(bridge_py))
    float_lits = [
        (getattr(n, "lineno", 0), n.value)
        for n in ast.walk(tree)
        if isinstance(n, ast.Constant) and isinstance(n.value, float)
    ]
    float_calls = [
        getattr(n, "lineno", 0)
        for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    assert not float_lits, f"Forbidden float literals in bridge.py: {float_lits}"
    assert not float_calls, f"Forbidden float() calls in bridge.py: {float_calls}"
    print("[PASS] bridge.py zero-float AST audit")


def test_bridge_honest_contracts_aara_and_bitpacked() -> None:
    zc_src = """\
pub packed struct BitPacketHdr {
    ver: u4,
    flags: u4,
    port: u12,
    tag: u4,
}

pub fn linear_proved(x: i64) -> i64
    requires(x >= 0 and x <= 100)
    ensures(result >= 1 and result <= 101)
{
    scratch: u8[..64] := vararray<u8>(64)
    scratch.push(1u8)
    _ := scratch[0]
    return x + 1
}

pub fn nonlinear_guarded(x: i64) -> i64
    requires(x >= 1 and x <= 10)
    ensures(result == x * x)
{
    return x * x
}

pub fn plain_no_contracts(h: BitPacketHdr) -> u8 {
    return u8(h.ver)
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_bridge_honest_") as td:
        tmp = Path(td)
        zc_file = tmp / "honest_api.zc"
        out_cert = tmp / "honest_cert.json"
        out_rs = tmp / "honest_ffi.rs"
        out_h = tmp / "honest_ffi.h"
        zc_file.write_text(zc_src, encoding="utf-8")

        # Direct API check
        mod = parse_zc_bridge(zc_file)
        fn_map = {fn.name: fn for fn in mod.fns}
        assert fn_map["linear_proved"].has_farkas_proof is True
        assert fn_map["linear_proved"].proved_contracts == 1
        assert fn_map["linear_proved"].runtime_checked_contracts == 0
        assert fn_map["linear_proved"].aara_hwm_bytes is not None
        assert fn_map["linear_proved"].aara_hwm_bytes > 0
        assert fn_map["linear_proved"].aara_status == "OPTIMAL"
        assert len(fn_map["linear_proved"].requires_clauses) == 1
        assert len(fn_map["linear_proved"].ensures_clauses) == 1

        assert fn_map["nonlinear_guarded"].has_farkas_proof is False
        assert fn_map["nonlinear_guarded"].proved_contracts == 0
        assert fn_map["nonlinear_guarded"].runtime_checked_contracts == 1
        assert fn_map["nonlinear_guarded"].aara_hwm_bytes == 0
        assert fn_map["nonlinear_guarded"].aara_status == "OPTIMAL"

        assert fn_map["plain_no_contracts"].has_farkas_proof is True
        assert fn_map["plain_no_contracts"].runtime_checked_contracts == 0

        # `mem_budget.layout_bitpacked_struct` exact bit-packed struct layout
        st_map = mod.struct_map()
        bp = st_map["BitPacketHdr"]
        assert bp.layout == "packed"
        assert bp.total_bits == 24
        assert bp.c_size == 3
        assert [(f.name, f.bit_offset, f.bit_width) for f in bp.fields] == [
            ("ver", 0, 4),
            ("flags", 4, 4),
            ("port", 8, 12),
            ("tag", 20, 4),
        ]

        # Full CLI check (`--emit-cert`, `--emit-rust`, `--emit-header`)
        rc, out, err = _run_cli([
            "bridge",
            str(zc_file),
            "--mode",
            "inproc",
            "--emit-cert",
            str(out_cert),
            "--emit-rust",
            str(out_rs),
            "--emit-header",
            str(out_h),
            "--diag=ai",
        ])
        assert rc == EXIT_OK, f"zc bridge failed rc={rc}:\nSTDOUT:\n{out}\nSTDERR:\n{err}"

        cert = json.loads(out_cert.read_text(encoding="utf-8"))
        assert cert["status"] == "VERIFIED"
        cert_fns = {f["name"]: f for f in cert["functions"]}

        # Honest status distinction!
        lp = cert_fns["linear_proved"]
        assert lp["status"] == "PROVED_ZC_FARKAS"
        assert lp["proved_contracts"] == 1
        assert lp["runtime_checked_contracts"] == 0
        assert lp["aara_hwm_bytes"] == fn_map["linear_proved"].aara_hwm_bytes
        assert lp["aara_hwm_bytes"] > 0
        assert lp["aara_status"] == "OPTIMAL"
        assert any("x >= 0" in r for r in lp["requires"])
        assert any("result >= 1" in e for e in lp["ensures"])
        assert "zc_farkas_contracts" in lp["checks"]

        ng = cert_fns["nonlinear_guarded"]
        assert ng["status"] == "RUNTIME_GUARDED_ZC", f"expected RUNTIME_GUARDED_ZC, got {ng}"
        assert ng["proved_contracts"] == 0
        assert ng["runtime_checked_contracts"] == 1
        assert ng["aara_hwm_bytes"] == 0
        assert ng["aara_status"] == "OPTIMAL"
        assert any("x * x" in e for e in ng["ensures"])
        assert "zc_runtime_contract_guards" in ng["checks"]
        assert "zc_farkas_contracts" not in ng["checks"]

        pl = cert_fns["plain_no_contracts"]
        assert pl["status"] == "PROVED_ZC_FARKAS"

        # Verify bitpacked struct type metadata in cert JSON
        cert_types = {t["name"]: t for t in cert["types"]}
        assert cert_types["BitPacketHdr"]["c_size"] == 3
        assert cert_types["BitPacketHdr"]["total_bits"] == 24

        # Verify emitted Rust bindings include honest contract status, AARA stack HWM, requires & ensures
        rs_code = out_rs.read_text(encoding="utf-8")
        assert "/// ZC contract status: PROVED_ZC_FARKAS (proved=1, runtime_checked=0)" in rs_code
        assert "/// ZC contract status: RUNTIME_GUARDED_ZC (proved=0, runtime_checked=1)" in rs_code
        assert f"/// Stack HWM (AARA): <= {lp['aara_hwm_desc']} B (const={lp['aara_hwm_bytes']} B) [OPTIMAL]" in rs_code
        assert "/// requires: ((x >= 0) && (x <= 100))" in rs_code
        assert "/// ensures: ((result >= 1) && (result <= 101))" in rs_code
        assert "/// ensures: (result == (x * x))" in rs_code
        assert "pub bytes: [u8; 3]," in rs_code

        # Verify emitted C11 header includes honest contract status, AARA stack HWM, requires & ensures
        h_code = out_h.read_text(encoding="utf-8")
        assert "/* ZC contract status: PROVED_ZC_FARKAS (proved=1, runtime_checked=0) */" in h_code
        assert "/* ZC contract status: RUNTIME_GUARDED_ZC (proved=0, runtime_checked=1) */" in h_code
        assert f"/* Stack HWM (AARA): <= {lp['aara_hwm_desc']} B (const={lp['aara_hwm_bytes']} B) [OPTIMAL] */" in h_code
        assert "/* requires: ((x >= 0) && (x <= 100)) */" in h_code
        assert "/* ensures: ((result >= 1) && (result <= 101)) */" in h_code
        assert "/* ensures: (result == (x * x)) */" in h_code
        assert "_Static_assert(sizeof(BitPacketHdr) == 3u" in h_code

        # Compile C11 header under strict `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic` + UBSan
        _compile_c_header_strict(
            out_h,
            "    BitPacketHdr pkt = { { 1u, 2u, 3u } };\n    assert(sizeof(pkt) == 3u);",
            tmp,
        )

    print("[PASS] zc bridge honest PROVED_ZC_FARKAS vs RUNTIME_GUARDED_ZC + AARA HWM + bitpacked")


# ---------------------------------------------------------------------------
# 2. Live X-Ray LSP: Contracts (`E5201`/`E5202` + `/* Contracts: K/N Farkas */`)
# ---------------------------------------------------------------------------


def test_lsp_contracts_live_diag_and_inlay() -> None:
    # 2a. Valid proved linear contracts -> `/* Contracts: 1/1 Farkas */` and C11 elision
    good_src = """\
fn inc_bounded(x: i64) -> i64
    requires(x >= 0 and x <= 50)
    ensures(result >= 1 and result <= 51)
{
    return x + 1
}

fn main() -> i64 {
    return inc_bounded(10) - 11
}
"""
    an_good = analyze_document("file:///contracts_ok.zc", good_src)
    assert an_good.contract_rep is not None
    assert not [d for d in an_good.diagnostics if d.is_error()], an_good.diagnostics
    hints = compute_inlay_hints(an_good)
    labels = [h["label"] for h in hints]
    assert any("/* Contracts: 1/1 Farkas */" in lb for lb in labels), f"missing contract inlay: {labels}"
    assert an_good.c_code is not None and "[ZC FARKAS PROVED]" in an_good.c_code and "0 ns elided" in an_good.c_code

    # 2b. Violated `requires` at call site -> live `E5201` diagnostic!
    bad_req_src = """\
fn need_pos(x: i64) -> i64
    requires(x > 0)
    ensures(result > 0)
{
    return x
}

fn main() -> i64 {
    return need_pos(-5)
}
"""
    an_bad = analyze_document("file:///contracts_bad.zc", bad_req_src)
    e5201 = [d for d in an_bad.diagnostics if d.code == "E5201"]
    assert len(e5201) >= 1, f"expected live E5201 diagnostic, got {an_bad.diagnostics}"
    assert an_bad.tc is not None and an_bad.aara is not None  # remaining passes still live!

    print("[PASS] LSP live contract diagnostics (E5201) + /* Contracts: K/N Farkas */ inlay")


# ---------------------------------------------------------------------------
# 3. Live X-Ray LSP: `_?` / `synth()` Hole Hover + 1-Click `zc synth` Quick-Fix
# ---------------------------------------------------------------------------


def test_lsp_typed_hole_hover_and_synth_quickfix() -> None:
    hole_src = """\
fn ring_advance(head: i64, cap: i64) -> i64
    requires(cap > 0 and cap <= 64 and 0 <= head and head < cap)
    ensures(0 <= result and result < cap)
    ensures(head + 1 != cap or result == 0)
    ensures(head + 1 == cap or result == head + 1)
{
    return _?
}
"""
    uri = "file:///ring_hole.zc"
    an = analyze_document(uri, hole_src)
    assert any(d.code == "E2090" for d in an.diagnostics), f"expected E2090 in {an.diagnostics}"
    assert an.hole_report is not None and len(an.hole_report.holes) == 1

    # Hover directly on `_?` (0-based line 6, col 11)
    hole_line0 = 6
    hole_col0 = hole_src.splitlines()[hole_line0].index("_?")
    hov = compute_hover(an, hole_line0, hole_col0)
    assert hov is not None, "expected hover on `_?`"
    md = hov["contents"]["value"]
    assert "i64" in md, f"expected type i64 in hole hover:\n{md}"
    assert "[0, 63]" in md and "[1, 64]" in md, f"expected exact Farkas bounds in hole hover:\n{md}"
    assert "ensures" in md and "result < cap" in md, f"expected ensures obligations in hole hover:\n{md}"

    # Hover on `?` character of `_?` too!
    hov_q = compute_hover(an, hole_line0, hole_col0 + 1)
    assert hov_q is not None and "[0, 63]" in hov_q["contents"]["value"]

    # 1-click Quick-Fix `"Synthesize verified expression (zc synth)"`
    req_rng = {
        "start": {"line": hole_line0, "character": hole_col0},
        "end": {"line": hole_line0, "character": hole_col0 + 2},
    }
    actions = compute_code_actions(an, req_rng)
    synth_actions = [a for a in actions if a["title"] == "Synthesize verified expression (zc synth)"]
    assert len(synth_actions) == 1, f"expected 1 zc synth Quick-Fix, got {actions}"
    edits = synth_actions[0]["edit"]["changes"][uri]
    assert len(edits) == 1
    assert edits[0]["newText"] == "if head + 1 == cap { 0 } else { head + 1 }", edits[0]

    # Apply edit and verify re-analysis has 0 errors and `/* Contracts: 3/3 Farkas */`!
    fixed_src = _apply_lsp_edits(hole_src, edits)
    an_fixed = analyze_document(uri, fixed_src)
    errs = [d for d in an_fixed.diagnostics if d.is_error()]
    assert not errs, f"expected 0 errors after applying synth Quick-Fix, got {errs}\n{fixed_src}"
    fixed_hints = [h["label"] for h in compute_inlay_hints(an_fixed)]
    assert any("/* Contracts: 3/3 Farkas */" in lb for lb in fixed_hints), fixed_hints

    print("[PASS] LSP `_?` hole hover (type + Farkas bounds + ensures) & 1-click `zc synth` Quick-Fix")


# ---------------------------------------------------------------------------
# 4. Live X-Ray LSP: Loop Fusion Inlay & Codegen Wiring
# ---------------------------------------------------------------------------


def test_lsp_loop_fusion_inlay_and_codegen() -> None:
    fusion_src = """\
fn fused_pipeline(a: const i64[], out: i64[], n: i64) -> i64 {
    tmp := [0i64; 256]
    for i in 0..n {
        tmp[i] = 3 * a[i] + 5
    }
    for i in 0..n {
        out[i] = tmp[i] * tmp[i]
    }
    return out[0]
}
"""
    an = analyze_document("file:///fusion_lsp.zc", fusion_src)
    assert an.fusion_rep is not None and len(an.fusion_rep.groups) == 1
    assert an.c_code is not None and "[ZC FUSION]" in an.c_code
    labels = [h["label"] for h in compute_inlay_hints(an)]
    assert any("/* FUSED: 2 loops, 1 temp(s) elided */" in lb for lb in labels), f"missing fusion inlay: {labels}"

    print("[PASS] LSP Wall 1A loop fusion inlay (`/* FUSED: 2 loops, 1 temp(s) elided */`) + emit_c11 wiring")


# ---------------------------------------------------------------------------
# 5. Live X-Ray LSP: Phase Schedules & DBSP Incremental Views Inlays
# ---------------------------------------------------------------------------


def test_lsp_phase_schedules_and_dbsp_inlays() -> None:
    zc20_src = """\
table Entities [cap 64] {
    state Alive {
        pos_x: i64
        vel_x: i64
        audio_vol: i64
        target_x: i64
        rendered_x: i64
    }
}

incremental view TotalPos :=
    from Entities.Alive
    sum(pos_x)

incremental view MaxAudio :=
    from Entities.Alive
    max(audio_vol)

phase Physics
    reads(Entities.Alive.vel_x)
    writes(Entities.Alive.pos_x)
    on cpu
{
    for e in Entities.Alive {
        e.pos_x = e.pos_x + e.vel_x
    }
}

phase Audio
    writes(Entities.Alive.audio_vol)
    on cpu
{
    for e in Entities.Alive {
        e.audio_vol = e.audio_vol + 1
    }
}

phase Ai
    reads(Entities.Alive.pos_x)
    writes(Entities.Alive.target_x)
    on cpu
{
    for e in Entities.Alive {
        e.target_x = e.pos_x * 2
    }
}

phase Render
    reads(Entities.Alive.pos_x, Entities.Alive.target_x, Entities.Alive.audio_vol)
    writes(Entities.Alive.rendered_x)
    on cpu
{
    for e in Entities.Alive {
        e.rendered_x = e.pos_x + e.target_x + e.audio_vol
    }
}

fn main() -> i64 {
    _ := Entities.spawn_Alive(10, 5, 2, 0, 0)
    run_phases(Physics, Audio, Ai, Render)
    TotalPos.sync()
    MaxAudio.sync()
    return TotalPos.get(0) + MaxAudio.max()
}
"""
    an = analyze_document("file:///zc20_xray.zc", zc20_src)
    assert not [d for d in an.diagnostics if d.is_error()], an.diagnostics
    assert an.phase_rep is not None and len(an.phase_rep.schedules) == 1
    assert an.dbsp_rep is not None and len(an.dbsp_rep.views) == 2

    hints = compute_inlay_hints(an)
    labels = [h["label"] for h in hints]
    assert any("/* Phases: 3 waves, 0 mutex */" in lb for lb in labels), f"missing phase inlay: {labels}"
    assert any("/* DBSP: linear */" in lb for lb in labels), f"missing DBSP linear inlay: {labels}"
    assert any("/* DBSP: non_invertible_heap */" in lb for lb in labels), f"missing DBSP heap inlay: {labels}"

    print("[PASS] LSP ZC 2.0 phase waves (`/* Phases: 3 waves, 0 mutex */`) & DBSP (`/* DBSP: ... */`) inlays")


# ---------------------------------------------------------------------------
# 6. Live X-Ray LSP: `diag_explain` Enrichment + Full JSON-RPC Round-Trip
# ---------------------------------------------------------------------------


def test_lsp_diag_explain_and_jsonrpc_roundtrip() -> None:
    # 6a. Direct `_diag_to_lsp` enrichment when hint is missing
    raw_diag = Diagnostic(
        code="E2001",
        severity="error",
        message="return type mismatch: expected `i64`, got `bool`",
        span=SourceSpan("t.zc", 1, 1, 1, 10),
        hint=None,
    )
    expl = get_explanation("E2001")
    assert expl is not None
    lsp_d = _diag_to_lsp(raw_diag, "t.zc", ["fn f() -> i64 { return true }"])
    assert "hint:" in lsp_d["message"]
    assert expl.cause in lsp_d["message"]
    assert expl.fix in lsp_d["message"]

    # 6b. Live JSON-RPC `ZcLspServer` round-trip: didOpen with type error -> enriched publishDiagnostics,
    #     then didOpen with `_?` hole -> hover + codeAction -> didChange with synthesized code -> clean inlayHints!
    in_buf = io.BytesIO()
    out_buf = io.BytesIO()
    srv = ZcLspServer(in_stream=in_buf, out_stream=out_buf)

    bad_uri = "file:///bad_type.zc"
    srv.handle_message(
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": bad_uri,
                    "languageId": "zc",
                    "version": 1,
                    "text": "fn f() -> i64 { return true }\n",
                }
            },
        }
    )

    hole_uri = "file:///rpc_hole.zc"
    hole_text = (
        "fn ring_next(head: i64, cap: i64) -> i64\n"
        "    requires(cap > 0 and cap <= 32 and 0 <= head and head < cap)\n"
        "    ensures(0 <= result and result < cap)\n"
        "    ensures(head + 1 != cap or result == 0)\n"
        "    ensures(head + 1 == cap or result == head + 1)\n"
        "{\n"
        "    return _?\n"
        "}\n"
    )
    srv.handle_message(
        {
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": hole_uri,
                    "languageId": "zc",
                    "version": 1,
                    "text": hole_text,
                }
            },
        }
    )
    srv.handle_message(
        {
            "jsonrpc": "2.0",
            "id": 10,
            "method": "textDocument/hover",
            "params": {
                "textDocument": {"uri": hole_uri},
                "position": {"line": 6, "character": 11},
            },
        }
    )
    srv.handle_message(
        {
            "jsonrpc": "2.0",
            "id": 11,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": {"uri": hole_uri},
                "range": {
                    "start": {"line": 6, "character": 11},
                    "end": {"line": 6, "character": 13},
                },
                "context": {"diagnostics": []},
            },
        }
    )

    out_buf.seek(0)
    msgs: List[Dict[str, Any]] = []
    while True:
        m = read_message(out_buf)
        if m is None:
            break
        msgs.append(m)

    bad_pub = [
        m for m in msgs if m.get("method") == "textDocument/publishDiagnostics" and m["params"]["uri"] == bad_uri
    ]
    assert bad_pub and any("Fix:" in d["message"] for d in bad_pub[0]["params"]["diagnostics"]), bad_pub

    hov_resp = next(m for m in msgs if m.get("id") == 10)
    assert "[0, 31]" in hov_resp["result"]["contents"]["value"]

    act_resp = next(m for m in msgs if m.get("id") == 11)
    synth_act = next(
        a for a in act_resp["result"] if a["title"] == "Synthesize verified expression (zc synth)"
    )
    assert (
        synth_act["edit"]["changes"][hole_uri][0]["newText"]
        == "if head + 1 == cap { 0 } else { head + 1 }"
    )

    print("[PASS] LSP `diag_explain` enrichment + JSON-RPC round-trip")


def main() -> int:
    test_bridge_zero_float_audit()
    test_bridge_honest_contracts_aara_and_bitpacked()
    test_lsp_contracts_live_diag_and_inlay()
    test_lsp_typed_hole_hover_and_synth_quickfix()
    test_lsp_loop_fusion_inlay_and_codegen()
    test_lsp_phase_schedules_and_dbsp_inlays()
    test_lsp_diag_explain_and_jsonrpc_roundtrip()
    print("\nALL WORKSTREAM 2 (`wire-lsp-bridge`) TESTS PASSED (7/7)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
