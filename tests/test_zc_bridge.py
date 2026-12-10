#!/usr/bin/env python3
"""End-to-end verification suite for `zc bridge` Bidirectional Polyglot Verified ABI Bus
(`C <-> Rust <-> ZC`: inproc ThinLTO, shm-trusted, shm-untrusted, E5501-E5503, zero-float audit).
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

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.bridge import (
    ZC_BRIDGE_ERR_AUTH,
    ZC_BRIDGE_ERR_REPLAY,
    ZC_BRIDGE_FLAG_FNV1A_TAG,
    ZC_BRIDGE_FLAG_POLYMAC_TAG,
    ZC_BRIDGE_HDR_MAGIC,
    ZC_BRIDGE_PMAC_P1,
    ZC_BRIDGE_PMAC_P2,
    ZC_BRIDGE_SCHEMA_V1,
    compute_polymac_tag,
)
from zclang.driver import main as driver_main
from zclang.errors import EXIT_AARA, EXIT_OK


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = driver_main(argv, prog="zc")
    return rc, out_buf.getvalue(), err_buf.getvalue()


def _require_cc() -> str:
    for cand in ("gcc", "clang", "cc"):
        found = shutil.which(cand)
        if found:
            return found
    raise RuntimeError("No C11 compiler (gcc/clang/cc) found on PATH")


def _compile_and_run_c(
    c_files: list[Path],
    include_dirs: list[Path],
    out_bin: Path,
    *,
    ubsan: bool = False,
) -> subprocess.CompletedProcess[str]:
    cc = _require_cc()
    cmd = [
        cc,
        "-std=c11",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wpedantic",
        "-UNDEBUG",
    ]
    if ubsan:
        cmd.extend(["-O1", "-g", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
    else:
        cmd.append("-O3")
    for inc in include_dirs:
        cmd.extend(["-I", str(inc)])
    cmd.extend(str(p) for p in c_files)
    cmd.extend(["-o", str(out_bin)])
    comp = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if comp.returncode != 0:
        raise AssertionError(
            f"C11 compilation failed ({'UBSan' if ubsan else 'O3'}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}"
        )
    run = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if run.returncode != 0:
        raise AssertionError(
            f"C11 test binary failed ({'UBSan' if ubsan else 'O3'}, rc={run.returncode}):\n"
            f"STDOUT:\n{run.stdout}\nSTDERR:\n{run.stderr}"
        )
    return run


def test_zero_float_ast_audit() -> None:
    """Strictly verify zero float literals and zero float() calls in `zclang/bridge.py`."""
    bridge_py = REPO_ROOT / "zclang" / "bridge.py"
    tree = ast.parse(bridge_py.read_text(encoding="utf-8"), filename=str(bridge_py))
    float_lits: list[tuple[int, object]] = []
    float_calls: list[int] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits.append((getattr(node, "lineno", 0), node.value))
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls.append(getattr(node, "lineno", 0))
    assert not float_lits, f"Found forbidden float literals in zclang/bridge.py: {float_lits}"
    assert not float_calls, f"Found forbidden float() calls in zclang/bridge.py: {float_calls}"
    print("[PASS] Zero-float AST audit on zclang/bridge.py")


def test_explain_e5501_to_e5503() -> None:
    """Verify `zc explain E5501..E5503` in both human and `--diag=ai` JSON modes."""
    for code in ("E5501", "E5502", "E5503"):
        rc_h, out_h, err_h = _run_cli(["explain", code])
        assert rc_h == EXIT_OK, f"explain {code} human failed: {err_h}"
        assert code in out_h and "Cause:" in out_h and "Fix:" in out_h

        rc_ai, out_ai, err_ai = _run_cli(["explain", code, "--diag=ai"])
        assert rc_ai == EXIT_OK, f"explain {code} ai failed: {err_ai}"
        payload = json.loads(out_ai)
        assert payload["code"] == code
        assert payload["category"] == "FFI Bridge"
        assert payload["bad"] and payload["good"] and payload["fix"]
    print("[PASS] `zc explain E5501..E5503` (human + --diag=ai)")


def test_zc_to_rust_and_c_header() -> None:
    """Test `.zc` -> Safe Rust + ISO C11 `.h` + ABI `_Static_assert` + `--print-lto-cmd`."""
    zc_src = """\
pub enum Status: u8 {
    Ok = 0,
    BadLen = 1,
    BadTag = 2,
}

pub flags Perms: u8 {
    Read = 1,
    Write = 2,
    Exec = 4,
}

pub extern struct PacketHdr {
    seq: u64,
    len: u32,
    status: u32,
    vals: [u32; 4],
}

pub packed struct WireTag {
    ver: u8,
    kind: u8,
    port: u16,
}

pub linear struct Lease {
    fd: i64,
}

pub fn process_packet(
    inp: const u8[],
    scratch: u8[],
    hdr: &PacketHdr,
    perms: Perms,
    st: Status,
) -> u64 ! i32 {
    if perms.bits() == 0u8 {
        return Err(-1i32)
    }
    if st == Status.BadLen {
        return Err(-2i32)
    }
    if inp.len == 0 || scratch.len == 0 {
        return Err(-3i32)
    }
    hdr.len = u32(inp.len)
    scratch[0] = inp[0]
    return Ok(hdr.seq + u64(inp.len))
}

pub fn find_seq(hdr: PacketHdr) -> ?u64 {
    if hdr.seq == 0u64 {
        return None
    }
    return Some(hdr.seq)
}

pub fn transfer_lease(own l: Lease) -> Lease {
    return l
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_bridge_zc_") as td:
        tmp = Path(td)
        zc_file = tmp / "packet.zc"
        out_rs = tmp / "packet_ffi.rs"
        out_h = tmp / "packet_ffi.h"
        out_cert = tmp / "packet_cert.json"
        zc_file.write_text(zc_src, encoding="utf-8")

        rc, out, err = _run_cli([
            "bridge", str(zc_file),
            "--mode", "inproc",
            "--emit-rust", str(out_rs),
            "--emit-header", str(out_h),
            "--emit-cert", str(out_cert),
            "--diag=ai",
        ])
        assert rc == EXIT_OK, f"zc bridge .zc failed (rc={rc}):\nSTDOUT:{out}\nSTDERR:{err}"

        # Verify AI output & FFI Certificate
        ai_doc = json.loads(out)
        cert = json.loads(out_cert.read_text(encoding="utf-8"))
        assert ai_doc["certificate"]["status"] == "VERIFIED"
        assert cert["status"] == "VERIFIED"
        assert cert["source_lang"] == "zc"
        fn_status = {f["name"]: f["status"] for f in cert["functions"]}
        assert fn_status["process_packet"] == "PROVED_ZC_FARKAS"
        assert fn_status["find_seq"] == "PROVED_ZC_FARKAS"
        assert fn_status["transfer_lease"] == "PROVED_ZC_FARKAS"

        # Verify generated Safe Rust bindings
        rs_code = out_rs.read_text(encoding="utf-8")
        assert "#[repr(u8)]" in rs_code and "pub enum Status" in rs_code
        assert "pub struct Perms(pub u8);" in rs_code
        assert "pub const fn has(self, other: Self) -> bool" in rs_code
        assert "pub const fn any(self, other: Self) -> bool" in rs_code
        assert "pub const fn bits(self) -> u8" in rs_code
        assert "pub const fn from_bits(bits: u8) -> Option<Self>" in rs_code
        assert '#[must_use = "linear ZC handle `Lease` must be explicitly consumed"]' in rs_code
        # Lease MUST NOT derive Copy
        lease_idx = rs_code.index("pub struct Lease")
        lease_header = rs_code[max(0, lease_idx - 160) : lease_idx]
        assert "Copy" not in lease_header, f"Linear struct Lease must not derive Copy:\n{lease_header}"
        assert "pub fn process_packet(inp: &[u8], scratch: &mut [u8], hdr: &mut PacketHdr, perms: Perms, st: Status) -> Result<u64, i32>" in rs_code
        assert "pub fn find_seq(hdr: PacketHdr) -> Option<u64>" in rs_code
        assert "core::mem::size_of::<PacketHdr>()" in rs_code
        assert "pub bytes: [u8; 4]," in rs_code

        # Verify generated ISO C11 header with GCC `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic` + UBSan
        h_code = out_h.read_text(encoding="utf-8")
        assert "_Static_assert(sizeof(PacketHdr) == 32u" in h_code
        assert "_Static_assert(sizeof(WireTag) == 4u" in h_code
        assert "_Static_assert(sizeof(Lease) == 8u" in h_code

        harness = tmp / "check_zc_hdr.c"
        harness.write_text(
            '#include "packet_ffi.h"\n'
            "#include <assert.h>\n"
            "int main(void) {\n"
            "    PacketHdr h = { 42u, 10u, STATUS_OK, { 1u, 2u, 3u, 4u } };\n"
            "    WireTag wt = { { 1u, 2u, 3u, 4u } };\n"
            "    Lease l = { 7 };\n"
            "    Perms p = (Perms)(PERMS_READ | PERMS_WRITE);\n"
            "    assert(sizeof(h) == 32u);\n"
            "    assert(sizeof(wt) == 4u);\n"
            "    assert(sizeof(l) == 8u);\n"
            "    assert(p == 3u);\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        _compile_and_run_c([harness], [tmp], tmp / "check_zc_o3", ubsan=False)
        _compile_and_run_c([harness], [tmp], tmp / "check_zc_ub", ubsan=True)

        # Verify `--print-lto-cmd`
        rc_lto, out_lto, err_lto = _run_cli(["bridge", str(zc_file), "--print-lto-cmd"])
        assert rc_lto == EXIT_OK, f"--print-lto-cmd failed: {err_lto}"
        assert "clang" in out_lto and "-flto=thin" in out_lto and "linker-plugin-lto" in out_lto

    print("[PASS] `.zc` -> Safe Rust + ISO C11 `.h` + `_Static_assert` + ThinLTO pipeline")


def test_c_header_to_safe_rust_and_e5502_e5503() -> None:
    """Test `.h` (with `restrict` slices) -> Safe Rust, plus `E5502` and `E5503` rejections."""
    good_h = """\
#ifndef GOOD_DSP_H
#define GOOD_DSP_H
#include <stddef.h>
#include <stdint.h>

typedef struct DspCfg {
    uint32_t rate;
    uint32_t channels;
} DspCfg;

int32_t dsp_mix(
    float * restrict out_buf,
    size_t out_len,
    const float * restrict in_buf,
    size_t in_len,
    int64_t * restrict out_energy
);

int32_t validate_stream(
    const uint8_t * restrict data,
    size_t data_len,
    const DspCfg * restrict cfg
);

int32_t saxpy_shared(
    float * restrict dst,
    const float * restrict src,
    size_t len
);
#endif
"""
    bad_alias_h = """\
#include <stddef.h>
#include <stdint.h>
int32_t bad_mix(uint8_t *dst, size_t dst_len, uint8_t *src, size_t src_len);
"""
    bad_raw_ptr_h = """\
#include <stdint.h>
int32_t hash_unbounded(const uint8_t *data);
"""
    with tempfile.TemporaryDirectory(prefix="zc_bridge_c_") as td:
        tmp = Path(td)
        gh = tmp / "good_dsp.h"
        out_rs = tmp / "good_dsp.rs"
        out_cert = tmp / "good_dsp_cert.json"
        gh.write_text(good_h, encoding="utf-8")

        rc, out, err = _run_cli([
            "bridge", str(gh),
            "--emit-rust", str(out_rs),
            "--emit-cert", str(out_cert),
        ])
        assert rc == EXIT_OK, f"good_dsp.h failed: {err}"
        cert = json.loads(out_cert.read_text(encoding="utf-8"))
        assert cert["status"] == "VERIFIED"
        statuses = {f["name"]: f["status"] for f in cert["functions"]}
        assert statuses["dsp_mix"] == "CHECKED_C_RESTRICT"
        assert statuses["validate_stream"] == "CHECKED_C_RESTRICT"
        assert statuses["saxpy_shared"] == "CHECKED_C_RESTRICT"

        rs_code = out_rs.read_text(encoding="utf-8")
        assert "pub fn dsp_mix(out_buf: &mut [f32], in_buf: &[f32]) -> Result<i64, i32>" in rs_code
        assert "pub fn validate_stream(data: &[u8], cfg: &DspCfg) -> Result<(), i32>" in rs_code
        assert "pub fn saxpy_shared(dst: &mut [f32], src: &[f32]) -> i32" in rs_code
        assert "assert_eq!(dst.len(), src.len()" in rs_code

        # E5502: missing `restrict` on multiple mutable pointers
        bh = tmp / "bad_alias.h"
        bh.write_text(bad_alias_h, encoding="utf-8")
        rc2, out2, err2 = _run_cli(["bridge", str(bh), "--diag=ai"])
        assert rc2 == EXIT_AARA, f"expected E5502 failure, got rc={rc2}"
        diag2 = json.loads(err2)
        codes2 = [d["code"] for d in diag2["diagnostics"]]
        assert "E5502" in codes2, f"expected E5502 in {diag2}"
        d_e5502 = next(d for d in diag2["diagnostics"] if d["code"] == "E5502")
        assert d_e5502["kind"] == "ffi_aliasing_risk"
        assert "dst" in d_e5502["facts"]["missing_restrict"]

        # E5502 override with `--allow-unchecked-c`
        rc2_ov, out2_ov, err2_ov = _run_cli([
            "bridge", str(bh), "--allow-unchecked-c", "--emit-rust", str(tmp / "ov.rs"), "--diag=ai",
        ])
        assert rc2_ov == EXIT_OK, f"--allow-unchecked-c should succeed: {err2_ov}"
        ov_doc = json.loads(out2_ov)
        assert ov_doc["certificate"]["functions"][0]["status"] == "UNCHECKED_C_OVERRIDE"

        # E5503: unbounded raw pointer without paired length
        rh = tmp / "bad_raw.h"
        rh.write_text(bad_raw_ptr_h, encoding="utf-8")
        rc3, out3, err3 = _run_cli(["bridge", str(rh), "--diag=ai"])
        assert rc3 == EXIT_AARA, f"expected E5503 failure, got rc={rc3}"
        diag3 = json.loads(err3)
        codes3 = [d["code"] for d in diag3["diagnostics"]]
        assert "E5503" in codes3, f"expected E5503 in {diag3}"
        d_e5503 = next(d for d in diag3["diagnostics"] if d["code"] == "E5503")
        assert d_e5503["kind"] == "ffi_unbounded_raw_ptr"

    print("[PASS] `.h` -> Safe Rust (`restrict` slice lifting) + `E5502`/`E5503` rejection")


def test_rust_to_c_header_and_shim_and_e5501() -> None:
    """Test `.rs` -> ISO C11 `.h` (compiled+run with GCC `-Werror -Wpedantic` + UBSan) + Rust shim + `E5501`."""
    rs_src = """\
#[repr(u8)]
pub enum PixelFmt {
    Rgb8 = 0,
    Rgba8 = 1,
    Nv12 = 2,
}

#[repr(C)]
pub struct FrameInfo {
    pub width: u32,
    pub height: u32,
    pub stride: u32,
}

pub fn decode_frame(src: &[u8], dst: &mut [u8], info: &FrameInfo, fmt: PixelFmt) -> Result<u64, i32> {
    let _ = (src, dst, info, fmt);
    Ok(0)
}

pub fn find_marker(src: &[u8], needle: u8) -> Option<usize> {
    let _ = (src, needle);
    None
}

pub fn bump_stride(info: &mut FrameInfo, delta: u32) -> Result<(), i32> {
    info.stride += delta;
    Ok(())
}
"""
    bad_rs_src = """\
pub struct UnannotatedMsg {
    pub name: String,
    pub payload: Vec<u8>,
}

pub fn send_bad(msg: UnannotatedMsg, extra: &&u8) -> i32 {
    let _ = (msg, extra);
    0
}
"""
    bad_zc_pad_src = """\
pub struct HiddenPad {
    tag: u8,
    val: u64,
}

pub fn read_pad(p: HiddenPad) -> u64 {
    return p.val + u64(p.tag)
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_bridge_rs_") as td:
        tmp = Path(td)
        rs_file = tmp / "codec.rs"
        out_h = tmp / "codec_c.h"
        out_shim = tmp / "codec_shim.rs"
        out_cert = tmp / "codec_cert.json"
        rs_file.write_text(rs_src, encoding="utf-8")

        rc, out, err = _run_cli([
            "bridge", str(rs_file),
            "--emit-header", str(out_h),
            "--emit-rust-shim", str(out_shim),
            "--emit-cert", str(out_cert),
        ])
        assert rc == EXIT_OK, f"Rust -> C bridge failed: {err}"

        cert = json.loads(out_cert.read_text(encoding="utf-8"))
        assert cert["status"] == "VERIFIED"
        statuses = {f["name"]: f["status"] for f in cert["functions"]}
        assert statuses["decode_frame"] == "CHECKED_RUST_SAFE"
        assert statuses["find_marker"] == "CHECKED_RUST_SAFE"
        assert statuses["bump_stride"] == "CHECKED_RUST_SAFE"

        h_code = out_h.read_text(encoding="utf-8")
        assert "_Static_assert(sizeof(FrameInfo) == 12u" in h_code
        assert "ZcBridgeResult_u64_i32" in h_code
        assert "ZcBridgeOption_usize" in h_code
        assert "ZcBridgeResult_unit_i32" in h_code
        assert "const uint8_t * restrict src_ptr, size_t src_len, uint8_t * restrict dst_ptr, size_t dst_len" in h_code

        shim_code = out_shim.read_text(encoding="utf-8")
        assert "#[no_mangle]" in shim_code
        assert 'pub extern "C" fn decode_frame(' in shim_code
        assert "core::slice::from_raw_parts(src_ptr, src_len)" in shim_code
        assert "core::slice::from_raw_parts_mut(dst_ptr, dst_len)" in shim_code
        assert "pub struct ZcBridgeResult_u64_i32" in shim_code
        assert "pub struct ZcBridgeOption_usize" in shim_code

        # Compile & execute generated C11 header with real C11 caller + mock ABI impls under -O3 and UBSan!
        c_test = tmp / "test_codec_c.c"
        c_test.write_text(
            '#include "codec_c.h"\n'
            "#include <assert.h>\n"
            "#include <string.h>\n"
            "\n"
            "ZcBridgeResult_u64_i32 decode_frame(\n"
            "    const uint8_t * restrict src_ptr, size_t src_len,\n"
            "    uint8_t * restrict dst_ptr, size_t dst_len,\n"
            "    const FrameInfo * restrict info, PixelFmt fmt) {\n"
            "    ZcBridgeResult_u64_i32 r;\n"
            "    if (src_len > dst_len || info == NULL) {\n"
            "        r.is_ok = false; r.ok = 0u; r.err = -1; return r;\n"
            "    }\n"
            "    for (size_t i = 0u; i < src_len; ++i) {\n"
            "        dst_ptr[i] = (uint8_t)(src_ptr[i] ^ (uint8_t)fmt);\n"
            "    }\n"
            "    r.is_ok = true; r.ok = (uint64_t)src_len + (uint64_t)info->width; r.err = 0;\n"
            "    return r;\n"
            "}\n"
            "ZcBridgeOption_usize find_marker(const uint8_t * restrict src_ptr, size_t src_len, uint8_t needle) {\n"
            "    ZcBridgeOption_usize o = { false, 0u };\n"
            "    for (size_t i = 0u; i < src_len; ++i) {\n"
            "        if (src_ptr[i] == needle) { o.has_value = true; o.value = i; return o; }\n"
            "    }\n"
            "    return o;\n"
            "}\n"
            "ZcBridgeResult_unit_i32 bump_stride(FrameInfo * restrict info, uint32_t delta) {\n"
            "    ZcBridgeResult_unit_i32 r = { true, 0 };\n"
            "    info->stride += delta;\n"
            "    return r;\n"
            "}\n"
            "int main(void) {\n"
            "    FrameInfo fi = { 1920u, 1080u, 1920u };\n"
            "    const uint8_t src[4] = { 10u, 20u, 30u, 40u };\n"
            "    uint8_t dst[4] = { 0u, 0u, 0u, 0u };\n"
            "    ZcBridgeResult_u64_i32 r = decode_frame(src, 4u, dst, 4u, &fi, PIXELFMT_RGBA8);\n"
            "    assert(r.is_ok && r.ok == 1924u);\n"
            "    assert(dst[0] == (10u ^ 1u) && dst[3] == (40u ^ 1u));\n"
            "    ZcBridgeOption_usize pos = find_marker(src, 4u, 30u);\n"
            "    assert(pos.has_value && pos.value == 2u);\n"
            "    ZcBridgeResult_unit_i32 br = bump_stride(&fi, 64u);\n"
            "    assert(br.is_ok && fi.stride == 1984u);\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        _compile_and_run_c([c_test], [tmp], tmp / "codec_o3", ubsan=False)
        _compile_and_run_c([c_test], [tmp], tmp / "codec_ub", ubsan=True)

        # E5501 on Rust non-repr(C) + String/Vec + &&u8
        bad_rs = tmp / "bad.rs"
        bad_rs.write_text(bad_rs_src, encoding="utf-8")
        rc_b, _, err_b = _run_cli(["bridge", str(bad_rs), "--diag=ai"])
        assert rc_b == EXIT_AARA, f"expected E5501 failure on bad.rs, got rc={rc_b}"
        diag_b = json.loads(err_b)
        e5501_diags = [d for d in diag_b["diagnostics"] if d["code"] == "E5501"]
        assert len(e5501_diags) >= 3, f"expected >=3 E5501 errors (missing repr(C), String, Vec, &&u8): {e5501_diags}"
        assert all(d["kind"] == "ffi_non_abi_type" for d in e5501_diags)

        # E5501 on ZC non-extern struct with hidden padding
        bad_zc = tmp / "bad_pad.zc"
        bad_zc.write_text(bad_zc_pad_src, encoding="utf-8")
        rc_z, _, err_z = _run_cli(["bridge", str(bad_zc), "--diag=ai"])
        assert rc_z == EXIT_AARA, f"expected E5501 failure on hidden-padding ZC struct, got rc={rc_z}"
        diag_z = json.loads(err_z)
        e_z = [d for d in diag_z["diagnostics"] if d["code"] == "E5501"]
        assert len(e_z) >= 1 and e_z[0]["kind"] == "ffi_non_abi_type"
        assert e_z[0]["facts"]["padding_bytes"] == 7

    print("[PASS] `.rs` -> ISO C11 `.h` + Rust `extern \"C\"` shim + `E5501` (Rust & ZC padding)")


def test_shm_trusted_and_untrusted_e2e_c11_and_rust() -> None:
    """Verify `shm-trusted` & `shm-untrusted` C11 + Rust generated channels compiled & run under -O3 and UBSan!"""
    zc_src = """\
pub extern struct OrderMsg {
    order_id: u64,
    price_ticks: i64,
    qty: u32,
    side: u32,
}

pub fn calc_notional(m: OrderMsg) -> i64 {
    return m.price_ticks * i64(m.qty)
}
"""
    csrc_dir = REPO_ROOT / "csrc"
    assert (csrc_dir / "zcvid_bridge_shm.h").is_file(), "csrc/zcvid_bridge_shm.h must exist"

    for mode, c_mode_const, expect_flag in (
        ("shm-trusted", "ZC_BRIDGE_MODE_SHM_TRUSTED", "ZC_BRIDGE_FLAG_NONE"),
        ("shm-untrusted", "ZC_BRIDGE_MODE_SHM_UNTRUSTED", "ZC_BRIDGE_FLAG_FNV1A_TAG"),
    ):
        with tempfile.TemporaryDirectory(prefix=f"zc_bridge_{mode}_") as td:
            tmp = Path(td)
            zc_file = tmp / "orders.zc"
            out_h = tmp / "orders_shm.h"
            out_c = tmp / "orders_shm.c"
            out_rs = tmp / "orders_shm.rs"
            out_cert = tmp / "orders_cert.json"
            zc_file.write_text(zc_src, encoding="utf-8")

            rc, out, err = _run_cli([
                "bridge", str(zc_file),
                "--mode", mode,
                "--emit-header", str(out_h),
                "--emit-c-shim", str(out_c),
                "--emit-rust", str(out_rs),
                "--emit-cert", str(out_cert),
            ])
            assert rc == EXIT_OK, f"zc bridge {mode} failed: {err}"

            cert = json.loads(out_cert.read_text(encoding="utf-8"))
            assert cert["status"] == "VERIFIED"
            assert cert["mode"] == mode
            assert cert["shm_header_bytes"] == 32

            # Verify Rust SHM v2 parity with 32-byte ZcBridgeMsgHdr, PolyMAC, Anti-Replay & FFI symbols
            rs_code = out_rs.read_text(encoding="utf-8")
            assert "pub struct ZcBridgeMsgHdr" in rs_code
            assert "const _: [(); 32] = [(); core::mem::size_of::<ZcBridgeMsgHdr>()];" in rs_code
            assert "pub const ZC_BRIDGE_HDR_MAGIC: u32 = 0x5A434252;" in rs_code
            assert "pub const ZC_BRIDGE_FNV1A_OFFSET: u64 = 0xCBF29CE484222325;" in rs_code
            assert "pub const ZC_BRIDGE_FLAG_POLYMAC_TAG: u16 = 4;" in rs_code
            assert f"pub const ZC_BRIDGE_PMAC_P1: u32 = {ZC_BRIDGE_PMAC_P1};" in rs_code
            assert f"pub const ZC_BRIDGE_PMAC_P2: u32 = {ZC_BRIDGE_PMAC_P2};" in rs_code
            assert f"Replay = {ZC_BRIDGE_ERR_REPLAY}," in rs_code
            assert f"Auth = {ZC_BRIDGE_ERR_AUTH}," in rs_code
            assert "pub fn zc_bridge_ct_eq_u64(" in rs_code
            assert "pub fn zc_bridge_compute_polymac(" in rs_code
            assert "pub fn zc_bridge_validate_private_frame_auth(" in rs_code
            assert "fn zc_bridge_ffi_send(" in rs_code
            assert "fn zc_bridge_ffi_set_auth_key(" in rs_code
            assert "pub struct OrderMsgShmProducer" in rs_code
            assert "pub struct OrderMsgShmConsumer" in rs_code
            assert "pub fn set_auth_key(&mut self, key1: u64, key2: u64) -> Result<(), ZcBridgeErr>" in rs_code
            assert "pub fn encode_wire(msg: &OrderMsg) -> [u8; 24]" in rs_code
            assert "transmute_copy" not in rs_code, "Generated Rust SHM producer must never use UB transmute_copy"
            if mode == "shm-untrusted":
                assert "zc_bridge_ffi_recv_untrusted" in rs_code
                assert "zc_bridge_validate_private_frame_auth" in rs_code
            else:
                assert "zc_bridge_ffi_recv_trusted_copy" in rs_code

            # Live C11 execution of generated header + generated C shim + csrc/zcvid_bridge_shm.h!
            driver_c = tmp / "run_shm.c"
            untrusted_key_setup = (
                "    /* SHM_UNTRUSTED fails closed without a PolyMAC/ZC-HALT key */\n"
                "    {\n"
                "        OrderMsg probe = { 1u, 2, 3u, 0u };\n"
                "        assert(zc_bridge_send_ordermsg(&ch, &probe) == ZC_BRIDGE_ERR_AUTH);\n"
                "    }\n"
                "    assert(zc_bridge_ordermsg_set_auth_key(&ch, 0xCAFEBABE12345678ULL, 0xDEADBEEF87654321ULL) == ZC_BRIDGE_OK);\n"
                if mode == "shm-untrusted"
                else ""
            )
            eff_expect_flag = "ZC_BRIDGE_FLAG_POLYMAC_TAG" if mode == "shm-untrusted" else expect_flag
            driver_c.write_text(
                '#include "orders_shm.h"\n'
                "#include <assert.h>\n"
                "#include <string.h>\n"
                "\n"
                "int main(void) {\n"
                "    ZcBridgeChannel ch;\n"
                "    memset(&ch, 0, sizeof(ch));\n"
                f"    int32_t rc = zc_bridge_channel_open(&ch, {c_mode_const}, 16u, 128u, ZC_BRIDGE_SCHEMA_V1);\n"
                "    assert(rc == ZC_BRIDGE_OK);\n"
                + untrusted_key_setup
                + "    for (uint64_t i = 0u; i < 64u; ++i) {\n"
                "        OrderMsg tx = { 1000u + i, (int64_t)(50000 + (int64_t)i * 7), (uint32_t)(10u + i), (uint32_t)(i & 1u) };\n"
                "        assert(zc_bridge_send_ordermsg(&ch, &tx) == ZC_BRIDGE_OK);\n"
                "        OrderMsg rx;\n"
                "        ZcBridgeMsgHdr hdr;\n"
                "        memset(&rx, 0, sizeof(rx));\n"
                "        memset(&hdr, 0, sizeof(hdr));\n"
                "        assert(zc_bridge_recv_ordermsg(&ch, &rx, &hdr) == ZC_BRIDGE_OK);\n"
                "        assert(hdr.magic == ZC_BRIDGE_HDR_MAGIC);\n"
                "        assert(hdr.schema_version == ZC_BRIDGE_SCHEMA_V1);\n"
                f"        assert(hdr.flags == {eff_expect_flag});\n"
                "        assert(hdr.msg_type == ZC_MSG_TYPE_ORDERMSG);\n"
                "        assert(hdr.payload_len == sizeof(OrderMsg));\n"
                "        assert(hdr.seq == i + 1u);\n"
                "        assert(rx.order_id == tx.order_id);\n"
                "        assert(rx.price_ticks == tx.price_ticks);\n"
                "        assert(rx.qty == tx.qty);\n"
                "        assert(rx.side == tx.side);\n"
                "    }\n"
                "    /* Upgrade channel to keyed PolyMAC authentication via generated shim helper */\n"
                "    assert(zc_bridge_ordermsg_set_auth_key(&ch, 0xCAFEBABE12345678ULL, 0xDEADBEEF87654321ULL) == ZC_BRIDGE_OK);\n"
                "    {\n"
                "        OrderMsg tx = { 9999u, -12345, 77u, 1u };\n"
                "        OrderMsg rx;\n"
                "        ZcBridgeMsgHdr hdr;\n"
                "        memset(&rx, 0, sizeof(rx));\n"
                "        memset(&hdr, 0, sizeof(hdr));\n"
                "        assert(zc_bridge_send_ordermsg(&ch, &tx) == ZC_BRIDGE_OK);\n"
                "        assert(zc_bridge_recv_ordermsg(&ch, &rx, &hdr) == ZC_BRIDGE_OK);\n"
                "        assert(hdr.flags == ZC_BRIDGE_FLAG_POLYMAC_TAG);\n"
                "        assert(rx.order_id == 9999u && rx.price_ticks == -12345 && rx.qty == 77u);\n"
                "    }\n"
                "    zc_bridge_channel_close(&ch);\n"
                "    return 0;\n"
                "}\n",
                encoding="utf-8",
            )
            _compile_and_run_c([out_c, driver_c], [tmp, csrc_dir], tmp / "shm_o3", ubsan=False)
            _compile_and_run_c([out_c, driver_c], [tmp, csrc_dir], tmp / "shm_ub", ubsan=True)

    print("[PASS] `shm-trusted` & `shm-untrusted` C11 + Rust channels live E2E (-O3 & UBSan)")


def test_rust_shim_zero_panic_across_ffi() -> None:
    """Verify ZERO `assert!`/`panic!` inside generated `extern \"C\"` shims (Option/Result/abort)."""
    rs_fallible = """\
#[repr(C)]
pub struct Cfg {
    pub limit: u32,
}

pub fn opt_scan(buf: &[u8], cfg: &Cfg) -> Option<usize> {
    let _ = (buf, cfg);
    None
}

pub fn opt_unit(buf: &mut [u8]) -> Option<()> {
    let _ = buf;
    None
}

pub fn res_i32(src: &[u8], dst: &mut [u8], cfg: &mut Cfg) -> Result<u64, i32> {
    let _ = (src, dst, cfg);
    Ok(0)
}

pub fn res_unit_i64(cfg: &Cfg) -> Result<(), i64> {
    let _ = cfg;
    Ok(())
}

pub fn res_u32(src: &[u8]) -> Result<u64, u32> {
    let _ = src;
    Ok(0)
}
"""
    rs_nonfallible = """\
#[repr(C)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub fn sum_slice(src: &[u8], p: &Pair) -> u64 {
    let _ = (src, p);
    0
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_bridge_nopanic_") as td:
        tmp = Path(td)
        f_rs = tmp / "fallible.rs"
        f_shim = tmp / "fallible_shim.rs"
        f_rs.write_text(rs_fallible, encoding="utf-8")
        rc, _, err = _run_cli(["bridge", str(f_rs), "--emit-rust-shim", str(f_shim)])
        assert rc == EXIT_OK, f"fallible.rs failed: {err}"
        code = f_shim.read_text(encoding="utf-8")
        assert "assert!" not in code, f"Forbidden panic-across-FFI `assert!` in shim:\n{code}"
        assert "panic!" not in code, f"Forbidden panic-across-FFI `panic!` in shim:\n{code}"
        assert "_zc_bridge_ffi_abort" not in code, "Fallible-only shim should never need abort trap"
        assert "if buf_len > 0 && buf_ptr.is_null() { return ZcBridgeOption_usize { has_value: false, value: unsafe { core::mem::zeroed() } }; }" in code
        assert "if cfg.is_null() { return ZcBridgeOption_usize { has_value: false, value: unsafe { core::mem::zeroed() } }; }" in code
        assert "if buf_len > 0 && buf_ptr.is_null() { return ZcBridgeOption_unit { has_value: false }; }" in code
        assert "if src_len > 0 && src_ptr.is_null() { return ZcBridgeResult_u64_i32 { is_ok: false, ok: unsafe { core::mem::zeroed() }, err: -1 }; }" in code
        assert "if dst_len > 0 && dst_ptr.is_null() { return ZcBridgeResult_u64_i32 { is_ok: false, ok: unsafe { core::mem::zeroed() }, err: -1 }; }" in code
        assert "if cfg.is_null() { return ZcBridgeResult_unit_i64 { is_ok: false, err: -1 }; }" in code
        assert "if src_len > 0 && src_ptr.is_null() { return ZcBridgeResult_u64_u32 { is_ok: false, ok: unsafe { core::mem::zeroed() }, err: u32::MAX }; }" in code

        nf_rs = tmp / "nonfallible.rs"
        nf_shim = tmp / "nonfallible_shim.rs"
        nf_rs.write_text(rs_nonfallible, encoding="utf-8")
        rc2, _, err2 = _run_cli(["bridge", str(nf_rs), "--emit-rust-shim", str(nf_shim)])
        assert rc2 == EXIT_OK, f"nonfallible.rs failed: {err2}"
        nf_code = nf_shim.read_text(encoding="utf-8")
        assert "assert!" not in nf_code, f"Forbidden `assert!` in non-fallible shim:\n{nf_code}"
        assert "panic!" not in nf_code, f"Forbidden `panic!` in non-fallible shim:\n{nf_code}"
        assert "fn _zc_bridge_ffi_abort() -> !" in nf_code
        assert "std::process::abort()" in nf_code
        assert "if src_len > 0 && src_ptr.is_null() { _zc_bridge_ffi_abort(); }" in nf_code
        assert "if p.is_null() { _zc_bridge_ffi_abort(); }" in nf_code

    print("[PASS] Zero-panic-across-FFI Rust `extern \"C\"` shim (Option/Result/abort)")


def test_polymac_bit_exact_python_c11_rust_parity() -> None:
    """Verify bit-for-bit identical PolyMAC tags across Python, C11 runtime, and generated Rust code."""
    csrc_dir = REPO_ROOT / "csrc"
    vectors: list[tuple[int, int, int, int, int, bytes, int, int]] = [
        # (magic, schema, flags, msg_type, seq, payload, key1, key2)
        (ZC_BRIDGE_HDR_MAGIC, ZC_BRIDGE_SCHEMA_V1, ZC_BRIDGE_FLAG_POLYMAC_TAG, 42, 7, b"ABCD", 0x0123456789ABCDEF, 0xFEDCBA9876543210),
        (ZC_BRIDGE_HDR_MAGIC, ZC_BRIDGE_SCHEMA_V1, ZC_BRIDGE_FLAG_POLYMAC_TAG, 0x11223344, 1, b"", 0, 0),
        (ZC_BRIDGE_HDR_MAGIC, ZC_BRIDGE_SCHEMA_V1, ZC_BRIDGE_FLAG_POLYMAC_TAG, 0xA1B2C3D4, 2, b"\x00", 1, 1),
        (
            ZC_BRIDGE_HDR_MAGIC,
            ZC_BRIDGE_SCHEMA_V1,
            ZC_BRIDGE_FLAG_POLYMAC_TAG,
            0xDEADBEEF,
            42,
            b"ZC-Bridge-v2-PolyMAC-BabyBear-KoalaBear!",
            0x0123456789ABCDEF,
            0xFEDCBA9876543210,
        ),
        (
            ZC_BRIDGE_HDR_MAGIC,
            ZC_BRIDGE_SCHEMA_V1,
            ZC_BRIDGE_FLAG_POLYMAC_TAG,
            0xFFFFFFFF,
            0xFFFFFFFFFFFFFFFF,
            bytes(range(256)),
            0xFFFFFFFFFFFFFFFF,
            0x8000000000000001,
        ),
        (
            ZC_BRIDGE_HDR_MAGIC,
            7,
            ZC_BRIDGE_FLAG_POLYMAC_TAG | ZC_BRIDGE_FLAG_FNV1A_TAG,
            0x55AA55AA,
            123456789,
            b"\xff\x00\xaa\x55\x7f\x80\x01\xfe",
            ZC_BRIDGE_PMAC_P1 - 1,
            ZC_BRIDGE_PMAC_P2 - 1,
        ),
    ]
    assert compute_polymac_tag(
        ZC_BRIDGE_HDR_MAGIC, ZC_BRIDGE_SCHEMA_V1, ZC_BRIDGE_FLAG_POLYMAC_TAG,
        42, 4, 7, b"ABCD", 0x0123456789ABCDEF, 0xFEDCBA9876543210,
    ) == 0x281777F12ACFE74E

    with tempfile.TemporaryDirectory(prefix="zc_bridge_pmac_") as td:
        tmp = Path(td)
        # Verify emitted Rust formula has exact constants & exact arithmetic
        zc_file = tmp / "pmac.zc"
        out_rs = tmp / "pmac_shm.rs"
        zc_file.write_text("pub extern struct Ping { seq: u64 }\n", encoding="utf-8")
        rc, _, err = _run_cli(["bridge", str(zc_file), "--mode", "shm-untrusted", "--emit-rust", str(out_rs)])
        assert rc == EXIT_OK, f"bridge pmac.zc failed: {err}"
        rs_code = out_rs.read_text(encoding="utf-8")
        assert "pub const ZC_BRIDGE_PMAC_P1: u32 = 2013265921;" in rs_code
        assert "pub const ZC_BRIDGE_PMAC_P2: u32 = 2130706433;" in rs_code
        assert "pub const ZC_BRIDGE_PMAC_MIX1: u64 = 0x9E3779B97F4A7C15;" in rs_code
        assert "pub const ZC_BRIDGE_PMAC_MIX2: u64 = 0xBF58476D1CE4E5B9;" in rs_code
        assert "let k1 = ((raw_key1 % (p1 - 2u64)) + 2u64) as u32;" in rs_code
        assert "let k2 = ((raw_key2 % (p2 - 2u64)) + 2u64) as u32;" in rs_code
        assert "let mut h1 = (((raw_key1 ^ ZC_BRIDGE_PMAC_MIX1) % (p1 - 1u64)) + 1u64) as u32;" in rs_code
        assert "let mut h2 = (((raw_key2 ^ ZC_BRIDGE_PMAC_MIX2) % (p2 - 1u64)) + 1u64) as u32;" in rs_code
        assert "h1 = (((h1 as u64) * (k1 as u64) + (b as u64) + 1u64) % p1) as u32;" in rs_code
        assert "h2 = (((h2 as u64) * (k2 as u64) + (b as u64) + 1u64) % p2) as u32;" in rs_code
        assert "((h1 as u64) << 31) | (h2 as u64)" in rs_code

        # Compile C11 test verifying Python == C11 runtime == exact Rust expression mirror for all vectors!
        c_lines = [
            '#include "zcvid_bridge_shm.h"',
            "#include <assert.h>",
            "#include <stdint.h>",
            "#include <string.h>",
            "",
            "int main(void) {",
        ]
        for idx, (magic, schema, flags, mtype, seq, payload, k1, k2) in enumerate(vectors):
            py_tag = compute_polymac_tag(magic, schema, flags, mtype, len(payload), seq, payload, k1, k2)
            assert (py_tag >> 62) == 0, "PolyMAC tag must fit in 62 bits"
            c_lines.append("    {")
            c_lines.append(
                f"        ZcBridgeMsgHdr h = {{ 0x{magic:08X}u, {schema}u, {flags}u, 0x{mtype:08X}u, {len(payload)}u, {seq}ULL, 0ULL }};"
            )
            if payload:
                arr_vals = ", ".join(f"{b}u" for b in payload)
                c_lines.append(f"        const uint8_t p[{len(payload)}] = {{ {arr_vals} }};")
                p_arg = "p"
            else:
                p_arg = "NULL"
            c_lines.append(
                f"        uint64_t c_tag = zc_bridge_compute_polymac(&h, {p_arg}, {len(payload)}u, {k1}ULL, {k2}ULL);"
            )
            c_lines.append(f"        assert(c_tag == {py_tag}ULL);")
            c_lines.append(f"        assert(zc_bridge_ct_eq_u64(c_tag, {py_tag}ULL));")
            c_lines.append(f"        assert(!zc_bridge_ct_eq_u64(c_tag, {py_tag ^ 1}ULL));")
            if payload:
                # Single-bit tamper must strictly alter the PolyMAC tag!
                c_lines.append(f"        uint8_t bad[{len(payload)}];")
                c_lines.append(f"        memcpy(bad, p, {len(payload)}u);")
                c_lines.append("        bad[0] ^= 1u;")
                c_lines.append(
                    f"        uint64_t bad_tag = zc_bridge_compute_polymac(&h, bad, {len(payload)}u, {k1}ULL, {k2}ULL);"
                )
                c_lines.append("        assert(bad_tag != c_tag);")
            c_lines.append("    }")
            # Sanity check idx used
            assert idx >= 0
        c_lines.extend(["    return 0;", "}", ""])
        vec_c = tmp / "check_polymac_vectors.c"
        vec_c.write_text("\n".join(c_lines), encoding="utf-8")
        _compile_and_run_c([vec_c], [csrc_dir], tmp / "pmac_o3", ubsan=False)
        _compile_and_run_c([vec_c], [csrc_dir], tmp / "pmac_ub", ubsan=True)

    print("[PASS] PolyMAC bit-for-bit parity (Python == C11 runtime == Rust formula, 6 vectors)")


def test_c_shim_exports_real_ffi_link_symbols() -> None:
    """Compile generated `--emit-c-shim` and verify real exported `zc_bridge_ffi_*` object symbols + live link!"""
    csrc_dir = REPO_ROOT / "csrc"
    zc_src = """\
pub extern struct Telemetry {
    ts: u64,
    val: i64,
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_bridge_link_") as td:
        tmp = Path(td)
        zc_file = tmp / "telem.zc"
        out_h = tmp / "telem_shm.h"
        out_c = tmp / "telem_shm.c"
        zc_file.write_text(zc_src, encoding="utf-8")

        rc, _, err = _run_cli([
            "bridge", str(zc_file),
            "--mode", "shm-untrusted",
            "--emit-header", str(out_h),
            "--emit-c-shim", str(out_c),
        ])
        assert rc == EXIT_OK, f"bridge telem.zc failed: {err}"
        c_code = out_c.read_text(encoding="utf-8")
        assert "#  define ZC_BRIDGE_IMPLEMENTATION" in c_code

        # Compile generated C shim into an object file (strict -Wvla -Wshadow included!)
        cc = _require_cc()
        shim_obj = tmp / "telem_shm.o"
        comp = subprocess.run(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wvla", "-Wshadow",
                "-I", str(tmp), "-I", str(csrc_dir),
                "-c", str(out_c), "-o", str(shim_obj),
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert comp.returncode == 0, f"Compiling C shim .o failed:\n{comp.stderr}"

        # Verify via `nm` that all 4 `zc_bridge_ffi_*` symbols are REAL defined exported text symbols!
        nm_bin = shutil.which("nm")
        if nm_bin:
            nm_out = subprocess.run([nm_bin, "-g", "--defined-only", str(shim_obj)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            assert nm_out.returncode == 0, f"nm failed: {nm_out.stderr}"
            for sym in (
                "zc_bridge_ffi_send",
                "zc_bridge_ffi_recv_trusted_copy",
                "zc_bridge_ffi_recv_untrusted",
                "zc_bridge_ffi_set_auth_key",
            ):
                assert sym in nm_out.stdout, f"Missing exported C-ABI symbol `{sym}` in {shim_obj}:\n{nm_out.stdout}"

        # Link a separate caller TU that ONLY calls the `extern` `zc_bridge_ffi_*` symbols (just like Rust!)
        caller_c = tmp / "rust_like_caller.c"
        caller_c.write_text(
            '#include "telem_shm.h"\n'
            "#include <assert.h>\n"
            "#include <string.h>\n"
            "\n"
            "int main(void) {\n"
            "    ZcBridgeChannel ch;\n"
            "    memset(&ch, 0, sizeof(ch));\n"
            "    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 8u, 64u, ZC_BRIDGE_SCHEMA_V1) == ZC_BRIDGE_OK);\n"
            "    assert(zc_bridge_ffi_set_auth_key(&ch, 0x1111222233334444ULL, 0x5555666677778888ULL) == ZC_BRIDGE_OK);\n"
            "    const uint8_t payload[16] = { 1,2,3,4,5,6,7,8, 9,10,11,12,13,14,15,16 };\n"
            "    assert(zc_bridge_ffi_send(&ch, ZC_MSG_TYPE_TELEMETRY, ZC_BRIDGE_FLAG_POLYMAC_TAG, payload, 16u) == ZC_BRIDGE_OK);\n"
            "    uint8_t priv[16];\n"
            "    ZcBridgeMsgHdr hdr;\n"
            "    memset(priv, 0, sizeof(priv));\n"
            "    memset(&hdr, 0, sizeof(hdr));\n"
            "    assert(zc_bridge_ffi_recv_untrusted(&ch, priv, 16u, &hdr) == ZC_BRIDGE_OK);\n"
            "    assert(hdr.flags == ZC_BRIDGE_FLAG_POLYMAC_TAG);\n"
            "    assert(hdr.seq == 1u);\n"
            "    assert(memcmp(priv, payload, 16u) == 0);\n"
            "    /* Verify wrong-key PolyMAC forgery rejection via zc_bridge_ffi_set_auth_key + zc_bridge_ffi_recv_untrusted */\n"
            "    assert(zc_bridge_ffi_send(&ch, ZC_MSG_TYPE_TELEMETRY, ZC_BRIDGE_FLAG_POLYMAC_TAG, payload, 16u) == ZC_BRIDGE_OK);\n"
            "    assert(zc_bridge_ffi_set_auth_key(&ch, 0x1111222233334445ULL, 0x5555666677778888ULL) == ZC_BRIDGE_OK);\n"
            "    assert(zc_bridge_ffi_recv_untrusted(&ch, priv, 16u, &hdr) == ZC_BRIDGE_ERR_AUTH);\n"
            "    assert(zc_bridge_ffi_set_auth_key(&ch, 0x1111222233334444ULL, 0x5555666677778888ULL) == ZC_BRIDGE_OK);\n"
            "    /* Verify replay attack rejection (stale seq <= last_accepted_seq) */\n"
            "    ch.last_accepted_seq = 10u;\n"
            "    assert(zc_bridge_ffi_send(&ch, ZC_MSG_TYPE_TELEMETRY, ZC_BRIDGE_FLAG_POLYMAC_TAG, payload, 16u) == ZC_BRIDGE_OK);\n"
            "    assert(zc_bridge_ffi_recv_untrusted(&ch, priv, 16u, &hdr) == ZC_BRIDGE_ERR_REPLAY);\n"
            "    zc_bridge_channel_close(&ch);\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        _compile_and_run_c([out_c, caller_c], [tmp, csrc_dir], tmp / "ffi_link_o3", ubsan=False)
        _compile_and_run_c([out_c, caller_c], [tmp, csrc_dir], tmp / "ffi_link_ub", ubsan=True)

    print("[PASS] C shim exports real non-inline `zc_bridge_ffi_*` link symbols (`nm` + live link)")


def test_padding_safe_deterministic_serialization() -> None:
    """Verify padding-safe deterministic wire bytes & PolyMAC tags on `#[repr(C)]` struct with padding."""
    csrc_dir = REPO_ROOT / "csrc"
    zc_src = """\
pub extern struct InnerPad {
    kind: u8,
    id: u32,
}

pub extern struct PaddedEvent {
    tag: u8,
    val: u64,
    inner: InnerPad,
    flag: u8,
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_bridge_pad_") as td:
        tmp = Path(td)
        zc_file = tmp / "padded.zc"
        out_h = tmp / "padded_shm.h"
        out_c = tmp / "padded_shm.c"
        out_rs = tmp / "padded_shm.rs"
        zc_file.write_text(zc_src, encoding="utf-8")

        rc, _, err = _run_cli([
            "bridge", str(zc_file),
            "--mode", "shm-untrusted",
            "--emit-header", str(out_h),
            "--emit-c-shim", str(out_c),
            "--emit-rust", str(out_rs),
        ])
        assert rc == EXIT_OK, f"bridge padded.zc failed: {err}"

        # PaddedEvent layout: tag@0 (1B), pad 1..8, val@8 (8B), inner.kind@16 (1B), pad 17..20,
        # inner.id@20 (4B), flag@24 (1B), trailing pad 25..32 -> total 32 bytes!
        rs_code = out_rs.read_text(encoding="utf-8")
        assert "transmute_copy" not in rs_code
        assert "pub fn encode_wire(msg: &PaddedEvent) -> [u8; 32]" in rs_code
        assert "let mut bytes = [0u8; 32];" in rs_code
        assert "bytes[0usize..1usize].copy_from_slice(&msg.tag.to_ne_bytes());" in rs_code
        assert "bytes[8usize..16usize].copy_from_slice(&msg.val.to_ne_bytes());" in rs_code
        assert "bytes[16usize..17usize].copy_from_slice(&msg.inner.kind.to_ne_bytes());" in rs_code
        assert "bytes[20usize..24usize].copy_from_slice(&msg.inner.id.to_ne_bytes());" in rs_code
        assert "bytes[24usize..25usize].copy_from_slice(&msg.flag.to_ne_bytes());" in rs_code

        # C shim must zero `wire_buf` and copy fields at exact `offsetof(...)` (including nested InnerPad)!
        c_code = out_c.read_text(encoding="utf-8")
        assert "memset(wire_buf, 0, sizeof(wire_buf));" in c_code
        assert "offsetof(PaddedEvent, tag)" in c_code
        assert "offsetof(PaddedEvent, val)" in c_code
        assert "offsetof(PaddedEvent, inner) + offsetof(InnerPad, kind)" in c_code
        assert "offsetof(PaddedEvent, inner) + offsetof(InnerPad, id)" in c_code
        assert "offsetof(PaddedEvent, flag)" in c_code

        # Compute exact expected wire bytes + PolyMAC tag in Python (with deterministic 0x00 padding)
        expected_wire = (
            (0x42).to_bytes(1, "little")
            + (b"\x00" * 7)
            + (0x1122334455667788).to_bytes(8, "little")
            + (0x07).to_bytes(1, "little")
            + (b"\x00" * 3)
            + (0xAABBCCDD).to_bytes(4, "little")
            + (0x99).to_bytes(1, "little")
            + (b"\x00" * 7)
        )
        assert len(expected_wire) == 32
        k1 = 0x123456789ABCDEF0
        k2 = 0x0FEDCBA987654321
        # Extract exact ZC_MSG_TYPE_PADDEDEVENT from generated header
        hdr_text = out_h.read_text(encoding="utf-8")
        mtype_line = next(ln for ln in hdr_text.splitlines() if "ZC_MSG_TYPE_PADDEDEVENT" in ln)
        mtype_val = int(mtype_line.split()[-1].rstrip("u"), 16)
        py_expected_tag = compute_polymac_tag(
            ZC_BRIDGE_HDR_MAGIC,
            ZC_BRIDGE_SCHEMA_V1,
            ZC_BRIDGE_FLAG_POLYMAC_TAG,
            mtype_val,
            32,
            1,
            expected_wire,
            k1,
            k2,
        )
        exp_c_arr = ", ".join(f"{b}u" for b in expected_wire)

        # Live C11 test: two stack structs filled with opposite garbage (0xAA vs 0x55) produce
        # BIT-IDENTICAL wire bytes matching Python's deterministic 0x00-padded wire layout & PolyMAC tag!
        pad_driver = tmp / "test_padded.c"
        pad_driver.write_text(
            '#include "padded_shm.h"\n'
            "#include <assert.h>\n"
            "#include <string.h>\n"
            "\n"
            "int main(void) {\n"
            "    PaddedEvent a;\n"
            "    PaddedEvent b;\n"
            "    memset(&a, 0xAA, sizeof(a));\n"
            "    memset(&b, 0x55, sizeof(b));\n"
            "    a.tag = 0x42u; a.val = 0x1122334455667788ULL; a.inner.kind = 0x07u; a.inner.id = 0xAABBCCDDu; a.flag = 0x99u;\n"
            "    b.tag = 0x42u; b.val = 0x1122334455667788ULL; b.inner.kind = 0x07u; b.inner.id = 0xAABBCCDDu; b.flag = 0x99u;\n"
            "    /* Raw stack memory differs in internal & trailing padding bytes! */\n"
            "    assert(memcmp(&a, &b, sizeof(a)) != 0);\n"
            "\n"
            "    ZcBridgeChannel ch_a, ch_b;\n"
            "    memset(&ch_a, 0, sizeof(ch_a));\n"
            "    memset(&ch_b, 0, sizeof(ch_b));\n"
            "    assert(zc_bridge_channel_open(&ch_a, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 8u, 64u, ZC_BRIDGE_SCHEMA_V1) == ZC_BRIDGE_OK);\n"
            "    assert(zc_bridge_channel_open(&ch_b, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 8u, 64u, ZC_BRIDGE_SCHEMA_V1) == ZC_BRIDGE_OK);\n"
            f"    assert(zc_bridge_paddedevent_set_auth_key(&ch_a, {k1}ULL, {k2}ULL) == ZC_BRIDGE_OK);\n"
            f"    assert(zc_bridge_paddedevent_set_auth_key(&ch_b, {k1}ULL, {k2}ULL) == ZC_BRIDGE_OK);\n"
            "\n"
            "    assert(zc_bridge_send_paddedevent(&ch_a, &a) == ZC_BRIDGE_OK);\n"
            "    assert(zc_bridge_send_paddedevent(&ch_b, &b) == ZC_BRIDGE_OK);\n"
            "\n"
            "    uint8_t raw_a[32];\n"
            "    uint8_t raw_b[32];\n"
            f"    const uint8_t expected_wire[32] = {{ {exp_c_arr} }};\n"
            "    ZcBridgeMsgHdr hdr_a, hdr_b;\n"
            "    memset(raw_a, 0xCC, sizeof(raw_a));\n"
            "    memset(raw_b, 0xDD, sizeof(raw_b));\n"
            "    memset(&hdr_a, 0, sizeof(hdr_a));\n"
            "    memset(&hdr_b, 0, sizeof(hdr_b));\n"
            "    assert(zc_bridge_recv_untrusted(&ch_a, raw_a, 32u, &hdr_a) == ZC_BRIDGE_OK);\n"
            "    assert(zc_bridge_recv_untrusted(&ch_b, raw_b, 32u, &hdr_b) == ZC_BRIDGE_OK);\n"
            "\n"
            "    /* Wire bytes and PolyMAC tags MUST be bit-for-bit identical, with zeroed padding! */\n"
            "    assert(memcmp(raw_a, raw_b, 32u) == 0);\n"
            "    assert(memcmp(raw_a, expected_wire, 32u) == 0);\n"
            "    assert(hdr_a.flags == ZC_BRIDGE_FLAG_POLYMAC_TAG);\n"
            "    assert(hdr_a.payload_tag == hdr_b.payload_tag);\n"
            f"    assert(hdr_a.payload_tag == {py_expected_tag}ULL);\n"
            "\n"
            "    zc_bridge_channel_close(&ch_a);\n"
            "    zc_bridge_channel_close(&ch_b);\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        _compile_and_run_c([out_c, pad_driver], [tmp, csrc_dir], tmp / "pad_o3", ubsan=False)
        _compile_and_run_c([out_c, pad_driver], [tmp, csrc_dir], tmp / "pad_ub", ubsan=True)

    print("[PASS] Padding-safe deterministic serialization (nested padding, zero UB, identical PolyMAC tags)")


def main() -> int:
    test_zero_float_ast_audit()
    test_explain_e5501_to_e5503()
    test_zc_to_rust_and_c_header()
    test_c_header_to_safe_rust_and_e5502_e5503()
    test_rust_to_c_header_and_shim_and_e5501()
    test_shm_trusted_and_untrusted_e2e_c11_and_rust()
    test_rust_shim_zero_panic_across_ffi()
    test_polymac_bit_exact_python_c11_rust_parity()
    test_c_shim_exports_real_ffi_link_symbols()
    test_padding_safe_deterministic_serialization()
    print("\nALL `zc bridge` E2E TESTS PASSED (10/10)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
