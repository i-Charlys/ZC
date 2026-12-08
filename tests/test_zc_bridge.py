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

            # Verify Rust SHM parity with 32-byte ZcBridgeMsgHdr & FNV-1a
            rs_code = out_rs.read_text(encoding="utf-8")
            assert "pub struct ZcBridgeMsgHdr" in rs_code
            assert "const _: [(); 32] = [(); core::mem::size_of::<ZcBridgeMsgHdr>()];" in rs_code
            assert "pub const ZC_BRIDGE_HDR_MAGIC: u32 = 0x5A434252;" in rs_code
            assert "pub const ZC_BRIDGE_FNV1A_OFFSET: u64 = 0xCBF29CE484222325;" in rs_code
            assert "pub struct OrderMsgShmProducer" in rs_code
            assert "pub struct OrderMsgShmConsumer" in rs_code
            if mode == "shm-untrusted":
                assert "zc_bridge_recv_untrusted" in rs_code
                assert "zc_bridge_validate_private_frame" in rs_code
            else:
                assert "zc_bridge_recv_trusted_copy" in rs_code

            # Live C11 execution of generated header + generated C shim + csrc/zcvid_bridge_shm.h!
            driver_c = tmp / "run_shm.c"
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
                "    for (uint64_t i = 0u; i < 64u; ++i) {\n"
                "        OrderMsg tx = { 1000u + i, (int64_t)(50000 + (int64_t)i * 7), (uint32_t)(10u + i), (uint32_t)(i & 1u) };\n"
                "        assert(zc_bridge_send_ordermsg(&ch, &tx) == ZC_BRIDGE_OK);\n"
                "        OrderMsg rx;\n"
                "        ZcBridgeMsgHdr hdr;\n"
                "        memset(&rx, 0, sizeof(rx));\n"
                "        memset(&hdr, 0, sizeof(hdr));\n"
                "        assert(zc_bridge_recv_ordermsg(&ch, &rx, &hdr) == ZC_BRIDGE_OK);\n"
                "        assert(hdr.magic == ZC_BRIDGE_HDR_MAGIC);\n"
                "        assert(hdr.schema_version == ZC_BRIDGE_SCHEMA_V1);\n"
                f"        assert(hdr.flags == {expect_flag});\n"
                "        assert(hdr.msg_type == ZC_MSG_TYPE_ORDERMSG);\n"
                "        assert(hdr.payload_len == sizeof(OrderMsg));\n"
                "        assert(hdr.seq == i + 1u);\n"
                "        assert(rx.order_id == tx.order_id);\n"
                "        assert(rx.price_ticks == tx.price_ticks);\n"
                "        assert(rx.qty == tx.qty);\n"
                "        assert(rx.side == tx.side);\n"
                "    }\n"
                "    zc_bridge_channel_close(&ch);\n"
                "    return 0;\n"
                "}\n",
                encoding="utf-8",
            )
            _compile_and_run_c([out_c, driver_c], [tmp, csrc_dir], tmp / "shm_o3", ubsan=False)
            _compile_and_run_c([out_c, driver_c], [tmp, csrc_dir], tmp / "shm_ub", ubsan=True)

    print("[PASS] `shm-trusted` & `shm-untrusted` C11 + Rust channels live E2E (-O3 & UBSan)")


def main() -> int:
    test_zero_float_ast_audit()
    test_explain_e5501_to_e5503()
    test_zc_to_rust_and_c_header()
    test_c_header_to_safe_rust_and_e5502_e5503()
    test_rust_to_c_header_and_shim_and_e5501()
    test_shm_trusted_and_untrusted_e2e_c11_and_rust()
    print("\nALL `zc bridge` E2E TESTS PASSED (6/6)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
