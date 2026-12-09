#!/usr/bin/env python3
"""End-to-end verification suite for ZC Bridge v3 (Wave 2 Workstream 1):
  1. Lean 4.36.0 pure Core certification (`lean4/ZcvidBridgeV3Cert.lean`, 12 theorems,
     -DwarningAsError=true, 0 sorry, axioms <= {propext, Classical.choice, Quot.sound}).
  2. Zero-float AST audit on `zclang/bridge_planner.py` and `zclang/bridge.py`.
  3. Auto-Strategy FFI Planner (`plan_bridge_strategy`), ThinLTO CPU/LLVM alignment,
     fail-closed per-language directive certification, and ELF/BTF Binary ABI checker.
  4. `zclang/bridge.py` `ByteAtomic` (`AtomicU8`, `iceoryx2` pattern) Rust `shm-untrusted`
     output (+ real `rustc --edition=2021` compile when available) and contract-carrying
     Java FFM / .NET / Go 1.24 / Python 3.13+ Arrow PyCapsule emitters.
  5. Strict ISO C11 `-O3 -Wpedantic -Werror` + ASan/UBSan execution of `csrc/test_bridge_shm.c`
     verifying Tests 16-18 (Lazy Value Handles, Arrow C/Device Data, F_SEAL_FUTURE_WRITE /
     MFD_NOEXEC_SEAL) and the honest 9-axis benchmark summary.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.bridge import (
    emit_csharp_library_import,
    emit_go_cgo_binding,
    emit_java_ffm_binding,
    emit_python_arrow_capsule,
    emit_rust_bindings,
    parse_zc_bridge,
)
from zclang.bridge_planner import (
    AbiFieldLayout,
    AbiStructLayout,
    BTF_KIND_STRUCT,
    BTF_MAGIC_LE,
    BridgeCallSpec,
    EST_NS_INPROC_THINLTO,
    EST_NS_SHM_TRUSTED_BATCH32,
    STRATEGY_ARROW_ZERO_COPY,
    STRATEGY_INPROC_THINLTO,
    STRATEGY_LAZY_MEMFD_HANDLE,
    STRATEGY_SHM_HALT_AEAD,
    STRATEGY_SHM_TRUSTED_BATCH32,
    certify_lang_directives,
    check_binary_abi_layout,
    inspect_elf_abi_info,
    parse_btf_structs,
    plan_bridge_strategy,
    validate_requested_directives,
)

CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _find_lean4() -> str:
    env_lean = os.environ.get("LEAN4_BIN") or os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    for suffix in ("lean", "lean.exe"):
        cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / suffix
        if cand.is_file():
            return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError("Lean 4.36.0 binary not found")


def _find_cc() -> str:
    for cand in ("gcc", "clang", "cc"):
        p = shutil.which(cand)
        if p and ".elan" not in p:
            return p
    if Path("/usr/bin/clang").is_file():
        return "/usr/bin/clang"
    raise RuntimeError("No C11 compiler (gcc/clang/cc) found on PATH")


def _find_rustc() -> str | None:
    p = shutil.which("rustc")
    if p:
        return p
    cargo_rustc = Path.home() / ".cargo" / "bin" / ("rustc.exe" if sys.platform == "win32" else "rustc")
    if cargo_rustc.is_file():
        return str(cargo_rustc)
    return None


# ============================================================================
# 1. Lean 4.36.0 Pure Core Verification (`lean4/ZcvidBridgeV3Cert.lean`)
# ============================================================================


def test_lean4_bridge_v3_cert() -> None:
    lean = _find_lean4()
    fpath = LEAN_DIR / "ZcvidBridgeV3Cert.lean"
    assert fpath.is_file(), f"Missing {fpath}"

    raw = fpath.read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/", " ", raw, flags=re.DOTALL)
    stripped = re.sub(r"--[^\n]*", " ", stripped)
    assert not re.search(r"^\s*import\s+", stripped, re.MULTILINE), "Must be pure Lean 4 Core (no imports)"
    assert not re.search(r"\b(sorry|sorryAx)\b", stripped), "Must contain zero sorry"

    proc = subprocess.run(
        [lean, "-DwarningAsError=true", str(fpath)],
        capture_output=True,
        text=True,
        cwd=str(REPO_ROOT),
    )
    assert proc.returncode == 0, f"Lean verification failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
    assert not proc.stderr.strip(), f"Unexpected Lean stderr:\n{proc.stderr}"
    assert "sorryAx" not in proc.stdout

    required = {
        "ZcvidBridgeV3Cert.thinlto_requires_llvm_and_cpu_match",
        "ZcvidBridgeV3Cert.thinlto_cpu_mismatch_rejected",
        "ZcvidBridgeV3Cert.auto_strategy_untrusted_never_inproc",
        "ZcvidBridgeV3Cert.untrusted_forces_halt_aead_or_sealed_lazy",
        "ZcvidBridgeV3Cert.auto_strategy_deterministic",
        "ZcvidBridgeV3Cert.lazy_handle_field_bounds_no_overflow",
        "ZcvidBridgeV3Cert.lazy_handle_unread_bytes_conservation",
        "ZcvidBridgeV3Cert.lazy_handle_skips_strictly_less_than_eager",
        "ZcvidBridgeV3Cert.contract_directive_safe_iff_no_upcall_and_bounded",
        "ZcvidBridgeV3Cert.critical_heap_and_noescape_rejects_escaping",
        "ZcvidBridgeV3Cert.arrow_device_reserved_24b_zero",
        "ZcvidBridgeV3Cert.arrow_explicit_validity_buffer_invariant",
    }
    found: set[str] = set()
    for line in proc.stdout.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m:
            found.add(m.group(1))
            axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
            assert axioms <= ALLOWED_AXIOMS, f"Disallowed axioms in {m.group(1)}: {axioms}"
        elif m0:
            found.add(m0.group(1))
    # Handle multiline axiom prints by collapsing whitespace if needed
    collapsed = re.sub(r"\s+", " ", proc.stdout)
    for req in required:
        assert f"'{req}'" in collapsed, f"Missing audited theorem {req} in:\n{proc.stdout}"
    print(f"[PASS] Lean 4.36.0 ZcvidBridgeV3Cert.lean: {len(required)} theorems verified (-DwarningAsError=true, 0 sorry)")


# ============================================================================
# 2. Zero-Float AST Audit on `zclang/bridge_planner.py` & `zclang/bridge.py`
# ============================================================================


def test_zero_float_ast_audit() -> None:
    for rel in ("zclang/bridge_planner.py", "zclang/bridge.py"):
        fpath = REPO_ROOT / rel
        tree = ast.parse(fpath.read_text(encoding="utf-8"), filename=str(fpath))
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
        assert not float_lits, f"Forbidden float literals in {rel}: {float_lits}"
        assert not float_calls, f"Forbidden float() calls in {rel}: {float_calls}"
    print("[PASS] Zero-float AST audit on zclang/bridge_planner.py & zclang/bridge.py")


# ============================================================================
# 3. Auto-Strategy Planner, Fail-Closed Directives & ELF/BTF Binary ABI Checker
# ============================================================================


def _build_synthetic_btf_struct(struct_name: str, fields: list[tuple[str, int, int]]) -> bytes:
    """Construct a real little-endian Linux `.BTF` blob (magic 0xEB9F) for ABI testing.
    `fields` is list of `(name, byte_size, byte_offset)` where byte_size in {1, 2, 4, 8}.
    """
    str_blob = bytearray(b"\x00")
    def add_str(s: str) -> int:
        off = len(str_blob)
        str_blob.extend(s.encode("utf-8") + b"\x00")
        return off

    type_blob = bytearray()
    size_to_tid: dict[int, int] = {}
    tid = 1
    for sz in (1, 2, 4, 8):
        noff = add_str(f"u{sz * 8}")
        info = (1 << 24)  # BTF_KIND_INT
        type_blob.extend(struct.pack("<IIII", noff, info, sz, sz * 8))
        size_to_tid[sz] = tid
        tid += 1

    st_noff = add_str(struct_name)
    max_align = max((sz for _, sz, _ in fields), default=1)
    raw_end = max((off + sz for _, sz, off in fields), default=0)
    total_sz = ((raw_end + max_align - 1) // max_align) * max_align if raw_end > 0 else 0
    st_info = (BTF_KIND_STRUCT << 24) | (len(fields) & 0xFFFF)
    type_blob.extend(struct.pack("<III", st_noff, st_info, total_sz))
    for fname, fsz, foff in fields:
        fnoff = add_str(fname)
        type_blob.extend(struct.pack("<III", fnoff, size_to_tid[fsz], foff * 8))

    hdr = struct.pack(
        "<HBBIIIII",
        BTF_MAGIC_LE,
        1,
        0,
        24,
        0,
        len(type_blob),
        len(type_blob),
        len(str_blob),
    )
    return hdr + bytes(type_blob) + bytes(str_blob)


def test_auto_strategy_planner_and_directives() -> None:
    # 1. inproc_thinlto (0 ns, matching LLVM + matching CPU)
    p_lto = plan_bridge_strategy(BridgeCallSpec(
        call_freq_hz=5000000,
        payload_bytes=64,
        trust_domain="same_process",
        escaping=False,
        no_upcall=True,
        bounded_ns=120,
        same_llvm_ver=True,
        target_lang="rust",
        target_cpu="x86-64-v3",
        host_cpu="x86-64-v3",
    ))
    assert p_lto.strategy == STRATEGY_INPROC_THINLTO
    assert p_lto.thinlto_eligible is True
    assert p_lto.estimated_fixed_ns == EST_NS_INPROC_THINLTO
    assert any("-march=x86-64-v3" in f for f in p_lto.thinlto_flags)
    assert any("-Ctarget-cpu=x86-64-v3" in f for f in p_lto.thinlto_flags)

    # 2. ThinLTO CPU mismatch MUST reject ThinLTO -> shm_trusted_batch32 (~6.7 ns)
    p_cpu_mis = plan_bridge_strategy(BridgeCallSpec(
        call_freq_hz=5000000,
        payload_bytes=64,
        trust_domain="same_process",
        escaping=False,
        no_upcall=True,
        bounded_ns=120,
        same_llvm_ver=True,
        target_lang="rust",
        target_cpu="znver4",
        host_cpu="x86-64-v3",
    ))
    assert p_cpu_mis.strategy == STRATEGY_SHM_TRUSTED_BATCH32
    assert p_cpu_mis.thinlto_eligible is False
    assert p_cpu_mis.thinlto_reject_reason is not None and "target_cpu_mismatch" in p_cpu_mis.thinlto_reject_reason
    assert p_cpu_mis.estimated_fixed_ns == EST_NS_SHM_TRUSTED_BATCH32
    assert isinstance(p_cpu_mis.estimated_fixed_ns, Fraction)

    # 3. ThinLTO LLVM version mismatch MUST reject ThinLTO
    p_llvm_mis = plan_bridge_strategy(BridgeCallSpec(
        call_freq_hz=1000000,
        payload_bytes=64,
        trust_domain="same_process",
        escaping=False,
        no_upcall=True,
        bounded_ns=120,
        same_llvm_ver=False,
        target_lang="rust",
        target_cpu="x86-64-v3",
    ))
    assert p_llvm_mis.strategy == STRATEGY_SHM_TRUSTED_BATCH32
    assert p_llvm_mis.thinlto_eligible is False
    assert p_llvm_mis.thinlto_reject_reason == "llvm_version_mismatch_rejects_thinlto_bitcode"

    # 4. Arrow C / Device Data zero-copy
    p_arrow = plan_bridge_strategy(BridgeCallSpec(
        call_freq_hz=10000,
        payload_bytes=65536,
        trust_domain="same_process",
        escaping=False,
        no_upcall=True,
        bounded_ns=400,
        same_llvm_ver=False,
        target_lang="python",
        target_cpu="apple-m3",
        is_columnar=True,
        on_device=True,
    ))
    assert p_arrow.strategy == STRATEGY_ARROW_ZERO_COPY
    assert p_arrow.estimated_copy_bytes == 0
    assert "#[pymodule(gil_used = false)]" in p_arrow.directives.allowed_directives
    assert "PyCapsule(__arrow_c_device_array__)" in p_arrow.directives.allowed_directives

    # 5. Lazy memfd handle (sparse unread field skipping: 256B read out of 65536B)
    p_lazy = plan_bridge_strategy(BridgeCallSpec(
        call_freq_hz=20000,
        payload_bytes=65536,
        trust_domain="untrusted",
        escaping=False,
        no_upcall=True,
        bounded_ns=300,
        same_llvm_ver=True,
        target_lang="rust",
        target_cpu="x86-64-v3",
        read_bytes=256,
    ))
    assert p_lazy.strategy == STRATEGY_LAZY_MEMFD_HANDLE
    assert p_lazy.estimated_copy_bytes == 256
    assert p_lazy.estimated_skipped_bytes == 65280

    # 6. Untrusted peer MUST pick shm_halt_aead (NEVER inproc_thinlto or shm_trusted_batch32)
    p_halt = plan_bridge_strategy(BridgeCallSpec(
        call_freq_hz=1000000,
        payload_bytes=128,
        trust_domain="untrusted",
        escaping=False,
        no_upcall=True,
        bounded_ns=100,
        same_llvm_ver=True,
        target_lang="rust",
        target_cpu="x86-64-v3",
    ))
    assert p_halt.strategy == STRATEGY_SHM_HALT_AEAD
    assert p_halt.thinlto_eligible is False

    # 7. Fail-closed per-language directive validation
    safe_java = BridgeCallSpec(10000, 64, "same_process", False, True, 250, False, "java", "x86-64-v3")
    ok_j, viol_j = validate_requested_directives(safe_java, ["Linker.Option.critical(true)"])
    assert ok_j and not viol_j

    unsafe_java_slow = BridgeCallSpec(10000, 64, "same_process", False, True, 1000, False, "java", "x86-64-v3")
    ok_js, viol_js = validate_requested_directives(unsafe_java_slow, ["Linker.Option.critical(true)"])
    assert not ok_js and any("bounded_ns=1000>=1000" in v for v in viol_js)

    unsafe_java_upcall = BridgeCallSpec(10000, 64, "same_process", False, False, 100, False, "java", "x86-64-v3")
    ok_ju, viol_ju = validate_requested_directives(unsafe_java_upcall, ["Linker.Option.critical(true)"])
    assert not ok_ju and any("upcall_possible" in v for v in viol_ju)

    unsafe_java_esc = BridgeCallSpec(10000, 64, "same_process", True, True, 100, False, "java", "x86-64-v3")
    ok_je, viol_je = validate_requested_directives(unsafe_java_esc, ["Linker.Option.critical(true)"])
    assert not ok_je and any("heap_segment_pointer_escapes" in v for v in viol_je)

    safe_cs = BridgeCallSpec(10000, 64, "same_process", False, True, 500, False, "csharp", "x86-64-v3")
    ok_cs, _ = validate_requested_directives(safe_cs, ["[SuppressGCTransition]", "[DisableRuntimeMarshalling]"])
    assert ok_cs

    unsafe_cs = BridgeCallSpec(10000, 64, "same_process", False, False, 500, False, "csharp", "x86-64-v3")
    ok_cs_bad, _ = validate_requested_directives(unsafe_cs, ["[SuppressGCTransition]"])
    assert not ok_cs_bad

    safe_go = BridgeCallSpec(10000, 64, "same_process", False, True, 500, False, "go", "x86-64-v3")
    ok_go, _ = validate_requested_directives(safe_go, ["#cgo noescape", "#cgo nocallback"])
    assert ok_go

    unsafe_go_esc = BridgeCallSpec(10000, 64, "same_process", True, True, 500, False, "go", "x86-64-v3")
    ok_go_bad, viol_go = validate_requested_directives(unsafe_go_esc, ["#cgo noescape"])
    assert not ok_go_bad and any("pointer_escapes" in v for v in viol_go)

    cert_py_bad = certify_lang_directives(
        BridgeCallSpec(10000, 64, "same_process", False, False, 200, False, "python", "x86-64-v3")
    )
    assert "#[pymodule(gil_used = false)]" not in cert_py_bad.allowed_directives
    print("[PASS] Auto-Strategy FFI Planner & fail-closed directive certification")


def test_binary_abi_layout_checker() -> None:
    # Synthesize minimal valid ELF64 LE x86_64 header
    elf_hdr = bytearray(64)
    elf_hdr[0:4] = b"\x7fELF"
    elf_hdr[4] = 2  # 64-bit
    elf_hdr[5] = 1  # little-endian
    struct.pack_into("<HH", elf_hdr, 16, 3, 62)  # ET_DYN, EM_X86_64
    info = inspect_elf_abi_info(bytes(elf_hdr))
    assert info.bits == 64 and info.endian == "little" and info.machine == "x86_64"

    # Synthesize real `.BTF` blob with 2 structs: clean `OrderHdr` (0 padding) & padded `PaddedMsg` (7B hole)
    btf_clean = _build_synthetic_btf_struct(
        "OrderHdr",
        [("seq", 8, 0), ("len", 4, 8), ("flags", 4, 12)],
    )
    btf_layouts = parse_btf_structs(btf_clean)
    assert "OrderHdr" in btf_layouts
    assert btf_layouts["OrderHdr"].size == 16 and btf_layouts["OrderHdr"].align == 8

    zc_order = AbiStructLayout(
        name="OrderHdr",
        size=16,
        align=8,
        fields=(
            AbiFieldLayout("seq", 0, 8, 8),
            AbiFieldLayout("len", 8, 4, 4),
            AbiFieldLayout("flags", 12, 4, 4),
        ),
    )
    rep_ok = check_binary_abi_layout(
        [zc_order], btf_layouts, forbid_padding_holes=True, elf_bytes=bytes(elf_hdr)
    )
    assert rep_ok.compatible is True
    assert rep_ok.elf_info is not None and rep_ok.elf_info.machine == "x86_64"
    assert rep_ok.results[0].zc_padding_bytes == 0

    # Padding hole detection + offset mismatch detection
    btf_padded = _build_synthetic_btf_struct("PaddedMsg", [("tag", 1, 0), ("val", 8, 8)])
    bin_padded = parse_btf_structs(btf_padded)
    zc_padded = AbiStructLayout(
        name="PaddedMsg",
        size=16,
        align=8,
        fields=(AbiFieldLayout("tag", 0, 1, 1), AbiFieldLayout("val", 8, 8, 8)),
    )
    rep_hole = check_binary_abi_layout([zc_padded], bin_padded, forbid_padding_holes=True)
    assert rep_hole.compatible is False
    assert rep_hole.results[0].binary_padding_bytes == 7
    assert rep_hole.results[0].binary_padding_holes[0].start == 1
    assert rep_hole.results[0].binary_padding_holes[0].end == 8

    # Offset mismatch rejected
    zc_wrong_off = AbiStructLayout(
        name="OrderHdr",
        size=16,
        align=8,
        fields=(
            AbiFieldLayout("seq", 0, 8, 8),
            AbiFieldLayout("len", 8, 4, 4),
            AbiFieldLayout("flags", 10, 4, 4),
        ),
    )
    rep_mis = check_binary_abi_layout([zc_wrong_off], btf_layouts)
    assert rep_mis.compatible is False
    assert any("field_offset_mismatch" in m for m in rep_mis.results[0].mismatches)
    print("[PASS] Binary ABI layout checker (ELF64 header + real .BTF parser + padding hole & offset checks)")


# ============================================================================
# 4. `zclang/bridge.py` ByteAtomic Rust + Contract-Carrying Multi-Lang Emitters
# ============================================================================


def test_bridge_byteatomic_and_multilang_emitters() -> None:
    zc_src = """\
pub extern struct TickMsg {
    seq: u64,
    price: i64,
    qty: u32,
    side: u32,
}

pub fn score_tick(data: const u8[], msg: &TickMsg) -> i64
    requires(msg.qty >= 0u32)
{
    if data.len == 0 {
        return 0
    }
    return msg.price + i64(data[0])
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_bridge_v3_") as td:
        tmp = Path(td)
        zc_file = tmp / "tick.zc"
        zc_file.write_text(zc_src, encoding="utf-8")
        mod = parse_zc_bridge(zc_file)

        # 4a. Rust shm-untrusted with iceoryx2 ByteAtomic pattern
        rs_untrusted = emit_rust_bindings(mod, mode="shm-untrusted")
        assert "use core::sync::atomic::{AtomicU8, Ordering};" in rs_untrusted
        assert "pub struct ByteAtomic(pub AtomicU8);" in rs_untrusted
        assert "self.0.load(Ordering::Relaxed)" in rs_untrusted
        assert "pub unsafe fn zc_bridge_read_once_untrusted_mmap(" in rs_untrusted
        assert "pub unsafe fn recv_from_untrusted_mmap(" in rs_untrusted
        assert "transmute_copy" not in rs_untrusted

        rustc = _find_rustc()
        if rustc:
            rs_path = tmp / "tick_shm.rs"
            rlib_path = tmp / "libtick_shm.rlib"
            rs_path.write_text(rs_untrusted, encoding="utf-8")
            rc = subprocess.run(
                [rustc, "--crate-type=lib", "--edition=2021", "--crate-name", "tick_shm", str(rs_path), "-o", str(rlib_path)],
                capture_output=True,
                text=True,
            )
            assert rc.returncode == 0, f"rustc failed on ByteAtomic shm-untrusted:\n{rc.stderr}"

        # 4b. Java FFM: safe emits critical(true); unsafe withholds critical(true) fail-closed!
        spec_safe = BridgeCallSpec(100000, 64, "same_process", False, True, 300, False, "java", "x86-64-v3")
        spec_unsafe = BridgeCallSpec(100000, 64, "same_process", False, False, 5000, False, "java", "x86-64-v3")
        java_safe = emit_java_ffm_binding(mod, spec_safe)
        java_unsafe = emit_java_ffm_binding(mod, spec_unsafe)
        assert "Linker.Option.critical(true)" in java_safe
        assert "Linker.Option.critical(true)" not in java_unsafe.split("public final class")[1]
        assert "Fail-closed rejected directive: Linker.Option.critical(true)" in java_unsafe

        # 4c. .NET LibraryImport: safe emits [SuppressGCTransition]; unsafe withholds it!
        cs_safe = emit_csharp_library_import(mod, spec_safe)
        cs_unsafe = emit_csharp_library_import(mod, spec_unsafe)
        assert "[assembly: DisableRuntimeMarshalling]" in cs_safe
        assert "[SuppressGCTransition]" in cs_safe
        assert "[SuppressGCTransition]" not in cs_unsafe.split("namespace")[1]
        assert "Fail-closed rejected directive: [SuppressGCTransition]" in cs_unsafe

        # 4d. Go 1.24 cgo: safe emits #cgo noescape + #cgo nocallback; escaping unsafe withholds both!
        spec_go_unsafe = BridgeCallSpec(100000, 64, "same_process", True, False, 2000, False, "go", "x86-64-v3")
        go_safe = emit_go_cgo_binding(mod, spec_safe)
        go_unsafe = emit_go_cgo_binding(mod, spec_go_unsafe)
        assert "#cgo noescape score_tick" in go_safe
        assert "#cgo nocallback score_tick" in go_safe
        assert "#cgo noescape score_tick" not in go_unsafe
        assert "#cgo nocallback score_tick" not in go_unsafe

        # 4e. Python 3.13+ PyO3 + Arrow PyCapsule: safe emits gil_used = false; unsafe withholds it!
        py_safe = emit_python_arrow_capsule(mod, spec_safe)
        py_unsafe = emit_python_arrow_capsule(mod, spec_unsafe)
        assert "#[pymodule(gil_used = false)]" in py_safe
        assert "pub fn __arrow_c_array__" in py_safe
        assert "pub fn __arrow_c_device_array__" in py_safe
        assert "reserved: [0i64; 3]," in py_safe
        assert "#[pymodule(gil_used = false)]" not in py_unsafe.split("use core::ffi")[1]
        assert "#[pymodule]\nfn " in py_unsafe

    print(
        f"[PASS] ByteAtomic Rust shm-untrusted ({'rustc PASS' if rustc else 'codegen verified'}) "
        "+ contract-carrying Java FFM / .NET / Go 1.24 / Python PyCapsule emitters"
    )


# ============================================================================
# 5. Strict C11 (-O3 -Wpedantic -Werror & ASan/UBSan) for Tests 16-18 + 9-Axis
# ============================================================================


def test_c11_bridge_v3_runtime() -> None:
    cc = _find_cc()
    src = str(CSRC_DIR / "test_bridge_shm.c")
    is_win = sys.platform == "win32"
    pthread_flags = [] if is_win else ["-pthread"]

    with tempfile.TemporaryDirectory(prefix="zc_bridge_v3_c_") as td:
        tmp = Path(td)
        bin_o3 = str(tmp / "test_bridge_v3_o3")
        cmd_o3 = [
            cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
            "-Wpedantic", "-Wcast-qual", "-Wshadow", "-Wvla", "-UNDEBUG",
            *pthread_flags, src, "-o", bin_o3,
        ]
        comp = subprocess.run(cmd_o3, capture_output=True, text=True)
        assert comp.returncode == 0, f"C11 -O3 build failed:\n{comp.stderr}"
        assert not comp.stderr.strip(), f"Unexpected C11 -O3 warnings:\n{comp.stderr}"

        run = subprocess.run([bin_o3], capture_output=True, text=True)
        assert run.returncode == 0, f"C11 -O3 run failed:\n{run.stdout}\n{run.stderr}"
        out = run.stdout
        assert "Test 16: Lazy Value Handles (256B copied, 65280B skipped" in out
        assert "Test 17: Arrow C Data & C Device Data zero-copy (24B reserved==0" in out
        assert "Test 18: F_SEAL_FUTURE_WRITE" in out
        assert "9-Axis Summary:" in out
        assert "lazy_copied=256B, lazy_skipped=65280B" in out
        assert "ALL BRIDGE SHM RUNTIME TESTS PASSED" in out

        # ASan + UBSan on POSIX (disable -lubsan on win32 MinGW)
        if not is_win:
            bin_san = str(tmp / "test_bridge_v3_ubasan")
            cmd_san = [
                cc, "-std=c11", "-O1", "-g",
                "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                *pthread_flags, src, "-o", bin_san,
            ]
            cs = subprocess.run(cmd_san, capture_output=True, text=True)
            assert cs.returncode == 0, f"C11 ASan/UBSan build failed:\n{cs.stderr}"
            rs = subprocess.run([bin_san], capture_output=True, text=True)
            assert rs.returncode == 0, f"C11 ASan/UBSan run failed:\n{rs.stdout}\n{rs.stderr}"
            assert "Test 16: Lazy Value Handles" in rs.stdout
            assert "Test 17: Arrow C Data & C Device Data" in rs.stdout
            assert "Test 18: F_SEAL_FUTURE_WRITE" in rs.stdout

    print("[PASS] C11 Bridge v3 runtime (-O3 -Wpedantic -Werror + ASan/UBSan: Tests 1-18 + 9-Axis Summary)")


def main() -> int:
    test_lean4_bridge_v3_cert()
    test_zero_float_ast_audit()
    test_auto_strategy_planner_and_directives()
    test_binary_abi_layout_checker()
    test_bridge_byteatomic_and_multilang_emitters()
    test_c11_bridge_v3_runtime()
    print("\nALL ZC BRIDGE V3 VERIFICATION SUITES PASSED (6/6)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
