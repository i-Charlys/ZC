#!/usr/bin/env python3
"""Comprehensive verification suite for ZC Milestone 2 Hardened Cross-Process
Shared Memory Bridge Runtime (`csrc/zcvid_bridge_shm.h`), Lean 4.36.0 Anti-TOCTOU
Formal Proofs (`lean4/ZcvidBridgeAntiToctou.lean`), and Canonical `stdlib/std/bridge.zc`.

Stdlib-only Python 3 (zero float decisions). Covers:
  1. Lean 4.36.0 pure Core verification (0 warnings, 0 sorry, standard axioms only) on
     `lean4/ZcvidBridgeAntiToctou.lean` (all 11 theorems covering the 5 required proofs).
  2. Static zero-malloc / zero-<stdlib.h> / zero-float / zero-/dev/shm / portability audit
     on `csrc/zcvid_bridge_shm.h`, `csrc/test_bridge_shm.c`, and zero-mut audit on
     `stdlib/std/bridge.zc`.
  3. Strict ISO C11 `-O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`, UBSan+ASan
     `-fsanitize=undefined,address -fno-sanitize-recover=all -Wpedantic`, plus
     `-DZC_BRIDGE_FORCE_NO_ATOMICS` and `-DZC_BRIDGE_DISABLE_MEMFD` fallback builds
     (including live 50,000-iter hostile TOCTOU attacker thread, split-page MMU SIGSEGV,
     sealed memfd EPERM, and honest 4-way latency benchmark).
  4. Canonical ZC syntax (`zc fmt --check`, `--strict-syntax`) and native E2E compile+run
     of a real zero-mut ZC program importing `std/bridge` under both `-O3` and `ubasan`.
"""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
STDLIB_DIR = REPO_ROOT / "stdlib" / "std"
ZC_BIN = REPO_ROOT / "bin" / "zc"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", " ", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", " ", out)
    return out


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_cc() -> str:
    for cand in ("gcc", "clang", "cc"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C11 compiler found on PATH")


def find_lean4() -> str:
    env_lean = os.environ.get("LEAN4_BIN") or os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    elan_cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if elan_cand.is_file():
        return str(elan_cand)
    elan_win = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if elan_win.is_file():
        return str(elan_win)
    path_lean = shutil.which("lean")
    if path_lean:
        return path_lean
    raise RuntimeError("Lean 4.36.0 executable not found")


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, cwd=str(REPO_ROOT))
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


# ============================================================================
# Suite 1: Lean 4.36.0 Pure Core Verification (`lean4/ZcvidBridgeAntiToctou.lean`)
# ============================================================================

def suite_1_lean4_anti_toctou() -> dict[str, set[str]]:
    lean = find_lean4()
    fpath = LEAN_DIR / "ZcvidBridgeAntiToctou.lean"
    assert fpath.is_file(), f"Missing Lean module: {fpath}"

    raw_src = fpath.read_text(encoding="utf-8")
    code_src = strip_lean_comments(raw_src)
    assert not re.search(r"^\s*import\s+", code_src, re.MULTILINE), (
        "ZcvidBridgeAntiToctou.lean must be standalone pure Lean 4 Core (no imports)"
    )
    assert not re.search(r"\bsorry\b", code_src), "ZcvidBridgeAntiToctou.lean contains 'sorry'"

    out = run_checked([lean, str(fpath)], "lean4:ZcvidBridgeAntiToctou.lean", require_empty_stderr=True)
    assert "warning:" not in out.lower(), f"Lean emitted warnings:\n{out}"
    assert "sorryAx" not in out, f"Lean depends on sorryAx:\n{out}"

    required_thms = [
        "ZcvidBridgeAntiToctou.split_page_mm_isolation",
        "ZcvidBridgeAntiToctou.split_page_mm_isolation_trace",
        "ZcvidBridgeAntiToctou.copy_once_immune_to_toctou",
        "ZcvidBridgeAntiToctou.copy_once_immune_to_toctou_trace",
        "ZcvidBridgeAntiToctou.sealed_memfd_immutable_zero_copy",
        "ZcvidBridgeAntiToctou.sealed_memfd_trace_immutable",
        "ZcvidBridgeAntiToctou.untrusted_ring_index_sanitized_no_oob",
        "ZcvidBridgeAntiToctou.untrusted_u64_wrap_sanitized_no_oob",
        "ZcvidBridgeAntiToctou.frame_encode_validate_roundtrip",
        "ZcvidBridgeAntiToctou.tampered_frame_rejected",
        "ZcvidBridgeAntiToctou.concrete_payload_bitflip_rejected",
    ]

    axiom_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_axiom_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    thm_axioms: dict[str, set[str]] = {}

    for line in out.splitlines():
        line_s = line.strip()
        if not line_s:
            continue
        m1 = axiom_re.match(line_s)
        m2 = no_axiom_re.match(line_s)
        if m1:
            thm = m1.group(1)
            axioms = {a.strip() for a in m1.group(2).split(",") if a.strip()}
            bad = axioms - ALLOWED_AXIOMS
            assert not bad, f"{thm} uses disallowed axioms: {bad}"
            thm_axioms[thm] = axioms
        elif m2:
            thm_axioms[m2.group(1)] = set()
        else:
            raise AssertionError(f"Unexpected Lean output: {line_s}")

    for req in required_thms:
        assert req in thm_axioms, f"Missing required audited theorem `{req}`"

    all_used = sorted({ax for s in thm_axioms.values() for ax in s})
    print(
        f"[PASS] Suite 1 (Lean 4.36.0 ZcvidBridgeAntiToctou.lean): {len(thm_axioms)} audited "
        f"theorems, 0 warnings, 0 sorry, axioms={all_used}"
    )
    return thm_axioms


# ============================================================================
# Suite 2: Static Zero-Malloc / Zero-<stdlib.h> / Zero-Float / Portability Audit
# ============================================================================

def suite_2_static_audits() -> None:
    banned_tokens = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
        "float", "double", "__int128", "__uint128_t",
    }
    banned_headers = (
        r"<\s*stdlib\.h\s*>",
        r"<\s*math\.h\s*>",
    )

    for fname in ("zcvid_bridge_shm.h", "test_bridge_shm.c"):
        fpath = CSRC_DIR / fname
        assert fpath.is_file(), f"Missing C file: {fpath}"
        raw = fpath.read_text(encoding="utf-8")
        assert "/dev/shm" not in raw, f"{fname} must NEVER reference /dev/shm"
        assert "shm_open" not in raw, f"{fname} must NEVER use named shm_open"
        code = strip_c_comments_and_strings(raw)
        for pat in banned_headers:
            assert not re.search(pat, code), f"{fname} includes banned header matching {pat}"
        for tok in banned_tokens:
            assert not re.search(rf"\b{re.escape(tok)}\b", code), (
                f"{fname} contains banned token `{tok}`"
            )

    # Portability audit on csrc/zcvid_bridge_shm.h
    hdr_raw = (CSRC_DIR / "zcvid_bridge_shm.h").read_text(encoding="utf-8")
    assert "sysconf(_SC_PAGESIZE)" in hdr_raw, "Must query dynamic OS page size via sysconf(_SC_PAGESIZE)"
    assert "GetSystemInfo" in hdr_raw, "Must query dynamic Win32 page size via GetSystemInfo"
    assert "ZC_BRIDGE_UNUSED" in hdr_raw, "Must define portable ZC_BRIDGE_UNUSED macro"
    assert "defined(__STDC_NO_ATOMICS__)" in hdr_raw, "Must guard C11 <stdatomic.h> for __STDC_NO_ATOMICS__"
    assert "defined(ZC_BRIDGE_DISABLE_MEMFD)" in hdr_raw, "Must support ZC_BRIDGE_DISABLE_MEMFD fallback"
    assert "(zc_bridge_au64 *)" in hdr_raw, "Must cast non-const _Atomic* for Clang compatibility"
    assert "_Static_assert(sizeof(ZcBridgeMsgHdr) == 32u" in hdr_raw, "Must assert 32B ZcBridgeMsgHdr"
    assert re.search(r"#\s*include\s*<intrin\.h>", hdr_raw), (
        "Must include <intrin.h> on MSVC for _ReadWriteBarrier"
    )
    assert not re.search(r"#\s*define\s+ZC_BRIDGE_CACHELINE\s+\d+u\b", hdr_raw), (
        "ZC_BRIDGE_CACHELINE must be unsuffixed integer for MSVC __declspec(align(N))"
    )

    # Zero-mut / canonical syntax audit on stdlib/std/bridge.zc
    zc_raw = (STDLIB_DIR / "bridge.zc").read_text(encoding="utf-8")
    zc_code = strip_c_comments_and_strings(zc_raw)
    for bad_kw in ("mut", "let", "match", "break", "continue"):
        assert not re.search(rf"\b{bad_kw}\b", zc_code), (
            f"stdlib/std/bridge.zc contains forbidden legacy/mut keyword `{bad_kw}`"
        )
    assert "::" not in zc_code, "stdlib/std/bridge.zc contains legacy `::` syntax"

    print(
        "[PASS] Suite 2 (Static Audits): 0 malloc/free/<stdlib.h>/float/__int128//dev/shm, "
        "portable Clang/macOS/Win32 guards verified, zero-mut stdlib/std/bridge.zc verified"
    )


# ============================================================================
# Suite 3: Strict C11 (-O3, UBSan+ASan, Fallbacks) & 4-Way Benchmark
# ============================================================================

def suite_3_c11_matrix_and_benchmark() -> list[str]:
    cc = find_cc()
    src = str(CSRC_DIR / "test_bridge_shm.c")
    is_win = os.name == "nt"
    pthread_flags = [] if is_win else ["-pthread"]

    bench_lines: list[str] = []

    with tempfile.TemporaryDirectory(prefix="zc_bridge_rt_") as tmpdir:
        tmp = Path(tmpdir)

        # 3a. Strict ISO C11 -O3 -Wall -Wextra -Werror -Wpedantic -Wcast-qual -Wshadow -UNDEBUG
        bin_o3 = str(tmp / "test_bridge_o3")
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-Wcast-qual", "-Wshadow", "-UNDEBUG",
                *pthread_flags, src, "-o", bin_o3,
            ],
            "compile:c11-o3",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([bin_o3], "run:c11-o3")
        assert "ALL BRIDGE SHM RUNTIME TESTS PASSED" in out_o3
        assert "corrupted_accepted=0" in out_o3
        assert "Hardware MMU PROT_READ enforcement" in out_o3 or is_win
        assert "Sealed memfd 64 KiB zero-copy" in out_o3 or sys.platform != "linux"

        for line in out_o3.splitlines():
            if "ns/op" in line or "Live TOCTOU attack" in line or "dynamic page_size=" in line:
                bench_lines.append(line.strip())

        # 3b. UBSan + ASan (live 50,000-iter hostile TOCTOU attack under sanitizers)
        if not is_win:
            bin_san = str(tmp / "test_bridge_ubasan")
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g",
                    "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    *pthread_flags, src, "-o", bin_san,
                ],
                "compile:ubasan",
                require_empty_stderr=True,
            )
            out_san = run_checked([bin_san], "run:ubasan")
            assert "ALL BRIDGE SHM RUNTIME TESTS PASSED" in out_san
            assert "corrupted_accepted=0" in out_san

        # 3c. Non-<stdatomic.h> fallback (-DZC_BRIDGE_FORCE_NO_ATOMICS)
        bin_noatom = str(tmp / "test_bridge_noatom")
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-UNDEBUG", "-DZC_BRIDGE_FORCE_NO_ATOMICS",
                *pthread_flags, src, "-o", bin_noatom,
            ],
            "compile:no-stdatomic-fallback",
            require_empty_stderr=True,
        )
        out_noatom = run_checked([bin_noatom], "run:no-stdatomic-fallback")
        assert "ALL BRIDGE SHM RUNTIME TESTS PASSED" in out_noatom

        # 3d. Non-memfd fallback (-DZC_BRIDGE_DISABLE_MEMFD)
        bin_nomemfd = str(tmp / "test_bridge_nomemfd")
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-UNDEBUG", "-DZC_BRIDGE_DISABLE_MEMFD",
                *pthread_flags, src, "-o", bin_nomemfd,
            ],
            "compile:disable-memfd-fallback",
            require_empty_stderr=True,
        )
        out_nomemfd = run_checked([bin_nomemfd], "run:disable-memfd-fallback")
        assert "ALL BRIDGE SHM RUNTIME TESTS PASSED" in out_nomemfd
        assert "clean -ENOSYS degradation verified" in out_nomemfd

        # 3e. Optional Clang build if clang is present
        clang = shutil.which("clang")
        if clang and clang != cc:
            bin_clang = str(tmp / "test_bridge_clang")
            run_checked(
                [
                    clang, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                    "-Wpedantic", "-UNDEBUG", *pthread_flags, src, "-o", bin_clang,
                ],
                "compile:clang-o3",
                require_empty_stderr=True,
            )
            out_clang = run_checked([bin_clang], "run:clang-o3")
            assert "ALL BRIDGE SHM RUNTIME TESTS PASSED" in out_clang

    print("[PASS] Suite 3 (C11 Matrix): -O3, UBSan+ASan, NO_ATOMICS fallback, DISABLE_MEMFD fallback ALL PASSED")
    for bl in bench_lines:
        print(f"       {bl}")
    return bench_lines


# ============================================================================
# Suite 4: Canonical ZC `stdlib/std/bridge.zc` Format, Strict Syntax & E2E Run
# ============================================================================

def suite_4_zc_stdlib_e2e() -> None:
    zc_file = str(STDLIB_DIR / "bridge.zc")
    run_checked([str(ZC_BIN), "fmt", "--check", zc_file], "zc-fmt:bridge.zc")
    run_checked([str(ZC_BIN), "--check-only", "--strict-syntax", zc_file], "zc-check:bridge.zc")

    e2e_src = """import "std/bridge"

fn run_bridge_e2e() -> i32 ! i32 {
    pg := bridge_page_size()
    if pg < 4096u64 => return Ok(1i32)

    // 1. SHM_TRUSTED roundtrip
    ch_t := zeroed[ZcBridgeChannel]()
    _ := bridge_open(ch_t, BRIDGE_MODE_SHM_TRUSTED, 8u32, 64u32, BRIDGE_SCHEMA_V1) ?
    tx := [10u8, 20u8, 30u8, 40u8]
    _ := bridge_send(ch_t, 7u32, BRIDGE_FLAG_NONE, tx) ?
    rx := [0u8; 4]
    hdr := zeroed[ZcBridgeMsgHdr]()
    _ := bridge_recv_trusted_copy(ch_t, rx, hdr) ?
    if hdr.magic != BRIDGE_HDR_MAGIC or hdr.msg_type != 7u32 or hdr.payload_len != 4u32 {
        bridge_close(ch_t)
        return Ok(5i32)
    }
    if rx[0] != 10u8 or rx[1] != 20u8 or rx[2] != 30u8 or rx[3] != 40u8 {
        bridge_close(ch_t)
        return Ok(6i32)
    }
    bridge_close(ch_t)

    // 2. SHM_UNTRUSTED roundtrip + integrity tag validation
    ch_u := zeroed[ZcBridgeChannel]()
    _ := bridge_open(ch_u, BRIDGE_MODE_SHM_UNTRUSTED, 8u32, 64u32, BRIDGE_SCHEMA_V1) ?
    msg := [0x41u8, 0x42u8, 0x43u8, 0x44u8]
    _ := bridge_send(ch_u, 42u32, BRIDGE_FLAG_FNV1A_TAG, msg) ?
    priv := [0u8; 4]
    hdr_u := zeroed[ZcBridgeMsgHdr]()
    _ := bridge_recv_untrusted(ch_u, priv, hdr_u) ?
    if priv[0] != 0x41u8 or priv[3] != 0x44u8 {
        bridge_close(ch_u)
        return Ok(10i32)
    }
    _ := bridge_hdr_validate(hdr_u, BRIDGE_SCHEMA_V1, 64u32, priv) ?
    // Mutating private byte must fail FNV-1a validation
    priv[3] = 0x45u8
    res_bad := bridge_hdr_validate(hdr_u, BRIDGE_SCHEMA_V1, 64u32, priv)
    switch res_bad {
        Ok(_) => {
            bridge_close(ch_u)
            return Ok(12i32)
        }
        Err(_) => {}
    }
    if bridge_accepted_count(ch_u) != 1u64 or bridge_rejected_count(ch_u) != 0u64 {
        bridge_close(ch_u)
        return Ok(13i32)
    }
    bridge_close(ch_u)
    Ok(0i32)
}

fn main() -> i32 {
    switch run_bridge_e2e() {
        Ok(code) => code
        Err(_) => 99i32
    }
}
"""

    with tempfile.TemporaryDirectory(prefix="zc_bridge_e2e_") as tmpdir:
        tmp = Path(tmpdir)
        prog = tmp / "bridge_e2e.zc"
        prog.write_text(e2e_src, encoding="utf-8")

        bin_o3 = str(tmp / "bridge_e2e_o3")
        run_checked(
            [str(ZC_BIN), "--strict-syntax", "--opt", "O3", str(prog), "-o", bin_o3],
            "zc-compile:bridge_e2e-o3",
        )
        run_checked([bin_o3], "zc-run:bridge_e2e-o3")

        if os.name != "nt":
            bin_san = str(tmp / "bridge_e2e_ubasan")
            run_checked(
                [
                    str(ZC_BIN), "--strict-syntax", "--opt", "O1",
                    "--sanitize", "ubasan", str(prog), "-o", bin_san,
                ],
                "zc-compile:bridge_e2e-ubasan",
            )
            run_checked([bin_san], "zc-run:bridge_e2e-ubasan")

    print("[PASS] Suite 4 (ZC std/bridge): zc fmt --check, --strict-syntax, native -O3 & ubasan E2E PASSED")


def main() -> int:
    suite_1_lean4_anti_toctou()
    suite_2_static_audits()
    suite_3_c11_matrix_and_benchmark()
    suite_4_zc_stdlib_e2e()
    print("\nALL BRIDGE RUNTIME VERIFICATION SUITES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
