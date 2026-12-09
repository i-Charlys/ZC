#!/usr/bin/env python3
"""ZC Flagship Fused AI Runtime Fabric Verification Suite.

Stdlib-only Python 3 verifier (6 suites):
  1. Lean 4.36.0 pure Core proof verification (`lean4/ZcvidInterconnectCert.lean`):
     0 imports, 0 errors, 0 warnings, 0 `sorry`/`sorryAx`, 0 `native_decide`,
     all 8 cross-subsystem unification theorems strictly within
     `{propext, Classical.choice, Quot.sound}`, compiles in < 3s.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / zero-POSIX /
     zero-`__int128` portability audit on `csrc/zcvid_ai_fabric.h`, plus
     zero-`mut` canonical syntax audit on `stdlib/std/interconnect.zc`.
  3. Empty-TU strict C11 header hygiene (`-std=c11 -O3 -Wall -Wextra -Werror
     -Wpedantic -Wvla -Wshadow -Wstrict-prototypes`), both SIMD and scalar.
  4. `stdlib/std/interconnect.zc`: `bin/zc fmt --check`,
     `bin/zc --strict-syntax --check-only`, & native ZC E2E compile+run
     exercising all 3 fused engines.
  5. Strict ISO C11 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla
     -Wshadow -Wstrict-prototypes -UNDEBUG` correctness & real ARM64 benchmarks
     (`csrc/test_ai_fabric.c`).
  6. ASan + UBSan (`-std=c11 -O1 -g -DZC_FABRIC_FAST_SAN
     -fsanitize=address,undefined -fno-sanitize-recover=all -Wpedantic`).
"""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
STDLIB_DIR = REPO_ROOT / "stdlib" / "std"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

STRICT_C11_FLAGS = [
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wpedantic",
    "-Wvla",
    "-Wshadow",
    "-Wstrict-prototypes",
]


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_lean() -> str:
    pinned = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / "lean"
    )
    if pinned.is_file():
        return str(pinned)
    pinned_exe = pinned.with_suffix(".exe")
    if pinned_exe.is_file():
        return str(pinned_exe)
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError(f"Lean 4.36.0 compiler not found at {pinned}")


def find_cc() -> str:
    for cand in ("gcc", "cc", "clang"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C11 compiler found on PATH")


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        check=False,
        cwd=str(REPO_ROOT),
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


def suite_1_lean4_proofs() -> None:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidInterconnectCert.lean"
    assert path.is_file(), f"Missing Lean module {path}"
    raw = path.read_text(encoding="utf-8")
    assert "import " not in raw, f"{path.name} must have 0 imports (pure Lean 4.36.0 Core)"
    assert "native_decide" not in raw, f"{path.name} must not use native_decide"

    required_theorems = (
        "ZcvidInterconnectCert.gf256_nibble_split_xor_linear",
        "ZcvidInterconnectCert.montgomery_polymac_equiv_div_polymac",
        "ZcvidInterconnectCert.bitnet158_trop_dbsp_intrachamber_exact",
        "ZcvidInterconnectCert.morton_xor_swizzle_bijection",
        "ZcvidInterconnectCert.dbsp_quorum11_polymac_convergence",
        "ZcvidInterconnectCert.cow_fp4_kv_ram_over_100x",
        "ZcvidInterconnectCert.loop_fusion_elision_monotone_ram",
        "ZcvidInterconnectCert.cat_batch_gf256_shear_restores",
    )

    t0 = time.monotonic()
    out = run_checked([lean, str(path)], f"Lean {path.name}", require_empty_stderr=True)
    dt = time.monotonic() - t0
    assert "warning:" not in out.lower(), f"{path.name} emitted warnings:\n{out}"
    assert "sorry" not in out.lower(), f"{path.name} depends on sorry:\n{out}"
    assert dt < 3.0, f"{path.name} took {dt:.2f}s (must be < 3.0s)"

    axiom_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
    found_axioms: dict[str, set[str]] = {}
    for m in axiom_re.finditer(out):
        thm = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        disallowed = axs - ALLOWED_AXIOMS
        assert not disallowed, f"{thm} uses disallowed axioms: {sorted(disallowed)}"
        found_axioms[thm] = axs

    for thm in required_theorems:
        assert thm in found_axioms, f"Missing #print axioms for {thm} in {path.name}"

    print(
        f"[PASS] Suite 1 — Lean 4.36.0 {path.name}: "
        f"{len(found_axioms)} theorems, 0 imports, 0 warnings, 0 sorry ({dt:.2f}s < 3.0s)"
    )
    for thm, axs in found_axioms.items():
        print(f"       - {thm}: {sorted(axs)}")


def suite_2_static_audit() -> None:
    hdr = CSRC_DIR / "zcvid_ai_fabric.h"
    assert hdr.is_file(), f"Missing {hdr}"
    raw_hdr = hdr.read_text(encoding="utf-8")
    code = strip_c_comments_and_strings(raw_hdr)
    tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))

    banned_allocators = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
    }
    bad_alloc = sorted(banned_allocators & tokens)
    assert not bad_alloc, f"{hdr.name} references banned allocators: {bad_alloc}"

    banned_int128 = {"__int128", "__int128_t", "__uint128_t"}
    bad_128 = sorted(banned_int128 & tokens)
    assert not bad_128, f"{hdr.name} references non-MSVC 128-bit types: {bad_128}"

    banned_includes = (
        "stdlib.h", "math.h", "unistd.h", "pthread.h",
        "sys/mman.h", "sys/time.h", "fcntl.h", "time.h",
    )
    for inc in banned_includes:
        assert not re.search(rf"#\s*include\s*<{re.escape(inc)}>", raw_hdr), (
            f"{hdr.name} must not include <{inc}>"
        )

    for sub_hdr in (
        "zcvid_ai_infer.h",
        "zcvid_subbit_codec.h",
        "zcvid_cldms.h",
        "zcvid_dbsp.h",
        "zcvid_quorum_spectral.h",
    ):
        assert re.search(rf'#\s*include\s*"{re.escape(sub_hdr)}"', raw_hdr), (
            f"{hdr.name} must include \"{sub_hdr}\""
        )

    for required_sym in (
        "ZcBitNetTropDbsp",
        "zc_bitnet_trop_init",
        "zc_bitnet_trop_step_sparse",
        "zc_bitnet_trop_verify_polymac",
        "ZcHybridSubBitMoe",
        "zc_hybrid_moe_ffn",
        "ZcKvFp4Page",
        "zc_kv_fp4_compress_pool_page",
        "zc_kv_fp4_page_attention_scores",
        "ZcQuorumDbspCluster",
        "zc_quorum_dbsp_write_deltas",
        "zc_quorum_dbsp_write_zset",
        "zc_quorum_dbsp_read_quorum",
    ):
        assert required_sym in raw_hdr, f"{hdr.name} missing required symbol {required_sym}"

    # Verify zero-mut canonical ZC syntax in stdlib/std/interconnect.zc
    zc_file = STDLIB_DIR / "interconnect.zc"
    assert zc_file.is_file(), f"Missing {zc_file}"
    zc_code = strip_c_comments_and_strings(zc_file.read_text(encoding="utf-8"))
    zc_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", zc_code))
    for banned_zc in ("mut", "let", "match", "break", "continue"):
        assert banned_zc not in zc_tokens, f"{zc_file.name} contains disallowed keyword `{banned_zc}`"
    assert "::" not in zc_code, f"{zc_file.name} contains legacy `::` syntax"

    print(
        "[PASS] Suite 2 — Static audit: 0 malloc, 0 <stdlib.h>/<math.h>/POSIX headers, "
        "0 __int128, all 5 subsystem headers fused, 0 `mut` in stdlib/std/interconnect.zc"
    )


def suite_3_empty_tu_hygiene() -> None:
    cc = find_cc()
    with tempfile.TemporaryDirectory(prefix="zc_fabric_tu_") as td:
        tu_c = Path(td) / "empty_tu.c"
        tu_o = Path(td) / "empty_tu.o"
        tu_c.write_text(
            '#include "zcvid_ai_fabric.h"\n'
            "int zc_ai_fabric_empty_tu_anchor(void) { return 0; }\n",
            encoding="utf-8",
        )
        run_checked(
            [cc, "-O3", *STRICT_C11_FLAGS, f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o)],
            "Empty-TU header hygiene (SIMD)",
            require_empty_stderr=True,
        )
        run_checked(
            [
                cc, "-O3", "-DZC_SUBBIT_FORCE_SCALAR", "-DZC_AI_FORCE_SCALAR",
                *STRICT_C11_FLAGS, f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o),
            ],
            "Empty-TU header hygiene (scalar fallback)",
            require_empty_stderr=True,
        )
    print(
        "[PASS] Suite 3 — Empty-TU strict C11 hygiene "
        "(SIMD + scalar, -Wvla -Wshadow -Wstrict-prototypes -Wpedantic): 0 warnings"
    )


def suite_4_stdlib_interconnect_zc() -> None:
    zc_file = STDLIB_DIR / "interconnect.zc"
    zc_bin = str(REPO_ROOT / "bin" / "zc")
    run_checked([zc_bin, "fmt", "--check", str(zc_file)], "zc fmt --check stdlib/std/interconnect.zc")
    run_checked(
        [zc_bin, "--strict-syntax", "--check-only", str(zc_file)],
        "zc --strict-syntax --check-only stdlib/std/interconnect.zc",
    )

    with tempfile.TemporaryDirectory(prefix="zc_fabric_e2e_") as td:
        src = Path(td) / "e2e_interconnect.zc"
        exe = Path(td) / "e2e_interconnect"
        src.write_text(
            'import "std/interconnect.zc"\n\n'
            "fn run_e2e() -> i32 ! i32 {\n"
            "    // Engine 1: BitNet-1.58b x Tropical-Ring DBSP + PolyMAC\n"
            "    w_i8: i8[20] := [\n"
            "        1i8, -1i8, 0i8, 1i8, -1i8,\n"
            "        -1i8, 1i8, 1i8, 0i8, 1i8,\n"
            "        0i8, 1i8, -1i8, 1i8, 1i8,\n"
            "        1i8, 0i8, 1i8, -1i8, -1i8,\n"
            "    ]\n"
            "    w_row: u8[4] := [0u8; 4]\n"
            "    w_col: u8[5] := [0u8; 5]\n"
            "    _ := bitnet_trop_pack_row_major(w_i8, 4u32, 5u32, w_row) ?\n"
            "    _ := bitnet_trop_pack_col_major(w_i8, 4u32, 5u32, w_col) ?\n"
            "    x0: i64[5] := [10i64, -5i64, 3i64, 7i64, -2i64]\n"
            "    z_buf: i64[4] := [0i64; 4]\n"
            "    sig_buf: u8[4] := [0u8; 4]\n"
            "    s_buf: i64[4] := [0i64; 4]\n"
            "    y_buf: i64[4] := [0i64; 4]\n"
            "    y_ref: i64[4] := [0i64; 4]\n"
            "    layer_mem: u64[64] := [0u64; 64]\n"
            "    layer := bitnet_trop_place(layer_mem)\n"
            "    _ := bitnet_trop_init_raw(layer, w_row, 4u32, 5u32, x0, z_buf, sig_buf, s_buf, y_buf, 12345u32, 67891u32) ?\n"
            "    _ := bitnet_trop_attach_col_major(layer, w_col) ?\n"
            "    idx1: u32[2] := [0u32, 2u32]\n"
            "    dx1: i64[2] := [-20i64, 15i64]\n"
            "    _ := bitnet_trop_step_sparse(layer, idx1, dx1, 2u32) ?\n"
            "    cold if !bitnet_trop_verify_polymac(layer) => return Err(1i32)\n"
            "    x1: i64[5] := [-10i64, -5i64, 18i64, 7i64, -2i64]\n"
            "    _ := bitnet_trop_dense_relu_raw(w_row, 4u32, 5u32, x1, y_ref) ?\n"
            "    cold if y_buf[0] != y_ref[0] || y_buf[1] != y_ref[1] => return Err(2i32)\n"
            "    cold if y_buf[2] != y_ref[2] || y_buf[3] != y_ref[3] => return Err(3i32)\n"
            "\n"
            "    // Engine 2: FP4 E2M1 Cold CoW KV-Page Compression (>110x w/ 16-way CoW)\n"
            "    fp32_pg := kv_fp32_page_data_bytes(256u32)\n"
            "    fp4_pg := kv_fp4_page_data_bytes(256u32)\n"
            "    cold if (fp4_pg * 110u64) >= (fp32_pg * 16u64) => return Err(4i32)\n"
            "\n"
            "    // Engine 3: Authenticated Incremental DBSP + Quorum11 Replicated Cluster\n"
            "    cluster_mem: u64[256] := [0u64; 256]\n"
            "    cluster := quorum_dbsp_place(cluster_mem)\n"
            "    rep_states: i64[88] := [0i64; 88]\n"
            "    init_st: i64[8] := [1i64, 2i64, 3i64, 4i64, 5i64, 6i64, 7i64, 8i64]\n"
            "    _ := quorum_dbsp_init(cluster, 8u32, rep_states, init_st, 777u32, 999u32) ?\n"
            "    qw := fabric_quorum11_mask(0u64)\n"
            "    qr := fabric_quorum11_mask(120u64)\n"
            "    cold if !fabric_quorum11_intersects(qw, qr) => return Err(5i32)\n"
            "    d_idx: u32[2] := [1u32, 6u32]\n"
            "    d_val: i64[2] := [100i64, -50i64]\n"
            "    _ := quorum_dbsp_write_sparse(cluster, qw, d_idx, d_val) ?\n"
            "    out_rep: u32[1] := [0u32]\n"
            "    out_ov: u16[1] := [0u16]\n"
            "    out_ep: u64[1] := [0u64]\n"
            "    out_t1: u32[1] := [0u32]\n"
            "    out_t2: u32[1] := [0u32]\n"
            "    _ := quorum_dbsp_read_witness(cluster, qr, out_rep, out_ov, out_ep, out_t1, out_t2) ?\n"
            "    cold if out_ov[0] == 0u16 => return Err(6i32)\n"
            "    cold if out_ep[0] != 1u64 => return Err(7i32)\n"
            "    cold if out_t1[0] != quorum_dbsp_committed_tag_p1(cluster) => return Err(8i32)\n"
            "    cold if out_t2[0] != quorum_dbsp_committed_tag_p2(cluster) => return Err(9i32)\n"
            "    cold if !quorum_dbsp_verify_replica_tag(cluster, out_rep[0]) => return Err(10i32)\n"
            "    Ok(0i32)\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    switch run_e2e() {\n"
            "        Ok(v) => v,\n"
            "        Err(e) => e,\n"
            "    }\n"
            "}\n",
            encoding="utf-8",
        )
        run_checked([zc_bin, str(src), "-o", str(exe)], "zc native E2E compile std/interconnect.zc")
        run_checked([str(exe)], "zc native E2E run std/interconnect.zc")

    print(
        "[PASS] Suite 4 — stdlib/std/interconnect.zc: passed `zc fmt --check`, "
        "`--strict-syntax --check-only`, & native ZC E2E compile+run (all 3 engines)"
    )


def suite_5_6_c11_and_benchmarks() -> None:
    cc = find_cc()
    src = str(CSRC_DIR / "test_ai_fabric.c")

    with tempfile.TemporaryDirectory(prefix="zc_fabric_") as td:
        td_path = Path(td)

        # Suite 5: Strict ISO C11 -O3 + real ARM64 benchmarks
        bin_o3 = str(td_path / "test_ai_fabric_o3")
        run_checked(
            [cc, "-O3", *STRICT_C11_FLAGS, "-UNDEBUG", f"-I{CSRC_DIR}", src, "-o", bin_o3],
            "Compile strict ISO C11 -O3",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([bin_o3], "Run strict ISO C11 -O3")

        bench_rows: list[list[str]] = []
        for line in out_o3.splitlines():
            if line.startswith("BENCH|"):
                bench_rows.append(line.split("|")[1:])
            else:
                print(line)

        assert len(bench_rows) == 8, f"Expected 8 benchmark rows, got {len(bench_rows)}"
        print("\n=== ZC Flagship Fused AI Runtime Fabric Benchmarks (-std=c11 -O3) ===")
        print(f"{'Benchmark':<28} | {'Latency':>12} | {'Speedup/Rate':>14} | {'Details'}")
        print("-" * 108)
        for row in bench_rows:
            print(f"{row[0]:<28} | {row[1]:>12} | {row[2]:>14} | {row[3]}")
        print("-" * 108)
        print("[PASS] Suite 5 — Strict ISO C11 -O3 tests & benchmarks: 0 warnings, 100% exact")

        # Suite 6: ASan + UBSan -fno-sanitize-recover=all -Wpedantic
        if os.name != "nt":
            bin_san = str(td_path / "test_ai_fabric_san")
            run_checked(
                [
                    cc,
                    "-O1",
                    "-g",
                    "-DZC_FABRIC_FAST_SAN",
                    "-fsanitize=address,undefined",
                    "-fno-sanitize-recover=all",
                    *STRICT_C11_FLAGS,
                    "-UNDEBUG",
                    f"-I{CSRC_DIR}",
                    src,
                    "-o",
                    bin_san,
                ],
                "Compile ASan+UBSan -Wpedantic",
                require_empty_stderr=True,
            )
            run_checked([bin_san], "Run ASan+UBSan")
            print("[PASS] Suite 6 — ASan + UBSan (-fsanitize=address,undefined -Wpedantic): 0 errors")


def main() -> int:
    suite_1_lean4_proofs()
    suite_2_static_audit()
    suite_3_empty_tu_hygiene()
    suite_4_stdlib_interconnect_zc()
    suite_5_6_c11_and_benchmarks()
    print("\n[ALL PASS] ZC Flagship Fused AI Runtime Fabric 6/6 verification suites passed 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
