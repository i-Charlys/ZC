#!/usr/bin/env python3
"""ZC 0.01% Ultra-Memory Engine Verification Suite (Workstream 1: mem-catalytic-succinct).

Stdlib-only Python 3 verifier:
  1. Lean 4.36.0 pure Core proof verification (`lean4/ZcvidUltraMemCert.lean`):
     0 imports, 0 errors, 0 warnings, 0 `sorry`/`sorryAx`, `#print axioms`
     strictly within `{propext, Classical.choice, Quot.sound}`, runtime < 3s.
  2. Static audit on `csrc/zcvid_ultra_mem.h` (0 malloc/free/allocators,
     0 `<stdlib.h>`/`<math.h>`/POSIX headers, 0 `__int128`, required symbols)
     and zero-`mut` canonical syntax audit on `stdlib/std/ultra_mem.zc`.
  3. Empty-TU header hygiene check (default & `-DZC_UMEM_FORCE_SWAR`) under
     `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
      -Wunused-function -Wstrict-prototypes`.
  4. `stdlib/std/ultra_mem.zc`: `bin/zc fmt --check`, `bin/zc --strict-syntax
     --check-only`, and native ZC E2E compile+run exercising all 4 pillars.
  5. Strict ISO C11 `-O3 -UNDEBUG` execution of `csrc/test_ultra_mem.c` +
     formatted real memory footprint & latency benchmark table.
  6. Pure C11 SWAR fallback (`-DZC_UMEM_FORCE_SWAR`) verification.
  7. ASan + UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all
     -Wpedantic`) verification.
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
    "-Wunused-function",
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
    path = LEAN_DIR / "ZcvidUltraMemCert.lean"
    assert path.is_file(), f"Missing Lean module {path}"
    raw = path.read_text(encoding="utf-8")
    assert "import " not in raw, f"{path.name} must have 0 imports (pure Lean 4.36.0 Core)"
    assert "native_decide" not in raw, f"{path.name} must not use native_decide"

    required_theorems = (
        "ZcvidUltraMemCert.catalytic_xor_restores",
        "ZcvidUltraMemCert.catalytic_xor_trace_restores",
        "ZcvidUltraMemCert.catalytic_dag_linear_cancellation",
        "ZcvidUltraMemCert.catalytic_add_sub_u64_restores",
        "ZcvidUltraMemCert.catalytic_add_sub_trace_restores",
        "ZcvidUltraMemCert.louds_space_ratio_over_100x",
        "ZcvidUltraMemCert.louds_dir_counts_exact",
        "ZcvidUltraMemCert.for64_block_roundtrip",
        "ZcvidUltraMemCert.entity5_fits_in_40_bits",
        "ZcvidUltraMemCert.bipolar_arena_strictly_disjoint",
        "ZcvidUltraMemCert.schorr_waite_push_pop_restores_links",
    )

    t0 = time.monotonic()
    out = run_checked([lean, str(path)], f"Lean {path.name}", require_empty_stderr=True)
    dt = time.monotonic() - t0
    assert "warning:" not in out.lower(), f"{path.name} emitted warnings:\n{out}"
    assert "sorry" not in out.lower(), f"{path.name} depends on sorry:\n{out}"
    assert dt < 3.0, f"{path.name} took {dt:.2f}s (expected < 3.0s)"

    dep_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
    none_re = re.compile(r"'([^']+)' does not depend on any axioms")
    found_axioms: dict[str, set[str]] = {}
    for m in dep_re.finditer(out):
        thm = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        disallowed = axs - ALLOWED_AXIOMS
        assert not disallowed, f"{thm} uses disallowed axioms: {sorted(disallowed)}"
        found_axioms[thm] = axs
    for m in none_re.finditer(out):
        found_axioms[m.group(1).strip()] = set()

    for thm in required_theorems:
        assert thm in found_axioms, f"Missing #print axioms for {thm} in {path.name}"

    print(
        f"[PASS] Suite 1 — Lean 4.36.0 {path.name}: "
        f"{len(found_axioms)} theorems, 0 imports, 0 warnings, 0 sorry ({dt:.2f}s)"
    )
    for thm, axs in found_axioms.items():
        print(f"       - {thm}: {sorted(axs)}")


def suite_2_static_audit() -> None:
    hdr = CSRC_DIR / "zcvid_ultra_mem.h"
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

    for required_sym in (
        "ZcCatalyticBorrow",
        "zc_cat_borrow_dirty",
        "zc_cat_xor_byte",
        "zc_cat_add_u64",
        "zc_cat_sub_u64",
        "zc_cat_gf256_madd",
        "zc_cat_dag_reach_gf256",
        "zc_cat_prefix_fold_dirty",
        "ZcLoudsTree",
        "zc_louds_build_from_degrees",
        "zc_louds_rank1",
        "zc_louds_select1",
        "zc_louds_select0",
        "zc_louds_first_child",
        "zc_louds_degree",
        "zc_louds_parent",
        "ZcFor64Array",
        "zc_for64_build",
        "zc_for64_get",
        "zc_bitbuf_get_u64",
        "zc_bitbuf_set_u64",
        "ZcQ8_4",
        "ZcQ12_4",
        "ZcPackedEntity5",
        "zc_entity5_pack",
        "zc_entity5_unpack",
        "ZcBipolarArena",
        "zc_bipolar_alloc_left",
        "zc_bipolar_alloc_right",
        "zc_schorr_waite_tree_sum",
    ):
        assert required_sym in raw_hdr, f"{hdr.name} missing required symbol {required_sym}"

    # Verify zero-mut canonical ZC syntax in stdlib/std/ultra_mem.zc
    zc_file = STDLIB_DIR / "ultra_mem.zc"
    assert zc_file.is_file(), f"Missing {zc_file}"
    zc_code = strip_c_comments_and_strings(zc_file.read_text(encoding="utf-8"))
    zc_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", zc_code))
    for banned_zc in ("mut", "let", "match", "break", "continue"):
        assert banned_zc not in zc_tokens, f"{zc_file.name} contains disallowed keyword `{banned_zc}`"
    assert "::" not in zc_code, f"{zc_file.name} contains legacy `::` syntax"

    print(
        "[PASS] Suite 2 — Static audit: 0 malloc, 0 <stdlib.h>/<math.h>/POSIX headers, "
        "0 __int128, all 4-pillar symbols present, 0 `mut` in stdlib/std/ultra_mem.zc"
    )


def suite_3_empty_tu_hygiene() -> None:
    cc = find_cc()
    with tempfile.TemporaryDirectory(prefix="zc_umem_tu_") as td:
        tu_c = Path(td) / "empty_tu.c"
        tu_o = Path(td) / "empty_tu.o"
        tu_o_swar = Path(td) / "empty_tu_swar.o"
        tu_c.write_text(
            '#include "zcvid_ultra_mem.h"\n'
            "int zc_ultra_mem_empty_tu_anchor(void) { return 0; }\n",
            encoding="utf-8",
        )
        run_checked(
            [cc, "-O3", *STRICT_C11_FLAGS, f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o)],
            "Empty-TU header hygiene (default)",
            require_empty_stderr=True,
        )
        run_checked(
            [
                cc, "-O3", "-DZC_UMEM_FORCE_SWAR", *STRICT_C11_FLAGS,
                f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o_swar),
            ],
            "Empty-TU header hygiene (SWAR)",
            require_empty_stderr=True,
        )
    print(
        "[PASS] Suite 3 — Empty-TU header hygiene (default & SWAR, "
        "-Wvla -Wshadow -Wunused-function -Wstrict-prototypes -Wpedantic): 0 warnings"
    )


def suite_4_stdlib_ultra_mem_zc() -> None:
    zc_file = STDLIB_DIR / "ultra_mem.zc"
    zc_bin = str(REPO_ROOT / "bin" / "zc")
    run_checked([zc_bin, "fmt", "--check", str(zc_file)], "zc fmt --check stdlib/std/ultra_mem.zc")
    run_checked(
        [zc_bin, "--strict-syntax", "--check-only", str(zc_file)],
        "zc --strict-syntax --check-only stdlib/std/ultra_mem.zc",
    )
    with tempfile.TemporaryDirectory(prefix="zc_umem_e2e_") as td:
        src = Path(td) / "e2e_ultra_mem.zc"
        exe = Path(td) / "e2e_ultra_mem"
        src.write_text(
            'import "std/ultra_mem.zc"\n\n'
            "fn main() -> i32 {\n"
            "    // Pillar 1: Catalytic GF(256) DAG + dirty restoration\n"
            "    dirty: u8[16] := [11u8, 22u8, 33u8, 44u8, 55u8, 66u8, 77u8, 88u8,\n"
            "                      99u8, 111u8, 123u8, 135u8, 147u8, 159u8, 171u8, 183u8]\n"
            "    cat := cat_borrow_dirty(dirty)\n"
            "    es: u32[4] := [0u32, 0u32, 1u32, 2u32]\n"
            "    ed: u32[4] := [1u32, 2u32, 3u32, 3u32]\n"
            "    ew: u8[4] := [3u8, 5u8, 7u8, 11u8]\n"
            "    dag_out: u8[1] := [0u8]\n"
            "    cold if !cat_dag_reach_gf256(&cat, 4u64, es, ed, ew, 0u32, 3u32, dag_out) => return 1i32\n"
            "    expected_dag := cat_gf256_mul(3u8, 7u8) ^ cat_gf256_mul(5u8, 11u8)\n"
            "    cold if dag_out[0] != expected_dag => return 2i32\n"
            "    cold if dirty[0] != 11u8 || dirty[3] != 44u8 => return 3i32\n"
            "\n"
            "    // Pillar 1b: Catalytic prefix fold\n"
            "    inp: u64[4] := [10u64, 20u64, 30u64, 40u64]\n"
            "    fold_out: u64[1] := [0u64]\n"
            "    cold if !cat_prefix_fold_dirty(&cat, 2u64, inp, fold_out) => return 4i32\n"
            "    cold if fold_out[0] != 130u64 => return 5i32\n"
            "    cold if dirty[0] != 11u8 || dirty[15] != 183u8 => return 6i32\n"
            "\n"
            "    // Pillar 2: Succinct LOUDS tree\n"
            "    degs: u32[4] := [2u32, 1u32, 0u32, 0u32]\n"
            "    lbits: u64[2] := [0u64, 0u64]\n"
            "    lsb: u32[2] := [0u32, 0u32]\n"
            "    lblk: u8[2] := [0u8, 0u8]\n"
            "    tree := louds_empty()\n"
            "    cold if !louds_build_from_degrees(&tree, degs, lbits, lsb, lblk) => return 7i32\n"
            "    cold if louds_degree(&tree, 0u32) != 2u32 => return 8i32\n"
            "    cold if louds_first_child(&tree, 1u32) != 3i32 => return 9i32\n"
            "    cold if louds_parent(&tree, 3u32) != 1i32 => return 10i32\n"
            "    cold if louds_parent(&tree, 0u32) != LOUDS_NONE => return 11i32\n"
            "\n"
            "    // Pillar 3: Adaptive ZcFor64Array\n"
            "    raw: u32[4] := [100u32, 105u32, 102u32, 107u32]\n"
            "    fmeta: ZcFor64BlockMeta[1] := [for64_meta_zero()]\n"
            "    fstream: u64[4] := [0u64, 0u64, 0u64, 0u64]\n"
            "    farr := for64_empty()\n"
            "    cold if !for64_build(&farr, raw, fmeta, fstream) => return 12i32\n"
            "    cold if for64_get(&farr, 1u64) != 105u32 => return 13i32\n"
            "    cold if for64_get(&farr, 3u64) != 107u32 => return 14i32\n"
            "\n"
            "    // Pillar 4: BitBuffer + q8.4 + Schorr-Waite\n"
            "    bb: u8[8] := [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8]\n"
            "    cold if !bitbuf_set_u64(bb, 5u64, 17u32, 99999u64) => return 15i32\n"
            "    cold if bitbuf_get_u64(bb, 5u64, 17u32) != 99999u64 => return 16i32\n"
            "    qa := q8_4_from_parts(12u8, 8u8)\n"
            "    qb := q8_4_from_parts(3u8, 4u8)\n"
            "    qs := q8_4_add(qa, qb)\n"
            "    cold if q8_4_int_part(qs) != 15u8 || q8_4_frac_part(qs) != 12u8 => return 17i32\n"
            "    sw_l: i32[3] := [1i32, -1i32, -1i32]\n"
            "    sw_r: i32[3] := [2i32, -1i32, -1i32]\n"
            "    sw_v: i64[3] := [10i64, 20i64, 30i64]\n"
            "    sw_t: u8[3] := [0u8, 0u8, 0u8]\n"
            "    cold if schorr_waite_tree_sum(sw_l, sw_r, sw_v, sw_t, 0i32) != 60i64 => return 18i32\n"
            "    cold if sw_l[0] != 1i32 || sw_r[0] != 2i32 || sw_t[0] != 0u8 => return 19i32\n"
            "    0i32\n"
            "}\n",
            encoding="utf-8",
        )
        run_checked([zc_bin, str(src), "-o", str(exe)], "zc native E2E compile std/ultra_mem.zc")
        run_checked([str(exe)], "zc native E2E run std/ultra_mem.zc")
    print(
        "[PASS] Suite 4 — stdlib/std/ultra_mem.zc: passed `zc fmt --check`, "
        "`--strict-syntax --check-only`, & native ZC E2E compile+run (all 4 pillars)"
    )


def suite_5_6_7_c11_and_benchmarks() -> None:
    cc = find_cc()
    src = str(CSRC_DIR / "test_ultra_mem.c")

    with tempfile.TemporaryDirectory(prefix="zc_umem_") as td:
        td_path = Path(td)

        # Suite 5: Strict ISO C11 -O3 + real benchmarks
        bin_o3 = str(td_path / "test_ultra_mem_o3")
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

        assert len(bench_rows) == 6, f"Expected 6 benchmark rows, got {len(bench_rows)}"
        print("\n=== ZC 0.01% Ultra-Memory Engine Benchmark (-std=c11 -O3) ===")
        print(f"{'Primitive':<28} | {'Memory Footprint':<26} | {'Latency':>14} | {'Notes'}")
        print("-" * 108)
        for row in bench_rows:
            print(f"{row[0]:<28} | {row[1]:<26} | {row[2]:>14} | {row[3]}")
        print("-" * 108)
        print("[PASS] Suite 5 — Strict ISO C11 -O3 tests & benchmarks: 0 warnings, 100% exact")

        # Suite 6: Pure C11 SWAR fallback (-DZC_UMEM_FORCE_SWAR)
        bin_swar = str(td_path / "test_ultra_mem_swar")
        run_checked(
            [
                cc, "-O3", "-DZC_UMEM_FORCE_SWAR", *STRICT_C11_FLAGS,
                "-UNDEBUG", f"-I{CSRC_DIR}", src, "-o", bin_swar,
            ],
            "Compile pure C11 SWAR fallback (-DZC_UMEM_FORCE_SWAR)",
            require_empty_stderr=True,
        )
        run_checked([bin_swar], "Run pure C11 SWAR fallback")
        print("[PASS] Suite 6 — Pure C11 SWAR fallback (-DZC_UMEM_FORCE_SWAR): 0 warnings, 100% exact")

        # Suite 7: ASan + UBSan -fno-sanitize-recover=all -Wpedantic
        if os.name != "nt":
            bin_san = str(td_path / "test_ultra_mem_san")
            run_checked(
                [
                    cc,
                    "-O1",
                    "-g",
                    "-DZC_UMEM_FAST_SAN",
                    "-fsanitize=address,undefined",
                    "-fno-sanitize-recover=all",
                    *STRICT_C11_FLAGS,
                    f"-I{CSRC_DIR}",
                    src,
                    "-o",
                    bin_san,
                ],
                "Compile ASan+UBSan -Wpedantic",
                require_empty_stderr=True,
            )
            run_checked([bin_san], "Run ASan+UBSan")
            print("[PASS] Suite 7 — ASan + UBSan (-fsanitize=address,undefined -Wpedantic): 0 errors")


def main() -> int:
    suite_1_lean4_proofs()
    suite_2_static_audit()
    suite_3_empty_tu_hygiene()
    suite_4_stdlib_ultra_mem_zc()
    suite_5_6_7_c11_and_benchmarks()
    print("\n[ALL PASS] ZC 0.01% Ultra-Memory Engine verification suite passed 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
