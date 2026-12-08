#!/usr/bin/env python3
"""CLDSM (Certified Linear Dual-Semiring Machine) Verification Suite.

Stdlib-only Python 3 verifier:
  1. Lean 4.36.0 pure Core proof verification (`lean4/ZcvidCldsmAlgebra.lean`):
     0 errors, 0 warnings, 0 `sorry`/`sorryAx`, `#print axioms` strictly within
     `{propext, Classical.choice, Quot.sound}`.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / zero-POSIX /
     zero-`__int128` portability audit on `csrc/zcvid_cldms.h` + zero-`mut`
     canonical syntax audit on `stdlib/std/ring_algebra.zc`.
  3. Empty-TU header hygiene check (`-std=c11 -O3 -Wall -Wextra -Werror
     -Wpedantic -Wshadow -Wstrict-prototypes`).
  4. Canonical ZC formatting & syntax verification on `stdlib/std/ring_algebra.zc`
     (`bin/zc fmt --check` and `bin/zc --strict-syntax --check-only`).
  5. Strict ISO C11 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`
     compilation & execution of `csrc/test_cldms.c` + real benchmark table.
  6. ASan + UBSan `-std=c11 -O1 -g -DZC_CLDMS_FAST_SAN
     -fsanitize=address,undefined -fno-sanitize-recover=all -Wpedantic`.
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

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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
    path = LEAN_DIR / "ZcvidCldsmAlgebra.lean"
    assert path.is_file(), f"Missing Lean module {path}"
    raw = path.read_text(encoding="utf-8")
    assert "import " not in raw, f"{path.name} must have 0 imports (pure Lean 4.36.0 Core)"

    required_theorems = (
        "ZcvidCldsmAlgebra.tropical_dbsp_intrachamber_exact",
        "ZcvidCldsmAlgebra.tropical_dbsp_wall_crossing_0_to_1",
        "ZcvidCldsmAlgebra.tropical_dbsp_wall_crossing_1_to_0",
        "ZcvidCldsmAlgebra.adelic_hensel_newton_step",
        "ZcvidCldsmAlgebra.adelic_hensel_newton_step_mod",
        "ZcvidCldsmAlgebra.montgomery_reduction_divisible",
        "ZcvidCldsmAlgebra.montgomery_reduction_congruent",
        "ZcvidCldsmAlgebra.xor_swizzle_involution",
        "ZcvidCldsmAlgebra.xor_swizzle_col_bijective",
        "ZcvidCldsmAlgebra.wht_2pt_involution",
        "ZcvidCldsmAlgebra.wht_2pt_parseval",
        "ZcvidCldsmAlgebra.polymac_homomorphic_additive",
        "ZcvidCldsmAlgebra.polymac_shard_order_independent",
        "ZcvidCldsmAlgebra.bilinear_leibniz_is_ivc_folding",
        "ZcvidCldsmAlgebra.bilinear_leibniz_r1_dbsp",
        "ZcvidCldsmAlgebra.grothendieck_k0_cow_homomorphism",
    )

    out = run_checked([lean, str(path)], f"Lean {path.name}", require_empty_stderr=True)
    assert "warning:" not in out.lower(), f"{path.name} emitted warnings:\n{out}"
    assert "sorry" not in out.lower(), f"{path.name} depends on sorry:\n{out}"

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
        f"{len(found_axioms)} theorems, 0 imports, 0 warnings, 0 sorry"
    )
    for thm, axs in found_axioms.items():
        print(f"       - {thm}: {sorted(axs)}")


def suite_2_static_audit() -> None:
    hdr = CSRC_DIR / "zcvid_cldms.h"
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
        "ZcTropDbspLayer",
        "zc_trop_dbsp_init",
        "zc_trop_dbsp_step_sparse",
        "zc_odd_inv_u32",
        "zc_odd_inv_u64",
        "zc_mont32_reduce",
        "zc_mont32_mul",
        "zc_xor_swizzle",
        "zc_xor_unswizzle",
        "zc_ntt_cyclic_convolve",
        "zc_ntt_negacyclic_convolve",
        "zc_wht_i64",
        "ZcPolyMacTag",
        "ZcRingDelta",
        "zc_polymac_eval_i64",
        "zc_polymac_update_sparse_i64",
        "zc_cldms_bilinear_fold_verify",
    ):
        assert required_sym in raw_hdr, f"{hdr.name} missing required symbol {required_sym}"

    # Verify zero-mut canonical ZC syntax in stdlib/std/ring_algebra.zc
    zc_file = STDLIB_DIR / "ring_algebra.zc"
    assert zc_file.is_file(), f"Missing {zc_file}"
    zc_code = strip_c_comments_and_strings(zc_file.read_text(encoding="utf-8"))
    zc_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", zc_code))
    for banned_zc in ("mut", "let", "match", "break", "continue"):
        assert banned_zc not in zc_tokens, f"{zc_file.name} contains disallowed keyword `{banned_zc}`"
    assert "::" not in zc_code, f"{zc_file.name} contains legacy `::` syntax"

    print(
        "[PASS] Suite 2 — Static audit: 0 malloc, 0 <stdlib.h>/<math.h>/POSIX headers, "
        "0 __int128, 0 `mut` in stdlib/std/ring_algebra.zc"
    )


def suite_3_empty_tu_hygiene() -> None:
    cc = find_cc()
    with tempfile.TemporaryDirectory(prefix="zc_cldms_tu_") as td:
        tu_c = Path(td) / "empty_tu.c"
        tu_o = Path(td) / "empty_tu.o"
        tu_c.write_text('#include "zcvid_cldms.h"\nint zc_cldms_empty_tu_anchor(void) { return 0; }\n', encoding="utf-8")
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                "-Wshadow", "-Wstrict-prototypes",
                f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o),
            ],
            "Empty-TU header hygiene (-Wshadow -Wstrict-prototypes)",
            require_empty_stderr=True,
        )
    print("[PASS] Suite 3 — Empty-TU header hygiene (-Wshadow -Wstrict-prototypes -Wpedantic): 0 warnings")


def suite_4_stdlib_ring_algebra_zc() -> None:
    zc_file = STDLIB_DIR / "ring_algebra.zc"
    zc_bin = str(REPO_ROOT / "bin" / "zc")
    run_checked([zc_bin, "fmt", "--check", str(zc_file)], "zc fmt --check stdlib/std/ring_algebra.zc")
    run_checked(
        [zc_bin, "--strict-syntax", "--check-only", str(zc_file)],
        "zc --strict-syntax --check-only stdlib/std/ring_algebra.zc",
    )
    print("[PASS] Suite 4 — stdlib/std/ring_algebra.zc: passed `zc fmt --check` & `--strict-syntax --check-only`")


def suite_5_6_c11_and_benchmarks() -> None:
    cc = find_cc()
    src = str(CSRC_DIR / "test_cldms.c")

    with tempfile.TemporaryDirectory(prefix="zc_cldms_") as td:
        td_path = Path(td)

        # Suite 5: Strict ISO C11 -O3 + benchmarks
        bin_o3 = str(td_path / "test_cldms_o3")
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                "-UNDEBUG", f"-I{CSRC_DIR}", src, "-o", bin_o3,
            ],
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

        assert len(bench_rows) == 9, f"Expected 9 benchmark rows, got {len(bench_rows)}"
        print("\n=== CLDSM Engine Benchmark (-std=c11 -O3) ===")
        print(
            f"{'Benchmark':<30} | {'Latency':>11} | {'Speedup / BW':>12} | {'Notes'}"
        )
        print("-" * 92)
        for row in bench_rows:
            print(f"{row[0]:<30} | {row[1]:>11} | {row[2]:>12} | {row[3]}")
        print("-" * 92)
        print("[PASS] Suite 5 — Strict ISO C11 -O3 tests & benchmarks: 0 warnings, 100% bit-exact")

        # Suite 6: ASan + UBSan -fno-sanitize-recover=all -Wpedantic
        if os.name != "nt":
            bin_san = str(td_path / "test_cldms_san")
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g", "-DZC_CLDMS_FAST_SAN",
                    "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                    f"-I{CSRC_DIR}", src, "-o", bin_san,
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
    suite_4_stdlib_ring_algebra_zc()
    suite_5_6_c11_and_benchmarks()
    print("\n[ALL PASS] CLDSM verification suite passed 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
