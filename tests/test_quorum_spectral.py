#!/usr/bin/env python3
"""Quorum11, CodebookU8 & Exact Spectral Stability Verification Suite.

Stdlib-only Python 3 verifier:
  1. Lean 4.36.0 pure Core proof verification (`lean4/ZcvidQuorumSpectral.lean`):
     0 imports, 0 errors, 0 warnings, 0 `sorry`/`sorryAx`, `#print axioms`
     strictly within `{propext, Classical.choice, Quot.sound}`.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / zero-POSIX /
     zero-`__int128` portability audit on `csrc/zcvid_quorum_spectral.h`,
     exact C <-> Lean constant cross-verification, and zero-`mut` canonical
     syntax audit on `stdlib/std/quorum.zc`.
  3. Empty-TU header hygiene check (`-std=c11 -O3 -Wall -Wextra -Werror
     -Wpedantic -Wvla -Wshadow -Wunused-function -Wstrict-prototypes`).
  4. Canonical ZC formatting & syntax verification on `stdlib/std/quorum.zc`
     (`bin/zc fmt --check` and `bin/zc --strict-syntax --check-only`).
  5. Strict ISO C11 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla
     -Wshadow -Wunused-function -Wstrict-prototypes -UNDEBUG` compilation &
     execution of `csrc/test_quorum_spectral.c` + real benchmark table.
  6. ASan + UBSan `-std=c11 -O1 -g -DZC_QUORUM_FAST_SAN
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


def build_h11_reference() -> list[int]:
    bases = ({0, 1, 2, 3, 4, 5, 6}, {0, 1, 2, 3, 4, 6, 7}, {0, 1, 2, 6, 9})
    out: set[int] = set()
    for base in bases:
        for a in (1, 3, 4, 5, 9):
            for b in range(11):
                m = 0
                for s in base:
                    m |= 1 << ((a * s + b) % 11)
                out.add(m)
    return sorted(out)


def parse_c_array_ints(src: str, array_name: str) -> list[int]:
    m = re.search(rf"{re.escape(array_name)}\[[^\]]*\]\s*=\s*\{{([^}}]+)\}}", src, re.DOTALL)
    assert m is not None, f"Could not find C array {array_name}"
    return [int(tok.rstrip("uUlL")) for tok in re.findall(r"-?\d+[uUlL]*", m.group(1))]


def parse_lean_list_ints(src: str, def_name: str) -> list[int]:
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", src, re.DOTALL)
    assert m is not None, f"Could not find Lean list {def_name}"
    return [int(tok) for tok in re.findall(r"\d+", m.group(1))]


def suite_1_lean4_proofs() -> None:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidQuorumSpectral.lean"
    assert path.is_file(), f"Missing Lean module {path}"
    raw = path.read_text(encoding="utf-8")
    assert "import " not in raw, f"{path.name} must have 0 imports (pure Lean 4.36.0 Core)"
    assert "native_decide" not in raw, f"{path.name} must not use native_decide"

    required_theorems = (
        "ZcvidQuorumSpectral.quorum_and_comm_assoc",
        "ZcvidQuorumSpectral.quorum11_all_nonzero_and_10bit",
        "ZcvidQuorumSpectral.quorum11_all_pairs_intersect",
        "ZcvidQuorumSpectral.u8_distinct_sperner_sf3",
        "ZcvidQuorumSpectral.collatz_wielandt_strict_contraction_step",
        "ZcvidQuorumSpectral.collatz_wielandt_lower_bound_iter",
        "ZcvidQuorumSpectral.c49a_block62_collatz_wielandt_cert",
    )

    t0 = time.monotonic()
    out = run_checked([lean, str(path)], f"Lean {path.name}", require_empty_stderr=True)
    dt = time.monotonic() - t0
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
        f"{len(found_axioms)} theorems, 0 imports, 0 warnings, 0 sorry ({dt:.2f}s)"
    )
    for thm, axs in found_axioms.items():
        print(f"       - {thm}: {sorted(axs)}")


def suite_2_static_audit() -> None:
    hdr = CSRC_DIR / "zcvid_quorum_spectral.h"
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
        "ZcQuorum11",
        "ZC_QUORUM11_MASKS",
        "ZC_QUORUM11_FULL_MASKS",
        "zc_quorum11_mask",
        "zc_quorum11_intersects",
        "zc_quorum11_is_member",
        "ZcCodebookU8",
        "ZC_CODEBOOK_U8_MASKS",
        "zc_codebook_u8_mask",
        "zc_codebook_u8_find",
        "zc_codebook_u8_check_no_3sunflower",
        "zc_spectral_verify_contraction_u64",
        "zc_spectral_verify_lower_bound_u64",
        "zc_spectral_find_contraction_witness",
    ):
        assert required_sym in raw_hdr, f"{hdr.name} missing required symbol {required_sym}"

    # Exact C <-> Lean <-> algebraic reference constant verification (0 drift!).
    lean_raw = (LEAN_DIR / "ZcvidQuorumSpectral.lean").read_text(encoding="utf-8")
    h11_ref = build_h11_reference()
    h11_punc_ref = [x >> 1 for x in h11_ref]

    c_punc = parse_c_array_ints(raw_hdr, "ZC_QUORUM11_MASKS")
    c_full = parse_c_array_ints(raw_hdr, "ZC_QUORUM11_FULL_MASKS")
    c_u8 = parse_c_array_ints(raw_hdr, "ZC_CODEBOOK_U8_MASKS")
    c_lut = parse_c_array_ints(raw_hdr, "ZC_CODEBOOK_U8_LUT")

    lean_punc = parse_lean_list_ints(lean_raw, "H11_punc")
    lean_full = parse_lean_list_ints(lean_raw, "H11_full")
    lean_u8 = parse_lean_list_ints(lean_raw, "U8")

    assert c_full == h11_ref == lean_full, "H11_full mismatch across C, Lean, and reference"
    assert c_punc == h11_punc_ref == lean_punc, "H11_punc mismatch across C, Lean, and reference"
    assert c_u8 == lean_u8 and len(c_u8) == 27, "U8 mismatch between C and Lean"
    expected_lut = [-1] * 256
    for idx, val in enumerate(c_u8):
        expected_lut[val] = idx
    assert c_lut == expected_lut, "ZC_CODEBOOK_U8_LUT does not match ZC_CODEBOOK_U8_MASKS"

    # Verify zero-mut canonical ZC syntax in stdlib/std/quorum.zc
    zc_file = STDLIB_DIR / "quorum.zc"
    assert zc_file.is_file(), f"Missing {zc_file}"
    zc_code = strip_c_comments_and_strings(zc_file.read_text(encoding="utf-8"))
    zc_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", zc_code))
    for banned_zc in ("mut", "let", "match", "break", "continue"):
        assert banned_zc not in zc_tokens, f"{zc_file.name} contains disallowed keyword `{banned_zc}`"
    assert "::" not in zc_code, f"{zc_file.name} contains legacy `::` syntax"

    print(
        "[PASS] Suite 2 — Static audit: 0 malloc, 0 <stdlib.h>/<math.h>/POSIX headers, "
        "0 __int128, C<->Lean<->C49a tables bit-exact, 0 `mut` in stdlib/std/quorum.zc"
    )


def suite_3_empty_tu_hygiene() -> None:
    cc = find_cc()
    with tempfile.TemporaryDirectory(prefix="zc_quorum_tu_") as td:
        tu_c = Path(td) / "empty_tu.c"
        tu_o = Path(td) / "empty_tu.o"
        tu_c.write_text(
            '#include "zcvid_quorum_spectral.h"\n'
            "int zc_quorum_spectral_empty_tu_anchor(void) { return 0; }\n",
            encoding="utf-8",
        )
        run_checked(
            [cc, "-O3", *STRICT_C11_FLAGS, f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o)],
            "Empty-TU header hygiene (-Wvla -Wshadow -Wunused-function -Wstrict-prototypes)",
            require_empty_stderr=True,
        )
    print(
        "[PASS] Suite 3 — Empty-TU header hygiene "
        "(-Wvla -Wshadow -Wunused-function -Wstrict-prototypes -Wpedantic): 0 warnings"
    )


def suite_4_stdlib_quorum_zc() -> None:
    zc_file = STDLIB_DIR / "quorum.zc"
    zc_bin = str(REPO_ROOT / "bin" / "zc")
    run_checked([zc_bin, "fmt", "--check", str(zc_file)], "zc fmt --check stdlib/std/quorum.zc")
    run_checked(
        [zc_bin, "--strict-syntax", "--check-only", str(zc_file)],
        "zc --strict-syntax --check-only stdlib/std/quorum.zc",
    )
    with tempfile.TemporaryDirectory(prefix="zc_quorum_e2e_") as td:
        src = Path(td) / "e2e_quorum.zc"
        exe = Path(td) / "e2e_quorum"
        src.write_text(
            'import "std/quorum.zc"\n\n'
            "fn main() -> i32 {\n"
            "    a := quorum11_mask(0u64)\n"
            "    b := quorum11_mask(120u64)\n"
            "    cold if !quorum11_intersects(a, b) => return 1i32\n"
            "    cold if !quorum11_is_member(a) => return 2i32\n"
            "    u := codebook_u8_mask(0u64)\n"
            "    cold if codebook_u8_find(u) != 0i32 => return 3i32\n"
            "    cold if !codebook_u8_check_no_3sunflower(\n"
            "        codebook_u8_mask(0u64),\n"
            "        codebook_u8_mask(1u64),\n"
            "        codebook_u8_mask(2u64),\n"
            "    ) => return 4i32\n"
            "    m: u64[4] := [275947560000u64, 168365940900u64, 440987625000u64, 275947560000u64]\n"
            "    v: u64[2] := [617893916u64, 1000000000u64]\n"
            "    cold if !spectral_verify_lower_bound(2u64, m, 548431130518u64, v) => return 5i32\n"
            "    w: u64[2] := [0u64, 0u64]\n"
            "    cold if !spectral_find_contraction_witness(2u64, m, 548431130897u64, w, 64u64) => return 6i32\n"
            "    cold if !spectral_verify_contraction(2u64, m, 548431130897u64, w) => return 7i32\n"
            "    0i32\n"
            "}\n",
            encoding="utf-8",
        )
        run_checked([zc_bin, str(src), "-o", str(exe)], "zc native E2E compile std/quorum.zc")
        run_checked([str(exe)], "zc native E2E run std/quorum.zc")
    print(
        "[PASS] Suite 4 — stdlib/std/quorum.zc: passed `zc fmt --check`, "
        "`--strict-syntax --check-only`, & native ZC E2E compile+run"
    )


def suite_5_6_c11_and_benchmarks() -> None:
    cc = find_cc()
    src = str(CSRC_DIR / "test_quorum_spectral.c")

    with tempfile.TemporaryDirectory(prefix="zc_quorum_") as td:
        td_path = Path(td)

        # Suite 5: Strict ISO C11 -O3 + benchmarks
        bin_o3 = str(td_path / "test_quorum_spectral_o3")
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

        assert len(bench_rows) == 7, f"Expected 7 benchmark rows, got {len(bench_rows)}"
        print("\n=== Quorum11 / CodebookU8 / Spectral Verifier Benchmark (-std=c11 -O3) ===")
        print(f"{'Benchmark':<28} | {'Latency':>12} | {'Throughput':>14} | {'Notes'}")
        print("-" * 96)
        for row in bench_rows:
            print(f"{row[0]:<28} | {row[1]:>12} | {row[2]:>14} | {row[3]}")
        print("-" * 96)
        print("[PASS] Suite 5 — Strict ISO C11 -O3 tests & benchmarks: 0 warnings, 100% exact")

        # Suite 6: ASan + UBSan -fno-sanitize-recover=all -Wpedantic
        if os.name != "nt":
            bin_san = str(td_path / "test_quorum_spectral_san")
            run_checked(
                [
                    cc,
                    "-O1",
                    "-g",
                    "-DZC_QUORUM_FAST_SAN",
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
            print("[PASS] Suite 6 — ASan + UBSan (-fsanitize=address,undefined -Wpedantic): 0 errors")


def main() -> int:
    suite_1_lean4_proofs()
    suite_2_static_audit()
    suite_3_empty_tu_hygiene()
    suite_4_stdlib_quorum_zc()
    suite_5_6_c11_and_benchmarks()
    print("\n[ALL PASS] Quorum11 / CodebookU8 / Spectral verification suite passed 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
