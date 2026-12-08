#!/usr/bin/env python3
"""Future-Proof Generalized Sub-1-Bit & Algebraic Operator Codec Verifier.

Stdlib-only Python 3 verification suite:
  1. Lean 4.36.0 pure Core proof verification (`lean4/ZcvidSubBitCodec.lean`):
     0 errors, 0 warnings, 0 `sorry`/`sorryAx`, `#print axioms` strictly within
     `{propext, Classical.choice, Quot.sound}`.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / portable-C11
     audit on `csrc/zcvid_subbit_codec.h` + zero-`mut` audit on `stdlib/std/codec.zc`.
  3. Canonical ZC syntax & formatting verification on `stdlib/std/codec.zc`
     (`zc fmt --check` & `zc --strict-syntax --check-only`).
  4. Strict ISO C11 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`
     compilation & execution of `csrc/test_subbit_codec.c` + benchmark table.
  5. ASan + UBSan `-std=c11 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -Wpedantic`.
  6. Portable fallback build (`-DZC_SUBBIT_FORCE_SCALAR -DZC_SUBBIT_FORCE_SWAR`).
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
    pinned = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if pinned.is_file():
        return str(pinned)
    pinned_exe = pinned.with_suffix(".exe")
    if pinned_exe.is_file():
        return str(pinned_exe)
    w = shutil.which("lean")
    if w:
        return w
    raise RuntimeError(f"Lean 4.36.0 compiler not found at {pinned}")


def find_cc() -> str:
    for cand in ("gcc", "cc", "clang"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C11 compiler found on PATH")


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


def suite_1_lean4_proofs() -> None:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidSubBitCodec.lean"
    assert path.is_file(), f"Missing Lean module {path}"
    raw = path.read_text(encoding="utf-8")
    assert "import Mathlib" not in raw, f"{path.name} must not import Mathlib"

    required_theorems = (
        "ZcvidSubBitCodec.bitnet158_pack_capacity",
        "ZcvidSubBitCodec.fp4_pack_capacity",
        "ZcvidSubBitCodec.vq05_compression_ratio",
        "ZcvidSubBitCodec.ternary5_pack_unpack_roundtrip",
        "ZcvidSubBitCodec.ternary5_unpack_pack_roundtrip",
        "ZcvidSubBitCodec.ternary5_unpack_bounds",
        "ZcvidSubBitCodec.xnor_popcount_dot_identity",
        "ZcvidSubBitCodec.factorized_matvec_equiv",
        "ZcvidSubBitCodec.littlebit_scaled_factor_equiv",
        "ZcvidSubBitCodec.factorized_subbit_storage_strictly_less",
        "ZcvidSubBitCodec.littlebit_4096_exact_quarter_bpw",
        "ZcvidSubBitCodec.dual_sign_residual_linearity",
        "ZcvidSubBitCodec.multifactor_operator_linearity",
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

    print(f"[PASS] Suite 1 — Lean 4.36.0 {path.name}: {len(found_axioms)} theorems, 0 warnings, 0 sorry")
    for thm, axs in found_axioms.items():
        print(f"       - {thm}: {sorted(axs)}")


def suite_2_static_audit() -> None:
    hdr = CSRC_DIR / "zcvid_subbit_codec.h"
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

    banned_includes = ("stdlib.h", "math.h", "unistd.h", "pthread.h", "sys/mman.h", "fcntl.h")
    for inc in banned_includes:
        assert not re.search(rf"#\s*include\s*<{re.escape(inc)}>", raw_hdr), (
            f"{hdr.name} must not include <{inc}>"
        )

    for required_sym in (
        "__popcnt64",
        "__builtin_popcountll",
        "arm64_neon.h",
        "zc_subbit_popcnt64_swar",
        "ZC_SUBBIT_FORCE_SCALAR",
        "ZC_SUBBIT_FORCE_SWAR",
        "zc_bitnet158_gemv",
        "zc_fp4_gemv",
        "zc_vq05_gemv",
        "zc_littlebit_gemv_f32",
        "zc_littlebit_gemv_xnor_popcnt",
        "zc_linear_op_apply",
    ):
        assert required_sym in raw_hdr, f"{hdr.name} missing required portable symbol {required_sym}"

    # Verify zero-mut canonical ZC syntax in stdlib/std/codec.zc
    codec_zc = STDLIB_DIR / "codec.zc"
    assert codec_zc.is_file(), f"Missing {codec_zc}"
    zc_code = strip_c_comments_and_strings(codec_zc.read_text(encoding="utf-8"))
    zc_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", zc_code))
    for banned_zc in ("mut", "let", "match", "break", "continue"):
        assert banned_zc not in zc_tokens, f"{codec_zc.name} contains disallowed keyword `{banned_zc}`"

    print(
        "[PASS] Suite 2 — Static audit: 0 malloc, 0 <stdlib.h>/<math.h>/POSIX headers, "
        "portable popcnt+SIMD guards, 0 `mut` in stdlib/std/codec.zc"
    )


def suite_3_stdlib_codec_zc() -> None:
    codec_zc = STDLIB_DIR / "codec.zc"
    zc_bin = str(REPO_ROOT / "bin" / "zc")
    run_checked([zc_bin, "fmt", "--check", str(codec_zc)], "zc fmt --check stdlib/std/codec.zc")
    run_checked(
        [zc_bin, "--strict-syntax", "--check-only", str(codec_zc)],
        "zc --strict-syntax --check-only stdlib/std/codec.zc",
    )
    print("[PASS] Suite 3 — stdlib/std/codec.zc: passed `zc fmt --check` & `--strict-syntax --check-only`")


def suite_4_5_6_c11_and_benchmarks() -> None:
    cc = find_cc()
    src = str(CSRC_DIR / "test_subbit_codec.c")

    with tempfile.TemporaryDirectory(prefix="zc_subbit_") as td:
        td_path = Path(td)

        # Suite 4: Strict ISO C11 -O3 + benchmarks
        bin_o3 = str(td_path / "test_subbit_o3")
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

        assert len(bench_rows) == 10, f"Expected 10 benchmark rows, got {len(bench_rows)}"
        print("\n=== Sub-1-Bit & Algebraic Operator Codec Benchmark (1024x1024, -std=c11 -O3) ===")
        print(
            f"{'Codec / Operator':<26} | {'Memory':>9} | {'Bitrate (payload/total)':<23} | "
            f"{'Ratio':>6} | {'Latency':>9} | {'Speedup':>7} | {'Throughput':>11}"
        )
        print("-" * 110)
        for row in bench_rows:
            print(
                f"{row[0]:<26} | {row[1]:>9} | {row[2]:<23} | "
                f"{row[3]:>6} | {row[4]:>9} | {row[5]:>7} | {row[6]:>11}"
            )
        print("-" * 110)

        # Suite 5: ASan + UBSan -Wpedantic
        if os.name != "nt":
            bin_san = str(td_path / "test_subbit_san")
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g", "-DZC_SUBBIT_FAST_SAN",
                    "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                    f"-I{CSRC_DIR}", src, "-o", bin_san,
                ],
                "Compile ASan+UBSan -Wpedantic",
                require_empty_stderr=True,
            )
            run_checked([bin_san], "Run ASan+UBSan")
            print("[PASS] Suite 5 — ASan + UBSan (-fsanitize=address,undefined -Wpedantic): 0 errors")

        # Suite 6: Portable scalar + SWAR fallback build
        bin_fb = str(td_path / "test_subbit_scalar_swar")
        run_checked(
            [
                cc, "-std=c11", "-O2", "-DZC_SUBBIT_FAST_SAN",
                "-DZC_SUBBIT_FORCE_SCALAR", "-DZC_SUBBIT_FORCE_SWAR",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", src, "-o", bin_fb,
            ],
            "Compile scalar+SWAR fallback",
            require_empty_stderr=True,
        )
        run_checked([bin_fb], "Run scalar+SWAR fallback")
        print("[PASS] Suite 6 — Portable fallback (-DZC_SUBBIT_FORCE_SCALAR -DZC_SUBBIT_FORCE_SWAR): 0 warnings, 0 errors")


def main() -> int:
    suite_1_lean4_proofs()
    suite_2_static_audit()
    suite_3_stdlib_codec_zc()
    suite_4_5_6_c11_and_benchmarks()
    print("\n[ALL PASS] Sub-1-Bit & Algebraic Operator Codec verification suite passed 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
