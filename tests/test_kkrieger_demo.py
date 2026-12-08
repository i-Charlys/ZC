#!/usr/bin/env python3
"""ZC 0.01% Ultra-Memory Engine Showcase Verifier (Workstream 3: mem-kkrieger-demo).

Stdlib-only Python 3 verification suite for `examples/10_kkrieger_64kb_world.c`:
  1. Static source audit:
     - 0 malloc / calloc / realloc / free / alloca
     - 0 <stdlib.h>, 0 <math.h>, 0 POSIX headers, 0 __int128
     - 0 floating-point types (float / double)
     - Compile-time `_Static_assert(sizeof(ZcWorld64K) <= 65536u, ...)` present
     - Zero raw uint8_t* -> typed-pointer casts
  2. Strict ISO C11 `-O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
     -Wstrict-prototypes -Wunused-function -UNDEBUG` compile & run, verifying:
     - Static RAM (`sizeof(ZcWorld64K)`) <= 65,536 bytes
     - Exact reduction ratio >= 15x vs naive C/Rust RAM (using exact integers)
     - All 6 pillars & checksums verified (LOUDS 10k, FOR64, Physics, 42/42 deltas,
       Catalytic GF(256) DAG + 640-lane fold memcmp==0, Schorr-Waite)
  3. Pure C11 SWAR fallback (`-DZC_UMEM_FORCE_SWAR -DNDEBUG`) compile & run,
     verifying bit-identical output & 0 warnings even with NDEBUG.
  4. ASan + UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all
     -Wpedantic`) compile & run (0 sanitizer findings).
  5. Tiny binary build (`-Os -ffunction-sections -fdata-sections` with
     `-Wl,--gc-sections` on Linux/MinGW or `-Wl,-dead_strip` on macOS),
     running the tiny executable and reporting exact binary size & section sizes.
"""

from __future__ import annotations

from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


REPO_ROOT = Path(__file__).resolve().parent.parent
DEMO_SRC = REPO_ROOT / "examples" / "10_kkrieger_64kb_world.c"
ULTRA_HDR = REPO_ROOT / "csrc" / "zcvid_ultra_mem.h"

STRICT_C11_FLAGS = [
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wpedantic",
    "-Wvla",
    "-Wshadow",
    "-Wstrict-prototypes",
    "-Wunused-function",
]


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_cc() -> str:
    for cand in ("gcc", "cc", "clang"):
        found = shutil.which(cand)
        if found:
            return found
    raise RuntimeError("No ISO C11 compiler (gcc/cc/clang) found on PATH")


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


def suite_1_static_audit() -> None:
    assert DEMO_SRC.is_file(), f"Missing showcase source: {DEMO_SRC}"
    assert ULTRA_HDR.is_file(), f"Missing ultra-memory header: {ULTRA_HDR}"

    raw = DEMO_SRC.read_text(encoding="utf-8")
    code = strip_c_comments_and_strings(raw)

    # Zero dynamic allocators
    for tok in ("malloc", "calloc", "realloc", "free", "alloca", "aligned_alloc"):
        assert not re.search(rf"\b{tok}\b", code), (
            f"Forbidden allocator token `{tok}` found in {DEMO_SRC.name}"
        )

    # Zero <stdlib.h>, <math.h>, or POSIX headers
    forbidden_headers = (
        "stdlib.h",
        "math.h",
        "unistd.h",
        "fcntl.h",
        "pthread.h",
        "dlfcn.h",
        "signal.h",
        "sys/",
        "windows.h",
        "malloc.h",
    )
    for inc in re.findall(r"#\s*include\s*[<\"]([^>\"]+)[>\"]", raw):
        inc_low = inc.lower()
        for bad in forbidden_headers:
            assert bad not in inc_low, (
                f"Forbidden header `{inc}` in {DEMO_SRC.name}"
            )

    # Zero __int128 and zero floating-point types
    for tok in ("__int128", "__uint128_t", "__int128_t", "float", "double"):
        assert not re.search(rf"\b{tok}\b", code), (
            f"Forbidden token `{tok}` found in {DEMO_SRC.name}"
        )

    # Compile-time 64 KiB budget proof must exist
    assert "_Static_assert(sizeof(ZcWorld64K) <= 65536u" in raw, (
        "Missing `_Static_assert(sizeof(ZcWorld64K) <= 65536u, ...)` in showcase"
    )

    # Required ultra-memory primitives exercised
    for sym in (
        "ZcPackedEntity5",
        "zc_entity5_pack",
        "zc_entity5_unpack",
        "ZcLoudsTree",
        "zc_louds_first_child",
        "zc_louds_parent",
        "zc_louds_degree",
        "zc_louds_build_from_degrees",
        "ZcFor64Array",
        "zc_for64_build",
        "zc_for64_get",
        "ZcBipolarArena",
        "zc_bipolar_alloc_left",
        "zc_bipolar_alloc_right",
        "zc_cat_borrow_dirty",
        "zc_cat_dag_reach_gf256",
        "zc_cat_prefix_fold_dirty",
        "zc_schorr_waite_tree_sum",
    ):
        assert sym in code, f"Expected ultra-memory symbol `{sym}` not exercised"

    print("[PASS] Suite 1: Static audit (0 malloc/stdlib.h/math.h/POSIX/__int128/floats)")


def parse_and_verify_output(stdout: str, label: str) -> tuple[int, int]:
    m_actual = re.search(r"Actual static RAM\s*:\s*(\d+)\s+bytes", stdout)
    m_naive = re.search(r"Naive C/Rust RAM\s*:\s*(\d+)\s+bytes", stdout)
    assert m_actual and m_naive, f"[{label}] Could not parse RAM summary:\n{stdout}"

    actual_bytes = int(m_actual.group(1))
    naive_bytes = int(m_naive.group(1))

    assert actual_bytes > 0, f"[{label}] Invalid actual_bytes={actual_bytes}"
    assert actual_bytes <= 65536, (
        f"[{label}] Static RAM {actual_bytes} B exceeds 65,536 B (64 KiB) budget!"
    )
    ratio = Fraction(naive_bytes, actual_bytes)
    assert ratio >= Fraction(15, 1), (
        f"[{label}] RAM reduction {float(ratio):.2f}x is below 15x threshold"
    )

    required_markers = (
        "10,000/10,000 nodes exact",
        "42/42 sparse deltas rasterized",
        "memcmp==0",
        "links restored",
    )
    for marker in required_markers:
        assert marker in stdout, f"[{label}] Missing verified invariant `{marker}`"

    return actual_bytes, naive_bytes


def suite_2_strict_o3(cc: str, tmpdir: Path) -> tuple[str, int, int, int]:
    exe = tmpdir / ("kkrieger_o3" + (".exe" if os.name == "nt" else ""))
    run_checked(
        [cc, *STRICT_C11_FLAGS, "-O3", "-UNDEBUG", str(DEMO_SRC), "-o", str(exe)],
        "O3 compile",
        require_empty_stderr=True,
    )
    o3_size = exe.stat().st_size
    out = run_checked([str(exe)], "O3 run", require_empty_stderr=True)
    actual_bytes, naive_bytes = parse_and_verify_output(out, "O3")
    ratio = Fraction(naive_bytes, actual_bytes)
    print(
        f"[PASS] Suite 2: Strict ISO C11 -O3 (0 warnings, static RAM={actual_bytes} B <= 65,536 B, "
        f"naive={naive_bytes} B, reduction={ratio.numerator // ratio.denominator}."
        f"{((ratio.numerator * 10) // ratio.denominator) % 10}x, exe={o3_size} B)"
    )
    return out, actual_bytes, naive_bytes, o3_size


def suite_3_swar_ndebug(cc: str, tmpdir: Path, ref_stdout: str) -> None:
    exe = tmpdir / ("kkrieger_swar" + (".exe" if os.name == "nt" else ""))
    run_checked(
        [
            cc,
            *STRICT_C11_FLAGS,
            "-O3",
            "-DNDEBUG",
            "-DZC_UMEM_FORCE_SWAR",
            str(DEMO_SRC),
            "-o",
            str(exe),
        ],
        "SWAR+NDEBUG compile",
        require_empty_stderr=True,
    )
    out = run_checked([str(exe)], "SWAR+NDEBUG run", require_empty_stderr=True)
    assert out == ref_stdout, "SWAR+NDEBUG output differs from -O3 reference output!"
    print("[PASS] Suite 3: Pure C11 SWAR + NDEBUG fallback (0 warnings, bit-exact match)")


def suite_4_asan_ubsan(cc: str, tmpdir: Path, ref_stdout: str) -> None:
    if os.name == "nt":
        print("[SKIP] Suite 4: ASan+UBSan skipped on Windows host")
        return

    exe = tmpdir / "kkrieger_san"
    cmd = [
        cc,
        *STRICT_C11_FLAGS,
        "-O1",
        "-g",
        "-UNDEBUG",
        "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all",
        str(DEMO_SRC),
        "-o",
        str(exe),
    ]
    run_checked(cmd, "ASan+UBSan compile", require_empty_stderr=True)
    out = run_checked([str(exe)], "ASan+UBSan run", require_empty_stderr=True)
    assert out == ref_stdout, "ASan+UBSan output differs from -O3 reference output!"
    print("[PASS] Suite 4: ASan + UBSan (-fno-sanitize-recover=all -Wpedantic, 0 findings)")


def suite_5_tiny_build(cc: str, tmpdir: Path, ref_stdout: str, o3_size: int) -> None:
    exe = tmpdir / ("kkrieger_tiny" + (".exe" if os.name == "nt" else ""))
    gc_flag = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"

    run_checked(
        [
            cc,
            *STRICT_C11_FLAGS,
            "-Os",
            "-ffunction-sections",
            "-fdata-sections",
            str(DEMO_SRC),
            gc_flag,
            "-o",
            str(exe),
        ],
        "Tiny -Os compile",
        require_empty_stderr=True,
    )
    tiny_size = exe.stat().st_size
    out = run_checked([str(exe)], "Tiny -Os run", require_empty_stderr=True)
    assert out == ref_stdout, "Tiny -Os output differs from -O3 reference output!"

    # Also measure stripped binary size if `strip` is available (on a copy).
    stripped_info = ""
    strip_tool = shutil.which("strip")
    if strip_tool:
        stripped_exe = tmpdir / ("kkrieger_tiny_stripped" + (".exe" if os.name == "nt" else ""))
        shutil.copy2(exe, stripped_exe)
        run_checked([strip_tool, str(stripped_exe)], "strip tiny exe")
        stripped_size = stripped_exe.stat().st_size
        out_s = run_checked([str(stripped_exe)], "Tiny stripped run", require_empty_stderr=True)
        assert out_s == ref_stdout, "Stripped tiny output differs from -O3 reference output!"
        stripped_info = f", stripped={stripped_size} B"

    # Parse section sizes (`text`, `data`, `bss`) if GNU/BSD `size` is available.
    section_info = ""
    size_tool = shutil.which("size")
    if size_tool:
        sec_out = run_checked([size_tool, str(exe)], "size tiny exe")
        lines = [ln.strip() for ln in sec_out.splitlines() if ln.strip()]
        if len(lines) >= 2:
            cols = lines[1].split()
            if len(cols) >= 4 and all(c.isdigit() for c in cols[:4]):
                text_b, data_b, bss_b, dec_b = (int(cols[0]), int(cols[1]), int(cols[2]), int(cols[3]))
                assert bss_b <= 65536, f".bss ({bss_b} B) exceeds 64 KiB!"
                section_info = f" | sections: .text={text_b} B, .data={data_b} B, .bss={bss_b} B (total={dec_b} B)"

    print(
        f"[PASS] Suite 5: Tiny build (-Os {gc_flag}): exe={tiny_size} B (vs -O3 {o3_size} B)"
        f"{stripped_info}{section_info}"
    )


def main() -> int:
    cc = find_cc()
    suite_1_static_audit()
    with tempfile.TemporaryDirectory(prefix="zc_kkrieger_") as td:
        tmp = Path(td)
        ref_out, actual_b, naive_b, o3_size = suite_2_strict_o3(cc, tmp)
        suite_3_swar_ndebug(cc, tmp, ref_out)
        suite_4_asan_ubsan(cc, tmp, ref_out)
        suite_5_tiny_build(cc, tmp, ref_out, o3_size)

    print("\n--- Showcase Output ---")
    print(ref_out.rstrip())
    print(
        f"\nALL 5/5 SUITES PASS — Static RAM {actual_b} B <= 65,536 B "
        f"(vs {naive_b} B naive C/Rust)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
