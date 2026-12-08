#!/usr/bin/env python3
"""Wall 1 Memory, Multi-CPU NUMA Pool, AMAC Prefetch, Morton Tiling & Lean 4 Verifier.

Stdlib-only Python 3 verification suite:
  1. Lean 4.36.0 pure Core proof verification (`lean4/ZcvidLoopFusion.lean`,
     `lean4/ZcvidNumaHierarchy.lean`) — 0 errors, 0 warnings, 0 `sorry`/`sorryAx`,
     all `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
  2. Static 0-malloc / 0-`<stdlib.h>` / 0-float audit on:
       - `csrc/zcvid_numa_pool.h`
       - `csrc/zcvid_amac.h`
       - `csrc/zcvid_morton_tile.h`
  3. Canonical ZC syntax & formatting verification on `stdlib/std/cpu.zc`
     (`zc fmt --check` & `zc --strict-syntax --check-only`).
  4. Strict ISO C11 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`
     execution of `csrc/test_wall1_memory.c` + honest benchmark table.
  5. UBSan + ASan `-std=c11 -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all -Wpedantic`.
  6. Multi-OS / fallback macro dry-compile & run (`-DZC_NUMA_FORCE_NO_ATOMICS`,
     `-DZC_NUMA_FORCE_SINGLE_NODE`, `-DZC_MORTON_FORCE_SWAR`, `-DZC_VMEM_FORCE_SCALAR`).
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
    modules = (
        (
            LEAN_DIR / "ZcvidLoopFusion.lean",
            (
                "ZcvidLoopFusion.fuse_seq_sound",
                "ZcvidLoopFusion.fuse_par_pointwise_sound",
                "ZcvidLoopFusion.array_contraction_dead_temp_equiv",
                "ZcvidLoopFusion.egraph_p0_p1_p2_prune_sound",
            ),
        ),
        (
            LEAN_DIR / "ZcvidNumaHierarchy.lean",
            (
                "ZcvidNumaHierarchy.numa_two_level_partition_covers",
                "ZcvidNumaHierarchy.numa_hierarchical_reduce_eq_seq",
                "ZcvidNumaHierarchy.chase_lev_fixed_ring_no_overflow_and_disjoint",
                "ZcvidNumaHierarchy.morton2d_encode_decode_bijection",
            ),
        ),
    )

    axiom_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
    for path, req_theorems in modules:
        assert path.is_file(), f"Missing Lean module {path}"
        raw = path.read_text(encoding="utf-8")
        assert "import Mathlib" not in raw, f"{path.name} must not import Mathlib"
        out = run_checked([lean, str(path)], f"Lean {path.name}", require_empty_stderr=True)
        assert "warning:" not in out.lower(), f"{path.name} emitted warnings:\n{out}"
        assert "sorry" not in out.lower(), f"{path.name} depends on sorry:\n{out}"

        found_axioms: dict[str, set[str]] = {}
        for m in axiom_re.finditer(out):
            thm = m.group(1).strip()
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            disallowed = axs - ALLOWED_AXIOMS
            assert not disallowed, f"{thm} uses disallowed axioms: {sorted(disallowed)}"
            found_axioms[thm] = axs

        for thm in req_theorems:
            assert thm in found_axioms, f"Missing #print axioms for {thm} in {path.name}"
        print(f"[PASS] Lean 4.36.0 {path.name}: {len(found_axioms)} theorems, 0 warnings, 0 sorry")
        for thm, axs in found_axioms.items():
            print(f"       - {thm}: {sorted(axs)}")


def suite_2_static_audit() -> None:
    banned_allocators = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
    }
    banned_floats = {"float", "double"}
    headers = (
        CSRC_DIR / "zcvid_numa_pool.h",
        CSRC_DIR / "zcvid_amac.h",
        CSRC_DIR / "zcvid_morton_tile.h",
    )
    for path in headers:
        assert path.is_file(), f"Missing {path}"
        code = strip_c_comments_and_strings(path.read_text(encoding="utf-8"))
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))
        bad_alloc = sorted(banned_allocators & tokens)
        bad_float = sorted(banned_floats & tokens)
        assert not bad_alloc, f"{path.name} references banned allocators: {bad_alloc}"
        assert not bad_float, f"{path.name} references binary float types: {bad_float}"
        assert not re.search(r"#\s*include\s*<stdlib\.h>", code), (
            f"{path.name} must not include <stdlib.h>"
        )

    numa_src = (CSRC_DIR / "zcvid_numa_pool.h").read_text(encoding="utf-8")
    assert re.search(r"#\s*ifndef\s+ZC_NUMA_MAX_THREADS", numa_src), (
        "zcvid_numa_pool.h must make ZC_NUMA_MAX_THREADS overridable via #ifndef"
    )
    assert re.search(r"#\s*define\s+ZC_NUMA_MAX_THREADS\s+512u\b", numa_src), (
        "zcvid_numa_pool.h must default ZC_NUMA_MAX_THREADS to 512u"
    )
    assert re.search(r"#\s*ifndef\s+ZC_NUMA_MAX_NODES", numa_src), (
        "zcvid_numa_pool.h must make ZC_NUMA_MAX_NODES overridable via #ifndef"
    )
    assert re.search(r"#\s*define\s+ZC_NUMA_MAX_NODES\s+32u\b", numa_src), (
        "zcvid_numa_pool.h must default ZC_NUMA_MAX_NODES to 32u"
    )
    assert "ZC_NUMA_MASK_WORDS" in numa_src, (
        "zcvid_numa_pool.h must use multi-word CPU bitset ZC_NUMA_MASK_WORDS"
    )
    assert "sys/qos.h" in numa_src, (
        "zcvid_numa_pool.h must retain #include <sys/qos.h> on Apple"
    )

    print("[PASS] Static audit: 0 malloc, 0 <stdlib.h>, 0 float + 512T/32N VM & bitset checks across Wall 1 headers")


def suite_3_stdlib_cpu_zc() -> None:
    cpu_zc = STDLIB_DIR / "cpu.zc"
    assert cpu_zc.is_file(), f"Missing {cpu_zc}"
    zc_bin = str(REPO_ROOT / "bin" / "zc")
    run_checked([zc_bin, "fmt", "--check", str(cpu_zc)], "zc fmt --check stdlib/std/cpu.zc")
    run_checked(
        [zc_bin, "--strict-syntax", "--check-only", str(cpu_zc)],
        "zc --strict-syntax --check-only stdlib/std/cpu.zc",
    )
    print("[PASS] stdlib/std/cpu.zc: passed `zc fmt --check` & `--strict-syntax --check-only`")


def suite_4_5_6_c11_tests_and_benchmarks() -> None:
    cc = find_cc()
    src = str(CSRC_DIR / "test_wall1_memory.c")
    link_flags = [] if os.name == "nt" else ["-lpthread"]

    with tempfile.TemporaryDirectory(prefix="zc_wall1_") as td:
        td_path = Path(td)

        # Suite 4: Strict ISO C11 -O3 + benchmarks
        bin_o3 = str(td_path / "test_wall1_o3")
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                "-UNDEBUG", f"-I{CSRC_DIR}", src, "-o", bin_o3, *link_flags,
            ],
            "Compile strict ISO C11 -O3",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([bin_o3], "Run strict ISO C11 -O3")
        print(out_o3.rstrip())

        # Extract & print structured benchmark table
        bench_rows: list[list[str]] = []
        for line in out_o3.splitlines():
            if line.startswith("BENCH|"):
                bench_rows.append(line.split("|")[1:])
        if bench_rows:
            print("\n=== Wall 1 Honest Benchmark Table (-std=c11 -O3) ===")
            print(f"{'Benchmark':<24} | {'Metrics'}")
            print("-" * 78)
            for row in bench_rows:
                print(f"{row[0]:<24} | {', '.join(row[1:])}")
            print("-" * 78)

        # Suite 5: UBSan + ASan -Wpedantic
        if os.name != "nt":
            bin_san = str(td_path / "test_wall1_san")
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g", "-DZC_WALL1_FAST_SAN",
                    "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                    f"-I{CSRC_DIR}", src, "-o", bin_san, *link_flags,
                ],
                "Compile UBSan+ASan -Wpedantic",
                require_empty_stderr=True,
            )
            run_checked([bin_san], "Run UBSan+ASan")
            print("[PASS] UBSan + ASan (-fsanitize=undefined,address -Wpedantic): 0 errors")

        # Suite 6: Fallback macro build & run (NO_ATOMICS + SINGLE_NODE + SWAR + SCALAR + DISABLE_VMEM)
        bin_fb = str(td_path / "test_wall1_fb")
        run_checked(
            [
                cc, "-std=c11", "-O2", "-DZC_WALL1_FAST_SAN",
                "-DZC_NUMA_FORCE_NO_ATOMICS", "-DZC_NUMA_FORCE_SINGLE_NODE",
                "-DZC_NUMA_DISABLE_VMEM",
                "-DZC_MORTON_FORCE_SWAR", "-DZC_VMEM_FORCE_SCALAR",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", src, "-o", bin_fb, *link_flags,
            ],
            "Compile fallback macros",
            require_empty_stderr=True,
        )
        run_checked([bin_fb], "Run fallback macros")
        print("[PASS] Fallback macro build (NO_ATOMICS + SINGLE_NODE + DISABLE_VMEM + SWAR + SCALAR): 0 errors")

        # Suite 7: Custom #ifndef override build (128 threads / 8 NUMA nodes)
        bin_ovr = str(td_path / "test_wall1_override")
        run_checked(
            [
                cc, "-std=c11", "-O2", "-DZC_WALL1_FAST_SAN",
                "-DZC_NUMA_MAX_THREADS=128u", "-DZC_NUMA_MAX_NODES=8u",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", src, "-o", bin_ovr, *link_flags,
            ],
            "Compile custom ZC_NUMA_MAX_THREADS/NODES override",
            require_empty_stderr=True,
        )
        run_checked([bin_ovr], "Run custom ZC_NUMA_MAX_THREADS/NODES override")
        print("[PASS] Custom override build (ZC_NUMA_MAX_THREADS=128u, ZC_NUMA_MAX_NODES=8u): 0 errors")


def main() -> int:
    suite_1_lean4_proofs()
    suite_2_static_audit()
    suite_3_stdlib_cpu_zc()
    suite_4_5_6_c11_tests_and_benchmarks()
    print("\n[ALL PASS] Wall 1 verification suite passed completely.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
