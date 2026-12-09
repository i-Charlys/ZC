#!/usr/bin/env python3
"""Wave 4 Flagship 2 Verification Suite:
Dynamic 1-Lipschitz Sparse Brick Clipmap SDF + Confidence-Guided Adaptive Subdivision
("Mike's Dynamic SDF x Jev Adaptive Refinement").

Stdlib-only Python 3 verifier (ZERO numpy, ZERO floats for exact checks):
  1. Lean 4.36.0 pure Core certification (`lean4/ZcvidSparseSdfCert.lean`):
     `-DwarningAsError=true`, 0 imports, 0 warnings, 0 `sorry`/`sorryAx`,
     0 `native_decide`, all 14 `#print axioms` strictly within
     `{propext, Classical.choice, Quot.sound}`.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / zero-`__int128`
     / zero-`0b` / zero-`typeof` / zero-POSIX-header audit on `csrc/zcvid_sparse_sdf.h`.
  3. Exact pure-Python `int` / `fractions.Fraction` mathematical oracle (ZERO floats):
     Morton 3D bijection, Tropical CSG & exact rational `smin` 1-Lipschitz & far-field
     identity, dyadic clipmap exponential reduction, exhaustive Q16 confidence `0..65536`.
  4. Empty-TU strict ISO C11 header hygiene on `csrc/zcvid_sparse_sdf.h`.
  5. Strict ISO C11 compilation & execution matrix on `csrc/test_sparse_sdf.c`:
     - `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes -UNDEBUG`
     - ASan + UBSan (`sanitize="none"` on `win32`)
     - Linux `-Wl,--wrap=malloc,calloc,realloc,free` runtime 0-heap abort trap + negative self-check
     - System Clang (skipping `.elan`) when available.
"""

from __future__ import annotations

from fractions import Fraction
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

WRAP_TRAP_C = r"""
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_w4_sdf_disable_stdio_buf(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t sz) {
    fprintf(stderr, "FATAL [w4_sdf_wrap_malloc]: forbidden malloc(%zu)!\n", sz);
    abort();
}

void *__wrap_calloc(size_t n, size_t sz) {
    fprintf(stderr, "FATAL [w4_sdf_wrap_malloc]: forbidden calloc(%zu, %zu)!\n", n, sz);
    abort();
}

void *__wrap_realloc(void *p, size_t sz) {
    fprintf(stderr, "FATAL [w4_sdf_wrap_malloc]: forbidden realloc(%p, %zu)!\n", p, sz);
    abort();
}

void __wrap_free(void *p) {
    if (p != NULL) {
        fprintf(stderr, "FATAL [w4_sdf_wrap_malloc]: forbidden free(%p)!\n", p);
        abort();
    }
}
"""

WRAP_NEG_PROBE_C = r"""
#include <stdlib.h>
int main(void) {
    volatile void *p = malloc(32u);
    return (p == NULL) ? 1 : 0;
}
"""


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_lean() -> str:
    env_bin = os.environ.get("LEAN_BIN") or os.environ.get("LEAN4_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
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
    raise RuntimeError(f"Lean 4.36.0 binary not found at {pinned}")


def _which_outside_elan(name: str) -> str | None:
    if os.path.isabs(name) and Path(name).is_file():
        return None if ".elan" in name.replace("\\", "/") else name
    path_dirs = os.environ.get("PATH", "").split(os.pathsep)
    for d in path_dirs:
        if ".elan" in d.replace("\\", "/"):
            continue
        p = shutil.which(name, path=d)
        if p and ".elan" not in p.replace("\\", "/"):
            return p
    p = shutil.which(name)
    if p and ".elan" not in p.replace("\\", "/"):
        return p
    return None


def find_cc() -> str:
    candidates: list[str] = []
    env_cc = os.environ.get("CC")
    if env_cc:
        candidates.append(env_cc)
    candidates.extend(("gcc", "clang", "cc"))
    for cand in candidates:
        found = _which_outside_elan(cand)
        if found:
            return found
    raise RuntimeError("No real C11 compiler (gcc/clang/cc) found outside .elan")


def find_system_clang(primary_cc: str) -> str | None:
    clang = _which_outside_elan("clang")
    if not clang:
        return None
    try:
        if Path(clang).resolve() == Path(primary_cc).resolve():
            return None
    except OSError:
        if clang == primary_cc:
            return None
    r = subprocess.run([clang, "--version"], capture_output=True, text=True, check=False)
    return clang if r.returncode == 0 else None


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        check=False,
        cwd=str(REPO_ROOT),
        timeout=180,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


def suite_1_lean4_cert() -> None:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidSparseSdfCert.lean"
    assert path.is_file(), f"Missing Lean cert {path}"
    raw = path.read_text(encoding="utf-8")
    assert not re.search(r"^\s*import\s+", raw, re.MULTILINE), f"{path.name} must have 0 imports"
    assert "native_decide" not in raw, f"{path.name} must not use native_decide"

    required_theorems = (
        "ZcvidSparseSdfCert.lipschitz_empty_brick_pos_sound",
        "ZcvidSparseSdfCert.lipschitz_empty_brick_neg_sound",
        "ZcvidSparseSdfCert.lipschitz_empty_brick_uniform_sign",
        "ZcvidSparseSdfCert.tropical_union_laws",
        "ZcvidSparseSdfCert.tropical_intersect_laws",
        "ZcvidSparseSdfCert.tropical_subtract_preserves_lipschitz",
        "ZcvidSparseSdfCert.tropical_ops_clamp_preserve_lipschitz",
        "ZcvidSparseSdfCert.tropical_smin_far_exact_and_bounded",
        "ZcvidSparseSdfCert.tropical_smin_preserves_lipschitz",
        "ZcvidSparseSdfCert.narrow_band_edit_identity_outside_aabb",
        "ZcvidSparseSdfCert.incremental_dirty_brick_equiv",
        "ZcvidSparseSdfCert.clipmap_exponential_cell_reduction",
        "ZcvidSparseSdfCert.conf_q16_bounds_symmetry_and_pruning_mono",
        "ZcvidSparseSdfCert.direct_sdf_sphere_separation_sound",
    )

    t0 = time.monotonic()
    out = run_checked(
        [lean, "-DwarningAsError=true", str(path)],
        f"Lean {path.name}",
        require_empty_stderr=True,
    )
    dt = time.monotonic() - t0
    assert "warning:" not in out.lower(), f"{path.name} emitted warnings:\n{out}"
    assert "sorry" not in out.lower(), f"{path.name} mentions sorry:\n{out}"

    axiom_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
    none_re = re.compile(r"'([^']+)' does not depend on any axioms")
    found: dict[str, set[str]] = {}
    for m in axiom_re.finditer(out):
        thm = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"{thm} uses disallowed axioms: {sorted(bad)}"
        found[thm] = axs
    for m in none_re.finditer(out):
        found[m.group(1).strip()] = set()

    for thm in required_theorems:
        assert thm in found, f"Missing #print axioms for {thm}"

    print(
        f"[PASS] Suite 1 — Lean 4.36.0 {path.name}: {len(found)} theorems, "
        f"0 imports, 0 warnings, 0 sorry ({dt:.2f}s)"
    )


def suite_2_static_audit() -> None:
    hdr = CSRC_DIR / "zcvid_sparse_sdf.h"
    assert hdr.is_file(), f"Missing {hdr}"
    raw = hdr.read_text(encoding="utf-8")
    code = strip_c_comments_and_strings(raw)
    tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))

    banned_alloc = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
    }
    banned_ext = {"__int128", "__int128_t", "__uint128_t", "typeof", "__typeof__"}
    banned_includes = ("stdlib.h", "math.h", "unistd.h", "pthread.h", "sys/mman.h", "fcntl.h")

    bad_a = sorted(banned_alloc & tokens)
    assert not bad_a, f"zcvid_sparse_sdf.h references banned allocators: {bad_a}"
    bad_e = sorted(banned_ext & tokens)
    assert not bad_e, f"zcvid_sparse_sdf.h references banned extensions: {bad_e}"
    assert not re.search(r"\b0[bB][01]+\b", code), (
        "zcvid_sparse_sdf.h must not use non-C11 0b binary literals"
    )
    for inc in banned_includes:
        assert not re.search(rf"#\s*include\s*<{re.escape(inc)}>", raw), (
            f"zcvid_sparse_sdf.h must not directly include <{inc}>"
        )

    required_syms = (
        "ZcSdfBrick", "ZcSdfBrickPool", "ZcSdfBrickEntry",
        "ZcSdfClipmapLevel", "ZcSdfClipmap",
        "ZcSdfEdit", "ZcSdfBvhNode", "ZcSdfScene",
        "ZcSdfCollisionHit", "ZcSdfAdaptQuadtree", "ZcSdfAdaptOctree",
        "zc_sdf_morton3_encode", "zc_sdf_morton3_decode",
        "zc_sdf_smin", "zc_sdf_scene_build_bvh", "zc_sdf_bvh_query_aabb",
        "zc_sdf_clipmap_init", "zc_sdf_clipmap_rebuild_all",
        "zc_sdf_scene_move_edit", "zc_sdf_scene_toggle_edit",
        "zc_sdf_clipmap_sample", "zc_sdf_clipmap_normal",
        "zc_sdf_collide_sphere", "zc_sdf_collide_capsule",
        "zc_sdf_conf_q16", "zc_sdf_quadtree_build", "zc_sdf_octree_build",
    )
    for sym in required_syms:
        assert sym in raw, f"zcvid_sparse_sdf.h missing required symbol {sym}"

    print(
        "[PASS] Suite 2 — Static audit on csrc/zcvid_sparse_sdf.h: "
        "0 malloc, 0 <stdlib.h>/<math.h>/POSIX, 0 __int128/0b/typeof, all symbols present"
    )


def _part1by2(n: int) -> int:
    n &= 0x3FF
    n = (n ^ (n << 16)) & 0x030000FF
    n = (n ^ (n << 8)) & 0x0300F00F
    n = (n ^ (n << 4)) & 0x030C30C3
    n = (n ^ (n << 2)) & 0x09249249
    return n


def _compact1by2(n: int) -> int:
    n &= 0x09249249
    n = (n ^ (n >> 2)) & 0x030C30C3
    n = (n ^ (n >> 4)) & 0x0300F00F
    n = (n ^ (n >> 8)) & 0x030000FF
    n = (n ^ (n >> 16)) & 0x000003FF
    return n


def _smin_exact(a: Fraction, b: Fraction, k: Fraction) -> Fraction:
    assert k > 0
    diff = abs(a - b)
    h = max(k - diff, Fraction(0)) / k
    return min(a, b) - Fraction(1, 4) * h * h * k


def suite_3_exact_rational_oracle() -> None:
    # 1. Exact 3D Morton bijection on 16^3 + 10-bit extremes (pure int)
    seen: set[int] = set()
    for z in range(16):
        for y in range(16):
            for x in range(16):
                code = _part1by2(x) | (_part1by2(y) << 1) | (_part1by2(z) << 2)
                assert 0 <= code < 4096
                seen.add(code)
                assert _compact1by2(code) == x
                assert _compact1by2(code >> 1) == y
                assert _compact1by2(code >> 2) == z
    assert len(seen) == 4096

    # 2. Exact rational Tropical CSG & smin band + far-field identity + 1-Lipschitz
    k = Fraction(6, 5)
    vals = [Fraction(i, 4) for i in range(-12, 13)]
    for a in vals:
        for b in vals:
            sm = _smin_exact(a, b, k)
            mn = min(a, b)
            assert mn - k * Fraction(1, 4) <= sm <= mn
            if b - a >= k:
                assert sm == a
            if a - b >= k:
                assert sm == b
            # Shift-equivariance and monotonicity -> 1-Lipschitz check
            delta = Fraction(3, 7)
            assert _smin_exact(a + delta, b + delta, k) == sm + delta
            assert _smin_exact(a + delta, b, k) >= sm
            assert _smin_exact(a, b + delta, k) >= sm

    # 3. Exact dyadic clipmap exponential reduction (pure Fraction)
    for lv in range(2, 7):
        g = 16
        virtual_cells = (g * (1 << (lv - 1))) ** 3
        clipmap_cells = lv * (g ** 3)
        assert virtual_cells == (8 ** (lv - 1)) * (g ** 3)
        assert clipmap_cells < virtual_cells
        if lv == 4:
            assert Fraction(virtual_cells, clipmap_cells) == Fraction(128, 1)

    # 4. Exhaustive exact Q16 confidence check over all 65,537 values (pure int)
    for p in range(65537):
        conf = abs(2 * p - 65536)
        assert 0 <= conf <= 65536
        assert abs(2 * (65536 - p) - 65536) == conf
        assert (conf >= 65536) == (p == 0 or p == 65536)

    print(
        "[PASS] Suite 3 — Exact pure-Python int/Fraction oracle (0 floats): "
        "Morton 4096 bijection, rational smin 1-Lipschitz, clipmap 128x exact, Q16 0..65536"
    )


def suite_4_empty_tu_hygiene(cc: str) -> None:
    strict_flags = [
        "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        "-Wvla", "-Wshadow", "-Wstrict-prototypes",
    ]
    with tempfile.TemporaryDirectory(prefix="zc_w4_sdf_tu_") as td:
        tdp = Path(td)
        tu_c = tdp / "tu_zcvid_sparse_sdf.c"
        tu_o = tdp / "tu_zcvid_sparse_sdf.o"
        tu_c.write_text(
            '#include "zcvid_sparse_sdf.h"\nint zc_w4_sdf_anchor(void) { return 0; }\n',
            encoding="utf-8",
        )
        run_checked(
            [cc, *strict_flags, f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o)],
            "Empty-TU zcvid_sparse_sdf.h",
            require_empty_stderr=True,
        )
    print(f"[PASS] Suite 4 — Empty-TU strict ISO C11 hygiene ({Path(cc).name}, 0 warnings)")


def _run_c_matrix(cc: str, label_prefix: str, run_wrap: bool) -> list[str]:
    is_win = sys.platform == "win32" or platform.system() == "Windows"
    is_linux = sys.platform.startswith("linux")
    sanitize = "none" if is_win else "asan_ubsan"
    src = str(CSRC_DIR / "test_sparse_sdf.c")
    benches: list[str] = []

    with tempfile.TemporaryDirectory(prefix="zc_w4_sdf_c11_") as td:
        tdp = Path(td)

        # A. Strict ISO C11 -O3 -Wpedantic -Werror -UNDEBUG
        bin_o3 = str(tdp / "test_sparse_sdf_o3")
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                "-Wvla", "-Wshadow", "-Wstrict-prototypes", "-UNDEBUG",
                f"-I{CSRC_DIR}", src, "-o", bin_o3,
            ],
            f"{label_prefix}:compile-O3",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([bin_o3], f"{label_prefix}:run-O3")
        assert "[ALL PASS] test_sparse_sdf.c verified 100%." in out_o3
        for line in out_o3.splitlines():
            if line.startswith("BENCH_W4|"):
                benches.append(line)

        # B. ASan + UBSan (disabled on win32 where sanitize="none")
        if sanitize != "none":
            bin_san = str(tdp / "test_sparse_sdf_san")
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g", "-DZC_SDF_FAST_SAN",
                    "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wvla",
                    "-Wshadow", "-Wstrict-prototypes", "-UNDEBUG",
                    f"-I{CSRC_DIR}", src, "-o", bin_san,
                ],
                f"{label_prefix}:compile-ASan+UBSan",
                require_empty_stderr=True,
            )
            run_checked([bin_san], f"{label_prefix}:run-ASan+UBSan")

        # C. Linux ELF --wrap=malloc,calloc,realloc,free runtime 0-heap abort trap
        if run_wrap and is_linux:
            wrap_flags = ["-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free"]
            trap_c = tdp / "w4_wrap_trap.c"
            trap_o = tdp / "w4_wrap_trap.o"
            trap_c.write_text(WRAP_TRAP_C, encoding="utf-8")
            run_checked(
                [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(trap_c), "-o", str(trap_o)],
                f"{label_prefix}:compile-wrap-trap",
                require_empty_stderr=True,
            )

            # Negative self-check: prove the trap genuinely aborts on malloc()!
            probe_c = tdp / "neg_probe.c"
            probe_bin = tdp / "neg_probe"
            probe_c.write_text(WRAP_NEG_PROBE_C, encoding="utf-8")
            run_checked(
                [cc, "-std=c11", "-O0", str(probe_c), str(trap_o), *wrap_flags, "-o", str(probe_bin)],
                f"{label_prefix}:compile-neg-probe",
            )
            rp = subprocess.run([str(probe_bin)], capture_output=True, text=True, check=False)
            assert rp.returncode != 0 and "forbidden malloc(" in rp.stderr, (
                f"Negative malloc probe did not abort! rc={rp.returncode} stderr={rp.stderr!r}"
            )

            bin_wrap = str(tdp / "test_sparse_sdf_wrap")
            run_checked(
                [
                    cc, "-std=c11", "-O2", "-DZC_SDF_FAST_SAN",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    f"-I{CSRC_DIR}", src, str(trap_o), *wrap_flags, "-o", bin_wrap,
                ],
                f"{label_prefix}:compile-wrap-malloc",
                require_empty_stderr=True,
            )
            run_checked([bin_wrap], f"{label_prefix}:run-wrap-malloc")

    return benches


def suite_5_c11_and_clang_matrix(cc: str) -> None:
    is_win = sys.platform == "win32" or platform.system() == "Windows"
    is_linux = sys.platform.startswith("linux")

    benches = _run_c_matrix(cc, Path(cc).name, run_wrap=True)
    assert len(benches) >= 5, f"Expected >= 5 BENCH_W4 rows, got {len(benches)}"

    print("\n=== Wave 4 Flagship 2 Benchmarks (-std=c11 -O3) ===")
    for b in benches:
        print(f"  {b}")

    clang = find_system_clang(cc)
    clang_note = ""
    if clang:
        _run_c_matrix(clang, "clang", run_wrap=False)
        clang_note = f" + system clang ({Path(clang).name})"

    print(
        f"[PASS] Suite 5 — test_sparse_sdf.c passed 100% ({Path(cc).name}: -O3"
        + (" + ASan/UBSan" if not is_win else " [sanitize=none on win32]")
        + (" + --wrap=malloc(0 heap)" if is_linux else "")
        + f"{clang_note})"
    )


def main() -> int:
    cc = find_cc()
    suite_1_lean4_cert()
    suite_2_static_audit()
    suite_3_exact_rational_oracle()
    suite_4_empty_tu_hygiene(cc)
    suite_5_c11_and_clang_matrix(cc)
    print("\n[ALL PASS] Wave 4 Flagship 2 (Dynamic 1-Lipschitz Sparse Brick Clipmap SDF) verified 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
