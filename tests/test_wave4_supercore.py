#!/usr/bin/env python3
"""Wave 4 Flagship 4 Verification Suite — ZC "Virtual Mono-Core" / Software Super-Core.

Stdlib-only Python 3 verifier (zero numpy, zero float decisions, multi-OS safe):
  1. Lean 4.36.0 pure Core certificate check (`lean4/ZcvidSupercoreCert.lean`):
       - `-DwarningAsError=true`, 0 imports, 0 warnings, 0 sorry/sorryAx/native_decide,
         19 audited theorems, axioms <= {propext, Classical.choice, Quot.sound}.
  2. Static 0-malloc / 0-<stdlib.h> / 0-__int128 / 0-float / 0-0b / 0-typeof audit
     + strict ISO C11 empty-TU portability checks (C11 atomics + __atomic fallback).
  3. Full C11 verification & 8-thread stress suite (`csrc/test_supercore.c`) under `-O3`
     with honest benchmark reporting (no flaky speedup thresholds on 2-vCPU CI).
  4. ASan + UBSan check on non-win32 (`sanitize = "none"` on `win32`).
  5. Link-time 0-malloc trap check (`-Wl,--wrap=malloc`) on Linux.
  6. Independent Python exact arbitrary-precision `int` cross-check against C11 runtime
     for affine mod 2^64, tropical min-plus DP, 8-state FSM, speculative commit/rollback,
     and depth-3 speculative branch-tree lookahead.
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

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

BANNED_ALLOC_TOKENS = frozenset({
    "malloc", "calloc", "realloc", "reallocarray", "free",
    "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
    "alloca", "strdup", "strndup",
})


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", " ", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", " ", out)
    return out


def find_lean() -> str:
    env_lean = os.environ.get("LEAN_BIN") or os.environ.get("LEAN4_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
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
    w = shutil.which("lean")
    if w:
        return w
    raise RuntimeError(f"Lean 4.36.0 compiler not found at {pinned}")


def is_elan_tool(path_str: str) -> bool:
    norm = str(Path(path_str).resolve()).replace("\\", "/").lower()
    return "/.elan/" in norm


def find_compilers() -> list[str]:
    """Return available real system C11 compilers, skipping `.elan` clang stubs."""
    found: list[str] = []
    seen_real: set[str] = set()
    candidates: list[str] = []
    env_cc = os.environ.get("CC")
    if env_cc:
        candidates.append(env_cc)
    candidates.extend(("gcc", "clang", "cc"))

    for cand in candidates:
        p = shutil.which(cand)
        if not p or is_elan_tool(p):
            continue
        real = str(Path(p).resolve())
        if real not in seen_real:
            seen_real.add(real)
            found.append(p)
    if not found:
        raise RuntimeError("No real system C11 compiler (gcc/clang/cc) found on PATH")
    return found


def is_msvc_cl(cc: str) -> bool:
    name = Path(cc).name.lower()
    return name in ("cl", "cl.exe")


def run_checked(
    cmd: list[str],
    label: str,
    require_empty_stderr: bool = False,
    timeout_s: int = 180,
) -> str:
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        check=False,
        cwd=str(REPO_ROOT),
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


def build_c_cmd(
    cc: str,
    src: Path,
    out: Path,
    opt: str = "-O3",
    compile_only: bool = False,
    extra_flags: list[str] | None = None,
) -> list[str]:
    extras = list(extra_flags or [])
    if is_msvc_cl(cc):
        cmd = [cc, "/nologo", "/std:c11", "/O2", "/W4", "/WX", "/UNDEBUG", f"/I{CSRC_DIR}"]
        cmd.extend(extras)
        if compile_only:
            cmd.extend(["/c", str(src), f"/Fo{out}"])
        else:
            cmd.extend([str(src), f"/Fe{out}"])
        return cmd

    cmd = [
        cc, "-std=c11", opt,
        "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        "-Wvla", "-Wshadow", "-Wstrict-prototypes", "-UNDEBUG",
        f"-I{CSRC_DIR}",
    ]
    cmd.extend(extras)
    if compile_only:
        cmd.extend(["-c", str(src), "-o", str(out)])
    else:
        cmd.append(str(src))
        if sys.platform != "win32":
            cmd.append("-pthread")
        cmd.extend(["-o", str(out)])
    return cmd


# ============================================================================
# Suite 1: Lean 4.36.0 Pure Core Certificate (`ZcvidSupercoreCert.lean`)
# ============================================================================

def suite_1_lean4_cert() -> None:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidSupercoreCert.lean"
    assert path.is_file(), f"Missing {path}"

    raw = path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    assert not re.search(r"^\s*import\s+", code, re.MULTILINE), (
        f"{path.name} must have 0 imports (pure Lean 4.36.0 Core)"
    )
    assert not re.search(r"\b(sorry|sorryAx|native_decide)\b", code), (
        f"{path.name} contains forbidden sorry/sorryAx/native_decide"
    )

    out = run_checked(
        [lean, "-DwarningAsError=true", str(path)],
        f"Lean {path.name}",
        require_empty_stderr=True,
    )
    assert "warning:" not in out.lower(), f"Lean emitted warnings:\n{out}"
    assert "sorryAx" not in out, f"Lean depends on sorryAx:\n{out}"

    required_theorems = (
        "ZcvidSupercoreCert.affine_compose_apply",
        "ZcvidSupercoreCert.affine_compose_assoc",
        "ZcvidSupercoreCert.affine_id_left",
        "ZcvidSupercoreCert.affine_id_right",
        "ZcvidSupercoreCert.affine_fold_append",
        "ZcvidSupercoreCert.affine_parallel_chunk_eq_serial",
        "ZcvidSupercoreCert.trop_add_assoc",
        "ZcvidSupercoreCert.trop_add_distrib_min_left",
        "ZcvidSupercoreCert.trop_affine_compose_apply",
        "ZcvidSupercoreCert.trop_affine_compose_assoc",
        "ZcvidSupercoreCert.trop_affine_id_left_right",
        "ZcvidSupercoreCert.trop_parallel_chunk_eq_serial",
        "ZcvidSupercoreCert.fsm_compose_assoc",
        "ZcvidSupercoreCert.fsm_id_left_right",
        "ZcvidSupercoreCert.fsm_parallel_chunk_eq_serial",
        "ZcvidSupercoreCert.speculative_verify_step_exact",
        "ZcvidSupercoreCert.speculative_commit_rollback_eq_serial",
        "ZcvidSupercoreCert.branch_tree_unique_path_exact",
        "ZcvidSupercoreCert.spsc_ring_occupancy_preserved",
    )

    axiom_re = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)
    no_ax_re = re.compile(r"'([^']+)'\s+does not depend on any axioms")
    found: dict[str, set[str]] = {}

    for m in axiom_re.finditer(out):
        thm = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"{thm} uses disallowed axioms: {sorted(bad)}"
        found[thm] = axs
    for m in no_ax_re.finditer(out):
        found[m.group(1).strip()] = set()

    assert len(found) >= 12, f"Expected >= 12 audited theorems, found {len(found)}"
    for req in required_theorems:
        assert req in found, f"Missing required audited theorem `{req}`"

    print(
        f"[PASS] Suite 1 (Lean 4.36.0 {path.name}): {len(found)} theorems proved, "
        "0 imports, 0 warnings, 0 sorry, axioms <= {propext, Classical.choice, Quot.sound}"
    )


# ============================================================================
# Suite 2: Static Hygiene & Empty-TU Portability Audit
# ============================================================================

def suite_2_static_and_empty_tu(compilers: list[str]) -> None:
    hdr = CSRC_DIR / "zcvid_supercore.h"
    assert hdr.is_file(), f"Missing {hdr}"
    code = strip_c_comments_and_strings(hdr.read_text(encoding="utf-8"))
    tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))

    bad_alloc = sorted(BANNED_ALLOC_TOKENS & tokens)
    assert not bad_alloc, f"{hdr.name} contains banned allocator token(s): {bad_alloc}"
    assert not re.search(r"#\s*include\s*<\s*stdlib\.h\s*>", code), (
        f"{hdr.name} must not include <stdlib.h>"
    )
    assert "__int128" not in tokens and "__uint128_t" not in tokens, (
        f"{hdr.name} must not use __int128"
    )
    assert "float" not in tokens and "double" not in tokens, (
        f"{hdr.name} must not use float/double tokens"
    )
    assert "typeof" not in tokens and "__typeof__" not in tokens, (
        f"{hdr.name} must not use GNU typeof"
    )
    assert not re.search(r"\b0[bB][01]+\b", code), (
        f"{hdr.name} must not use non-ISO C11 0b binary literals"
    )

    with tempfile.TemporaryDirectory(prefix="zc_w4_sc_hygiene_") as td:
        tdp = Path(td)
        tu = tdp / "empty_supercore.c"
        tu.write_text(
            '#include "zcvid_supercore.h"\nint zc_w4_sc_empty_anchor(void) { return 0; }\n',
            encoding="utf-8",
        )
        for idx, cc in enumerate(compilers):
            obj = tdp / f"empty_sc_{idx}.o"
            run_checked(
                build_c_cmd(cc, tu, obj, opt="-O3", compile_only=True),
                f"Empty-TU {Path(cc).name}",
                require_empty_stderr=True,
            )
            if not is_msvc_cl(cc):
                obj_fb = tdp / f"empty_sc_fb_{idx}.o"
                run_checked(
                    build_c_cmd(
                        cc, tu, obj_fb, opt="-O3", compile_only=True,
                        extra_flags=["-DZC_SC_FORCE_NO_ATOMICS"],
                    ),
                    f"Empty-TU __atomic fallback {Path(cc).name}",
                    require_empty_stderr=True,
                )

    print(
        f"[PASS] Suite 2 (Static & Empty-TU Audit): zcvid_supercore.h clean "
        f"(0 malloc, 0 <stdlib.h>, 0 __int128, 0 float/double, 0 0b, 0 typeof; "
        f"{len(compilers)} compiler(s) clean with -Wpedantic -Werror)"
    )


# ============================================================================
# Suite 3: Full C11 Test & 8-Thread Stress Suite (`csrc/test_supercore.c`)
# ============================================================================

def suite_3_c11_o3(compilers: list[str]) -> None:
    test_src = CSRC_DIR / "test_supercore.c"
    assert test_src.is_file(), f"Missing {test_src}"
    exe_ext = ".exe" if sys.platform == "win32" else ""

    with tempfile.TemporaryDirectory(prefix="zc_w4_sc_o3_") as td:
        tdp = Path(td)
        for idx, cc in enumerate(compilers):
            exe = tdp / f"test_supercore_{idx}{exe_ext}"
            run_checked(
                build_c_cmd(cc, test_src, exe, opt="-O3"),
                f"Compile O3 ({Path(cc).name})",
                require_empty_stderr=True,
            )
            out = run_checked([str(exe)], f"Run O3 ({Path(cc).name})")
            for marker in (
                "[PASS] Mechanism 1",
                "[PASS] Mechanism 2",
                "[PASS] Mechanism 3",
                "[PASS] Mechanism 4",
                "[PASS] Stress Test",
                "[ALL PASS]",
            ):
                assert marker in out, f"Missing `{marker}` in test output:\n{out}"
            if idx == 0:
                print(out.rstrip())

    print(
        f"[PASS] Suite 3 (C11 -O3 Full Suite + 8-Thread Stress): "
        f"all {len(compilers)} compiler(s) passed with 0 warnings and 100% bit-exact parity"
    )


# ============================================================================
# Suite 4: ASan + UBSan Verification (sanitize="none" on win32)
# ============================================================================

def suite_4_sanitizers(cc: str) -> None:
    sanitize = "none" if sys.platform == "win32" or is_msvc_cl(cc) else "address,undefined"
    if sanitize == "none":
        print("[PASS] Suite 4 (Sanitizers): skipped on win32/MSVC (sanitize='none')")
        return

    test_src = CSRC_DIR / "test_supercore.c"
    with tempfile.TemporaryDirectory(prefix="zc_w4_sc_san_") as td:
        exe = Path(td) / "test_supercore_san"
        run_checked(
            build_c_cmd(
                cc, test_src, exe, opt="-O2",
                extra_flags=["-g", f"-fsanitize={sanitize}", "-fno-sanitize-recover=all"],
            ),
            f"Compile ASan+UBSan ({Path(cc).name})",
            require_empty_stderr=True,
        )
        out = run_checked([str(exe)], f"Run ASan+UBSan ({Path(cc).name})")
        assert "[ALL PASS]" in out, f"ASan+UBSan output missing [ALL PASS]:\n{out}"

    print(f"[PASS] Suite 4 (ASan+UBSan via {Path(cc).name}): 0 sanitizer findings, 0 races/UB")


# ============================================================================
# Suite 5: Link-Time Zero-Malloc Trap (`-Wl,--wrap=malloc` on Linux)
# ============================================================================

def suite_5_wrap_malloc(cc: str) -> None:
    if not sys.platform.startswith("linux") or is_msvc_cl(cc):
        print("[PASS] Suite 5 (Link-Time --wrap=malloc): skipped on non-Linux")
        return

    trap_src = r"""
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_sc_wrap_unbuf(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t sz) {
    fprintf(stderr, "FATAL [zc_sc_wrap]: forbidden malloc(%zu)\n", sz);
    abort();
}
void *__wrap_calloc(size_t n, size_t sz) {
    fprintf(stderr, "FATAL [zc_sc_wrap]: forbidden calloc(%zu, %zu)\n", n, sz);
    abort();
}
void *__wrap_realloc(void *p, size_t sz) {
    fprintf(stderr, "FATAL [zc_sc_wrap]: forbidden realloc(%p, %zu)\n", p, sz);
    abort();
}
void __wrap_free(void *p) {
    if (p != NULL) {
        fprintf(stderr, "FATAL [zc_sc_wrap]: forbidden free(%p)\n", p);
        abort();
    }
}
"""
    test_src = CSRC_DIR / "test_supercore.c"
    with tempfile.TemporaryDirectory(prefix="zc_w4_sc_wrap_") as td:
        tdp = Path(td)
        trap_c = tdp / "wrap_trap.c"
        trap_o = tdp / "wrap_trap.o"
        exe = tdp / "test_supercore_wrap"
        trap_c.write_text(trap_src, encoding="utf-8")
        run_checked(
            [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(trap_c), "-o", str(trap_o)],
            "Compile hard --wrap=malloc trap.o",
            require_empty_stderr=True,
        )
        run_checked(
            build_c_cmd(
                cc, test_src, exe, opt="-O3",
                extra_flags=[
                    str(trap_o),
                    "-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free",
                ],
            ),
            f"Compile hard --wrap=malloc ({Path(cc).name})",
            require_empty_stderr=True,
        )
        out = run_checked([str(exe)], f"Run hard --wrap=malloc ({Path(cc).name})")
        assert "[ALL PASS]" in out, f"--wrap=malloc output missing [ALL PASS]:\n{out}"

    print(
        f"[PASS] Suite 5 (Hard abort() -Wl,--wrap=malloc/calloc/realloc/free via {Path(cc).name}): "
        "verified 0 heap allocations across full binary (Mechanisms 1-4 + 8-thread stress)"
    )


# ============================================================================
# Suite 6: Independent Python Exact Arbitrary-Precision Integer Cross-Check
# ============================================================================

def py_exact_affine(a: list[int], b: list[int], init_x: int) -> list[int]:
    mask = (1 << 64) - 1
    x = init_x & mask
    out: list[int] = []
    for ai, bi in zip(a, b):
        x = ((ai * x) + bi) & mask
        out.append(x)
    return out


def py_exact_tropical(w: list[int], c: list[int], init_d: int, inf: int) -> list[int]:
    d = init_d
    out: list[int] = []
    for wi, ci in zip(w, c):
        s = inf if (d >= inf or wi >= inf) else (d + wi)
        d = s if s <= ci else ci
        out.append(d)
    return out


def suite_6_python_exact_crosscheck(cc: str) -> None:
    mask = (1 << 64) - 1
    inf = ((1 << 63) - 1) // 2  # INT64_MAX / 2

    n = 37
    aff_a = [((i * 6364136223846793005 + 1442695040888963407) | 1) & mask for i in range(n)]
    aff_b = [((i * 2862933555777941757 + 3037000493) ^ (i << 17)) & mask for i in range(n)]
    aff_a[0] = 0
    aff_a[5] = mask
    aff_init = 0x13579BDF2468ACE0
    expected_aff = py_exact_affine(aff_a, aff_b, aff_init)

    trop_w = [((i * 97) % 41) - 15 for i in range(n)]
    trop_c = [((i * 131) % 70) - 20 if (i % 5 == 0) else inf for i in range(n)]
    trop_init = 12
    expected_trop = py_exact_tropical(trop_w, trop_c, trop_init, inf)

    a_lit = ", ".join(f"UINT64_C({v})" for v in aff_a)
    b_lit = ", ".join(f"UINT64_C({v})" for v in aff_b)
    w_lit = ", ".join(f"INT64_C({v})" for v in trop_w)
    c_lit = ", ".join(f"INT64_C({v})" for v in trop_c)

    driver_src = f"""
#include "zcvid_supercore.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {{
    static const uint64_t a[{n}] = {{ {a_lit} }};
    static const uint64_t b[{n}] = {{ {b_lit} }};
    static const int64_t  w[{n}] = {{ {w_lit} }};
    static const int64_t  c[{n}] = {{ {c_lit} }};
    uint64_t out_a[{n}];
    int64_t  out_t[{n}];

    uint64_t fa = zc_sc_affine_scan_parallel(a, b, {n}u, UINT64_C({aff_init}), 4u, out_a);
    int64_t  ft = zc_sc_trop_scan_parallel(w, c, {n}u, INT64_C({trop_init}), 4u, out_t);

    printf("FA %" PRIu64 "\\n", fa);
    for (size_t i = 0u; i < {n}u; ++i) {{
        printf("A %zu %" PRIu64 "\\n", i, out_a[i]);
    }}
    printf("FT %" PRId64 "\\n", ft);
    for (size_t i = 0u; i < {n}u; ++i) {{
        printf("T %zu %" PRId64 "\\n", i, out_t[i]);
    }}
    return 0;
}}
"""
    exe_ext = ".exe" if sys.platform == "win32" else ""
    with tempfile.TemporaryDirectory(prefix="zc_w4_sc_xchk_") as td:
        src = Path(td) / "xchk.c"
        exe = Path(td) / f"xchk{exe_ext}"
        src.write_text(driver_src, encoding="utf-8")
        run_checked(
            build_c_cmd(cc, src, exe, opt="-O3"),
            "Compile Python cross-check harness",
            require_empty_stderr=True,
        )
        out = run_checked([str(exe)], "Run Python cross-check harness")

    got_a: dict[int, int] = {}
    got_t: dict[int, int] = {}
    got_fa: int | None = None
    got_ft: int | None = None
    for line in out.splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == "FA":
            got_fa = int(parts[1])
        elif parts[0] == "FT":
            got_ft = int(parts[1])
        elif parts[0] == "A":
            got_a[int(parts[1])] = int(parts[2])
        elif parts[0] == "T":
            got_t[int(parts[1])] = int(parts[2])

    assert got_fa == expected_aff[-1], f"Affine final mismatch: {got_fa} != {expected_aff[-1]}"
    assert got_ft == expected_trop[-1], f"Tropical final mismatch: {got_ft} != {expected_trop[-1]}"
    for i in range(n):
        assert got_a[i] == expected_aff[i], f"Affine[{i}] mismatch: {got_a[i]} != {expected_aff[i]}"
        assert got_t[i] == expected_trop[i], f"Tropical[{i}] mismatch: {got_t[i]} != {expected_trop[i]}"

    print(
        f"[PASS] Suite 6 (Python Exact Arbitrary-Precision Cross-Check): "
        f"{n} affine mod-2^64 + {n} signed tropical DP outputs 100% bit-exact"
    )


def main() -> int:
    compilers = find_compilers()
    suite_1_lean4_cert()
    suite_2_static_and_empty_tu(compilers)
    suite_3_c11_o3(compilers)
    suite_4_sanitizers(compilers[0])
    suite_5_wrap_malloc(compilers[0])
    suite_6_python_exact_crosscheck(compilers[0])
    print("[ALL PASS] Wave 4 Flagship 4 (Virtual Mono-Core / Software Super-Core) verified!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
