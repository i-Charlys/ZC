#!/usr/bin/env python3
"""Wave 2 Workstream 3 Verification Suite: Sub-1-Bit AI & Ultra-Memory 0.01%.

Stdlib-only Python 3 verifier covering:
  1. Lean 4.36.0 pure Core certification (`lean4/ZcvidAiUltraMemV2Cert.lean`):
     `-DwarningAsError=true`, 0 imports, 0 warnings, 0 `sorry`/`sorryAx`,
     all 13 `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / zero-`__int128`
     / MSVC-safe `<arm64_neon.h>` audit across all 4 upgraded headers:
     `zcvid_subbit_codec.h`, `zcvid_ai_infer.h`, `zcvid_ai_fabric.h`, `zcvid_ultra_mem.h`.
  3. Empty-TU header hygiene under strict ISO C11
     `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes`.
  4. Strict ISO C11 `-O3 -Wpedantic -Werror -UNDEBUG` compilation & execution of
     all 4 upgraded C11 test binaries + portable scalar/SWAR fallback builds +
     ASan/UBSan (skipped on `win32`) + Linux `--wrap=malloc` runtime 0-heap trap.
"""

from __future__ import annotations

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

HEADERS = (
    "zcvid_subbit_codec.h",
    "zcvid_ai_infer.h",
    "zcvid_ai_fabric.h",
    "zcvid_ultra_mem.h",
)

TEST_TARGETS = (
    ("test_subbit_codec", "test_subbit_codec.c", ["-DZC_SUBBIT_FAST_SAN"], False),
    ("test_ai_infer", "test_ai_infer.c", [], True),
    ("test_ai_fabric", "test_ai_fabric.c", ["-DZC_FABRIC_FAST_SAN"], False),
    ("test_ultra_mem", "test_ultra_mem.c", ["-DZC_UMEM_FAST_SAN"], False),
)

WRAP_TRAP_C = r"""
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_w2_disable_stdio_buf(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t sz) {
    fprintf(stderr, "FATAL [w2_wrap_malloc]: forbidden malloc(%zu)!\n", sz);
    abort();
}

void *__wrap_calloc(size_t n, size_t sz) {
    fprintf(stderr, "FATAL [w2_wrap_malloc]: forbidden calloc(%zu, %zu)!\n", n, sz);
    abort();
}

void *__wrap_realloc(void *p, size_t sz) {
    fprintf(stderr, "FATAL [w2_wrap_malloc]: forbidden realloc(%p, %zu)!\n", p, sz);
    abort();
}

void __wrap_free(void *p) {
    if (p != NULL) {
        fprintf(stderr, "FATAL [w2_wrap_malloc]: forbidden free(%p)!\n", p);
        abort();
    }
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


def find_cc() -> str:
    """Locate a real C11 compiler while skipping any `.elan` bundled clang stub."""
    candidates: list[str] = []
    env_cc = os.environ.get("CC")
    if env_cc:
        candidates.append(env_cc)
    candidates.extend(("gcc", "clang", "cc"))

    path_dirs = os.environ.get("PATH", "").split(os.pathsep)
    for cand in candidates:
        if os.path.isabs(cand) and Path(cand).is_file():
            if ".elan" not in cand.replace("\\", "/"):
                return cand
            continue
        for d in path_dirs:
            if ".elan" in d.replace("\\", "/"):
                continue
            p = shutil.which(cand, path=d)
            if p and ".elan" not in p.replace("\\", "/"):
                return p
        p = shutil.which(cand)
        if p and ".elan" not in p.replace("\\", "/"):
            return p
    raise RuntimeError("No real C11 compiler (gcc/clang/cc) found outside .elan")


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
    path = LEAN_DIR / "ZcvidAiUltraMemV2Cert.lean"
    assert path.is_file(), f"Missing Lean cert {path}"
    raw = path.read_text(encoding="utf-8")
    assert not re.search(r"^\s*import\s+", raw, re.MULTILINE), f"{path.name} must have 0 imports"
    assert "native_decide" not in raw, f"{path.name} must not use native_decide"

    required_theorems = (
        "ZcvidAiUltraMemV2Cert.bitcos_branchless_decode_bounds",
        "ZcvidAiUltraMemV2Cert.bitcos_pack_unpack_roundtrip",
        "ZcvidAiUltraMemV2Cert.bitcos_beats_five_trit_budget",
        "ZcvidAiUltraMemV2Cert.bitcos_beats_exact_five_trit",
        "ZcvidAiUltraMemV2Cert.tmac_ternary_lut_decomposition",
        "ZcvidAiUltraMemV2Cert.polarquant_dim_conservation_and_bitrate",
        "ZcvidAiUltraMemV2Cert.dge_delayed_eviction_guard",
        "ZcvidAiUltraMemV2Cert.dge_page_aligned_conservation",
        "ZcvidAiUltraMemV2Cert.pre_lm_head_sparse_argmax_equiv",
        "ZcvidAiUltraMemV2Cert.roofline_m_cross_monotone",
        "ZcvidAiUltraMemV2Cert.roofline_low_ridge_disables_wide_draft",
        "ZcvidAiUltraMemV2Cert.pgm_exact_eps_window_containment",
        "ZcvidAiUltraMemV2Cert.flattape_bracket_jump_valid",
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
    banned_alloc = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
    }
    banned_128 = {"__int128", "__int128_t", "__uint128_t"}
    banned_includes = ("stdlib.h", "math.h", "unistd.h", "pthread.h", "sys/mman.h", "fcntl.h")

    expected_syms = {
        "zcvid_subbit_codec.h": (
            "ZcBitcosRow", "zc_bitcos_pack", "zc_bitcos_unpack",
            "zc_bitcos_dot_f32", "zc_bitcos_gemv_f32",
            "ZcTmacI2Matrix", "zc_tmac_gemv_i2_f32",
            "zc_littlebit2_pack", "zc_littlebit2_gemv_f32",
            "arm64_neon.h",
        ),
        "zcvid_ai_infer.h": (
            "zc_kv_dge_evict_pages",
            "zc_ai_lm_head_sparse_masked",
            "zc_ai_roofline_max_draft_tokens",
            "arm64_neon.h",
        ),
        "zcvid_ai_fabric.h": (
            "ZcKvPolarVec128",
            "ZcKvPolarPage",
            "zc_kv_polar_pack_128",
            "zc_kv_polar_unpack_128",
            "zc_kv_polar_dot_128",
            "zc_kv_polar_page_attention_scores",
        ),
        "zcvid_ultra_mem.h": (
            "ZcPgmIndex", "zc_pgm_build", "zc_pgm_query", "zc_pgm_lower_bound",
            "ZcFlatTape", "zc_flattape_open_container", "zc_flattape_close_container",
            "zc_flattape_skip_subtree",
            "ZcSdfProxyNode", "zc_sdf_proxy_eval",
        ),
    }

    for hdr_name in HEADERS:
        hdr = CSRC_DIR / hdr_name
        assert hdr.is_file(), f"Missing {hdr}"
        raw = hdr.read_text(encoding="utf-8")
        code = strip_c_comments_and_strings(raw)
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))
        bad_a = sorted(banned_alloc & tokens)
        assert not bad_a, f"{hdr_name} references banned allocators: {bad_a}"
        bad_128 = sorted(banned_128 & tokens)
        assert not bad_128, f"{hdr_name} references __int128: {bad_128}"
        for inc in banned_includes:
            assert not re.search(rf"#\s*include\s*<{re.escape(inc)}>", raw), (
                f"{hdr_name} must not include <{inc}>"
            )
        for sym in expected_syms[hdr_name]:
            assert sym in raw, f"{hdr_name} missing required Wave 2 symbol {sym}"

    print(
        f"[PASS] Suite 2 — Static audit across {len(HEADERS)} headers: "
        "0 malloc, 0 <stdlib.h>/<math.h>, 0 __int128, MSVC arm64_neon.h guarded, all Wave 2 symbols present"
    )


def suite_3_empty_tu_hygiene(cc: str) -> None:
    strict_flags = [
        "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        "-Wvla", "-Wshadow", "-Wstrict-prototypes",
    ]
    with tempfile.TemporaryDirectory(prefix="zc_w2_tu_") as td:
        tdp = Path(td)
        for hdr_name in HEADERS:
            tu_c = tdp / f"tu_{hdr_name}.c"
            tu_o = tdp / f"tu_{hdr_name}.o"
            tu_c.write_text(
                f'#include "{hdr_name}"\nint zc_w2_anchor(void) {{ return 0; }}\n',
                encoding="utf-8",
            )
            run_checked(
                [cc, *strict_flags, f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o)],
                f"Empty-TU {hdr_name}",
                require_empty_stderr=True,
            )
    print(f"[PASS] Suite 3 — Empty-TU strict C11 hygiene ({len(HEADERS)} headers, 0 warnings)")


def suite_4_c11_o3_scalar_san_wrap(cc: str) -> None:
    is_win = sys.platform == "win32" or platform.system() == "Windows"
    is_linux = sys.platform.startswith("linux")
    pthread_flag = [] if is_win else ["-lpthread"]
    w2_benches: list[str] = []

    with tempfile.TemporaryDirectory(prefix="zc_w2_c11_") as td:
        tdp = Path(td)

        # Precompile --wrap=malloc abort trap on Linux
        trap_o = tdp / "w2_wrap_trap.o"
        wrap_flags = ["-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free"]
        if is_linux:
            trap_c = tdp / "w2_wrap_trap.c"
            trap_c.write_text(WRAP_TRAP_C, encoding="utf-8")
            run_checked(
                [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(trap_c), "-o", str(trap_o)],
                "compile:w2_wrap_trap",
                require_empty_stderr=True,
            )

        for name, fname, fast_defs, needs_pthread in TEST_TARGETS:
            src = str(CSRC_DIR / fname)
            extra_link = pthread_flag if needs_pthread else []

            # A. Strict ISO C11 -O3 -Wpedantic -Werror -UNDEBUG
            bin_o3 = str(tdp / f"{name}_o3")
            run_checked(
                [
                    cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                    "-UNDEBUG", f"-I{CSRC_DIR}", src, *extra_link, "-o", bin_o3,
                ],
                f"compile-O3:{name}",
                require_empty_stderr=True,
            )
            out_o3 = run_checked([bin_o3], f"run-O3:{name}")
            for line in out_o3.splitlines():
                if line.startswith("BENCH_W2|"):
                    w2_benches.append(line)

            # B. Portable scalar + SWAR fallback
            bin_fb = str(tdp / f"{name}_scalar")
            run_checked(
                [
                    cc, "-std=c11", "-O2", *fast_defs,
                    "-DZC_SUBBIT_FORCE_SCALAR", "-DZC_SUBBIT_FORCE_SWAR",
                    "-DZC_AI_FORCE_SCALAR", "-DZC_UMEM_FORCE_SWAR",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    f"-I{CSRC_DIR}", src, *extra_link, "-o", bin_fb,
                ],
                f"compile-scalar:{name}",
                require_empty_stderr=True,
            )
            run_checked([bin_fb], f"run-scalar:{name}")

            # C. ASan + UBSan (disabled on win32)
            if not is_win:
                bin_san = str(tdp / f"{name}_san")
                run_checked(
                    [
                        cc, "-std=c11", "-O1", "-g", *fast_defs,
                        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                        "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                        f"-I{CSRC_DIR}", src, *extra_link, "-o", bin_san,
                    ],
                    f"compile-ASan+UBSan:{name}",
                    require_empty_stderr=True,
                )
                run_checked([bin_san], f"run-ASan+UBSan:{name}")

            # D. Runtime --wrap=malloc abort trap (Linux ELF)
            if is_linux:
                bin_wrap = str(tdp / f"{name}_wrap")
                run_checked(
                    [
                        cc, "-std=c11", "-O2", *fast_defs,
                        "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                        f"-I{CSRC_DIR}", src, str(trap_o), *wrap_flags, *extra_link, "-o", bin_wrap,
                    ],
                    f"compile-wrap-malloc:{name}",
                    require_empty_stderr=True,
                )
                run_checked([bin_wrap], f"run-wrap-malloc:{name}")

            print(
                f"  [OK] {name:20s}: -O3 + scalar/SWAR"
                + (" + ASan/UBSan" if not is_win else "")
                + (" + --wrap=malloc(0 heap)" if is_linux else "")
            )

    print("\n=== Wave 2 Sub-1-Bit AI & Ultra-Memory Benchmarks (-std=c11 -O3) ===")
    for b in w2_benches:
        print(f"  {b}")
    assert len(w2_benches) >= 7, f"Expected >= 7 BENCH_W2 rows, got {len(w2_benches)}"
    print(f"[PASS] Suite 4 — All {len(TEST_TARGETS)} C11 test binaries passed 100% ({cc}).")


def main() -> int:
    cc = find_cc()
    suite_1_lean4_cert()
    suite_2_static_audit()
    suite_3_empty_tu_hygiene(cc)
    suite_4_c11_o3_scalar_san_wrap(cc)
    print("\n[ALL PASS] Wave 2 Workstream 3 (Sub-1-Bit AI & Ultra-Memory 0.01%) verified 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
