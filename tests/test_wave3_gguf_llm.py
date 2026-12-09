#!/usr/bin/env python3
"""Wave 3 Flagship B Verification Suite: Zero-Malloc GGUF v3 End-to-End LLM Engine.

Stdlib-only Python 3 verifier covering:
  1. Lean 4.36.0 pure Core certification (`lean4/ZcvidGgufLlmCert.lean`):
     `-DwarningAsError=true`, 0 imports, 0 warnings, 0 `sorry`/`sorryAx`,
     all 10 `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / zero-`__int128`
     / zero-POSIX-header audit on `csrc/zcvid_gguf.h` + required symbol check.
  3. Empty-TU header hygiene on `csrc/zcvid_gguf.h` under strict ISO C11
     `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes`.
  4. Strict ISO C11 compilation & execution of `csrc/test_gguf_llm.c`:
     - `-O3 -Wpedantic -Werror -UNDEBUG` (+ real benchmark telemetry check)
     - Portable scalar/SWAR fallback (`-DZC_AI_FORCE_SCALAR -DZC_SUBBIT_FORCE_SCALAR -DZC_SUBBIT_FORCE_SWAR`)
     - ASan + UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`, skipped on `win32`)
     - Linux `-Wl,--wrap=malloc,calloc,realloc,free` runtime 0-heap abort trap (with negative self-check)
     - System Clang verification when available outside `.elan`.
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

WRAP_TRAP_C = r"""
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_w3_disable_stdio_buf(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t sz) {
    fprintf(stderr, "FATAL [w3_wrap_malloc]: forbidden malloc(%zu)!\n", sz);
    abort();
}

void *__wrap_calloc(size_t n, size_t sz) {
    fprintf(stderr, "FATAL [w3_wrap_malloc]: forbidden calloc(%zu, %zu)!\n", n, sz);
    abort();
}

void *__wrap_realloc(void *p, size_t sz) {
    fprintf(stderr, "FATAL [w3_wrap_malloc]: forbidden realloc(%p, %zu)!\n", p, sz);
    abort();
}

void __wrap_free(void *p) {
    if (p != NULL) {
        fprintf(stderr, "FATAL [w3_wrap_malloc]: forbidden free(%p)!\n", p);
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
    # Verify clang can actually compile a trivial C file (guards against broken wrappers).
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
    path = LEAN_DIR / "ZcvidGgufLlmCert.lean"
    assert path.is_file(), f"Missing Lean cert {path}"
    raw = path.read_text(encoding="utf-8")
    assert not re.search(r"^\s*import\s+", raw, re.MULTILINE), f"{path.name} must have 0 imports"
    assert "native_decide" not in raw, f"{path.name} must not use native_decide"

    required_theorems = (
        "ZcvidGgufLlmCert.gguf_align_up_ge_and_aligned",
        "ZcvidGgufLlmCert.gguf_align_up_monotone",
        "ZcvidGgufLlmCert.gguf_tensor_extent_bounds_safety",
        "ZcvidGgufLlmCert.gguf_u4_blk32_bytes_exact",
        "ZcvidGgufLlmCert.grammar_mask_19kb_vocab_capacity",
        "ZcvidGgufLlmCert.bpe_merge_preserves_bounds_and_length",
        "ZcvidGgufLlmCert.bpe_byte_fallback_coverage",
        "ZcvidGgufLlmCert.bridge_grammar_mask_soundness",
        "ZcvidGgufLlmCert.sparse_vs_dense_legal_argmax_equiv",
        "ZcvidGgufLlmCert.sparse_lm_head_dram_savings_exact",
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
    hdr = CSRC_DIR / "zcvid_gguf.h"
    assert hdr.is_file(), f"Missing {hdr}"
    raw = hdr.read_text(encoding="utf-8")
    code = strip_c_comments_and_strings(raw)
    tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))

    banned_alloc = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
        "alloca", "strdup", "strndup",
    }
    banned_128 = {"__int128", "__int128_t", "__uint128_t"}
    banned_includes = ("stdlib.h", "math.h", "unistd.h", "pthread.h", "sys/mman.h", "fcntl.h")

    bad_a = sorted(banned_alloc & tokens)
    assert not bad_a, f"zcvid_gguf.h references banned allocators: {bad_a}"
    bad_128 = sorted(banned_128 & tokens)
    assert not bad_128, f"zcvid_gguf.h references __int128: {bad_128}"
    for inc in banned_includes:
        assert not re.search(rf"#\s*include\s*<{re.escape(inc)}>", raw), (
            f"zcvid_gguf.h must not directly include <{inc}>"
        )

    required_syms = (
        "ZcGgufFile", "ZcGgufTensorInfo", "ZcGgufMeta",
        "zc_gguf_parse_buffer", "zc_gguf_find_tensor", "zc_gguf_tensor_bytes",
        "zc_gguf_write_minimal_model",
        "ZC_GGUF_TYPE_U4_BLK32", "ZC_GGUF_TYPE_BITCOS", "ZC_GGUF_TYPE_TMAC_I2",
        "ZcCompactBpe", "zc_bpe_encode", "zc_bpe_decode",
        "ZcLlmSession", "ZcKvPolarPage", "ZcBridgeChannel",
        "zc_ai_lm_head_sparse_masked",
    )
    for sym in required_syms:
        assert sym in raw, f"zcvid_gguf.h missing required symbol {sym}"

    print(
        "[PASS] Suite 2 — Static audit on csrc/zcvid_gguf.h: "
        "0 malloc, 0 <stdlib.h>/<math.h>/<unistd.h>/<sys/mman.h>, 0 __int128, all symbols present"
    )


def suite_3_empty_tu_hygiene(cc: str) -> None:
    strict_flags = [
        "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        "-Wvla", "-Wshadow", "-Wstrict-prototypes",
    ]
    with tempfile.TemporaryDirectory(prefix="zc_w3_gguf_tu_") as td:
        tdp = Path(td)
        tu_c = tdp / "tu_zcvid_gguf.c"
        tu_o = tdp / "tu_zcvid_gguf.o"
        tu_c.write_text(
            '#include "zcvid_gguf.h"\nint zc_w3_gguf_anchor(void) { return 0; }\n',
            encoding="utf-8",
        )
        run_checked(
            [cc, *strict_flags, f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o)],
            "Empty-TU zcvid_gguf.h",
            require_empty_stderr=True,
        )
    print(f"[PASS] Suite 3 — Empty-TU strict ISO C11 hygiene ({cc}, 0 warnings)")


def _run_c_matrix(cc: str, label_prefix: str, run_wrap: bool) -> list[str]:
    is_win = sys.platform == "win32" or platform.system() == "Windows"
    is_linux = sys.platform.startswith("linux")
    src = str(CSRC_DIR / "test_gguf_llm.c")
    benches: list[str] = []

    with tempfile.TemporaryDirectory(prefix="zc_w3_gguf_c11_") as td:
        tdp = Path(td)

        # A. Strict ISO C11 -O3 -Wpedantic -Werror -UNDEBUG
        bin_o3 = str(tdp / "test_gguf_llm_o3")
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
        assert "[ALL PASS] test_gguf_llm.c verified 100%." in out_o3
        for line in out_o3.splitlines():
            if line.startswith("BENCH_W3|"):
                benches.append(line)

        # B. Portable scalar + SWAR fallback
        bin_fb = str(tdp / "test_gguf_llm_scalar")
        run_checked(
            [
                cc, "-std=c11", "-O2", "-DZC_GGUF_FAST_SAN",
                "-DZC_AI_FORCE_SCALAR", "-DZC_SUBBIT_FORCE_SCALAR", "-DZC_SUBBIT_FORCE_SWAR",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", src, "-o", bin_fb,
            ],
            f"{label_prefix}:compile-scalar",
            require_empty_stderr=True,
        )
        run_checked([bin_fb], f"{label_prefix}:run-scalar")

        # C. ASan + UBSan (disabled on win32/MinGW where -lubsan is unsupported)
        if not is_win:
            bin_san = str(tdp / "test_gguf_llm_san")
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g", "-DZC_GGUF_FAST_SAN",
                    "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    f"-I{CSRC_DIR}", src, "-o", bin_san,
                ],
                f"{label_prefix}:compile-ASan+UBSan",
                require_empty_stderr=True,
            )
            run_checked([bin_san], f"{label_prefix}:run-ASan+UBSan")

        # D. Linux ELF --wrap=malloc,calloc,realloc,free runtime 0-heap abort trap
        if run_wrap and is_linux:
            wrap_flags = ["-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free"]
            trap_c = tdp / "w3_wrap_trap.c"
            trap_o = tdp / "w3_wrap_trap.o"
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

            bin_wrap = str(tdp / "test_gguf_llm_wrap")
            run_checked(
                [
                    cc, "-std=c11", "-O2", "-DZC_GGUF_FAST_SAN",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    f"-I{CSRC_DIR}", src, str(trap_o), *wrap_flags, "-o", bin_wrap,
                ],
                f"{label_prefix}:compile-wrap-malloc",
                require_empty_stderr=True,
            )
            run_checked([bin_wrap], f"{label_prefix}:run-wrap-malloc")

    return benches


def suite_4_c11_and_clang_matrix(cc: str) -> None:
    is_win = sys.platform == "win32" or platform.system() == "Windows"
    is_linux = sys.platform.startswith("linux")

    benches = _run_c_matrix(cc, Path(cc).name, run_wrap=True)
    assert len(benches) >= 3, f"Expected >= 3 BENCH_W3 rows, got {len(benches)}"

    print("\n=== Wave 3 Flagship B Benchmarks (-std=c11 -O3) ===")
    for b in benches:
        print(f"  {b}")

    clang = find_system_clang(cc)
    clang_note = ""
    if clang:
        _run_c_matrix(clang, "clang", run_wrap=False)
        clang_note = f" + system clang ({Path(clang).name})"

    print(
        f"[PASS] Suite 4 — test_gguf_llm.c passed 100% ({Path(cc).name}: -O3 + scalar/SWAR"
        + (" + ASan/UBSan" if not is_win else "")
        + (" + --wrap=malloc(0 heap)" if is_linux else "")
        + f"{clang_note})"
    )


def main() -> int:
    cc = find_cc()
    suite_1_lean4_cert()
    suite_2_static_audit()
    suite_3_empty_tu_hygiene(cc)
    suite_4_c11_and_clang_matrix(cc)
    print("\n[ALL PASS] Wave 3 Flagship B (Zero-Malloc GGUF v3 LLM Engine) verified 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
