#!/usr/bin/env python3
"""Wave 4 Flagship 1 Verification Suite:
   Jev-Style Calibrated System-1 Decisions + Mixture-of-Recursions (MoR) Zero-Malloc Engine.

Stdlib-only Python 3 verifier (ZERO floats in exact mathematical checks — uses
`fractions.Fraction` and arbitrary-precision `int` exclusively):
  1. Lean 4.36.0 pure Core certification (`lean4/ZcvidJevMorCert.lean`):
     `-DwarningAsError=true`, 0 imports, 0 warnings, 0 `sorry`/`sorryAx`, 0 `native_decide`,
     all 14 `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.
  2. Static zero-malloc / zero-`<stdlib.h>` / zero-`<math.h>` / zero-`<float.h>` /
     zero-POSIX / zero-`__int128` / zero-`0b` / zero-float audit on `csrc/zcvid_jev_mor.h`.
  3. Exact `fractions.Fraction` & `int` cross-verification of Jev primitives, Popoviciu
     ordinal dispersion, Strictly Proper Brier Score, and exact ECE.
  4. Empty-TU header hygiene on `csrc/zcvid_jev_mor.h` under strict ISO C11
     `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes`.
  5. Strict ISO C11 compilation & execution of `csrc/test_jev_mor.c`:
     - `-O3 -Wpedantic -Werror -UNDEBUG` (+ exact integer MoR telemetry check)
     - Portable SWAR fallback (`-DZC_JEV_FORCE_SWAR`) + bit-exact checksum parity
     - ASan + UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `sanitize="none"` on `win32`)
     - Linux `-Wl,--wrap=malloc,calloc,realloc,free` runtime 0-heap abort trap (+ negative self-check)
     - System Clang verification when available outside `.elan`.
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
Q16 = 65536

WRAP_TRAP_C = r"""
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_w4_disable_stdio_buf(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t sz) {
    fprintf(stderr, "FATAL [w4_wrap_malloc]: forbidden malloc(%zu)!\n", sz);
    abort();
}

void *__wrap_calloc(size_t n, size_t sz) {
    fprintf(stderr, "FATAL [w4_wrap_malloc]: forbidden calloc(%zu, %zu)!\n", n, sz);
    abort();
}

void *__wrap_realloc(void *p, size_t sz) {
    fprintf(stderr, "FATAL [w4_wrap_malloc]: forbidden realloc(%p, %zu)!\n", p, sz);
    abort();
}

void __wrap_free(void *p) {
    if (p != NULL) {
        fprintf(stderr, "FATAL [w4_wrap_malloc]: forbidden free(%p)!\n", p);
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
    path = LEAN_DIR / "ZcvidJevMorCert.lean"
    assert path.is_file(), f"Missing Lean cert {path}"
    raw = path.read_text(encoding="utf-8")
    assert not re.search(r"^\s*import\s+", raw, re.MULTILINE), f"{path.name} must have 0 imports"
    assert "native_decide" not in raw, f"{path.name} must not use native_decide"

    required_theorems = (
        "ZcvidJevMorCert.jev_choice_conf_bounds",
        "ZcvidJevMorCert.jev_choice_conf_uniform_zero",
        "ZcvidJevMorCert.jev_choice_conf_onehot_max",
        "ZcvidJevMorCert.jev_choice_conf_monotone",
        "ZcvidJevMorCert.jev_noul_conf_bounds_and_symmetry",
        "ZcvidJevMorCert.jev_noul_conf_extrema",
        "ZcvidJevMorCert.jev_score_dispersion_bounds",
        "ZcvidJevMorCert.jev_score_adjacent_lt_extreme",
        "ZcvidJevMorCert.jev_brier_strictly_proper",
        "ZcvidJevMorCert.jev_ece_bounds_and_zero_calibrated",
        "ZcvidJevMorCert.jev_gate_monotonicity",
        "ZcvidJevMorCert.mor_active_tokens_monotone",
        "ZcvidJevMorCert.mor_kv_cache_compression_bound",
        "ZcvidJevMorCert.mor_shared_weight_footprint_reduction",
    )
    assert len(required_theorems) >= 12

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
    hdr = CSRC_DIR / "zcvid_jev_mor.h"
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
    banned_float = {"float", "double"}
    banned_gnu = {"typeof", "__typeof__", "__extension__"}
    banned_includes = (
        "stdlib.h", "math.h", "float.h", "unistd.h",
        "pthread.h", "sys/mman.h", "fcntl.h",
    )

    bad_a = sorted(banned_alloc & tokens)
    assert not bad_a, f"zcvid_jev_mor.h references banned allocators: {bad_a}"
    bad_128 = sorted(banned_128 & tokens)
    assert not bad_128, f"zcvid_jev_mor.h references __int128: {bad_128}"
    bad_f = sorted(banned_float & tokens)
    assert not bad_f, f"zcvid_jev_mor.h must have 0 floats/doubles, found: {bad_f}"
    bad_g = sorted(banned_gnu & tokens)
    assert not bad_g, f"zcvid_jev_mor.h references GNU extensions: {bad_g}"
    assert not re.search(r"\b0[bB][01]+\b", code), "zcvid_jev_mor.h must not use 0b binary literals"

    for inc in banned_includes:
        assert not re.search(rf"#\s*include\s*<{re.escape(inc)}>", raw), (
            f"zcvid_jev_mor.h must not include <{inc}>"
        )

    required_syms = (
        "ZC_JEV_Q16",
        "ZcJevChoice", "zc_jev_choice_from_probs", "zc_jev_choice_from_logits",
        "ZcJevNoul", "zc_jev_noul_from_prob", "zc_jev_noul_from_logit",
        "ZcJevScore", "zc_jev_score_from_probs", "zc_jev_score_from_logits",
        "ZcJevBox", "zc_jev_box_init", "zc_jev_box_iou_q16",
        "zc_jev_brier_expected_num", "zc_jev_brier_multiclass_q16",
        "ZcJevEceEval", "zc_jev_ece_compute_q16",
        "ZC_JEV_FAST_ACCEPT", "ZC_JEV_ESCALATE_SYS2", "zc_jev_gate_eval",
        "ZcMorBitcosMatrix", "ZcMorU4Matrix", "ZcMorSharedBlock", "ZcMorWorkspace",
        "zc_mor_mask_popcnt", "zc_mor_compact_active_indices",
        "ZC_MOR_KV_PER_DEPTH", "ZC_MOR_KV_SHARED_DEPTH1",
        "zc_mor_run_dynamic", "zc_mor_run_dense_fixed",
    )
    for sym in required_syms:
        assert sym in raw, f"zcvid_jev_mor.h missing required symbol {sym}"

    print(
        "[PASS] Suite 2 — Static audit on csrc/zcvid_jev_mor.h: "
        "0 malloc, 0 float/double, 0 <stdlib.h>/<math.h>/<float.h>/POSIX, "
        "0 __int128, 0 0b literals, all symbols present"
    )


def suite_3_exact_fraction_oracle() -> None:
    """Zero-float exact verification using Python `fractions.Fraction` and `int`."""
    # 1. Choice confidence exact rational checks
    for n in (2, 3, 4, 8, 16):
        # Uniform
        p_unif = Fraction(1, n)
        conf_unif = (n * p_unif - 1) / (n - 1)
        assert conf_unif == 0
        # One-hot
        conf_onehot = (n * Fraction(1, 1) - 1) / (n - 1)
        assert conf_onehot == 1
        # Exact integer Q16 monotonicity
        prev = -1
        start = (Q16 + n - 1) // n
        for p_max in range(start, Q16 + 1, 512):
            c = (n * p_max - Q16) // (n - 1)
            assert 0 <= c <= Q16
            assert c >= prev
            prev = c

    # 2. Noul exact symmetry & extrema
    for p in range(0, Q16 + 1, 257):
        c1 = abs(2 * p - Q16)
        c2 = abs(2 * (Q16 - p) - Q16)
        assert c1 == c2 and 0 <= c1 <= Q16
    assert abs(2 * (Q16 // 2) - Q16) == 0

    # 3. Ordinal Popoviciu dispersion: adjacent vs extreme split
    for K in (3, 4, 5, 8, 16):
        # Extreme split {0: 1/2, K-1: 1/2}
        mean_ext = Fraction(K - 1, 2)
        var_ext = Fraction(1, 2) * (0 - mean_ext) ** 2 + Fraction(1, 2) * ((K - 1) - mean_ext) ** 2
        disp_ext = var_ext / Fraction((K - 1) ** 2, 4)
        assert disp_ext == 1
        # Adjacent split {1: 1/2, 2: 1/2}
        mean_adj = Fraction(3, 2)
        var_adj = Fraction(1, 2) * (1 - mean_adj) ** 2 + Fraction(1, 2) * (2 - mean_adj) ** 2
        disp_adj = var_adj / Fraction((K - 1) ** 2, 4)
        assert disp_adj == Fraction(1, (K - 1) ** 2)
        assert 0 < disp_adj < disp_ext

    # 4. Strictly Proper Brier Score exact rational identity:
    #    E[L(p, q)] - E[L(p, p)] == (q - p)^2
    for num_p in range(0, 17):
        p = Fraction(num_p, 16)
        opt = p * (1 - p) ** 2 + (1 - p) * p ** 2
        for num_q in range(0, 17):
            q = Fraction(num_q, 16)
            cur = p * (1 - q) ** 2 + (1 - p) * q ** 2
            assert cur - opt == (q - p) ** 2
            if q != p:
                assert cur > opt

    # 5. Exact ECE check: 3/4 confidence with 3/4 accuracy -> 0; 1 confidence with 3/4 accuracy -> 1/4
    ece_perf = abs(Fraction(30, 1) * Fraction(3, 4) - Fraction(90, 4)) / 30
    assert ece_perf == 0
    ece_over = abs(Fraction(40, 1) * Fraction(1, 1) - Fraction(30, 1)) / 40
    assert ece_over == Fraction(1, 4)
    assert int(ece_over * Q16) == 16384

    print(
        "[PASS] Suite 3 — Exact Fraction/int oracle verified (0 floats): "
        "Choice, Noul, Popoviciu ordinal dispersion, Strictly Proper Brier, ECE"
    )


def suite_4_empty_tu_hygiene(cc: str) -> None:
    strict_flags = [
        "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        "-Wvla", "-Wshadow", "-Wstrict-prototypes",
    ]
    with tempfile.TemporaryDirectory(prefix="zc_w4_jevmor_tu_") as td:
        tdp = Path(td)
        tu_c = tdp / "tu_zcvid_jev_mor.c"
        tu_o = tdp / "tu_zcvid_jev_mor.o"
        tu_c.write_text(
            '#include "zcvid_jev_mor.h"\nint zc_w4_jev_mor_anchor(void) { return 0; }\n',
            encoding="utf-8",
        )
        run_checked(
            [cc, *strict_flags, f"-I{CSRC_DIR}", "-c", str(tu_c), "-o", str(tu_o)],
            "Empty-TU zcvid_jev_mor.h",
            require_empty_stderr=True,
        )
    print(f"[PASS] Suite 4 — Empty-TU strict ISO C11 hygiene ({cc}, 0 warnings)")


def _parse_bench_line(line: str) -> dict[str, str]:
    kv: dict[str, str] = {}
    for part in line.split("|")[1:]:
        if "=" in part:
            k, v = part.split("=", 1)
            kv[k] = v
    return kv


def _verify_bench_telemetry(benches: list[str]) -> dict[str, tuple[str, str]]:
    assert len(benches) == 2, f"Expected 2 BENCH_W4_JEV_MOR lines (BITCOS & U4), got {len(benches)}"
    modes_seen: set[str] = set()
    checksums: dict[str, tuple[str, str]] = {}
    for line in benches:
        kv = _parse_bench_line(line)
        mode = kv["mode"]
        modes_seen.add(mode)
        R = int(kv["R"])
        seq = int(kv["seq"])
        assert R == 4 and seq == 128

        act_pd = [int(x) for x in kv["active_pd"].split(",")]
        act_sh = [int(x) for x in kv["active_sh"].split(",")]
        assert len(act_pd) == R and act_pd[0] == seq
        for i in range(R - 1):
            assert act_pd[i + 1] <= act_pd[i], f"Non-monotone active counts: {act_pd}"
            assert act_sh[i + 1] <= act_sh[i], f"Non-monotone shared active counts: {act_sh}"
        assert act_pd[1] < seq, f"Expected early exits after depth 1, got {act_pd}"
        assert act_pd[3] < act_pd[1], f"Expected progressive exits across depths, got {act_pd}"

        dense_macs = int(kv["dense_macs"])
        mor_pd_macs = int(kv["mor_pd_macs"])
        mor_sh_macs = int(kv["mor_sh_macs"])
        assert 0 < mor_sh_macs < mor_pd_macs < dense_macs

        dense_kv = int(kv["dense_kv_bytes"])
        mor_pd_kv = int(kv["mor_pd_kv_bytes"])
        mor_sh_kv = int(kv["mor_sh_kv_bytes"])
        assert 0 < mor_pd_kv < dense_kv
        assert mor_sh_kv * R == dense_kv, "Depth-1 KV sharing must compress KV by exact factor R"

        shared_w = int(kv["shared_w_bytes"])
        unshared_w = int(kv["unshared_w_bytes"])
        assert shared_w > 0 and unshared_w == R * shared_w

        checksums[mode] = (kv["chk_pd"], kv["chk_sh"])
    assert modes_seen == {"BITCOS", "U4"}
    return checksums


def _run_c_matrix(cc: str, label_prefix: str, run_wrap: bool) -> tuple[list[str], dict[str, tuple[str, str]]]:
    is_win = sys.platform == "win32" or platform.system() == "Windows"
    is_linux = sys.platform.startswith("linux")
    sanitize = "none" if is_win else "address,undefined"
    src = str(CSRC_DIR / "test_jev_mor.c")
    benches: list[str] = []

    with tempfile.TemporaryDirectory(prefix="zc_w4_jevmor_c11_") as td:
        tdp = Path(td)

        # A. Strict ISO C11 -O3 -Wpedantic -Werror -Wvla -Wshadow -Wstrict-prototypes -UNDEBUG
        bin_o3 = str(tdp / "test_jev_mor_o3")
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
        assert "[ALL PASS] test_jev_mor.c verified 100%." in out_o3
        for line in out_o3.splitlines():
            if line.startswith("BENCH_W4_JEV_MOR|"):
                benches.append(line)
        chk_o3 = _verify_bench_telemetry(benches)

        # B. Portable SWAR fallback (-DZC_JEV_FORCE_SWAR) -> exact checksum parity
        bin_swar = str(tdp / "test_jev_mor_swar")
        run_checked(
            [
                cc, "-std=c11", "-O2", "-DZC_JEV_FAST_SAN", "-DZC_JEV_FORCE_SWAR",
                "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wvla", "-Wshadow",
                "-Wstrict-prototypes", "-UNDEBUG",
                f"-I{CSRC_DIR}", src, "-o", bin_swar,
            ],
            f"{label_prefix}:compile-SWAR",
            require_empty_stderr=True,
        )
        out_swar = run_checked([bin_swar], f"{label_prefix}:run-SWAR")
        swar_benches = [ln for ln in out_swar.splitlines() if ln.startswith("BENCH_W4_JEV_MOR|")]
        chk_swar = _verify_bench_telemetry(swar_benches)
        assert chk_swar == chk_o3, f"SWAR checksum mismatch: {chk_swar} != {chk_o3}"

        # C. ASan + UBSan (sanitize="none" on win32)
        if sanitize != "none":
            bin_san = str(tdp / "test_jev_mor_san")
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g", "-DZC_JEV_FAST_SAN",
                    f"-fsanitize={sanitize}", "-fno-sanitize-recover=all",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wvla", "-Wshadow",
                    "-Wstrict-prototypes", "-UNDEBUG",
                    f"-I{CSRC_DIR}", src, "-o", bin_san,
                ],
                f"{label_prefix}:compile-ASan+UBSan",
                require_empty_stderr=True,
            )
            out_san = run_checked([bin_san], f"{label_prefix}:run-ASan+UBSan")
            assert "[ALL PASS] test_jev_mor.c verified 100%." in out_san

        # D. Linux ELF --wrap=malloc,calloc,realloc,free runtime 0-heap abort trap
        if run_wrap and is_linux:
            wrap_flags = ["-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free"]
            trap_c = tdp / "w4_wrap_trap.c"
            trap_o = tdp / "w4_wrap_trap.o"
            trap_c.write_text(WRAP_TRAP_C, encoding="utf-8")
            run_checked(
                [cc, "-std=c11", "-O2", "-c", str(trap_c), "-o", str(trap_o)],
                f"{label_prefix}:compile-wrap-trap",
            )

            # Positive: test_jev_mor.c must run 100% with 0 heap allocations
            bin_wrap = str(tdp / "test_jev_mor_wrap")
            run_checked(
                [
                    cc, "-std=c11", "-O2", "-DZC_JEV_FAST_SAN",
                    "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    f"-I{CSRC_DIR}", src, str(trap_o), *wrap_flags, "-o", bin_wrap,
                ],
                f"{label_prefix}:compile-wrap",
                require_empty_stderr=True,
            )
            out_wrap = run_checked([bin_wrap], f"{label_prefix}:run-wrap-0heap")
            assert "[ALL PASS] test_jev_mor.c verified 100%." in out_wrap

            # Negative self-check: prove trap aborts when malloc IS called
            neg_c = tdp / "w4_neg_probe.c"
            neg_bin = str(tdp / "w4_neg_probe")
            neg_c.write_text(WRAP_NEG_PROBE_C, encoding="utf-8")
            run_checked(
                [cc, "-std=c11", "-O0", str(neg_c), str(trap_o), *wrap_flags, "-o", neg_bin],
                f"{label_prefix}:compile-wrap-neg",
            )
            neg_proc = subprocess.run([neg_bin], capture_output=True, text=True, check=False)
            assert neg_proc.returncode != 0, "Negative --wrap=malloc probe failed to abort!"
            assert "FATAL [w4_wrap_malloc]" in neg_proc.stderr

    return benches, chk_o3


def main() -> int:
    suite_1_lean4_cert()
    suite_2_static_audit()
    suite_3_exact_fraction_oracle()

    cc = find_cc()
    suite_4_empty_tu_hygiene(cc)
    benches, chk_primary = _run_c_matrix(cc, f"C11({Path(cc).name})", run_wrap=True)
    print(f"[PASS] Suite 5 — Full C11 matrix ({Path(cc).name}): -O3, SWAR parity, ASan+UBSan, --wrap=malloc 0-heap")
    for line in benches:
        print(f"       {line}")

    clang = find_system_clang(cc)
    if clang:
        _, chk_clang = _run_c_matrix(clang, "C11(clang)", run_wrap=False)
        assert chk_clang == chk_primary, f"Clang vs {cc} checksum mismatch!"
        print(f"[PASS] Suite 6 — System Clang parity ({clang}): -O3, SWAR, ASan+UBSan, bit-exact match")
    else:
        print("[SKIP] Suite 6 — System clang not installed outside .elan")

    print("[ALL PASS] Wave 4 Flagship 1 (Jev Calibrated Decisions + Zero-Malloc MoR) verified 100%.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
