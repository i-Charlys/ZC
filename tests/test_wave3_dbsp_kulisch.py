#!/usr/bin/env python3
"""Wave 3 Flagship A Verification Suite:
  - DBSP + Exact 54-Bin Fixed-Radix Kulisch/ReproBLAS Abelian Integrator (`csrc/zcvid_dbsp.h`)
  - Static Anti-Run-Away DBSP Recursion Guard (`csrc/zcvid_dbsp.h`)
  - Adaptive ChaCha20 SIMD Width Selector & 4-Block CTR Path (`csrc/zcvid_crypto.h`)
  - eAVID Verify-Before-Decode Redundancy Planner 4x -> 1.5x (`csrc/zcvid_quorum_spectral.h`)
  - Pure Lean 4.36.0 Core Formal Certificate (`lean4/ZcvidDbspKulischEavidCert.lean`)

Stdlib-only Python 3 verifier (zero numpy, zero float decisions):
  1. Lean 4.36.0 pure Core check on `lean4/ZcvidDbspKulischEavidCert.lean`
     (-DwarningAsError=true, 0 imports, 0 warnings, 0 sorry/sorryAx,
      15 audited theorems, axioms <= {propext, Classical.choice, Quot.sound}).
  2. Static 0-malloc / 0-<stdlib.h> / 0-__int128 / 0-float portability audit
     + empty-TU strict C11 hygiene on `zcvid_dbsp.h`, `zcvid_crypto.h`, `zcvid_quorum_spectral.h`.
  3. Dedicated C11 harnesses (O3 + ASan/UBSan + Linux `--wrap=malloc`):
       - Real IEEE 754 `double` Kulisch catastrophic cancellation (`+1e16 + 1.0 - 1e16 == 1.0`
         vs naive IEEE 754 `0.0`), 100-tick `D(I(s)) == s`, and 3-replica BFT shuffled delta consensus.
       - Adaptive ChaCha20 SIMD threshold (256B) & bit-exact RFC 8439 parity across 18 lengths
         and 32-bit counter wraparound.
  4. Full C11 test suites (`test_dbsp_table.c`, `test_quorum_spectral.c`) under
     `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` + ASan/UBSan + `--wrap=malloc`.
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

OWNED_HEADERS = (
    "zcvid_dbsp.h",
    "zcvid_crypto.h",
    "zcvid_quorum_spectral.h",
)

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


def find_cc() -> str:
    """Find a real system C11 compiler, explicitly skipping `.elan` clang stubs."""
    candidates: list[str] = []
    env_cc = os.environ.get("CC")
    if env_cc:
        candidates.append(env_cc)
    candidates.extend(("gcc", "clang", "cc"))

    for cand in candidates:
        p = shutil.which(cand)
        if not p:
            continue
        norm = str(Path(p).resolve()).replace("\\", "/").lower()
        if "/.elan/" in norm:
            continue
        return p
    raise RuntimeError("No real system C11 compiler (gcc/clang/cc) found on PATH")


def run_checked(
    cmd: list[str],
    label: str,
    require_empty_stderr: bool = False,
    timeout_s: int = 120,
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


# ============================================================================
# Suite 1: Lean 4.36.0 Pure Core Certificate (`ZcvidDbspKulischEavidCert.lean`)
# ============================================================================

def suite_1_lean4_cert() -> None:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidDbspKulischEavidCert.lean"
    assert path.is_file(), f"Missing {path}"

    raw = path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    assert not re.search(r"^\s*import\s+", code, re.MULTILINE), (
        f"{path.name} must have 0 imports (pure Lean 4.36.0 Core)"
    )
    assert not re.search(r"\b(sorry|sorryAx|native_decide)\b", code), (
        f"{path.name} contains forbidden sorry/native_decide"
    )

    out = run_checked(
        [lean, "-DwarningAsError=true", str(path)],
        f"Lean {path.name}",
        require_empty_stderr=True,
    )
    assert "warning:" not in out.lower(), f"Lean emitted warnings:\n{out}"
    assert "sorryAx" not in out, f"Lean depends on sorryAx:\n{out}"

    required_theorems = (
        "ZcvidDbspKulischEavidCert.kulisch_add_comm",
        "ZcvidDbspKulischEavidCert.kulisch_add_assoc",
        "ZcvidDbspKulischEavidCert.kulisch_add_neg_zero",
        "ZcvidDbspKulischEavidCert.kulisch_val_add",
        "ZcvidDbspKulischEavidCert.kulisch_val_neg",
        "ZcvidDbspKulischEavidCert.kulisch_catastrophic_cancellation_exact",
        "ZcvidDbspKulischEavidCert.dbsp_kulisch_diff_integ_exact",
        "ZcvidDbspKulischEavidCert.dbsp_kulisch_integ_diff_exact",
        "ZcvidDbspKulischEavidCert.bft_replica_perm_invariance",
        "ZcvidDbspKulischEavidCert.bft_three_replicas_consensus",
        "ZcvidDbspKulischEavidCert.mds_singleton_predecode_jump",
        "ZcvidDbspKulischEavidCert.eavid_optimistic_expansion_le_1_5x",
        "ZcvidDbspKulischEavidCert.eavid_algebraic_to_optimistic_drop",
        "ZcvidDbspKulischEavidCert.dbsp_distinct_recursion_bounded_termination",
        "ZcvidDbspKulischEavidCert.chacha20_adaptive_width_partition",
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

    assert len(found) >= 10, f"Expected >= 10 audited theorems, found {len(found)}"
    for req in required_theorems:
        assert req in found, f"Missing required audited theorem `{req}`"

    print(
        f"[PASS] Suite 1 (Lean 4.36.0 {path.name}): {len(found)} theorems proved, "
        "0 imports, 0 warnings, 0 sorry, axioms <= {propext, Classical.choice, Quot.sound}"
    )


# ============================================================================
# Suite 2: Static Hygiene & Empty-TU Portability Audit
# ============================================================================

def suite_2_static_and_empty_tu(cc: str) -> None:
    for fname in OWNED_HEADERS:
        fpath = CSRC_DIR / fname
        assert fpath.is_file(), f"Missing owned header {fpath}"
        code = strip_c_comments_and_strings(fpath.read_text(encoding="utf-8"))
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))

        bad_alloc = sorted(BANNED_ALLOC_TOKENS & tokens)
        assert not bad_alloc, f"{fname} contains banned allocator token(s): {bad_alloc}"
        assert not re.search(r"#\s*include\s*<\s*stdlib\.h\s*>", code), (
            f"{fname} must not include <stdlib.h>"
        )
        assert "__int128" not in tokens and "__uint128_t" not in tokens, (
            f"{fname} must not use __int128"
        )
        assert "float" not in tokens and "double" not in tokens, (
            f"{fname} must not use float/double tokens"
        )

    with tempfile.TemporaryDirectory(prefix="zc_w3_hdr_hygiene_") as td:
        tdp = Path(td)
        for fname in OWNED_HEADERS:
            tu = tdp / f"empty_{fname}.c"
            obj = tdp / f"empty_{fname}.o"
            tu.write_text(
                f'#include "{fname}"\nint zc_w3_empty_tu_anchor(void) {{ return 0; }}\n',
                encoding="utf-8",
            )
            run_checked(
                [
                    cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                    "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes",
                    f"-I{CSRC_DIR}", "-c", str(tu), "-o", str(obj),
                ],
                f"Empty-TU {fname}",
                require_empty_stderr=True,
            )

    print(
        f"[PASS] Suite 2 (Static & Empty-TU Audit): all {len(OWNED_HEADERS)} owned headers "
        "clean (0 malloc, 0 <stdlib.h>, 0 __int128, 0 float/double, -Wpedantic -Werror)"
    )


# ============================================================================
# Suite 3: Real IEEE 754 `double` Kulisch + Adaptive ChaCha20 C11 Harnesses
# ============================================================================

KULISCH_DOUBLE_HARNESS_C = r"""
#include "zcvid_dbsp.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t f64_bits(double x) {
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

int main(void) {
    /* 1. Catastrophic cancellation contrast: naive IEEE 754 vs DBSP Kulisch */
    volatile double v_big = 1e16;
    volatile double v_one = 1.0;
    volatile double naive = (v_big + v_one) - v_big;
    assert(naive == 0.0); /* Naive IEEE 754 loses +1.0 completely! */

    double big = 1e16;
    double one = 1.0;
    double exact_out = 0.0;
    ZcDbspKulischAcc acc;
    zc_dbsp_kulisch_init(&acc);
    zc_dbsp_kulisch_insert_f64_ptr(&acc, &big);
    zc_dbsp_kulisch_insert_f64_ptr(&acc, &one);
    zc_dbsp_kulisch_retract_f64_ptr(&acc, &big);
    zc_dbsp_kulisch_finalize_f64_ptr(&acc, &exact_out);
    assert(f64_bits(exact_out) == f64_bits(one)); /* Bit-exact 1.0! */

    /* 2. 3 simulated BFT replicas receiving shuffled real `double` deltas */
    static const double vals[12] = {
        1e16, 1.0, -1e16, 1e100, 1e-16, -1e100,
        3.5, -1.25, 1e300, -1e300, -1e-16, 0.75
    };
    static const uint32_t p0[12] = { 0u, 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u, 9u, 10u, 11u };
    static const uint32_t p1[12] = { 11u, 10u, 9u, 8u, 7u, 6u, 5u, 4u, 3u, 2u, 1u, 0u };
    static const uint32_t p2[12] = { 8u, 4u, 0u, 11u, 3u, 7u, 1u, 9u, 2u, 5u, 10u, 6u };

    ZcDbspKulischAcc r0, r1, r2a, r2b, r2;
    zc_dbsp_kulisch_init(&r0);
    zc_dbsp_kulisch_init(&r1);
    zc_dbsp_kulisch_init(&r2a);
    zc_dbsp_kulisch_init(&r2b);
    for (uint32_t i = 0u; i < 12u; ++i) {
        zc_dbsp_kulisch_insert_f64_ptr(&r0, &vals[p0[i]]);
        zc_dbsp_kulisch_insert_f64_ptr(&r1, &vals[p1[i]]);
        if (i < 6u) {
            zc_dbsp_kulisch_insert_f64_ptr(&r2a, &vals[p2[i]]);
        } else {
            zc_dbsp_kulisch_insert_f64_ptr(&r2b, &vals[p2[i]]);
        }
    }
    zc_dbsp_kulisch_merge(&r2, &r2a, &r2b);

    double d0 = 0.0, d1 = 0.0, d2 = 0.0;
    double expected = 4.0; /* 1.0 + 3.5 - 1.25 + 0.75 == 4.0 exact */
    zc_dbsp_kulisch_finalize_f64_ptr(&r0, &d0);
    zc_dbsp_kulisch_finalize_f64_ptr(&r1, &d1);
    zc_dbsp_kulisch_finalize_f64_ptr(&r2, &d2);
    assert(f64_bits(d0) == f64_bits(expected));
    assert(f64_bits(d1) == f64_bits(expected));
    assert(f64_bits(d2) == f64_bits(expected));
    assert(zc_dbsp_kulisch_hash64(&r0) == zc_dbsp_kulisch_hash64(&r1));
    assert(zc_dbsp_kulisch_hash64(&r1) == zc_dbsp_kulisch_hash64(&r2));

    printf("[PASS] Real IEEE 754 double Kulisch harness: naive=0.0 vs exact=1.0 + 3-replica BFT consensus\n");
    return 0;
}
"""

CHACHA_ADAPTIVE_HARNESS_C = r"""
#include "zcvid_crypto.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    /* 1. Verify exact threshold boundary at ZC_CHACHA20_WIDE_THRESHOLD_BYTES == 256u */
    assert(ZC_CHACHA20_WIDE_THRESHOLD_BYTES == 256u);
    assert(zc_chacha20_select_lane_width(0u) == ZC_CHACHA20_LANE_128);
    assert(zc_chacha20_select_lane_width(64u) == ZC_CHACHA20_LANE_128);
    assert(zc_chacha20_select_lane_width(114u) == ZC_CHACHA20_LANE_128);
    assert(zc_chacha20_select_lane_width(255u) == ZC_CHACHA20_LANE_128);
    assert(zc_chacha20_select_lane_width(256u) == ZC_CHACHA20_LANE_512);
    assert(zc_chacha20_select_lane_width(257u) == ZC_CHACHA20_LANE_512);
    assert(zc_chacha20_select_lane_width(4096u) == ZC_CHACHA20_LANE_512);

    /* 2. RFC 8439 Section 2.4.2 exact vector via adaptive path */
    static const uint8_t key[32] = {
        0x00u, 0x01u, 0x02u, 0x03u, 0x04u, 0x05u, 0x06u, 0x07u,
        0x08u, 0x09u, 0x0au, 0x0bu, 0x0cu, 0x0du, 0x0eu, 0x0fu,
        0x10u, 0x11u, 0x12u, 0x13u, 0x14u, 0x15u, 0x16u, 0x17u,
        0x18u, 0x19u, 0x1au, 0x1bu, 0x1cu, 0x1du, 0x1eu, 0x1fu
    };
    static const uint8_t nonce[12] = {
        0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x00u, 0x4au,
        0x00u, 0x00u, 0x00u, 0x00u
    };
    static const char pt_242[] =
        "Ladies and Gentlemen of the class of '99: If I could offer you "
        "only one tip for the future, sunscreen would be it.";
    static const uint8_t exp_242[114] = {
        0x6eu, 0x2eu, 0x35u, 0x9au, 0x25u, 0x68u, 0xf9u, 0x80u,
        0x41u, 0xbau, 0x07u, 0x28u, 0xddu, 0x0du, 0x69u, 0x81u,
        0xe9u, 0x7eu, 0x7au, 0xecu, 0x1du, 0x43u, 0x60u, 0xc2u,
        0x0au, 0x27u, 0xafu, 0xccu, 0xfdu, 0x9fu, 0xaeu, 0x0bu,
        0xf9u, 0x1bu, 0x65u, 0xc5u, 0x52u, 0x47u, 0x33u, 0xabu,
        0x8fu, 0x59u, 0x3du, 0xabu, 0xcdu, 0x62u, 0xb3u, 0x57u,
        0x16u, 0x39u, 0xd6u, 0x24u, 0xe6u, 0x51u, 0x52u, 0xabu,
        0x8fu, 0x53u, 0x0cu, 0x35u, 0x9fu, 0x08u, 0x61u, 0xd8u,
        0x07u, 0xcau, 0x0du, 0xbfu, 0x50u, 0x0du, 0x6au, 0x61u,
        0x56u, 0xa3u, 0x8eu, 0x08u, 0x8au, 0x22u, 0xb6u, 0x5eu,
        0x52u, 0xbcu, 0x51u, 0x4du, 0x16u, 0xccu, 0xf8u, 0x06u,
        0x81u, 0x8cu, 0xe9u, 0x1au, 0xb7u, 0x79u, 0x37u, 0x36u,
        0x5au, 0xf9u, 0x0bu, 0xbfu, 0x74u, 0xa3u, 0x5bu, 0xe6u,
        0xb4u, 0x0bu, 0x8eu, 0xedu, 0xf2u, 0x78u, 0x5eu, 0x42u,
        0x87u, 0x4du
    };
    uint8_t ct_242[114];
    zc_chacha20_xor_adaptive(key, 1u, nonce, (const uint8_t *)pt_242, ct_242, 114u);
    assert(zc_crypto_ct_eq(ct_242, exp_242, 114u));

    /* 3. Exhaustive bit-exact parity vs scalar zc_chacha20_xor across 18 lengths & counter wrap */
    static const size_t lengths[18] = {
        0u, 1u, 15u, 16u, 63u, 64u, 65u, 114u, 255u,
        256u, 257u, 319u, 320u, 511u, 512u, 513u, 1024u, 4097u
    };
    static const uint32_t counters[3] = { 0u, 1u, 0xFFFFFFFEu };
    static uint8_t in_buf[4097];
    static uint8_t out_ref[4097];
    static uint8_t out_adp[4097];
    static uint8_t out_dec[4097];

    for (size_t i = 0u; i < sizeof(in_buf); ++i) {
        in_buf[i] = (uint8_t)((i * 73u + 19u) & 0xFFu);
    }

    for (size_t ci = 0u; ci < 3u; ++ci) {
        uint32_t ctr = counters[ci];
        for (size_t li = 0u; li < 18u; ++li) {
            size_t len = lengths[li];
            /* XOR mode */
            zc_chacha20_xor(key, ctr, nonce, in_buf, out_ref, len);
            zc_chacha20_xor_adaptive(key, ctr, nonce, in_buf, out_adp, len);
            assert(zc_crypto_ct_eq(out_ref, out_adp, len));

            /* Roundtrip decrypt */
            zc_chacha20_xor_adaptive(key, ctr, nonce, out_adp, out_dec, len);
            assert(zc_crypto_ct_eq(in_buf, out_dec, len));

            /* Pure keystream mode (in_buf == NULL) */
            zc_chacha20_xor(key, ctr, nonce, NULL, out_ref, len);
            zc_chacha20_xor_adaptive(key, ctr, nonce, NULL, out_adp, len);
            assert(zc_crypto_ct_eq(out_ref, out_adp, len));
        }
    }

    printf("[PASS] Adaptive ChaCha20 SIMD harness: 256B threshold + RFC 8439 + 18 lengths x 3 counters bit-exact\n");
    return 0;
}
"""

WRAP_TRAP_C = r"""
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_w3_disable_stdio_buf(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t sz) {
    fprintf(stderr, "FATAL [wrap_malloc]: forbidden malloc(%zu)!\n", sz);
    abort();
}
void *__wrap_calloc(size_t n, size_t sz) {
    fprintf(stderr, "FATAL [wrap_malloc]: forbidden calloc(%zu, %zu)!\n", n, sz);
    abort();
}
void *__wrap_realloc(void *p, size_t sz) {
    fprintf(stderr, "FATAL [wrap_malloc]: forbidden realloc(%p, %zu)!\n", p, sz);
    abort();
}
void __wrap_free(void *p) {
    if (p != NULL) {
        fprintf(stderr, "FATAL [wrap_malloc]: forbidden free(%p)!\n", p);
        abort();
    }
}
"""


def _build_and_run_matrix(
    cc: str,
    tdp: Path,
    name: str,
    src: Path,
    trap_o: Path | None,
    san_defs: list[str],
    extra_link: list[str],
) -> None:
    is_linux = sys.platform.startswith("linux")
    is_win32 = (sys.platform == "win32")
    wrap_flags = ["-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free"]

    # 1. Strict -O3 -Wpedantic -Werror
    bin_o3 = tdp / f"{name}_o3"
    run_checked(
        [
            cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
            f"-I{CSRC_DIR}", str(src), *extra_link, "-o", str(bin_o3),
        ],
        f"Build {name} (O3)",
        require_empty_stderr=True,
    )
    run_checked([str(bin_o3)], f"Run {name} (O3)")

    # 2. ASan + UBSan (disabled on win32 where -lubsan is absent on MinGW)
    if not is_win32:
        bin_san = tdp / f"{name}_san"
        run_checked(
            [
                cc, "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-UNDEBUG", *san_defs,
                "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                f"-I{CSRC_DIR}", str(src), *extra_link, "-o", str(bin_san),
            ],
            f"Build {name} (ASan+UBSan)",
            require_empty_stderr=True,
        )
        run_checked([str(bin_san)], f"Run {name} (ASan+UBSan)")

    # 3. Linux ELF --wrap=malloc runtime trap
    if is_linux and trap_o is not None:
        bin_wrap = tdp / f"{name}_wrap"
        run_checked(
            [
                cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", str(src), str(trap_o), *wrap_flags, *extra_link,
                "-o", str(bin_wrap),
            ],
            f"Build {name} (--wrap=malloc)",
            require_empty_stderr=True,
        )
        run_checked([str(bin_wrap)], f"Run {name} (--wrap=malloc)")

    print(
        f"  [OK] {name:28s} (O3"
        + (" + ASan/UBSan" if not is_win32 else "")
        + (" + --wrap=malloc" if is_linux else "")
        + ")"
    )


def suite_3_and_4_c11_matrix(cc: str) -> None:
    is_linux = sys.platform.startswith("linux")
    is_win32 = (sys.platform == "win32")

    with tempfile.TemporaryDirectory(prefix="zc_w3_dbsp_kulisch_") as td:
        tdp = Path(td)
        trap_o: Path | None = None
        if is_linux:
            trap_c = tdp / "wrap_trap.c"
            trap_o = tdp / "wrap_trap.o"
            trap_c.write_text(WRAP_TRAP_C, encoding="utf-8")
            run_checked(
                [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(trap_c), "-o", str(trap_o)],
                "Build wrap_trap.o",
                require_empty_stderr=True,
            )

        kul_c = tdp / "test_kulisch_double.c"
        kul_c.write_text(KULISCH_DOUBLE_HARNESS_C, encoding="utf-8")
        _build_and_run_matrix(cc, tdp, "test_kulisch_double", kul_c, trap_o, [], [])

        chacha_c = tdp / "test_chacha20_adaptive.c"
        chacha_c.write_text(CHACHA_ADAPTIVE_HARNESS_C, encoding="utf-8")
        _build_and_run_matrix(cc, tdp, "test_chacha20_adaptive", chacha_c, trap_o, [], [])

        _build_and_run_matrix(
            cc, tdp, "test_dbsp_table", CSRC_DIR / "test_dbsp_table.c", trap_o, [], []
        )
        _build_and_run_matrix(
            cc,
            tdp,
            "test_quorum_spectral",
            CSRC_DIR / "test_quorum_spectral.c",
            trap_o,
            ["-DZC_QUORUM_FAST_SAN"],
            [] if is_win32 else ["-lm"],
        )

    print("[PASS] Suites 3 & 4 (Wave 3 Flagship A C11 Matrix): all targets 100% green!")


def main() -> int:
    cc = find_cc()
    print(f"[INFO] Wave 3 Flagship A Verifier (cc={cc}, platform={sys.platform})")
    suite_1_lean4_cert()
    suite_2_static_and_empty_tu(cc)
    suite_3_and_4_c11_matrix(cc)
    print("\n[ALL PASS] Wave 3 Flagship A (DBSP+Kulisch, Recursion Guard, Adaptive ChaCha20, eAVID) complete.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
