#!/usr/bin/env python3
"""Wave 2 Workstream 4 Verification Suite: Hardware Fabric, NUMA 512T,
io_uring SEND_ZC 2-CQE, ARM64 SGL Single-DSB, RFC 9669 eBPF Emitter/Verifier,
ExBLAS/ReproBLAS, RFC 8452 POLYVAL, Signed Plantard NTT & Byzantine Spectral 2b < mu_2.

Stdlib-only Python 3 verifier (zero numpy, zero float decisions):
  1. Lean 4.36.0 pure Core check on `lean4/ZcvidHwFabricV2Cert.lean`
     (-DwarningAsError=true, 0 imports, 0 warnings, 0 sorry/sorryAx,
      >= 9 theorems, axioms <= {propext, Classical.choice, Quot.sound}).
  2. Static 0-malloc / 0-<stdlib.h> / 0-__int128 portability audit + empty-TU
     `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic` hygiene on all 8 owned headers.
  3. Official RFC 8452 Appendix A POLYVAL test vector & GF(2^128) linearity test
     against `csrc/zcvid_crypto.h` (strict C11 + ASan/UBSan + --wrap=malloc).
  4. Strict ISO C11 `-O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` + ASan/UBSan
     (disabled on win32) + Linux `--wrap=malloc` runtime trap for `test_ebpf_gen.c`
     and all upgraded Wave 2 C11 test suites (`test_wall1_memory.c`, `test_io_uring.c`,
     `test_dma_uma.c`, `test_gpu_runtime.c`, `test_cldms.c`, `test_quorum_spectral.c`).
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
    "zcvid_numa_pool.h",
    "zcvid_io_uring.h",
    "zcvid_dma_uma.h",
    "zcvid_gpu_runtime.h",
    "zcvid_ebpf_gen.h",
    "zcvid_crypto.h",
    "zcvid_cldms.h",
    "zcvid_quorum_spectral.h",
)

NO_FLOAT_HEADERS = frozenset({
    "zcvid_numa_pool.h",
    "zcvid_io_uring.h",
    "zcvid_dma_uma.h",
    "zcvid_ebpf_gen.h",
    "zcvid_crypto.h",
    "zcvid_cldms.h",
    "zcvid_quorum_spectral.h",
})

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
# Suite 1: Lean 4.36.0 Pure Core Certificate (`ZcvidHwFabricV2Cert.lean`)
# ============================================================================

def suite_1_lean4_cert() -> None:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidHwFabricV2Cert.lean"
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
        "ZcvidHwFabricV2Cert.sendzc_cqe1_more_stays_inflight",
        "ZcvidHwFabricV2Cert.sendzc_2cqe_safe_reclaim_iff_notif",
        "ZcvidHwFabricV2Cert.sgl_single_dsb_amortization",
        "ZcvidHwFabricV2Cert.sgl_single_dsb_bytes_and_reclaim",
        "ZcvidHwFabricV2Cert.ebpf_stack_access_within_512",
        "ZcvidHwFabricV2Cert.ebpf_bounded_loop_terminates",
        "ZcvidHwFabricV2Cert.repro_bins_merge_assoc",
        "ZcvidHwFabricV2Cert.repro_bins_merge_comm",
        "ZcvidHwFabricV2Cert.polyval_step_xinv_linear",
        "ZcvidHwFabricV2Cert.signed_plantard_congruent",
        "ZcvidHwFabricV2Cert.byzantine_spectral_complete_honest_majority",
        "ZcvidHwFabricV2Cert.byzantine_robust_implies_necessary",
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

    assert len(found) >= 9, f"Expected >= 9 audited theorems, found {len(found)}"
    for req in required_theorems:
        assert req in found, f"Missing required audited theorem `{req}`"

    print(
        f"[PASS] Suite 1 (Lean 4.36.0 {path.name}): {len(found)} theorems proved, "
        "0 imports, 0 warnings, 0 sorry, axioms <= {propext, Classical.choice, Quot.sound}"
    )


# ============================================================================
# Suite 2: Static Hygiene & Empty-TU Portability Audit across ALL 8 Headers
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
        if fname in NO_FLOAT_HEADERS:
            assert "float" not in tokens and "double" not in tokens, (
                f"{fname} must not use float/double"
            )

    with tempfile.TemporaryDirectory(prefix="zc_w2_hdr_hygiene_") as td:
        tdp = Path(td)
        for fname in OWNED_HEADERS:
            tu = tdp / f"empty_{fname}.c"
            obj = tdp / f"empty_{fname}.o"
            tu.write_text(f'#include "{fname}"\nint zc_dummy_sym(void) {{ return 0; }}\n', encoding="utf-8")
            run_checked(
                [
                    cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                    f"-I{CSRC_DIR}", "-c", str(tu), "-o", str(obj),
                ],
                f"Empty-TU {fname}",
            )

    print(
        f"[PASS] Suite 2 (Static & Empty-TU Audit): all {len(OWNED_HEADERS)} owned headers "
        "clean (0 malloc, 0 <stdlib.h>, 0 __int128, -std=c11 -O3 -Werror -Wpedantic)"
    )


# ============================================================================
# Suite 3: RFC 8452 Appendix A POLYVAL Vector + GF(2^128) Linearity Harness
# ============================================================================

POLYVAL_HARNESS_C = r"""
#include "zcvid_crypto.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    /* Official IETF RFC 8452 Appendix A POLYVAL test vector:
     *   H   = 25629347589242761d31f826ba4b757b
     *   X_1 = 4f4f95668c83dfb6401762bb2d01a262
     *   X_2 = d1a24ddd2721d006bbe45f20d3c9f362
     *   Expected = f7a3b47b846119fae5b7866cf5e5b77e
     */
    static const uint8_t key_h[16] = {
        0x25u, 0x62u, 0x93u, 0x47u, 0x58u, 0x92u, 0x42u, 0x76u,
        0x1du, 0x31u, 0xf8u, 0x26u, 0xbau, 0x4bu, 0x75u, 0x7bu
    };
    static const uint8_t msg[32] = {
        0x4fu, 0x4fu, 0x95u, 0x66u, 0x8cu, 0x83u, 0xdfu, 0xb6u,
        0x40u, 0x17u, 0x62u, 0xbbu, 0x2du, 0x01u, 0xa2u, 0x62u,
        0xd1u, 0xa2u, 0x4du, 0xddu, 0x27u, 0x21u, 0xd0u, 0x06u,
        0xbbu, 0xe4u, 0x5fu, 0x20u, 0xd3u, 0xc9u, 0xf3u, 0x62u
    };
    static const uint8_t expected[16] = {
        0xf7u, 0xa3u, 0xb4u, 0x7bu, 0x84u, 0x61u, 0x19u, 0xfau,
        0xe5u, 0xb7u, 0x86u, 0x6cu, 0xf5u, 0xe5u, 0xb7u, 0x7eu
    };

    uint8_t tag_one[16];
    uint8_t tag_stream[16];
    ZcPolyvalCtx ctx;

    assert(zc_polyval_oneshot(key_h, msg, sizeof(msg), tag_one) == ZC_CRYPTO_OK);
    assert(memcmp(tag_one, expected, 16u) == 0);

    /* Streaming update parity (X_1 then X_2) */
    assert(zc_polyval_init(&ctx, key_h) == ZC_CRYPTO_OK);
    assert(zc_polyval_update(&ctx, msg, 16u) == ZC_CRYPTO_OK);
    assert(zc_polyval_update(&ctx, msg + 16u, 16u) == ZC_CRYPTO_OK);
    assert(zc_polyval_final(&ctx, tag_stream) == ZC_CRYPTO_OK);
    assert(memcmp(tag_stream, expected, 16u) == 0);
    zc_polyval_clear(&ctx);

    /* GF(2^128) linearity: POLYVAL(H, A XOR B) == POLYVAL(H, A) XOR POLYVAL(H, B) */
    uint8_t a[32], b[32], ab[32];
    uint8_t ta[16], tb[16], tab[16];
    for (size_t i = 0u; i < 32u; ++i) {
        a[i]  = (uint8_t)(i * 37u + 11u);
        b[i]  = (uint8_t)(i * 53u + 97u);
        ab[i] = (uint8_t)(a[i] ^ b[i]);
    }
    assert(zc_polyval_oneshot(key_h, a, sizeof(a), ta) == ZC_CRYPTO_OK);
    assert(zc_polyval_oneshot(key_h, b, sizeof(b), tb) == ZC_CRYPTO_OK);
    assert(zc_polyval_oneshot(key_h, ab, sizeof(ab), tab) == ZC_CRYPTO_OK);
    for (size_t i = 0u; i < 16u; ++i) {
        assert(tab[i] == (uint8_t)(ta[i] ^ tb[i]));
    }

    /* Partial block zero-padding parity */
    uint8_t short_in[5] = { 0x11u, 0x22u, 0x33u, 0x44u, 0x55u };
    uint8_t padded_in[16];
    uint8_t t_short[16], t_pad[16];
    memset(padded_in, 0, sizeof(padded_in));
    memcpy(padded_in, short_in, sizeof(short_in));
    assert(zc_polyval_oneshot(key_h, short_in, sizeof(short_in), t_short) == ZC_CRYPTO_OK);
    assert(zc_polyval_oneshot(key_h, padded_in, sizeof(padded_in), t_pad) == ZC_CRYPTO_OK);
    assert(memcmp(t_short, t_pad, 16u) == 0);

    printf("[PASS] RFC 8452 Appendix A POLYVAL exact match + GF(2^128) linearity verified\n");
    return 0;
}
"""

WRAP_TRAP_C = r"""
#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_w2_disable_stdio_buf(void) {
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


def _extra_link_flags(name: str) -> list[str]:
    flags: list[str] = []
    if sys.platform != "win32":
        if name in ("test_wall1_memory", "test_dma_uma", "test_gpu_runtime"):
            flags.append("-pthread")
        if name == "test_gpu_runtime" and sys.platform.startswith("linux"):
            flags.append("-ldl")
        if name in ("test_cldms", "test_quorum_spectral", "test_gpu_runtime"):
            flags.append("-lm")
    else:
        if name == "test_io_uring":
            flags.append("-lws2_32")
    return flags


def suite_3_and_4_c11_matrix(cc: str) -> None:
    is_linux = sys.platform.startswith("linux")
    is_win32 = (sys.platform == "win32")

    with tempfile.TemporaryDirectory(prefix="zc_w2_hw_fabric_") as td:
        tdp = Path(td)

        # Build --wrap=malloc trap object on Linux ELF
        trap_o: Path | None = None
        wrap_flags = ["-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free"]
        if is_linux:
            trap_c = tdp / "wrap_trap.c"
            trap_o = tdp / "wrap_trap.o"
            trap_c.write_text(WRAP_TRAP_C, encoding="utf-8")
            run_checked(
                [cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(trap_c), "-o", str(trap_o)],
                "Build wrap_trap.o",
            )

        # 3a. RFC 8452 POLYVAL test (O3 + ASan/UBSan + wrap=malloc)
        poly_c = tdp / "test_polyval_rfc8452.c"
        poly_c.write_text(POLYVAL_HARNESS_C, encoding="utf-8")
        poly_o3 = tdp / "test_polyval_o3"
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                f"-I{CSRC_DIR}", str(poly_c), "-o", str(poly_o3),
            ],
            "Build test_polyval (O3)",
        )
        run_checked([str(poly_o3)], "Run test_polyval (O3)")

        if not is_win32:
            poly_san = tdp / "test_polyval_san"
            run_checked(
                [
                    cc, "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                    f"-I{CSRC_DIR}", str(poly_c), "-o", str(poly_san),
                ],
                "Build test_polyval (ASan+UBSan)",
            )
            run_checked([str(poly_san)], "Run test_polyval (ASan+UBSan)")

        if is_linux and trap_o is not None:
            poly_wrap = tdp / "test_polyval_wrap"
            run_checked(
                [
                    cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    f"-I{CSRC_DIR}", str(poly_c), str(trap_o), *wrap_flags, "-o", str(poly_wrap),
                ],
                "Build test_polyval (--wrap=malloc)",
            )
            run_checked([str(poly_wrap)], "Run test_polyval (--wrap=malloc)")

        print("[PASS] Suite 3 (RFC 8452 POLYVAL): O3 + ASan/UBSan + --wrap=malloc exact")

        # 4. All Wave 2 C11 suites
        # Note: test_io_uring / test_dma_uma use POSIX pthreads/sockets; run them on POSIX
        c_targets: list[tuple[str, list[str], bool]] = [
            # (name, extra_san_defs, run_wrap_malloc)
            ("test_ebpf_gen", [], True),
            ("test_cldms", ["-DZC_CLDMS_FAST_SAN"], True),
            ("test_quorum_spectral", ["-DZC_QUORUM_FAST_SAN"], True),
            ("test_gpu_runtime", [], False),
        ]
        if not is_win32:
            c_targets.extend([
                ("test_wall1_memory", [], False),
                ("test_dma_uma", [], False),
                ("test_io_uring", [], False),
            ])

        for name, san_defs, do_wrap in c_targets:
            src = CSRC_DIR / f"{name}.c"
            assert src.is_file(), f"Missing {src}"
            link_flags = _extra_link_flags(name)

            # Strict -O3 -Wpedantic -Werror build & run
            bin_o3 = tdp / f"{name}_o3"
            run_checked(
                [
                    cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-UNDEBUG",
                    f"-I{CSRC_DIR}", str(src), *link_flags, "-o", str(bin_o3),
                ],
                f"Build {name} (O3)",
            )
            run_checked([str(bin_o3)], f"Run {name} (O3)")

            # ASan + UBSan build & run (explicitly disabled on win32 where -lubsan is absent)
            if not is_win32:
                bin_san = tdp / f"{name}_san"
                run_checked(
                    [
                        cc, "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror",
                        "-Wpedantic", "-UNDEBUG", *san_defs,
                        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                        f"-I{CSRC_DIR}", str(src), *link_flags, "-o", str(bin_san),
                    ],
                    f"Build {name} (ASan+UBSan)",
                )
                run_checked([str(bin_san)], f"Run {name} (ASan+UBSan)")

            # Runtime --wrap=malloc trap on Linux ELF
            if is_linux and do_wrap and trap_o is not None:
                bin_wrap = tdp / f"{name}_wrap"
                run_checked(
                    [
                        cc, "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                        "-Wpedantic", "-UNDEBUG",
                        f"-I{CSRC_DIR}", str(src), str(trap_o), *wrap_flags, *link_flags,
                        "-o", str(bin_wrap),
                    ],
                    f"Build {name} (--wrap=malloc)",
                )
                run_checked([str(bin_wrap)], f"Run {name} (--wrap=malloc)")

            print(
                f"  [OK] {name:22s} (O3"
                + (" + ASan/UBSan" if not is_win32 else "")
                + (" + --wrap=malloc" if (is_linux and do_wrap) else "")
                + ")"
            )

    print("[PASS] Suite 4 (Wave 2 Hardware Fabric C11 Matrix): all targets 100% green!")


def main() -> int:
    cc = find_cc()
    print(f"[INFO] Wave 2 Workstream 4 Verifier (cc={cc}, platform={sys.platform})")
    suite_1_lean4_cert()
    suite_2_static_and_empty_tu(cc)
    suite_3_and_4_c11_matrix(cc)
    print("\n[ALL PASS] Wave 2 Hardware Fabric & eBPF verification complete.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
