#!/usr/bin/env python3
"""Verification & benchmark suite for Workstream 3 (`wire-rt-simd-bridge`):
  1. Unified SIMD 4-bit Nibble-LUT GF(256) (`csrc/zcvid_gf256_simd.h`) wired into
     ZCRUDP Cauchy FEC (`csrc/zcrudp_fec_ge.h`) & Catalytic Memory (`csrc/zcvid_ultra_mem.h`)
  2. Zero-DIV 2-adic Montgomery PolyMAC in Bridge v2 (`csrc/zcvid_bridge_shm.h`)
  3. Opt-in Keyed PolyMAC Trace Commitment in SimDST (`csrc/zcvid_sim_dst.h`)
  4. Zero-Padding Morton + XOR-Involution Bank Swizzling (`csrc/zcvid_morton_tile.h`)
     & 512-thread `stdlib/std/cpu.zc`

Stdlib-only Python 3 (zero float decisions).
"""

from __future__ import annotations

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
STDLIB_DIR = REPO_ROOT / "stdlib" / "std"
ZC_BIN = REPO_ROOT / "bin" / "zc"
ZCLANG_BIN = REPO_ROOT / "bin" / "zclang"

PMAC_P1 = 2013265921
PMAC_P2 = 2130706433
GOLDEN_TAG = 0x281777F12ACFE74E


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def find_cc() -> str:
    for cand in ("gcc", "clang", "cc"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No C11 compiler found on PATH")


def run_checked(cmd: list[str], label: str, require_empty_stderr: bool = False) -> str:
    proc = subprocess.run(
        cmd, capture_output=True, text=True, check=False, cwd=str(REPO_ROOT)
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


def py_polymac_tag(
    magic: int,
    schema: int,
    flags: int,
    msg_type: int,
    seq: int,
    payload: bytes,
    raw_k1: int,
    raw_k2: int,
) -> int:
    k1 = (raw_k1 % (PMAC_P1 - 2)) + 2
    k2 = (raw_k2 % (PMAC_P2 - 2)) + 2
    h1 = ((raw_k1 ^ 0x9E3779B97F4A7C15) % (PMAC_P1 - 1)) + 1
    h2 = ((raw_k2 ^ 0xBF58476D1CE4E5B9) % (PMAC_P2 - 1)) + 1
    prefix = (
        magic.to_bytes(4, "little")
        + schema.to_bytes(2, "little")
        + flags.to_bytes(2, "little")
        + msg_type.to_bytes(4, "little")
        + len(payload).to_bytes(4, "little")
        + seq.to_bytes(8, "little")
    )
    for b in prefix + payload:
        b1 = b + 1
        h1 = (h1 * k1 + b1) % PMAC_P1
        h2 = (h2 * k2 + b1) % PMAC_P2
    return (h1 << 31) | h2


# ============================================================================
# Suite 1: Static Portability, Zero-Malloc, Zero-__int128 & Canonical ZC Audits
# ============================================================================

def suite_1_static_audits() -> None:
    banned_alloc = {
        "malloc", "calloc", "realloc", "reallocarray", "free",
        "aligned_alloc", "posix_memalign", "alloca", "strdup", "strndup",
    }
    banned_128 = {"__int128", "__int128_t", "__uint128_t"}
    banned_floats = {"float", "double"}
    posix_headers = (
        "unistd.h", "pthread.h", "sys/mman.h", "sys/time.h", "fcntl.h", "sys/syscall.h",
    )

    strict_no_posix = (
        "zcvid_gf256_simd.h",
        "zcrudp_fec_ge.h",
        "zcvid_ultra_mem.h",
        "zcvid_sim_dst.h",
        "zcvid_morton_tile.h",
    )
    all_headers = strict_no_posix + ("zcvid_bridge_shm.h",)

    for name in all_headers:
        path = CSRC_DIR / name
        assert path.is_file(), f"Missing header: {path}"
        raw = path.read_text(encoding="utf-8")
        code = strip_c_comments_and_strings(raw)
        tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))

        bad_alloc = sorted(banned_alloc & tokens)
        assert not bad_alloc, f"{name} contains banned allocators: {bad_alloc}"
        bad_128 = sorted(banned_128 & tokens)
        assert not bad_128, f"{name} contains non-MSVC 128-bit types: {bad_128}"
        for inc in ("stdlib.h", "math.h"):
            assert not re.search(rf"#\s*include\s*<{re.escape(inc)}>", raw), (
                f"{name} must not include <{inc}>"
            )
        if name != "zcvid_ultra_mem.h":
            bad_flt = sorted(banned_floats & tokens)
            assert not bad_flt, f"{name} contains floating-point types: {bad_flt}"
        if name in strict_no_posix:
            for pinc in posix_headers:
                assert not re.search(rf"#\s*include\s*<{re.escape(pinc)}>", raw), (
                    f"{name} must not include POSIX header <{pinc}>"
                )

    # Verify ARM64/MSVC/AVX2/scalar portability guards in zcvid_gf256_simd.h
    gf_raw = (CSRC_DIR / "zcvid_gf256_simd.h").read_text(encoding="utf-8")
    for guard in (
        "ZC_GF256_FORCE_SCALAR",
        "__AVX2__",
        "_mm256_shuffle_epi8",
        "__aarch64__",
        "_M_ARM64",
        "_MSC_VER",
        "arm64_neon.h",
        "arm_neon.h",
        "vqtbl1q_u8",
        "ZC_GF256_INV_0X1D",
        "zc_gf256_build_nibble_luts",
        "zc_gf256_muladd_buf",
    ):
        assert guard in gf_raw, f"zcvid_gf256_simd.h missing portability/API marker `{guard}`"

    # Verify stdlib/std/cpu.zc bumped to 512u32, 0 mut, canonical syntax & fmt
    cpu_zc = STDLIB_DIR / "cpu.zc"
    cpu_raw = cpu_zc.read_text(encoding="utf-8")
    assert re.search(r"pub\s+const\s+MAX_THREADS\s*:\s*u32\s*:=\s*512u32\b", cpu_raw), (
        "stdlib/std/cpu.zc must set MAX_THREADS := 512u32"
    )
    cpu_code = strip_c_comments_and_strings(cpu_raw)
    cpu_tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", cpu_code))
    for banned_kw in ("mut", "let", "match", "break", "continue"):
        assert banned_kw not in cpu_tokens, f"stdlib/std/cpu.zc contains `{banned_kw}`"
    assert "::" not in cpu_code, "stdlib/std/cpu.zc contains legacy `::` syntax"

    run_checked([str(ZC_BIN), "fmt", "--check", str(cpu_zc)], "zc fmt --check std/cpu.zc")
    run_checked(
        [str(ZCLANG_BIN), "--strict-syntax", "--check-only", str(cpu_zc)],
        "zclang --strict-syntax std/cpu.zc",
    )
    print("[PASS] Suite 1 (Static Audits & std/cpu.zc 512T): 0 malloc/<stdlib.h>/<math.h>/__int128/float, portable SIMD guards, zc fmt & --strict-syntax OK")


# ============================================================================
# Suite 2: Empty-TU Strict ISO C11 Compilation Matrix + Zero-DIV ASM Audit
# ============================================================================

def suite_2_empty_tu_and_zero_div_asm() -> None:
    cc = find_cc()
    strict_flags = [
        "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
        "-Wpedantic", "-Wvla", "-Wshadow", "-c",
    ]
    cases = [
        ("zcvid_gf256_simd.h", []),
        ("zcvid_gf256_simd.h", ["-DZC_GF256_FORCE_SCALAR"]),
        ("zcrudp_fec_ge.h", []),
        ("zcvid_ultra_mem.h", []),
        ("zcvid_bridge_shm.h", []),
        ("zcvid_bridge_shm.h", ["-DZC_BRIDGE_IMPLEMENTATION"]),
        ("zcvid_sim_dst.h", []),
        ("zcvid_morton_tile.h", []),
    ]
    with tempfile.TemporaryDirectory(prefix="zc_rt_empty_") as td:
        tdir = Path(td)
        for idx, (hdr, extra) in enumerate(cases):
            src = tdir / f"empty_{idx}.c"
            obj = tdir / f"empty_{idx}.o"
            src.write_text(
                f'#include "{hdr}"\nint zc_empty_tu_{idx}(void) {{ return 0; }}\n',
                encoding="utf-8",
            )
            run_checked(
                [cc, *strict_flags, *extra, f"-I{CSRC_DIR}", str(src), "-o", str(obj)],
                f"empty-tu:{hdr}{''.join(extra)}",
                require_empty_stderr=True,
            )

        # Verify ZERO hardware div instructions in Montgomery PolyMAC hot loops
        asm_src = tdir / "pmac_asm.c"
        asm_out = tdir / "pmac_asm.s"
        asm_src.write_text(
            '#include "zcvid_bridge_shm.h"\n'
            "void audit_pmac_update(const uint8_t *d, size_t n, const ZcBridgePolyMacKey *k,\n"
            "                       uint32_t *h1, uint32_t *h2) {\n"
            "    zc_bridge_polymac_update_prepared(d, n, k, h1, h2);\n"
            "}\n"
            "uint64_t audit_pmac_fused(uint8_t *dst, const uint8_t *src, size_t n,\n"
            "                          uint32_t h1, uint32_t h2, const ZcBridgePolyMacKey *k) {\n"
            "    return zc_bridge_read_once_and_polymac_prepared(dst, src, n, h1, h2, k);\n"
            "}\n",
            encoding="utf-8",
        )
        run_checked(
            [cc, "-std=c11", "-O3", "-S", f"-I{CSRC_DIR}", str(asm_src), "-o", str(asm_out)],
            "asm-audit:montgomery-polymac",
        )
        asm_text = asm_out.read_text(encoding="utf-8")
        div_insns = re.findall(r"^\s+(?:udiv|sdiv|divq|idivq|divl|idivl)\b", asm_text, re.MULTILINE)
        assert not div_insns, f"Unexpected hardware division instructions in Montgomery PolyMAC: {div_insns}"

    print("[PASS] Suite 2 (Empty-TU Strict C11 Matrix & Zero-DIV ASM Audit): 8/8 strict builds clean, 0 hardware div instructions in PolyMAC hot loops")


# ============================================================================
# Suite 3: Exhaustive Correctness (O3, ASan+UBSan, FORCE_SCALAR) + Python Parity
# ============================================================================

C_TEST_HARNESS = r"""
#include "zcvid_bridge_shm.h"
#include "zcvid_gf256_simd.h"
#include "zcrudp_fec_ge.h"
#include "zcvid_ultra_mem.h"
#include "zcvid_sim_dst.h"
#include "zcvid_morton_tile.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint8_t ref_gf256_mul(uint8_t a, uint8_t b, uint8_t poly) {
    uint8_t p = 0U;
    for (unsigned i = 0U; i < 8U; ++i) {
        if (b & 1U) {
            p ^= a;
        }
        uint8_t hi = (uint8_t)(a & 0x80U);
        a = (uint8_t)((uint8_t)(a << 1U) ^ (hi ? poly : 0U));
        b = (uint8_t)(b >> 1U);
    }
    return p;
}

static uint8_t ref_gf256_inv_0x1d(uint8_t a) {
    uint8_t acc = 1U;
    uint8_t p = a;
    for (unsigned bit = 1U; bit < 8U; ++bit) {
        p = ref_gf256_mul(p, p, 0x1DU);
        acc = ref_gf256_mul(acc, p, 0x1DU);
    }
    return (a <= 1U) ? a : acc;
}

static void test_gf256_and_catalytic_and_cauchy(void) {
    /* 1. Verify full 256-entry 0x1D inverse LUT */
    assert(zcrudp_gf256_inv(0U) == 0U);
    for (unsigned a = 1U; a < 256U; ++a) {
        uint8_t inv = zcrudp_gf256_inv((uint8_t)a);
        assert(inv == ref_gf256_inv_0x1d((uint8_t)a));
        assert(ref_gf256_mul((uint8_t)a, inv, 0x1DU) == 1U);
    }

    /* 2. Exhaustively verify nibble LUTs for BOTH 0x1D and 0x1B (2 * 65536 pairs) */
    const uint8_t polys[2] = { ZC_GF256_POLY_0X1D, ZC_GF256_POLY_0X1B };
    for (unsigned pi = 0U; pi < 2U; ++pi) {
        uint8_t poly = polys[pi];
        for (unsigned c = 0U; c < 256U; ++c) {
            uint8_t lo[16], hi[16];
            zc_gf256_build_nibble_luts((uint8_t)c, poly, lo, hi);
            for (unsigned x = 0U; x < 256U; ++x) {
                uint8_t got = (uint8_t)(lo[x & 0x0FU] ^ hi[x >> 4U]);
                uint8_t exp = ref_gf256_mul((uint8_t)x, (uint8_t)c, poly);
                assert(got == exp);
            }
        }
    }

    /* 3. Verify zc_gf256_muladd_buf across unaligned & tail lengths for both polynomials */
    static const size_t lengths[] = {
        0U, 1U, 2U, 3U, 4U, 7U, 15U, 16U, 17U, 31U, 32U, 33U, 47U, 48U,
        63U, 64U, 65U, 127U, 128U, 255U, 1024U, 4099U
    };
    static const uint8_t coeffs[] = { 0U, 1U, 2U, 3U, 0x53U, 0xCAU, 0xFFU };
    static uint8_t src[4104];
    static uint8_t dst_got[4104];
    static uint8_t dst_ref[4104];
    static uint8_t dirty_orig[4104];

    for (size_t i = 0U; i < sizeof(src); ++i) {
        src[i] = (uint8_t)((i * 73U + 19U) & 0xFFU);
        dirty_orig[i] = (uint8_t)((i * 131U + 0xA5U) & 0xFFU);
    }

    for (unsigned pi = 0U; pi < 2U; ++pi) {
        uint8_t poly = polys[pi];
        for (size_t li = 0U; li < sizeof(lengths) / sizeof(lengths[0]); ++li) {
            size_t len = lengths[li];
            for (size_t ci = 0U; ci < sizeof(coeffs); ++ci) {
                uint8_t coeff = coeffs[ci];
                memcpy(dst_got, dirty_orig, len);
                memcpy(dst_ref, dirty_orig, len);
                zc_gf256_muladd_buf(dst_got, src, len, coeff, poly);
                for (size_t i = 0U; i < len; ++i) {
                    dst_ref[i] = (uint8_t)(dst_ref[i] ^ ref_gf256_mul(src[i], coeff, poly));
                }
                assert(memcmp(dst_got, dst_ref, len) == 0);
            }
        }
    }

    /* 4. Verify zcrudp_cauchy_muladd_buf */
    assert(zcrudp_cauchy_muladd_buf(NULL, src, 16U, 0U, 0U) == -1);
    assert(zcrudp_cauchy_muladd_buf(dst_got, NULL, 16U, 0U, 0U) == -1);
    assert(zcrudp_cauchy_muladd_buf(NULL, NULL, 0U, 0U, 0U) == 0);
    for (uint16_t r = 0U; r < 8U; ++r) {
        for (uint16_t s = 0U; s < 8U; ++s) {
            size_t len = 137U + (size_t)r * 31U;
            memcpy(dst_got, dirty_orig, len);
            memcpy(dst_ref, dirty_orig, len);
            assert(zcrudp_cauchy_muladd_buf(dst_got, src, len, r, s) == 0);
            uint8_t c = zcrudp_cauchy_coeff(r, s);
            for (size_t i = 0U; i < len; ++i) {
                dst_ref[i] = (uint8_t)(dst_ref[i] ^ zcrudp_gf256_mul(src[i], c));
            }
            assert(memcmp(dst_got, dst_ref, len) == 0);
        }
    }

    /* 5. Verify vectorized Catalytic GF(256) shear gate: exact match + 100% restoration + overlap reject */
    for (size_t li = 0U; li < sizeof(lengths) / sizeof(lengths[0]); ++li) {
        size_t len = lengths[li];
        for (size_t ci = 0U; ci < sizeof(coeffs); ++ci) {
            uint8_t coeff = coeffs[ci];
            memcpy(dst_got, dirty_orig, len);
            memcpy(dst_ref, dirty_orig, len);
            assert(zc_cat_gf256_madd_slice(dst_got, src, len, coeff));
            for (size_t i = 0U; i < len; ++i) {
                dst_ref[i] = (uint8_t)(dst_ref[i] ^ zc_cat_gf256_mul(src[i], coeff));
            }
            assert(memcmp(dst_got, dst_ref, len) == 0);
            /* Applying twice MUST restore 100% of dirty_orig verbatim */
            assert(zc_cat_gf256_madd_slice(dst_got, src, len, coeff));
            assert(memcmp(dst_got, dirty_orig, len) == 0);
        }
    }
    /* Overlap safety check */
    memcpy(dst_got, dirty_orig, 128U);
    assert(!zc_cat_gf256_madd_slice(dst_got, dst_got, 64U, 0x53U));
    assert(!zc_cat_gf256_madd_slice(dst_got + 16U, dst_got, 64U, 0x53U));
    assert(!zc_cat_gf256_madd_slice(dst_got, dst_got + 16U, 64U, 0x53U));
    assert(memcmp(dst_got, dirty_orig, 128U) == 0);
    printf("[OK] GF(256) SIMD (%s) + ZCRUDP Cauchy + Catalytic shear gate verified\n",
           zc_gf256_simd_backend());
}

static void test_montgomery_polymac_parity(void) {
    /* 1. Frozen Bridge v2 Golden Vector */
    ZcBridgeMsgHdr gh;
    gh.magic = ZC_BRIDGE_HDR_MAGIC;
    gh.schema_version = 1U;
    gh.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
    gh.msg_type = 42U;
    gh.payload_len = 4U;
    gh.seq = 7U;
    gh.payload_tag = 0U;
    const uint8_t gp[4] = { 'A', 'B', 'C', 'D' };
    uint64_t gtag = zc_bridge_compute_polymac(
        &gh, gp, 4U, 0x0123456789ABCDEFULL, 0xFEDCBA9876543210ULL);
    assert(gtag == 0x281777F12ACFE74EULL);

    /* 2. Exhaustive parity vs naive byte-by-byte across lengths 0..127 & large lengths */
    static const uint64_t k1s[4] = {
        0x0123456789ABCDEFULL, 0ULL, UINT64_MAX, 0xCAFEBABEDEADBEEFULL
    };
    static const uint64_t k2s[4] = {
        0xFEDCBA9876543210ULL, 1ULL, UINT64_MAX - 1ULL, 0x13579BDF2468ACE0ULL
    };
    static uint8_t payload[1040];
    static uint8_t dst_copy[1040];
    for (size_t i = 0U; i < sizeof(payload); ++i) {
        payload[i] = (uint8_t)((i * 29U + 7U) & 0xFFU);
    }

    for (unsigned ki = 0U; ki < 4U; ++ki) {
        ZcBridgePolyMacKey pmk;
        zc_bridge_polymac_prepare_key(k1s[ki], k2s[ki], &pmk);
        uint32_t dk1 = 0U, dk2 = 0U, dn1 = 0U, dn2 = 0U;
        zc_bridge_polymac_derive_keys(k1s[ki], k2s[ki], &dk1, &dk2, &dn1, &dn2);

        for (uint32_t len = 0U; len <= 135U; ++len) {
            ZcBridgeMsgHdr h;
            h.magic = ZC_BRIDGE_HDR_MAGIC;
            h.schema_version = 1U;
            h.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
            h.msg_type = 100U + len;
            h.payload_len = len;
            h.seq = (uint64_t)len + 1ULL;
            h.payload_tag = 0U;

            uint64_t mont_tag = zc_bridge_compute_polymac_prepared(&h, payload, len, &pmk);

            /* Naive byte-by-byte reference */
            uint8_t prefix[24];
            zc_bridge_encode_hdr_prefix(&h, len, prefix);
            uint32_t nh1 = dn1, nh2 = dn2;
            zc_bridge_polymac_update_bytes(prefix, sizeof(prefix), dk1, dk2, &nh1, &nh2);
            if (len > 0U) {
                zc_bridge_polymac_update_bytes(payload, (size_t)len, dk1, dk2, &nh1, &nh2);
            }
            uint64_t naive_tag = (((uint64_t)nh1) << 31U) | (uint64_t)nh2;
            assert(mont_tag == naive_tag);

            /* Fused read-once + Montgomery PolyMAC parity */
            uint32_t fh1 = dn1, fh2 = dn2;
            zc_bridge_polymac_update_prepared(prefix, sizeof(prefix), &pmk, &fh1, &fh2);
            uint64_t fused_tag = zc_bridge_read_once_and_polymac_prepared(
                dst_copy, payload, (size_t)len, fh1, fh2, &pmk);
            assert(fused_tag == naive_tag);
            if (len > 0U) {
                assert(memcmp(dst_copy, payload, (size_t)len) == 0);
            }
        }
    }

    /* Emit 104 vectors for Python exact-int verification */
    for (uint32_t len = 0U; len < 104U; ++len) {
        ZcBridgeMsgHdr h;
        h.magic = ZC_BRIDGE_HDR_MAGIC;
        h.schema_version = 1U;
        h.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
        h.msg_type = 77U + len;
        h.payload_len = len;
        h.seq = 1000ULL + (uint64_t)len;
        h.payload_tag = 0U;
        uint64_t tag = zc_bridge_compute_polymac(
            &h, payload, len, 0x0123456789ABCDEFULL, 0xFEDCBA9876543210ULL);
        printf("PMAC_VEC %u %016llx\n", len, (unsigned long long)tag);
    }
    printf("[OK] Zero-DIV Montgomery PolyMAC parity verified (golden=0x%016llx)\n",
           (unsigned long long)gtag);
}

static void run_sim_scenario(ZcSimWorld *w, uint64_t seed, bool enable_pmac,
                             uint64_t k1, uint64_t k2, uint32_t timer_tag) {
    assert(zc_sim_world_init(w, seed, 4U) == ZC_SIM_OK);
    if (enable_pmac) {
        assert(zc_sim_enable_polymac_trace(w, k1, k2) == ZC_SIM_OK);
    }
    const uint8_t msg[8] = { 1U, 2U, 3U, 4U, 5U, 6U, 7U, 8U };
    assert(zc_sim_net_send(w, 0U, 1U, 42U, msg, 8U) == 1);
    assert(zc_sim_schedule_timer(w, 2U, 5000ULL, timer_tag, 7U) == ZC_SIM_OK);
    ZcSimEvent ev;
    while (zc_sim_step(w, &ev) == ZC_SIM_OK) {
        zc_sim_trace_mix_u64(w, ev.seq_id ^ (uint64_t)ev.tag);
    }
    zc_sim_trace_mix_bytes(w, msg, sizeof(msg));
}

static void test_sim_dst_polymac(void) {
    static ZcSimWorld w_legacy;
    static ZcSimWorld w_pmac_a;
    static ZcSimWorld w_pmac_b;
    static ZcSimWorld w_key2;
    static ZcSimWorld w_tamper;

    run_sim_scenario(&w_legacy, 0xD57001ULL, false, 0ULL, 0ULL, 99U);
    assert(zc_sim_trace_polymac(&w_legacy) == 0ULL);

    run_sim_scenario(&w_pmac_a, 0xD57001ULL, true, 0x1111222233334444ULL, 0x5555666677778888ULL, 99U);
    run_sim_scenario(&w_pmac_b, 0xD57001ULL, true, 0x1111222233334444ULL, 0x5555666677778888ULL, 99U);
    run_sim_scenario(&w_key2,   0xD57001ULL, true, 0x1111222233334445ULL, 0x5555666677778888ULL, 99U);
    run_sim_scenario(&w_tamper, 0xD57001ULL, true, 0x1111222233334444ULL, 0x5555666677778888ULL, 100U);

    /* Legacy FNV-1a trace_digest MUST be 100% identical regardless of PolyMAC enable */
    assert(zc_sim_trace_digest(&w_legacy) == zc_sim_trace_digest(&w_pmac_a));
    assert(zc_sim_trace_digest(&w_pmac_a) == zc_sim_trace_digest(&w_key2));

    /* Keyed PolyMAC commitment: deterministic, non-zero, key-sensitive, tamper-detecting */
    uint64_t pm_a = zc_sim_trace_polymac(&w_pmac_a);
    uint64_t pm_b = zc_sim_trace_polymac(&w_pmac_b);
    uint64_t pm_k2 = zc_sim_trace_polymac(&w_key2);
    uint64_t pm_t = zc_sim_trace_polymac(&w_tamper);
    assert(pm_a != 0ULL);
    assert(pm_a == pm_b);
    assert(w_pmac_a.polymac_h1 == w_pmac_b.polymac_h1);
    assert(w_pmac_a.polymac_h2 == w_pmac_b.polymac_h2);
    assert(pm_a != pm_k2);
    assert(pm_a != pm_t);
    assert(zc_sim_enable_polymac_trace(NULL, 1ULL, 2ULL) == ZC_SIM_ERR_ARG);
    assert(zc_sim_trace_polymac(NULL) == 0ULL);
    printf("[OK] SimDST dual FNV-1a + Keyed PolyMAC verified (pmac=0x%016llx)\n",
           (unsigned long long)pm_a);
}

static void test_morton_xor_swizzle_bijection(void) {
    /* 1. Self-inverse involution & column bank conflict-freedom */
    for (uint32_t shift = 2U; shift <= 5U; ++shift) {
        uint32_t B = 1U << shift;
        uint32_t mask = B - 1U;
        for (uint32_t lx = 0U; lx < B; ++lx) {
            uint32_t col_seen = 0U;
            for (uint32_t ly = 0U; ly < B; ++ly) {
                uint32_t sw = zc_morton_xor_swizzle_col(ly, lx, mask);
                assert(sw < B);
                assert(zc_morton_xor_swizzle_col(ly, sw, mask) == lx);
                col_seen |= (1U << sw);
            }
            /* Every bank 0..B-1 hit exactly once on column traversal (0 conflicts!) */
            assert(col_seen == (uint32_t)((1ULL << B) - 1ULL));
        }
    }

    /* 2. Full bijection across 64x64 and 256x256 grids with tile_shift in {3, 4, 5} */
    static uint8_t seen[256U * 256U];
    const uint32_t dims[2] = { 64U, 256U };
    for (unsigned di = 0U; di < 2U; ++di) {
        uint32_t N = dims[di];
        for (uint32_t shift = 3U; shift <= 5U; ++shift) {
            ZcMortonGrid2D g;
            assert(zc_morton_grid_init(&g, N, N, shift));
            size_t total = (size_t)N * (size_t)N;
            /* Zero-padding guarantee for power-of-two grids */
            assert(zc_morton_grid_required_elems(&g) == total);
            memset(seen, 0, total);
            for (uint32_t y = 0U; y < N; ++y) {
                for (uint32_t x = 0U; x < N; ++x) {
                    size_t idx = zc_morton_swizzled_idx(&g, y, x);
                    assert(idx < total);
                    assert(seen[idx] == 0U);
                    seen[idx] = 1U;
                    uint32_t ry = 0U, rx = 0U;
                    zc_morton_swizzled_decode(&g, idx, &ry, &rx);
                    assert(ry == y && rx == x);
                }
            }
            for (size_t k = 0U; k < total; ++k) {
                assert(seen[k] == 1U);
            }
        }
    }
    printf("[OK] Morton + XOR-involution 0-padding bijection verified across 64x64 & 256x256\n");
}

int main(void) {
    test_gf256_and_catalytic_and_cauchy();
    test_montgomery_polymac_parity();
    test_sim_dst_polymac();
    test_morton_xor_swizzle_bijection();
    printf("ALL RUNTIME INTERCONNECT CORRECTNESS TESTS PASSED\n");
    return 0;
}
"""


def suite_3_correctness_and_sanitizers() -> None:
    cc = find_cc()
    payload_bytes = bytes((i * 29 + 7) & 0xFF for i in range(104))

    with tempfile.TemporaryDirectory(prefix="zc_rt_test_") as td:
        tdir = Path(td)
        src = tdir / "test_interconnects.c"
        src.write_text(C_TEST_HARNESS, encoding="utf-8")

        builds = [
            (
                "o3-simd",
                ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wvla", "-Wshadow", "-UNDEBUG"],
            ),
            (
                "o3-force-scalar",
                ["-std=c11", "-O3", "-DZC_GF256_FORCE_SCALAR", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wvla", "-Wshadow", "-UNDEBUG"],
            ),
            (
                "asan-ubsan",
                ["-std=c11", "-O1", "-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-Wvla", "-Wshadow", "-UNDEBUG"],
            ),
        ]
        for label, flags in builds:
            exe = tdir / f"test_{label}"
            run_checked(
                [cc, *flags, f"-I{CSRC_DIR}", str(src), "-o", str(exe)],
                f"compile:{label}",
                require_empty_stderr=True,
            )
            out = run_checked([str(exe)], f"run:{label}")
            assert "ALL RUNTIME INTERCONNECT CORRECTNESS TESTS PASSED" in out

            # Verify all 104 emitted PolyMAC vectors against exact Python arbitrary-precision int
            vec_count = 0
            for ln in out.splitlines():
                if ln.startswith("PMAC_VEC "):
                    parts = ln.split()
                    length = int(parts[1])
                    got = int(parts[2], 16)
                    exp = py_polymac_tag(
                        0x5A434252,
                        1,
                        4,
                        77 + length,
                        1000 + length,
                        payload_bytes[:length],
                        0x0123456789ABCDEF,
                        0xFEDCBA9876543210,
                    )
                    assert got == exp, f"[{label}] PolyMAC mismatch at len={length}: got={got:#x} exp={exp:#x}"
                    vec_count += 1
            assert vec_count == 104, f"[{label}] Expected 104 PolyMAC vectors, got {vec_count}"

        # Double-check golden vector in Python too
        py_gold = py_polymac_tag(
            0x5A434252, 1, 4, 42, 7, b"ABCD", 0x0123456789ABCDEF, 0xFEDCBA9876543210
        )
        assert py_gold == GOLDEN_TAG, f"Python golden tag mismatch: {py_gold:#x}"

    print("[PASS] Suite 3 (Correctness, ASan+UBSan, FORCE_SCALAR & 104+ Python PolyMAC Vectors): ALL PASSED")


# ============================================================================
# Suite 4: Real ARM64 / Host Benchmarks (GF256 SIMD vs Scalar, PolyMAC, Catalytic)
# ============================================================================

C_BENCH_HARNESS = r"""
#include "zcvid_bridge_shm.h"
#include "zcvid_gf256_simd.h"
#include "zcvid_ultra_mem.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static volatile uint64_t g_sink = 0ULL;

/* Reference pre-upgrade 8-byte Horner PolyMAC using hardware `%` modulo */
static void ref_div_polymac_update(
    const uint8_t *data,
    size_t len,
    const ZcBridgePolyMacKey *pmk,
    uint32_t *io_h1,
    uint32_t *io_h2
) {
    uint64_t h1 = (uint64_t)(*io_h1);
    uint64_t h2 = (uint64_t)(*io_h2);
    const uint64_t p1_1 = (uint64_t)pmk->k1_pow[0];
    const uint64_t p1_2 = (uint64_t)pmk->k1_pow[1];
    const uint64_t p1_3 = (uint64_t)pmk->k1_pow[2];
    const uint64_t p1_4 = (uint64_t)pmk->k1_pow[3];
    const uint64_t p1_5 = (uint64_t)pmk->k1_pow[4];
    const uint64_t p1_6 = (uint64_t)pmk->k1_pow[5];
    const uint64_t p1_7 = (uint64_t)pmk->k1_pow[6];
    const uint64_t p1_8 = (uint64_t)pmk->k1_pow[7];
    const uint64_t p2_1 = (uint64_t)pmk->k2_pow[0];
    const uint64_t p2_2 = (uint64_t)pmk->k2_pow[1];
    const uint64_t p2_3 = (uint64_t)pmk->k2_pow[2];
    const uint64_t p2_4 = (uint64_t)pmk->k2_pow[3];
    const uint64_t p2_5 = (uint64_t)pmk->k2_pow[4];
    const uint64_t p2_6 = (uint64_t)pmk->k2_pow[5];
    const uint64_t p2_7 = (uint64_t)pmk->k2_pow[6];
    const uint64_t p2_8 = (uint64_t)pmk->k2_pow[7];
    size_t i = 0U;
    while (i + 8U <= len) {
        uint64_t x0 = (uint64_t)data[i + 0U] + 1ULL;
        uint64_t x1 = (uint64_t)data[i + 1U] + 1ULL;
        uint64_t x2 = (uint64_t)data[i + 2U] + 1ULL;
        uint64_t x3 = (uint64_t)data[i + 3U] + 1ULL;
        uint64_t x4 = (uint64_t)data[i + 4U] + 1ULL;
        uint64_t x5 = (uint64_t)data[i + 5U] + 1ULL;
        uint64_t x6 = (uint64_t)data[i + 6U] + 1ULL;
        uint64_t x7 = (uint64_t)data[i + 7U] + 1ULL;
        uint64_t t1 = x0 * p1_7 + x1 * p1_6 + x2 * p1_5 + x3 * p1_4 +
                      x4 * p1_3 + x5 * p1_2 + x6 * p1_1 + x7;
        uint64_t t2 = x0 * p2_7 + x1 * p2_6 + x2 * p2_5 + x3 * p2_4 +
                      x4 * p2_3 + x5 * p2_2 + x6 * p2_1 + x7;
        h1 = (h1 * p1_8 + t1) % (uint64_t)ZC_BRIDGE_PMAC_P1;
        h2 = (h2 * p2_8 + t2) % (uint64_t)ZC_BRIDGE_PMAC_P2;
        i += 8U;
    }
    while (i < len) {
        uint64_t b1 = (uint64_t)data[i] + 1ULL;
        h1 = (h1 * p1_1 + b1) % (uint64_t)ZC_BRIDGE_PMAC_P1;
        h2 = (h2 * p2_1 + b1) % (uint64_t)ZC_BRIDGE_PMAC_P2;
        ++i;
    }
    *io_h1 = (uint32_t)h1;
    *io_h2 = (uint32_t)h2;
}

static void print_ns_tenths(const char *label, uint64_t dt_ns, uint64_t iters) {
    uint64_t tenths = (dt_ns * 10ULL + iters / 2ULL) / iters;
    printf("BENCH %-42s : %llu.%llu ns/op\n",
           label,
           (unsigned long long)(tenths / 10ULL),
           (unsigned long long)(tenths % 10ULL));
}

static void bench_shm_polymac(uint32_t sz, uint64_t iters, const char *label) {
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 64U, sz, 1U) == ZC_BRIDGE_OK);
    assert(zc_bridge_channel_set_auth_key(&ch, 0x0123456789ABCDEFULL, 0xFEDCBA9876543210ULL) == ZC_BRIDGE_OK);
    static uint8_t tx[2048];
    static uint8_t rx[2048];
    for (uint32_t i = 0U; i < sz; ++i) {
        tx[i] = (uint8_t)(i * 37U + 11U);
    }
    ZcBridgeMsgHdr hdr;
    uint64_t acc = 0ULL;
    for (uint64_t k = 0U; k < 2000U; ++k) {
        tx[0] = (uint8_t)k;
        assert(zc_bridge_send(&ch, 1U, 0U, tx, sz) == ZC_BRIDGE_OK);
        assert(zc_bridge_recv_untrusted(&ch, rx, sz, &hdr) == ZC_BRIDGE_OK);
        acc += rx[0];
    }
    uint64_t t0 = now_ns();
    for (uint64_t k = 0U; k < iters; ++k) {
        tx[0] = (uint8_t)k;
        assert(zc_bridge_send(&ch, 1U, 0U, tx, sz) == ZC_BRIDGE_OK);
        assert(zc_bridge_recv_untrusted(&ch, rx, sz, &hdr) == ZC_BRIDGE_OK);
        acc += rx[0];
    }
    uint64_t t1 = now_ns();
    g_sink ^= acc;
    zc_bridge_channel_close(&ch);
    print_ns_tenths(label, t1 - t0, iters);
}

int main(void) {
    static uint8_t src[4096];
    static uint8_t dst[4096];
    for (size_t i = 0U; i < 4096U; ++i) {
        src[i] = (uint8_t)((i * 53U + 17U) & 0xFFU);
        dst[i] = (uint8_t)((i * 97U + 3U) & 0xFFU);
    }

    /* 1. GF(256) 4096B muladd: active backend vs naive 8-iter scalar (runtime-varying coeff) */
    const uint64_t gf_iters = 40001ULL;
    uint64_t t0 = now_ns();
    for (uint64_t k = 0U; k < gf_iters; ++k) {
        uint8_t c = (uint8_t)((k % 253U) + 2U);
        zc_gf256_muladd_buf(dst, src, 4096U, c, ZC_GF256_POLY_0X1D);
    }
    uint64_t t1 = now_ns();
    g_sink ^= dst[0] ^ dst[4095];
    char lbl[64];
    snprintf(lbl, sizeof(lbl), "GF256 4KB muladd (%s)", zc_gf256_simd_backend());
    print_ns_tenths(lbl, t1 - t0, gf_iters);

    const uint64_t naive_iters = 5001ULL;
    volatile uint8_t poly_rt = ZC_GF256_POLY_0X1D;
    t0 = now_ns();
    for (uint64_t k = 0U; k < naive_iters; ++k) {
        uint8_t c = (uint8_t)((k % 253U) + 2U);
        uint8_t p = poly_rt;
        for (size_t i = 0U; i < 4096U; ++i) {
            dst[i] = (uint8_t)(dst[i] ^ zc_gf256_mul_poly(src[i], c, p));
        }
        g_sink ^= dst[k & 4095U];
    }
    t1 = now_ns();
    print_ns_tenths("GF256 4KB muladd (naive 8-iter)", t1 - t0, naive_iters);

    /* 2. Catalytic 4096B double-shear (apply + uncompute): SIMD vs scalar zc_cat_gf256_mul */
    const uint64_t cat_iters = 20001ULL;
    t0 = now_ns();
    for (uint64_t k = 0U; k < cat_iters; ++k) {
        uint8_t c = (uint8_t)((k % 253U) + 2U);
        assert(zc_cat_gf256_madd_slice(dst, src, 4096U, c));
        g_sink ^= dst[k & 4095U];
        assert(zc_cat_gf256_madd_slice(dst, src, 4096U, c));
    }
    t1 = now_ns();
    g_sink ^= dst[1];
    snprintf(lbl, sizeof(lbl), "Catalytic 4KB 2x-shear (%s)", zc_gf256_simd_backend());
    print_ns_tenths(lbl, t1 - t0, cat_iters);

    const uint64_t cat_scalar_iters = 2501ULL;
    t0 = now_ns();
    for (uint64_t k = 0U; k < cat_scalar_iters; ++k) {
        uint8_t c = (uint8_t)((k % 253U) + 2U);
        for (size_t i = 0U; i < 4096U; ++i) {
            dst[i] = (uint8_t)(dst[i] ^ zc_cat_gf256_mul(src[i], c));
        }
        g_sink ^= dst[k & 4095U];
        for (size_t i = 0U; i < 4096U; ++i) {
            dst[i] = (uint8_t)(dst[i] ^ zc_cat_gf256_mul(src[i], c));
        }
    }
    t1 = now_ns();
    g_sink ^= dst[1];
    print_ns_tenths("Catalytic 4KB 2x-shear (scalar 8-iter)", t1 - t0, cat_scalar_iters);

    /* 3. PolyMAC kernel: 8B `%` division vs Zero-DIV 2-adic Montgomery REDC (1024B) */
    ZcBridgePolyMacKey pmk;
    zc_bridge_polymac_prepare_key(0x0123456789ABCDEFULL, 0xFEDCBA9876543210ULL, &pmk);
    const uint64_t pm_iters = 100000ULL;
    uint32_t h1 = pmk.nonce1, h2 = pmk.nonce2;
    t0 = now_ns();
    for (uint64_t k = 0U; k < pm_iters; ++k) {
        ref_div_polymac_update(src, 1024U, &pmk, &h1, &h2);
    }
    t1 = now_ns();
    uint32_t ref_h1 = h1, ref_h2 = h2;
    print_ns_tenths("PolyMAC 1024B kernel (8B % div)", t1 - t0, pm_iters);

    h1 = pmk.nonce1;
    h2 = pmk.nonce2;
    t0 = now_ns();
    for (uint64_t k = 0U; k < pm_iters; ++k) {
        zc_bridge_polymac_update_prepared(src, 1024U, &pmk, &h1, &h2);
    }
    t1 = now_ns();
    assert(h1 == ref_h1 && h2 == ref_h2);
    g_sink ^= ((uint64_t)h1 << 31U) | (uint64_t)h2;
    print_ns_tenths("PolyMAC 1024B kernel (Zero-DIV Mont)", t1 - t0, pm_iters);

    /* 4. Live Bridge v2 SHM untrusted Keyed PolyMAC roundtrip (64B & 1024B) */
    bench_shm_polymac(64U, 200000ULL, "Bridge v2 shm(untrusted,PolyMAC) 64B");
    bench_shm_polymac(1024U, 100000ULL, "Bridge v2 shm(untrusted,PolyMAC) 1024B");
    return 0;
}
"""


def suite_4_benchmarks() -> None:
    cc = find_cc()
    with tempfile.TemporaryDirectory(prefix="zc_rt_bench_") as td:
        tdir = Path(td)
        src = tdir / "bench_interconnects.c"
        src.write_text(C_BENCH_HARNESS, encoding="utf-8")

        exe_simd = tdir / "bench_simd"
        exe_scalar = tdir / "bench_scalar"
        run_checked(
            [cc, "-std=c11", "-O3", f"-I{CSRC_DIR}", str(src), "-o", str(exe_simd)],
            "compile:bench-simd",
        )
        run_checked(
            [cc, "-std=c11", "-O3", "-DZC_GF256_FORCE_SCALAR", f"-I{CSRC_DIR}", str(src), "-o", str(exe_scalar)],
            "compile:bench-scalar",
        )
        out_simd = run_checked([str(exe_simd)], "run:bench-simd")
        out_scalar = run_checked([str(exe_scalar)], "run:bench-scalar")

        print("[PASS] Suite 4 (Real Host Benchmarks):")
        for ln in out_simd.splitlines():
            if ln.startswith("BENCH "):
                print(f"       {ln}")
        for ln in out_scalar.splitlines():
            if ln.startswith("BENCH GF256 4KB muladd (scalar)") or ln.startswith("BENCH Catalytic 4KB 2x-shear (scalar)"):
                print(f"       {ln} [FORCE_SCALAR]")


def main() -> int:
    suite_1_static_audits()
    suite_2_empty_tu_and_zero_div_asm()
    suite_3_correctness_and_sanitizers()
    suite_4_benchmarks()
    print("\nALL RUNTIME INTERCONNECTS VERIFICATION SUITES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
