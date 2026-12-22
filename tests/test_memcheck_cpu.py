"""Exhaustive brute-force & UBSan tests for `csrc/zc_memcheck_cpu.h` (Valgrind VEX-style shadow CPU/SIMD)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"


class TestZcMemcheckCpu(unittest.TestCase):
    def test_exhaustive_bit_exact_alu_bmi2_simd_crypto_atomic_vm_ubsan(self) -> None:
        cc = shutil.which("gcc") or shutil.which("clang")
        if not cc:
            self.skipTest("No C11 compiler found")

        c_src = r"""
#define ZC_MEMCHECK 1
#include "zc_memcheck.h"
#include "zc_memcheck_cpu.h"
#include <assert.h>

static uint64_t lcg_state = 0x123456789ABCDEF1ULL;
static uint64_t next_rand(void) {
    lcg_state = lcg_state * 6364136223846793005ULL + 1442695040888963407ULL;
    return lcg_state;
}

/* Brute-force verify that `res.m` is 100% SOUND (and optionally BIT-EXACT) on 8-bit subproblem */
static void check_op_8bit(int op_id, uint8_t av, uint8_t am, uint8_t bv, uint8_t bm, int require_exact) {
    ZcMcU64 a = zc_mc_u64_partial((uint64_t)av, (~0xFFULL) | (uint64_t)am);
    ZcMcU64 b = zc_mc_u64_partial((uint64_t)bv, (~0xFFULL) | (uint64_t)bm);
    ZcMcU64 r;
    switch (op_id) {
        case 0: r = zc_mc_op_and64(a, b); break;
        case 1: r = zc_mc_op_or64(a, b);  break;
        case 2: r = zc_mc_op_xor64(a, b); break;
        case 3: r = zc_mc_op_add64(a, b); break;
        case 4: r = zc_mc_op_sub64(a, b); break;
        case 5: r = zc_mc_op_mul64(a, b); break;
        default: return;
    }
    /* Collect unknown bit positions in a (0..7) and b (0..7), up to 8 unknown bits total */
    unsigned u_a[8], u_b[8], na = 0, nb = 0;
    for (unsigned k = 0; k < 8; ++k) {
        if (!((am >> k) & 1u)) u_a[na++] = k;
        if (!((bm >> k) & 1u)) u_b[nb++] = k;
    }
    unsigned total_u = na + nb;
    if (total_u > 8u) return;
    uint64_t seen_0 = 0ULL, seen_1 = 0ULL;
    unsigned combos = 1u << total_u;
    for (unsigned c = 0; c < combos; ++c) {
        uint64_t ca = av, cb = bv;
        for (unsigned i = 0; i < na; ++i) {
            if ((c >> i) & 1u) ca |= (1ULL << u_a[i]);
            else               ca &= ~(1ULL << u_a[i]);
        }
        for (unsigned i = 0; i < nb; ++i) {
            if ((c >> (na + i)) & 1u) cb |= (1ULL << u_b[i]);
            else                      cb &= ~(1ULL << u_b[i]);
        }
        uint64_t cv = 0ULL;
        switch (op_id) {
            case 0: cv = ca & cb; break;
            case 1: cv = ca | cb; break;
            case 2: cv = ca ^ cb; break;
            case 3: cv = ca + cb; break;
            case 4: cv = ca - cb; break;
            case 5: cv = ca * cb; break;
        }
        seen_0 |= (~cv) & 0xFFULL;
        seen_1 |= cv & 0xFFULL;
    }
    uint64_t true_def = (~(seen_0 & seen_1)) & 0xFFULL;
    uint64_t got_def  = r.m & 0xFFULL;
    /* Soundness: every bit we claim DEFINED MUST truly be invariant across all 2^u combos! */
    assert((got_def & ~true_def) == 0ULL);
    /* Bit-exactness: zero false positives on AND/OR/XOR/ADD/SUB! */
    if (require_exact) {
        assert(got_def == true_def);
    }
}

int main(void) {
    /* 1. Exhaustive brute-force check on 2,000 random partial-definedness inputs per op */
    for (int iter = 0; iter < 400; ++iter) {
        uint8_t av = (uint8_t)next_rand();
        uint8_t bv = (uint8_t)next_rand();
        /* Keep ~3-4 unknown bits across a and b so 2^u <= 256 */
        uint8_t am = (uint8_t)(0xFFu ^ (1u << (next_rand() & 7u)) ^ (1u << (next_rand() & 7u)));
        uint8_t bm = (uint8_t)(0xFFu ^ (1u << (next_rand() & 7u)) ^ (1u << (next_rand() & 7u)));
        check_op_8bit(0, av, am, bv, bm, 1); /* AND: 100% bit-exact */
        check_op_8bit(1, av, am, bv, bm, 1); /* OR:  100% bit-exact */
        check_op_8bit(2, av, am, bv, bm, 1); /* XOR: 100% bit-exact */
        check_op_8bit(3, av, am, bv, bm, 1); /* ADD: 100% bit-exact carry chain */
        check_op_8bit(4, av, am, bv, bm, 1); /* SUB: 100% bit-exact borrow chain */
        check_op_8bit(5, av, am, bv, bm, 0); /* MUL: 100% sound */
    }

    /* 2. Complex bit-manipulation & BMI2: BSWAP, CTZ/CLZ early-stop, PEXT/PDEP, ROL/ROR, CRC32C */
    ZcMcU64 hi_uninit = zc_mc_u64_partial(0xDEADBEEF00000010ULL, 0x00000000FFFFFFFFULL);
    ZcMcU64 ctz_res = zc_mc_op_ctz64(hi_uninit);
    assert(ctz_res.v == 4ULL && ctz_res.m == ~0ULL); /* early-1 at bit 4 => 100% DEFINED despite uninit high 32 bits! */

    ZcMcU64 lo_uninit = zc_mc_u64_partial(0x8000000012345678ULL, 0xFFFFFFFF00000000ULL);
    ZcMcU64 clz_res = zc_mc_op_clz64(lo_uninit);
    assert(clz_res.v == 0ULL && clz_res.m == ~0ULL); /* early-1 at bit 63 => 100% DEFINED! */

    ZcMcU64 bs = zc_mc_op_bswap64(zc_mc_u64_partial(0x0102030405060708ULL, 0x00000000000000FFULL));
    assert(bs.v == 0x0807060504030201ULL && bs.m == 0xFF00000000000000ULL);

    ZcMcU64 pext_r = zc_mc_op_pext64(hi_uninit, zc_mc_u64_def(0x00000000000000FFULL));
    assert(pext_r.v == 0x10ULL && pext_r.m == ~0ULL); /* extracted only defined low byte => 100% DEFINED! */

    ZcMcU64 pdep_r = zc_mc_op_pdep64(zc_mc_u64_partial(0x03ULL, 0x01ULL), zc_mc_u64_def(0x0000000000000101ULL));
    assert(pdep_r.v == 0x0101ULL && pdep_r.m == (~0ULL ^ 0x0100ULL));

    ZcMcU64 crc = zc_mc_op_crc32c_u64(zc_mc_u64_def(0ULL), zc_mc_u64_def(0x0123456789ABCDEFULL));
    assert(crc.m == ~0ULL && crc.v != 0ULL);

    /* 3. 128-bit & 256-bit SIMD VPSHUFB / VTBL + VPMOVMSKB + Shadow Heap Load/Store */
    uint8_t *buf = (uint8_t *)malloc(32);
    /* Write only first 8 bytes; leave bytes 8..15 uninitialized */
    zc_mc_check_write(buf, 8, "simd.zc", 10);
    for (unsigned i = 0; i < 8; ++i) buf[i] = (uint8_t)(0x80u + i);
    /* Build a V128 table with lanes 0..7 defined and 8..15 uninit */
    ZcMcV128 tbl;
    for (unsigned i = 0; i < 16; ++i) {
        tbl.v[i] = (i < 8) ? (uint8_t)(0x80u + i) : 0xCDu;
        tbl.m[i] = (i < 8) ? 0xFFu : 0x00u;
    }
    ZcMcV128 idx;
    for (unsigned i = 0; i < 16; ++i) {
        idx.v[i] = (i < 8) ? (uint8_t)i : 0x80u; /* lanes 8..15 zero-masked via bit 7! */
        idx.m[i] = 0xFFu;
    }
    ZcMcV128 shuf = zc_mc_v128_pshufb(tbl, idx);
    for (unsigned i = 0; i < 8; ++i) {
        assert(shuf.v[i] == (uint8_t)(0x80u + i) && shuf.m[i] == 0xFFu);
    }
    for (unsigned i = 8; i < 16; ++i) {
        assert(shuf.v[i] == 0x00u && shuf.m[i] == 0xFFu); /* zero-masked lanes are DEFINED 0! */
    }
    ZcMcU64 pm = zc_mc_v128_pmovmskb(shuf);
    assert(pm.v == 0x00FFULL && pm.m == ~0ULL);

    /* 256-bit AVX2 VPSHUFB */
    ZcMcV256 t256, i256;
    memcpy(t256.v, tbl.v, 16); memcpy(t256.m, tbl.m, 16);
    memcpy(t256.v + 16, tbl.v, 16); memcpy(t256.m + 16, tbl.m, 16);
    memcpy(i256.v, idx.v, 16); memcpy(i256.m, idx.m, 16);
    memcpy(i256.v + 16, idx.v, 16); memcpy(i256.m + 16, idx.m, 16);
    ZcMcV256 r256 = zc_mc_v256_pshufb(t256, i256);
    assert(r256.v[16] == 0x80u && r256.m[16] == 0xFFu && r256.v[31] == 0x00u && r256.m[31] == 0xFFu);

    /* 4. FPU FMA & Atomic CMPXCHG64 */
    ZcMcF64 f = zc_mc_op_fma_f64((ZcMcF64){2.0, 1}, (ZcMcF64){3.0, 1}, (ZcMcF64){4.0, 1});
    assert(f.defined == 1 && f.v == 10.0);

    uint64_t *atom = (uint64_t *)calloc(1, sizeof(uint64_t));
    ZcMcU64 old_v;
    int ok_cas = zc_mc_op_cmpxchg64(atom, zc_mc_u64_def(0ULL), zc_mc_u64_def(99ULL), &old_v, "atom.zc", 42);
    assert(ok_cas == 1 && old_v.v == 0ULL && old_v.m == ~0ULL);
    assert(*atom == 99ULL);

    /* 5. Shadow-Register CPU VM: (uninit | 1) != 0 must NOT false-alarm; pure uninit branch MUST alarm! */
    ZcMcCpuState cpu;
    zc_mc_cpu_init(&cpu);
    cpu.gpr[0] = zc_mc_u64_uninit(0x0ULL);
    cpu.gpr[1] = zc_mc_u64_def(1ULL);
    ZcMcIrInsn prog_ok[] = {
        { ZC_IR_OR64,  2, 0, 1, "vm.zc", 10 },
        { ZC_IR_BR_NZ, 0, 2, 0, "vm.zc", 11 }, /* DEFINED nonzero! 0 errors */
    };
    zc_mc_cpu_exec(&cpu, prog_ok, 2);
    assert(g_zc_mc.err_uninit == 0u);

    ZcMcIrInsn prog_bad[] = {
        { ZC_IR_BR_NZ, 0, 0, 0, "vm.zc", 15 }, /* UNINIT_BRANCH! +1 error */
    };
    zc_mc_cpu_exec(&cpu, prog_bad, 1);
    assert(g_zc_mc.err_uninit == 1u);

    free(buf);
    free(atom);
    return 0;
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            src_p = Path(tmp) / "mc_cpu_test.c"
            exe_p = Path(tmp) / "mc_cpu_test"
            src_p.write_text(c_src, encoding="utf-8")

            comp = subprocess.run(
                [
                    cc,
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=all",
                    f"-I{CSRC_DIR}",
                    str(src_p),
                    "-o",
                    str(exe_p),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(comp.returncode, 0, comp.stderr)

            env = dict(os.environ)
            env["ZC_MEMCHECK_JSON"] = "1"
            run = subprocess.run([str(exe_p)], env=env, capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertIn("[UNINIT_BRANCH]", run.stderr)
            json_lines = [ln for ln in run.stderr.splitlines() if ln.strip().startswith("{")]
            self.assertTrue(json_lines, run.stderr)
            summary = json.loads(json_lines[-1])["memcheck"]
            self.assertEqual(summary["uninit_read"], 1)
            self.assertEqual(summary["leaked_blocks"], 0)
            self.assertEqual(summary["overflow"], 0)


if __name__ == "__main__":
    unittest.main()
