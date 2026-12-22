"""Tests for ZC Wave 6 APA Class 1f — Automatic Exact Integer Convolution Lift (3-Prime NTT + Garner CRT)."""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = REPO_ROOT / "bin" / "zc"
CSRC_DIR = REPO_ROOT / "csrc"


def _run_zc(*args: str) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT)
    return subprocess.run(
        [sys.executable, str(ZC_BIN), *args],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class TestApaConvNtt(unittest.TestCase):
    def test_c11_ntt_conv_exact_bit_identical_and_ubsan_clean(self) -> None:
        cc = shutil.which("gcc") or shutil.which("clang")
        if not cc:
            self.skipTest("No C11 compiler found")

        c_src = r"""
#include "zc_ntt_conv.h"
#include <assert.h>
#include <stdio.h>

static uint64_t lcg = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd64(void) {
    lcg = lcg * 6364136223846793005ULL + 1442695040888963407ULL;
    return lcg;
}

static void check_u64_case(size_t n, size_t m, uint64_t mask) {
    size_t out = n + m - 1u;
    uint64_t *a = (uint64_t *)malloc(n * sizeof(uint64_t));
    uint64_t *b = (uint64_t *)malloc(m * sizeof(uint64_t));
    uint64_t *c_ntt = (uint64_t *)calloc(out, sizeof(uint64_t));
    uint64_t *c_ref = (uint64_t *)calloc(out, sizeof(uint64_t));
    assert(a && b && c_ntt && c_ref);
    for (size_t i = 0; i < n; ++i) a[i] = rnd64() & mask;
    for (size_t j = 0; j < m; ++j) b[j] = rnd64() & mask;
    /* Pre-seed c to verify accumulate semantics (+=). */
    for (size_t k = 0; k < out; ++k) {
        uint64_t seed = rnd64();
        c_ntt[k] = seed;
        c_ref[k] = seed;
    }
    zc_ntt_conv_add_u64(c_ntt, out, a, n, b, m);
    zc_ntt_conv_add_u64_naive(c_ref, out, a, n, b, m);
    for (size_t k = 0; k < out; ++k) {
        assert(c_ntt[k] == c_ref[k]);
    }
    free(a); free(b); free(c_ntt); free(c_ref);
}

static void check_i64_case(size_t n, size_t m, int64_t max_mag) {
    size_t out = n + m - 1u;
    int64_t *a = (int64_t *)malloc(n * sizeof(int64_t));
    int64_t *b = (int64_t *)malloc(m * sizeof(int64_t));
    int64_t *c_ntt = (int64_t *)calloc(out, sizeof(int64_t));
    int64_t *c_ref = (int64_t *)calloc(out, sizeof(int64_t));
    assert(a && b && c_ntt && c_ref);
    for (size_t i = 0; i < n; ++i) {
        int64_t v = (int64_t)(rnd64() % (uint64_t)max_mag);
        a[i] = (rnd64() & 1ULL) ? -v : v;
    }
    for (size_t j = 0; j < m; ++j) {
        int64_t v = (int64_t)(rnd64() % (uint64_t)max_mag);
        b[j] = (rnd64() & 1ULL) ? -v : v;
    }
    zc_ntt_conv_add_i64(c_ntt, out, a, n, b, m);
    for (size_t i = 0; i < n; ++i) {
        uint64_t ai = (uint64_t)a[i];
        for (size_t j = 0; j < m; ++j) {
            c_ref[i + j] = (int64_t)((uint64_t)c_ref[i + j] + ai * (uint64_t)b[j]);
        }
    }
    for (size_t k = 0; k < out; ++k) {
        assert(c_ntt[k] == c_ref[k]);
    }
    free(a); free(b); free(c_ntt); free(c_ref);
}

int main(void) {
    /* Small & odd sizes (fallback + boundary) */
    check_u64_case(1, 1, 0xFFFFFFFFULL);
    check_u64_case(7, 13, 0xFFFFFFFFULL);
    check_u64_case(64, 64, 0xFFFFULL);
    /* NTT fast path sizes (n*m >= 4096) with 32-bit unsigned values */
    check_u64_case(129, 257, 0xFFFFFFFFULL);
    check_u64_case(513, 513, 0xFFFFFFFFULL);
    /* Huge 64-bit values that MUST trigger exact naive fallback (0 silent error!) */
    check_u64_case(128, 128, 0xFFFFFFFFFFFFFFFFULL);
    /* Signed positive/negative exact 3-prime Garner CRT + fallback */
    check_i64_case(200, 150, 1000000000LL);
    check_i64_case(512, 512, 2000000000LL);
    /* Force exact fallback with values > 2^45 */
    check_i64_case(100, 100, (1LL << 50));
    puts("NTT_CONV_EXACT_OK");
    return 0;
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            src_p = Path(tmp) / "test_ntt.c"
            exe_p = Path(tmp) / "test_ntt"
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
            run = subprocess.run([str(exe_p)], capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertIn("NTT_CONV_EXACT_OK", run.stdout)

    def test_zc_class_1f_auto_lift_end_to_end(self) -> None:
        zc_src = """
fn conv_auto(a: const i64[], b: const i64[], c: i64[], n: i64, m: i64) {
    for k in 0..(n + m - 1) {
        c[k] = 0
    }
    for i in 0..n {
        for j in 0..m {
            c[i + j] = c[i + j] +% a[i] *% b[j]
        }
    }
}

fn main() -> i32 {
    n := 256
    m := 256
    a := [0; 256]
    b := [0; 256]
    c_ntt := [0; 511]
    c_ref := [0; 511]
    for i in 0..256 {
        a[i] = ((i * 37 + 13) % 1000) - 500
        b[i] = ((i * 53 + 7) % 1000) - 500
    }
    conv_auto(a, b, c_ntt, n, m)
    // Inline reference loop inside main (never lifted)
    for i in 0..256 {
        for j in 0..256 {
            c_ref[i + j] = c_ref[i + j] +% a[i] *% b[j]
        }
    }
    for k in 0..511 {
        if c_ntt[k] != c_ref[k] {
            return 1
        }
    }
    return 0
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "conv_lift.zc"
            c_out = Path(tmp) / "conv_lift.c"
            exe = Path(tmp) / "conv_lift"
            p.write_text(zc_src, encoding="utf-8")

            proc_c = _run_zc("--strict-syntax", "--emit-c", str(c_out), str(p))
            self.assertEqual(proc_c.returncode, 0, proc_c.stderr)
            emitted = c_out.read_text(encoding="utf-8")
            self.assertIn("zc_ntt_conv_add_i64", emitted)
            self.assertIn('#include "zc_ntt_conv.h"', emitted)

            proc_bin = _run_zc("--strict-syntax", "--opt", "O3", "--sanitize", "ubsan", "-o", str(exe), str(p))
            self.assertEqual(proc_bin.returncode, 0, proc_bin.stderr)
            run = subprocess.run([str(exe)], capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 0, run.stderr)


if __name__ == "__main__":
    unittest.main()
