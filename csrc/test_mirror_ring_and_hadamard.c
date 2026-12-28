#if !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif
#include "zc_mirror_ring.h"
#include "zc_hadamard_reservoir.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;

static uint64_t rng_next(void) {
    uint64_t x = g_rng;
    x ^= x << 13u;
    x ^= x >> 7u;
    x ^= x << 17u;
    g_rng = x;
    return x;
}

static double rng_unit(void) {
    return ((double)(rng_next() >> 11u) * (1.0 / 9007199254740992.0)) * 2.0 - 1.0;
}

static uint64_t now_ns(void) {
#if defined(_WIN32)
    return 0u;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static void test_mirror_ring(void) {
    ZcMirrorRing r;
    assert(zc_mirror_ring_init(&r, 1u) == ZC_MRING_OK);
    assert(r.page_sz > 0u);
    assert(r.cap >= r.page_sz && (r.cap & (r.cap - 1u)) == 0u);
    assert(r.base != NULL);

    /* 1. Zero-copy alias check at +cap + 16 */
    uint32_t magic = 0xCAFEBABEu;
    uint32_t alias = 0u;
    memcpy(r.base + 16u, &magic, sizeof(magic));
    memcpy(&alias, r.base + r.cap + 16u, sizeof(alias));
    assert(alias == magic);

    /* 2. Full / empty error guards */
    uint8_t tmp8[8];
    assert(zc_mirror_ring_pop(&r, tmp8, 1u) == ZC_MRING_ERR_EMPTY);
    assert(zc_mirror_ring_commit_write(&r, r.cap + 1u) == ZC_MRING_ERR_FULL);

    /* 3. Contiguous push/pop & LE peeks straddling the seam [cap - 3 .. cap + 5) */
    size_t pre = r.cap - 37u;
    assert(zc_mirror_ring_commit_write(&r, pre) == ZC_MRING_OK);
    assert(zc_mirror_ring_commit_read(&r, pre) == ZC_MRING_OK);

    uint8_t payload[128];
    for (size_t i = 0u; i < 128u; ++i) {
        payload[i] = (uint8_t)(0x10u + i);
    }
    assert(zc_mirror_ring_push(&r, payload, 128u) == ZC_MRING_OK);
    assert(zc_mirror_ring_used(&r) == 128u);

    uint32_t p32 = 0u;
    uint64_t p64 = 0u;
    /* rel_off = 34 places byte index at cap - 3, straddling seam across [cap-3 .. cap+5) */
    assert(zc_mirror_ring_peek_u32_le(&r, 34u, &p32) == ZC_MRING_OK);
    assert(zc_mirror_ring_peek_u64_le(&r, 34u, &p64) == ZC_MRING_OK);
    uint32_t exp32 = (uint32_t)payload[34] | ((uint32_t)payload[35] << 8u)
                   | ((uint32_t)payload[36] << 16u) | ((uint32_t)payload[37] << 24u);
    uint64_t exp64 = (uint64_t)exp32
                   | ((uint64_t)payload[38] << 32u) | ((uint64_t)payload[39] << 40u)
                   | ((uint64_t)payload[40] << 48u) | ((uint64_t)payload[41] << 56u);
    assert(p32 == exp32 && p64 == exp64);

    uint8_t out[128];
    assert(zc_mirror_ring_pop(&r, out, 128u) == ZC_MRING_OK);
    assert(memcmp(payload, out, 128u) == 0);
    assert(zc_mirror_ring_used(&r) == 0u);

    /* 4. 1000 wrap-around frames verifying every byte */
    uint8_t frame_in[193];
    uint8_t frame_out[193];
    for (uint32_t k = 0u; k < 1000u; ++k) {
        for (size_t i = 0u; i < sizeof(frame_in); ++i) {
            frame_in[i] = (uint8_t)((k * 37u + i * 13u) & 0xFFu);
        }
        assert(zc_mirror_ring_push(&r, frame_in, sizeof(frame_in)) == ZC_MRING_OK);
        assert(zc_mirror_ring_pop(&r, frame_out, sizeof(frame_out)) == ZC_MRING_OK);
        assert(memcmp(frame_in, frame_out, sizeof(frame_in)) == 0);
    }

    size_t saved_page = r.page_sz;
    size_t saved_cap = r.cap;
    int saved_guard = (int)r.has_guard_page;
    zc_mirror_ring_destroy(&r);
    assert(r.base == NULL && r.cap == 0u);
    printf("[PASS] 1. ZcMirrorRing (page=%zu, cap=%zu, guard=%d, seam alias+peek+1000 wraps)\n",
           saved_page, saved_cap, saved_guard);
}

static void test_fwht_simd_bit_identity(void) {
    int32_t a[ZC_HR256_DIM];
    int32_t b[ZC_HR256_DIM];
    for (int trial = 0; trial < 16; ++trial) {
        for (uint32_t i = 0u; i < ZC_HR256_DIM; ++i) {
            int32_t v = (int32_t)(int16_t)(rng_next() & 0xFFFFu);
            a[i] = v;
            b[i] = v;
        }
        zc_hr256_fwht(a);
        zc_hr256_fwht_scalar(b);
        assert(memcmp(a, b, sizeof(a)) == 0);
    }
    printf("[PASS] 2. ZcHadamardReservoir256 FWHT bit-identity (16/16 vectors; AVX2=%d NEON=%d)\n",
           (int)ZC_HR_HAS_AVX2, (int)ZC_HR_HAS_NEON);
}

static void test_hr256_boundedness(void) {
    static ZcHadamardReservoir256 res;
    zc_hr256_init(&res, 0u);
    int32_t max_abs = 0;
    for (uint32_t t = 0u; t < 10000u; ++t) {
        int32_t u = (t & 1u) ? ZC_HR256_INPUT_CLAMP : -ZC_HR256_INPUT_CLAMP;
        zc_hr256_step(&res, u);
        const int32_t *st = zc_hr256_state(&res);
        for (uint32_t i = 0u; i < ZC_HR256_DIM; ++i) {
            int32_t v = st[i];
            int32_t av = (v < 0) ? -v : v;
            if (av > max_abs) {
                max_abs = av;
            }
            assert(av <= ZC_HR256_MAX_STATE_L2_BOUND);
        }
    }
    printf("[PASS] 3. ZcHadamardReservoir256 boundedness (10000 sat ticks, max_abs=%d <= %d)\n",
           (int)max_abs, (int)ZC_HR256_MAX_STATE_L2_BOUND);
}

static void solve_linear_5(double A[25], double b[5], double w[5]) {
    for (int i = 0; i < 5; ++i) {
        A[i * 5 + i] += 1e-4;
    }
    for (int col = 0; col < 5; ++col) {
        int piv = col;
        double maxv = zc_hr_dabs(A[col * 5 + col]);
        for (int r = col + 1; r < 5; ++r) {
            double v = zc_hr_dabs(A[r * 5 + col]);
            if (v > maxv) { maxv = v; piv = r; }
        }
        if (piv != col) {
            for (int c = col; c < 5; ++c) {
                double t = A[col * 5 + c]; A[col * 5 + c] = A[piv * 5 + c]; A[piv * 5 + c] = t;
            }
            double tb = b[col]; b[col] = b[piv]; b[piv] = tb;
        }
        double d = A[col * 5 + col];
        for (int r = col + 1; r < 5; ++r) {
            double f = A[r * 5 + col] / d;
            for (int c = col; c < 5; ++c) {
                A[r * 5 + c] -= f * A[col * 5 + c];
            }
            b[r] -= f * b[col];
        }
    }
    for (int i = 4; i >= 0; --i) {
        double s = b[i];
        for (int c = i + 1; c < 5; ++c) {
            s -= A[i * 5 + c] * w[c];
        }
        w[i] = s / A[i * 5 + i];
    }
}

static void test_hr256_nonlinear_q16(void) {
    enum { T_WARM = 64u, T_TRAIN = 2400u, T_TEST = 600u, T_ALL = T_WARM + T_TRAIN + T_TEST };
    static ZcHadamardReservoir256 res;
    static double scratch[ZC_HR256_RIDGE_SCRATCH_DOUBLES];
    static int32_t u_q12[T_ALL];
    static double u_dbl[T_ALL];
    static double y_dbl[T_ALL];

    double uh[4] = { 0.0, 0.0, 0.0, 0.0 };
    double A_lin[25];
    double b_lin[5];
    double w_lin[5];
    memset(A_lin, 0, sizeof(A_lin));
    memset(b_lin, 0, sizeof(b_lin));
    memset(w_lin, 0, sizeof(w_lin));

    for (size_t t = 0u; t < T_ALL; ++t) {
        double u = rng_unit();
        uh[3] = uh[2]; uh[2] = uh[1]; uh[1] = uh[0]; uh[0] = u;
        double y = 0.7 * uh[1] * uh[2] + 0.6 * uh[2] * uh[2] - 0.25 * uh[3];
        u_dbl[t] = u;
        y_dbl[t] = y;
        u_q12[t] = (int32_t)(u * 4096.0);
        if (t >= T_WARM && t < (T_WARM + T_TRAIN)) {
            double pl[5] = { uh[0], uh[1], uh[2], uh[3], 1.0 };
            for (int i = 0; i < 5; ++i) {
                b_lin[i] += pl[i] * y;
                for (int j = 0; j < 5; ++j) {
                    A_lin[i * 5 + j] += pl[i] * pl[j];
                }
            }
        }
    }
    solve_linear_5(A_lin, b_lin, w_lin);

    zc_hr256_init(&res, 0u);
    assert(zc_hr256_fit_ridge_q16(&res, u_q12, y_dbl, T_WARM, T_TRAIN, 0.5,
                                  scratch, ZC_HR256_RIDGE_SCRATCH_DOUBLES) == 0);

    /* Replay warmup + train then evaluate test purely with integer step + Q16 readout */
    zc_hr256_reset(&res);
    double mse_q16 = 0.0;
    double mse_lin = 0.0;
    double sum_y = 0.0;
    double sum_y2 = 0.0;
    for (size_t t = 0u; t < T_ALL; ++t) {
        zc_hr256_step(&res, u_q12[t]);
        if (t < (T_WARM + T_TRAIN)) {
            continue;
        }
        int64_t pred_q16 = zc_hr256_predict_q16(&res);
        double pred_res = (double)pred_q16 * (1.0 / 65536.0);
        double pred_lin = w_lin[0] * u_dbl[t] + w_lin[1] * u_dbl[t - 1]
                        + w_lin[2] * u_dbl[t - 2] + w_lin[3] * u_dbl[t - 3] + w_lin[4];
        double er = pred_res - y_dbl[t];
        double el = pred_lin - y_dbl[t];
        mse_q16 += er * er;
        mse_lin += el * el;
        sum_y += y_dbl[t];
        sum_y2 += y_dbl[t] * y_dbl[t];
    }
    double mean_y = sum_y / (double)T_TEST;
    double var_y = (sum_y2 / (double)T_TEST) - (mean_y * mean_y);
    double r2_q16 = 1.0 - (mse_q16 / (double)T_TEST) / var_y;
    double r2_lin = 1.0 - (mse_lin / (double)T_TEST) / var_y;
    assert(r2_q16 > 0.80);

    /* Bulk throughput timing (no per-step serializing fence inside loop) */
    uint64_t t0 = now_ns();
    int64_t sink = 0;
    for (uint32_t k = 0u; k < 10000u; ++k) {
        zc_hr256_step(&res, (int32_t)(k & 4095u) - 2048);
        sink += zc_hr256_predict_q16(&res);
    }
    uint64_t t1 = now_ns();
    uint64_t per_step_ns = (t1 > t0) ? ((t1 - t0) / 10000u) : 0u;
    (void)sink;
    printf("[PASS] 4. ZcHadamardReservoir256 Q16 nonlinear (R2_lin=%.4f, R2_q16=%.4f, bulk=%llu ns/tick)\n",
           r2_lin, r2_q16, (unsigned long long)per_step_ns);
}

int main(void) {
    test_mirror_ring();
    test_fwht_simd_bit_identity();
    test_hr256_boundedness();
    test_hr256_nonlinear_q16();
    printf("[ALL PASS] test_mirror_ring_and_hadamard.c (4/4)\n");
    return 0;
}
