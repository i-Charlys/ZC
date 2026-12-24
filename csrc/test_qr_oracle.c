/*
 * test_qr_oracle.c — Verification & Head-to-Head Benchmark for ZcQrOracle
 *
 * Strictly zero malloc / zero <stdlib.h> / zero <math.h> (pure C11 + POSIX clock_gettime).
 * Benchmarks Dense FP32 MLP baseline vs <= 2,953-byte QR-40L BitNet 1.58-bit + GF(256) RS ECC
 * micro-oracle across realistic compiler/scheduler decision workloads.
 */

#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "zc_qr_oracle.h"

/* ============================================================================
 * Deterministic PRNG & Math-Free Timing Helpers
 * ============================================================================ */

static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;

static uint64_t rng_next_u64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

/* Uniform float in [-1, 1]. */
static float rng_uniform_sym(void) {
    uint32_t u = (uint32_t)(rng_next_u64() >> 40u); /* 24-bit mantissa */
    return ((float)u * (1.0f / 8388608.0f)) - 1.0f;
}

/* Approximate standard normal via CLT sum of 6 uniform[-1,1] (var = 6 * 1/3 = 2 -> * 0.7071). */
static float rng_normal(void) {
    float s = rng_uniform_sym() + rng_uniform_sym() + rng_uniform_sym() +
              rng_uniform_sym() + rng_uniform_sym() + rng_uniform_sym();
    return s * 0.70710678f;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* ============================================================================
 * Dense FP32 MLP Baselines:
 *   1. Strict ISO C11 scalar FP32 (exact IEEE-754 left-to-right reduction)
 *   2. 4-way SIMD/unrolled FP32 (NEON vfmaq_f32 on ARM64, 4-acc unroll fallback)
 * ============================================================================ */

static void fp32_mlp_infer_scalar(
    uint32_t d_in,
    uint32_t d_hid,
    uint32_t d_out,
    const float *w1,
    const float *b1,
    const float *w2,
    const float *b2,
    const float *x,
    float *out_logits
) {
    _Alignas(16) float hid[ZC_QR_ORACLE_MAX_HID];
    for (uint32_t i = 0u; i < d_hid; ++i) {
        const float *row = w1 + (size_t)i * (size_t)d_in;
        float acc = b1[i];
        for (uint32_t j = 0u; j < d_in; ++j) {
            acc += row[j] * x[j];
        }
        hid[i] = (acc > 0.0f) ? acc : 0.0f;
    }
    for (uint32_t i = 0u; i < d_out; ++i) {
        const float *row = w2 + (size_t)i * (size_t)d_hid;
        float acc = b2[i];
        for (uint32_t j = 0u; j < d_hid; ++j) {
            acc += row[j] * hid[j];
        }
        out_logits[i] = acc;
    }
}

static void fp32_mlp_infer_simd(
    uint32_t d_in,
    uint32_t d_hid,
    uint32_t d_out,
    const float *w1,
    const float *b1,
    const float *w2,
    const float *b2,
    const float *x,
    float *out_logits
) {
    _Alignas(16) float hid[ZC_QR_ORACLE_MAX_HID];
    for (uint32_t i = 0u; i < d_hid; ++i) {
        const float *row = w1 + (size_t)i * (size_t)d_in;
        uint32_t j = 0u;
#if ZC_SUBBIT_HAS_NEON
        float32x4_t v0 = vdupq_n_f32(0.0f);
        float32x4_t v1 = vdupq_n_f32(0.0f);
        for (; j + 8u <= d_in; j += 8u) {
            v0 = vfmaq_f32(v0, vld1q_f32(row + j), vld1q_f32(x + j));
            v1 = vfmaq_f32(v1, vld1q_f32(row + j + 4u), vld1q_f32(x + j + 4u));
        }
        float acc = b1[i] + vaddvq_f32(vaddq_f32(v0, v1));
#else
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        for (; j + 4u <= d_in; j += 4u) {
            a0 += row[j + 0u] * x[j + 0u];
            a1 += row[j + 1u] * x[j + 1u];
            a2 += row[j + 2u] * x[j + 2u];
            a3 += row[j + 3u] * x[j + 3u];
        }
        float acc = b1[i] + ((a0 + a1) + (a2 + a3));
#endif
        for (; j < d_in; ++j) {
            acc += row[j] * x[j];
        }
        hid[i] = (acc > 0.0f) ? acc : 0.0f;
    }
    for (uint32_t i = 0u; i < d_out; ++i) {
        const float *row = w2 + (size_t)i * (size_t)d_hid;
        uint32_t j = 0u;
#if ZC_SUBBIT_HAS_NEON
        float32x4_t v0 = vdupq_n_f32(0.0f);
        float32x4_t v1 = vdupq_n_f32(0.0f);
        for (; j + 8u <= d_hid; j += 8u) {
            v0 = vfmaq_f32(v0, vld1q_f32(row + j), vld1q_f32(hid + j));
            v1 = vfmaq_f32(v1, vld1q_f32(row + j + 4u), vld1q_f32(hid + j + 4u));
        }
        float acc = b2[i] + vaddvq_f32(vaddq_f32(v0, v1));
#else
        float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
        for (; j + 4u <= d_hid; j += 4u) {
            a0 += row[j + 0u] * hid[j + 0u];
            a1 += row[j + 1u] * hid[j + 1u];
            a2 += row[j + 2u] * hid[j + 2u];
            a3 += row[j + 3u] * hid[j + 3u];
        }
        float acc = b2[i] + ((a0 + a1) + (a2 + a3));
#endif
        for (; j < d_hid; ++j) {
            acc += row[j] * hid[j];
        }
        out_logits[i] = acc;
    }
}

static uint32_t argmax_f32(const float *v, uint32_t n) {
    uint32_t best = 0u;
    float best_val = v[0];
    for (uint32_t i = 1u; i < n; ++i) {
        if (v[i] > best_val) {
            best_val = v[i];
            best = i;
        }
    }
    return best;
}

/* ============================================================================
 * Synthetic Compiler/Scheduler Workload Generator + FP32 & QAT Trainer
 * ============================================================================ */

#define N_TRAIN 1024u
#define N_TEST  1024u
#define N_BENCH_VECS 256u

static float g_proto[ZC_QR_ORACLE_MAX_OUT][ZC_QR_ORACLE_MAX_IN];
static float g_x_train[N_TRAIN][ZC_QR_ORACLE_MAX_IN];
static uint32_t g_y_train[N_TRAIN];
static float g_x_test[N_TEST][ZC_QR_ORACLE_MAX_IN];
static uint32_t g_y_test[N_TEST];

static float g_w1[ZC_QR_ORACLE_MAX_HID * ZC_QR_ORACLE_MAX_IN];
static float g_b1[ZC_QR_ORACLE_MAX_HID];
static float g_w2[ZC_QR_ORACLE_MAX_OUT * ZC_QR_ORACLE_MAX_HID];
static float g_b2[ZC_QR_ORACLE_MAX_OUT];

static float g_w1_qat[ZC_QR_ORACLE_MAX_HID * ZC_QR_ORACLE_MAX_IN];
static float g_b1_qat[ZC_QR_ORACLE_MAX_HID];
static float g_w2_qat[ZC_QR_ORACLE_MAX_OUT * ZC_QR_ORACLE_MAX_HID];
static float g_b2_qat[ZC_QR_ORACLE_MAX_OUT];

static float g_w1_qtmp[ZC_QR_ORACLE_MAX_HID * ZC_QR_ORACLE_MAX_IN];
static float g_w2_qtmp[ZC_QR_ORACLE_MAX_OUT * ZC_QR_ORACLE_MAX_HID];

static void generate_scheduler_dataset(uint32_t d_in, uint32_t d_out, uint64_t seed) {
    rng_state = seed;
    /* Create structured prototypes representing compiler IR / scheduler regimes
     * (e.g., memory-bound streaming, compute-bound SIMD, branchy control flow,
     * high register pressure, small-trip unroll, prefetch-friendly, etc.). */
    for (uint32_t c = 0u; c < d_out; ++c) {
        for (uint32_t j = 0u; j < d_in; ++j) {
            float v = rng_normal() * 0.45f;
            /* Give each scheduling class distinct correlated feature bands. */
            if ((j % d_out) == c) {
                v += 0.95f;
            } else if (((j + 1u) % d_out) == c) {
                v -= 0.45f;
            }
            g_proto[c][j] = v;
        }
    }

    for (uint32_t n = 0u; n < N_TRAIN; ++n) {
        uint32_t cls = n % d_out;
        g_y_train[n] = cls;
        float regime_scale = (n & 1u) ? 1.15f : 0.85f;
        for (uint32_t j = 0u; j < d_in; ++j) {
            g_x_train[n][j] = g_proto[cls][j] * regime_scale + rng_normal() * 0.85f;
        }
    }
    for (uint32_t n = 0u; n < N_TEST; ++n) {
        uint32_t cls = (uint32_t)(rng_next_u64() % d_out);
        g_y_test[n] = cls;
        float regime_scale = (n & 1u) ? 1.15f : 0.85f;
        for (uint32_t j = 0u; j < d_in; ++j) {
            g_x_test[n][j] = g_proto[cls][j] * regime_scale + rng_normal() * 0.85f;
        }
    }
}

static void init_weights(uint32_t d_in, uint32_t d_hid, uint32_t d_out,
                         float *w1, float *b1, float *w2, float *b2, uint64_t seed) {
    rng_state = seed;
    float s1 = 1.0f / (float)(d_in > 16u ? 10u : 4u);
    float s2 = 1.0f / (float)(d_hid > 16u ? 6u : 4u);
    for (uint32_t i = 0u; i < d_hid * d_in; ++i) {
        w1[i] = rng_normal() * s1;
    }
    for (uint32_t i = 0u; i < d_hid; ++i) {
        b1[i] = 0.05f;
    }
    for (uint32_t i = 0u; i < d_out * d_hid; ++i) {
        w2[i] = rng_normal() * s2;
    }
    for (uint32_t i = 0u; i < d_out; ++i) {
        b2[i] = 0.0f;
    }
}

/* Quantize-dequantize helper for Straight-Through Estimator (QAT). */
static void bitnet_ste_project(const float *w_in, uint32_t rows, uint32_t cols, float *w_out) {
    for (uint32_t i = 0u; i < rows; ++i) {
        const float *r = w_in + (size_t)i * (size_t)cols;
        float *o = w_out + (size_t)i * (size_t)cols;
        float abs_sum = 0.0f;
        for (uint32_t j = 0u; j < cols; ++j) {
            abs_sum += zc_subbit_fabsf(r[j]);
        }
        float gamma = abs_sum / (float)cols;
        if (gamma <= 1e-30f) {
            for (uint32_t j = 0u; j < cols; ++j) {
                o[j] = 0.0f;
            }
            continue;
        }
        float inv_g = 1.0f / gamma;
        for (uint32_t j = 0u; j < cols; ++j) {
            float v = r[j] * inv_g;
            if (v >= 0.5f) {
                o[j] = gamma;
            } else if (v <= -0.5f) {
                o[j] = -gamma;
            } else {
                o[j] = 0.0f;
            }
        }
    }
}

/* Train 2-layer MLP with SGD + MSE-on-margins (if qat!=0, uses BitNet 1.58-bit STE). */
static void train_mlp(
    uint32_t d_in,
    uint32_t d_hid,
    uint32_t d_out,
    float *w1,
    float *b1,
    float *w2,
    float *b2,
    uint32_t epochs,
    float lr,
    int qat
) {
    float hid[ZC_QR_ORACLE_MAX_HID];
    float logits[ZC_QR_ORACLE_MAX_OUT];
    float grad_logits[ZC_QR_ORACLE_MAX_OUT];
    float grad_hid[ZC_QR_ORACLE_MAX_HID];

    for (uint32_t ep = 0u; ep < epochs; ++ep) {
        float cur_lr = lr * (1.0f - 0.5f * ((float)ep / (float)epochs));
        for (uint32_t n = 0u; n < N_TRAIN; ++n) {
            if (qat && ((n & 31u) == 0u)) {
                bitnet_ste_project(w1, d_hid, d_in, g_w1_qtmp);
                bitnet_ste_project(w2, d_out, d_hid, g_w2_qtmp);
            }
            const float *fw1 = qat ? g_w1_qtmp : w1;
            const float *fw2 = qat ? g_w2_qtmp : w2;
            const float *x = g_x_train[n];
            uint32_t y = g_y_train[n];

            /* Forward */
            for (uint32_t i = 0u; i < d_hid; ++i) {
                const float *row = fw1 + (size_t)i * (size_t)d_in;
                float acc = b1[i];
                for (uint32_t j = 0u; j < d_in; ++j) {
                    acc += row[j] * x[j];
                }
                hid[i] = (acc > 0.0f) ? acc : 0.0f;
            }
            for (uint32_t i = 0u; i < d_out; ++i) {
                const float *row = fw2 + (size_t)i * (size_t)d_hid;
                float acc = b2[i];
                for (uint32_t j = 0u; j < d_hid; ++j) {
                    acc += row[j] * hid[j];
                }
                logits[i] = acc;
            }

            /* Squared-hinge / target-margin gradient (+1 for target class, -1 for others) */
            for (uint32_t i = 0u; i < d_out; ++i) {
                float target = (i == y) ? 1.0f : -1.0f;
                float err = logits[i] - target;
                /* Clamp gradient for stability */
                if (err > 2.0f) {
                    err = 2.0f;
                } else if (err < -2.0f) {
                    err = -2.0f;
                }
                grad_logits[i] = err * (2.0f / (float)d_out);
            }

            for (uint32_t j = 0u; j < d_hid; ++j) {
                grad_hid[j] = 0.0f;
            }
            for (uint32_t i = 0u; i < d_out; ++i) {
                float dl = grad_logits[i];
                const float *fw2_row = fw2 + (size_t)i * (size_t)d_hid;
                float *w2_row = w2 + (size_t)i * (size_t)d_hid;
                for (uint32_t j = 0u; j < d_hid; ++j) {
                    grad_hid[j] += dl * fw2_row[j];
                    w2_row[j] -= cur_lr * dl * hid[j];
                }
                b2[i] -= cur_lr * dl;
            }

            for (uint32_t i = 0u; i < d_hid; ++i) {
                if (hid[i] <= 0.0f) {
                    continue;
                }
                float dh = grad_hid[i];
                float *w1_row = w1 + (size_t)i * (size_t)d_in;
                for (uint32_t j = 0u; j < d_in; ++j) {
                    w1_row[j] -= cur_lr * dh * x[j];
                }
                b1[i] -= cur_lr * dh;
            }
        }
    }
}

/* ============================================================================
 * Unit Tests: Exact BitNet Parity, Exhaustive Single-Byte ECC, Double-Byte Detect
 * ============================================================================ */

static void test_ecc_and_exact_parity(
    uint32_t d_in,
    uint32_t d_hid,
    uint32_t d_out,
    const float *w1,
    const float *b1,
    const float *w2,
    const float *b2
) {
    uint8_t capsule[ZC_QR_ORACLE_MAX_BYTES];
    uint8_t orig[ZC_QR_ORACLE_MAX_BYTES];
    size_t cap_len = 0u;

    int rc = zc_qr_oracle_encode(d_in, d_hid, d_out, w1, b1, w2, b2,
                                 capsule, sizeof(capsule), &cap_len);
    assert(rc == ZC_QR_ORACLE_OK);
    assert(cap_len <= ZC_QR_ORACLE_MAX_BYTES);
    memcpy(orig, capsule, cap_len);

    /* 1. Verify clean load & exact numerical parity against explicit dequantized BitNet FP32 */
    ZcQrOracle oracle;
    uint32_t corrected = 999u;
    rc = zc_qr_oracle_load(&oracle, capsule, cap_len, &corrected);
    assert(rc == ZC_QR_ORACLE_OK);
    assert(corrected == 0u);

    bitnet_ste_project(w1, d_hid, d_in, g_w1_qtmp);
    bitnet_ste_project(w2, d_out, d_hid, g_w2_qtmp);

    float ref_logits[ZC_QR_ORACLE_MAX_OUT];
    float qr_logits[ZC_QR_ORACLE_MAX_OUT];
    float max_diff = 0.0f;
    for (uint32_t n = 0u; n < 32u; ++n) {
        fp32_mlp_infer_scalar(d_in, d_hid, d_out, g_w1_qtmp, b1, g_w2_qtmp, b2, g_x_test[n], ref_logits);
        rc = zc_qr_oracle_infer(&oracle, g_x_test[n], qr_logits);
        assert(rc == ZC_QR_ORACLE_OK);
        for (uint32_t o = 0u; o < d_out; ++o) {
            float d = zc_subbit_fabsf(ref_logits[o] - qr_logits[o]);
            if (d > max_diff) {
                max_diff = d;
            }
        }
    }
    assert(max_diff < 1e-4f);

    /* 2. Exhaustive single-byte corruption & recovery across EVERY byte 0..cap_len-1 */
    uint32_t recovered_count = 0u;
    for (size_t pos = 0u; pos < cap_len; ++pos) {
        memcpy(capsule, orig, cap_len);
        uint8_t err_mask = (uint8_t)(0x5Au ^ (uint8_t)(pos & 0xFFu));
        if (err_mask == 0u) {
            err_mask = 0xA5u;
        }
        capsule[pos] = (uint8_t)(capsule[pos] ^ err_mask);

        ZcQrOracle repaired_oracle;
        uint32_t rep = 0u;
        rc = zc_qr_oracle_load(&repaired_oracle, capsule, cap_len, &rep);
        assert(rc == ZC_QR_ORACLE_OK);
        assert(rep == 1u);
        assert(memcmp(capsule, orig, cap_len) == 0);
        recovered_count++;
    }
    assert(recovered_count == (uint32_t)cap_len);

    /* 3. Simultaneous 1-byte corruption in EVERY RS block -> 100% recovery */
    size_t num_blocks = (cap_len + (ZC_QR_ORACLE_RS_BLOCK_MAX - 1u)) / ZC_QR_ORACLE_RS_BLOCK_MAX;
    memcpy(capsule, orig, cap_len);
    for (size_t b = 0u; b < num_blocks; ++b) {
        size_t pos = b * ZC_QR_ORACLE_RS_DATA_MAX + 3u;
        if (pos < cap_len - num_blocks * ZC_QR_ORACLE_RS_PARITY) {
            capsule[pos] = (uint8_t)(capsule[pos] ^ 0x3Cu);
        }
    }
    uint32_t multi_rep = 0u;
    rc = zc_qr_oracle_load(&oracle, capsule, cap_len, &multi_rep);
    assert(rc == ZC_QR_ORACLE_OK);
    assert(multi_rep == (uint32_t)num_blocks);
    assert(memcmp(capsule, orig, cap_len) == 0);

    /* 4. Double-byte corruption in the SAME RS block -> strictly rejected */
    memcpy(capsule, orig, cap_len);
    capsule[10] = (uint8_t)(capsule[10] ^ 0xFFu);
    capsule[42] = (uint8_t)(capsule[42] ^ 0x7Fu);
    rc = zc_qr_oracle_load(&oracle, capsule, cap_len, &corrected);
    assert(rc == ZC_QR_ORACLE_ERR_ECC || rc == ZC_QR_ORACLE_ERR_CRC);
}

/* ============================================================================
 * Head-to-Head Benchmark Runner
 * ============================================================================ */

static void run_workload(const char *label, uint32_t d_in, uint32_t d_hid, uint32_t d_out, uint64_t seed) {
    generate_scheduler_dataset(d_in, d_out, seed);
    init_weights(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2, seed ^ 0x12345678ULL);

    /* Train dense FP32 teacher MLP */
    train_mlp(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2, 18u, 0.015f, 0);

    /* Copy teacher weights and fine-tune QAT (STE) student for 12 epochs */
    memcpy(g_w1_qat, g_w1, (size_t)d_hid * (size_t)d_in * sizeof(float));
    memcpy(g_b1_qat, g_b1, (size_t)d_hid * sizeof(float));
    memcpy(g_w2_qat, g_w2, (size_t)d_out * (size_t)d_hid * sizeof(float));
    memcpy(g_b2_qat, g_b2, (size_t)d_out * sizeof(float));
    train_mlp(d_in, d_hid, d_out, g_w1_qat, g_b1_qat, g_w2_qat, g_b2_qat, 12u, 0.010f, 1);

    /* Run exhaustive unit & ECC tests on PTQ capsule */
    test_ecc_and_exact_parity(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2);

    /* Encode PTQ & QAT capsules */
    uint8_t cap_ptq[ZC_QR_ORACLE_MAX_BYTES];
    uint8_t cap_qat[ZC_QR_ORACLE_MAX_BYTES];
    size_t cap_len = 0u, cap_len_qat = 0u;
    int rc1 = zc_qr_oracle_encode(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2,
                                  cap_ptq, sizeof(cap_ptq), &cap_len);
    int rc2 = zc_qr_oracle_encode(d_in, d_hid, d_out, g_w1_qat, g_b1_qat, g_w2_qat, g_b2_qat,
                                  cap_qat, sizeof(cap_qat), &cap_len_qat);
    assert(rc1 == ZC_QR_ORACLE_OK && rc2 == ZC_QR_ORACLE_OK);
    assert(cap_len == cap_len_qat && cap_len <= ZC_QR_ORACLE_MAX_BYTES);

    ZcQrOracle oracle_ptq, oracle_qat;
    uint32_t corr = 0u;
    assert(zc_qr_oracle_load(&oracle_ptq, cap_ptq, cap_len, &corr) == ZC_QR_ORACLE_OK);
    assert(zc_qr_oracle_load(&oracle_qat, cap_qat, cap_len_qat, &corr) == ZC_QR_ORACLE_OK);

    /* Measure accuracy & decision agreement on 1,024 held-out test samples */
    uint32_t fp32_correct = 0u;
    uint32_t ptq_correct = 0u;
    uint32_t qat_correct = 0u;
    uint32_t ptq_agree = 0u;
    uint32_t qat_agree = 0u;
    uint32_t qat_fast_agree = 0u;

    for (uint32_t n = 0u; n < N_TEST; ++n) {
        float logits_fp32[ZC_QR_ORACLE_MAX_OUT];
        fp32_mlp_infer_scalar(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2, g_x_test[n], logits_fp32);
        uint32_t pred_fp32 = argmax_f32(logits_fp32, d_out);
        uint32_t pred_ptq  = zc_qr_oracle_predict(&oracle_ptq, g_x_test[n]);
        uint32_t pred_qat  = zc_qr_oracle_predict(&oracle_qat, g_x_test[n]);
        uint32_t pred_qat_fast = zc_qr_oracle_predict_fast(&oracle_qat, g_x_test[n]);

        if (pred_fp32 == g_y_test[n]) {
            fp32_correct++;
        }
        if (pred_ptq == g_y_test[n]) {
            ptq_correct++;
        }
        if (pred_qat == g_y_test[n]) {
            qat_correct++;
        }
        if (pred_ptq == pred_fp32) {
            ptq_agree++;
        }
        if (pred_qat == pred_fp32) {
            qat_agree++;
        }
        if (pred_qat_fast == pred_fp32) {
            qat_fast_agree++;
        }
    }
    assert(qat_fast_agree * 100u >= 95u * N_TEST);

    /* Benchmark latency over 200,000 inferences (rotating 256 test vectors) */
    const uint32_t iters = 200000u;
    volatile float sink = 0.0f;
    float out_buf[ZC_QR_ORACLE_MAX_OUT];

    /* Warmup */
    for (uint32_t i = 0u; i < 4096u; ++i) {
        fp32_mlp_infer_scalar(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2, g_x_test[i & (N_BENCH_VECS - 1u)], out_buf);
        sink += out_buf[0];
        fp32_mlp_infer_simd(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2, g_x_test[i & (N_BENCH_VECS - 1u)], out_buf);
        sink += out_buf[0];
        zc_qr_oracle_infer(&oracle_qat, g_x_test[i & (N_BENCH_VECS - 1u)], out_buf);
        sink += out_buf[0];
    }

    uint64_t t0 = now_ns();
    float acc_fp32 = 0.0f;
    for (uint32_t i = 0u; i < iters; ++i) {
        fp32_mlp_infer_scalar(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2, g_x_test[i & (N_BENCH_VECS - 1u)], out_buf);
        acc_fp32 += out_buf[0];
    }
    uint64_t t1 = now_ns();
    sink += acc_fp32;

    uint64_t t1b = now_ns();
    float acc_fp32_simd = 0.0f;
    for (uint32_t i = 0u; i < iters; ++i) {
        fp32_mlp_infer_simd(d_in, d_hid, d_out, g_w1, g_b1, g_w2, g_b2, g_x_test[i & (N_BENCH_VECS - 1u)], out_buf);
        acc_fp32_simd += out_buf[0];
    }
    uint64_t t2 = now_ns();
    sink += acc_fp32_simd;

    uint64_t t2b = now_ns();
    float acc_qr = 0.0f;
    for (uint32_t i = 0u; i < iters; ++i) {
        zc_qr_oracle_infer(&oracle_qat, g_x_test[i & (N_BENCH_VECS - 1u)], out_buf);
        acc_qr += out_buf[0];
    }
    uint64_t t3 = now_ns();
    sink += acc_qr;

    uint64_t t3b = now_ns();
    float acc_qr_fast = 0.0f;
    for (uint32_t i = 0u; i < iters; ++i) {
        zc_qr_oracle_infer_fast(&oracle_qat, g_x_test[i & (N_BENCH_VECS - 1u)], out_buf);
        acc_qr_fast += out_buf[0];
    }
    uint64_t t4 = now_ns();
    sink += acc_qr_fast;
    (void)sink;

    size_t fp32_bytes = ((size_t)d_hid * (size_t)d_in + (size_t)d_hid +
                         (size_t)d_out * (size_t)d_hid + (size_t)d_out) * sizeof(float);
    double comp_ratio = (double)fp32_bytes / (double)cap_len;
    double fp32_scalar_ns = (double)(t1 - t0) / (double)iters;
    double fp32_simd_ns   = (double)(t2 - t1b) / (double)iters;
    double qr_ns          = (double)(t3 - t2b) / (double)iters;
    double qr_fast_ns     = (double)(t4 - t3b) / (double)iters;

    printf("=== Workload %s (%u->%u->%u) ===\n", label, d_in, d_hid, d_out);
    printf("  Memory:      Dense FP32 = %zu B | ZcQrOracle (hdr+weights+CRC32+ECC) = %zu B / %u B (%.2fx compression)\n",
           fp32_bytes, cap_len, ZC_QR_ORACLE_MAX_BYTES, comp_ratio);
    printf("  Latency:     FP32-scalar = %.1f ns | FP32-SIMD = %.1f ns | QR-exact = %.1f ns | QR-TMAC-NEON = %.1f ns (%.2fx vs scalar, %.2fx vs FP32-SIMD; %u evals)\n",
           fp32_scalar_ns, fp32_simd_ns, qr_ns, qr_fast_ns,
           fp32_scalar_ns / qr_fast_ns, fp32_simd_ns / qr_fast_ns, iters);
    printf("  Accuracy:    FP32 teacher = %.2f%% | PTQ = %.2f%% | QAT = %.2f%% (on %u held-out)\n",
           100.0 * (double)fp32_correct / (double)N_TEST,
           100.0 * (double)ptq_correct / (double)N_TEST,
           100.0 * (double)qat_correct / (double)N_TEST,
           N_TEST);
    printf("  Agreement:   PTQ vs FP32 = %.2f%% | QAT vs FP32 = %.2f%% | QAT-TMAC vs FP32 = %.2f%%\n",
           100.0 * (double)ptq_agree / (double)N_TEST,
           100.0 * (double)qat_agree / (double)N_TEST,
           100.0 * (double)qat_fast_agree / (double)N_TEST);
    printf("  ECC Recovery: 100.00%% (%zu/%zu single-byte positions recovered; multi-block & 2-byte detect PASS)\n\n",
           cap_len, cap_len);
}

int main(void) {
    /* Verify oversized capsule rejection (> 2953 bytes) */
    uint8_t dummy_buf[ZC_QR_ORACLE_MAX_BYTES];
    size_t dummy_len = 0u;
    int rc_big = zc_qr_oracle_encode(256u, 64u, 8u, g_w1, g_b1, g_w2, g_b2,
                                     dummy_buf, sizeof(dummy_buf), &dummy_len);
    assert(rc_big == ZC_QR_ORACLE_ERR_TOO_LARGE);

    run_workload("A",  64u, 32u, 8u, 0xCAFEBABE11111111ULL);
    run_workload("B", 128u, 32u, 4u, 0xDEADBEEF22222222ULL);
    run_workload("C", 128u, 64u, 8u, 0x0123456789ABCDEFULL);

    printf("ALL ZcQrOracle TESTS PASSED.\n");
    return 0;
}
