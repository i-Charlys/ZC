/*
 * zc_hadamard_reservoir.h - L1-Resident 256D Walsh-Hadamard Leaky-ReLU Reservoir
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO <math.h> / -lm link dependency
 *   - ZERO floating-point operations on the hot path (`step` & `predict_q16`)
 *   - ZERO memcpy per step (ping-pong double-buffered 1 KiB L1 state)
 *   - ZERO signed-overflow or implementation-defined signed-shift UB under UBSan -Wpedantic
 *   - Bit-identical FWHT across AVX2, ARM64 NEON, and strict scalar fallback
 *     (override with -DZC_HR_FORCE_SCALAR)
 *
 * Mathematical contraction bound:
 *   - Input u_q12 is clamped to [-32768, 32767] (Q12 scale: 4096 == 1.0).
 *   - Normalized Hadamard (H_256 / 16) is orthogonal: ||H_256 s / 16||_2 = ||s||_2.
 *   - Leak factor 0.75 (`v - (v >> 2)`) contracts ||s||_2 strictly by 3/4 per tick.
 *   - Bias |b_i| <= 2048 and shifted input |u_s| <= 32768 yield an absolute upper
 *     bound on every coordinate: |s_i| <= ZC_HR256_MAX_STATE_L2_BOUND (2,228,288 << 2^31-1).
 */

#ifndef ZC_HADAMARD_RESERVOIR_H
#define ZC_HADAMARD_RESERVOIR_H

#ifdef __cplusplus
#  include <cstddef>
#  include <cstdint>
#  include <cstring>
#  define ZC_HR_ALIGNAS(n) alignas(n)
#else
#  include <stddef.h>
#  include <stdint.h>
#  include <string.h>
#  define ZC_HR_ALIGNAS(n) _Alignas(n)
#endif

#if !defined(ZC_HR_FORCE_SCALAR) && defined(__AVX2__)
#  include <immintrin.h>
#  define ZC_HR_HAS_AVX2 1
#else
#  define ZC_HR_HAS_AVX2 0
#endif

#if !defined(ZC_HR_FORCE_SCALAR) && (defined(__aarch64__) || defined(_M_ARM64))
#  if defined(_MSC_VER) && !defined(__clang__)
#    include <arm64_neon.h>
#  else
#    include <arm_neon.h>
#  endif
#  define ZC_HR_HAS_NEON 1
#else
#  define ZC_HR_HAS_NEON 0
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_HR256_DIM               256u
#define ZC_HR256_INPUT_CLAMP       32768
#define ZC_HR256_MAX_STATE_L2_BOUND 2228288
#define ZC_HR256_RIDGE_SCRATCH_DOUBLES ((257u * 257u) + (2u * 257u))

/* ============================================================================
 * UBSan-Clean Exact Two's-Complement Helpers (Zero Signed UB)
 * ============================================================================ */

static inline int32_t zc_hr_u32_to_i32(uint32_t u) {
    int32_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline uint32_t zc_hr_i32_to_u32(int32_t s) {
    uint32_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline int64_t zc_hr_u64_to_i64(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline uint64_t zc_hr_i64_to_u64(int64_t s) {
    uint64_t u = 0u;
    memcpy(&u, &s, sizeof(u));
    return u;
}

/* Arithmetic right shift for sh in [1, 31], zero implementation-defined behavior. */
static inline int32_t zc_hr_asr32(int32_t x, uint32_t sh) {
    uint32_t ux = zc_hr_i32_to_u32(x);
    uint32_t sign = ux >> 31u;
    uint32_t fill = (uint32_t)0u - sign;
    uint32_t r = (ux >> sh) | (fill << (32u - sh));
    return zc_hr_u32_to_i32(r);
}

/* Arithmetic right shift for sh in [1, 63], zero implementation-defined behavior. */
static inline int64_t zc_hr_asr64(int64_t x, uint32_t sh) {
    uint64_t ux = zc_hr_i64_to_u64(x);
    uint64_t sign = ux >> 63u;
    uint64_t fill = (uint64_t)0u - sign;
    uint64_t r = (ux >> sh) | (fill << (64u - sh));
    return zc_hr_u64_to_i64(r);
}

static inline int32_t zc_hr_wrap_add32(int32_t a, int32_t b) {
    return zc_hr_u32_to_i32(zc_hr_i32_to_u32(a) + zc_hr_i32_to_u32(b));
}

static inline int32_t zc_hr_wrap_sub32(int32_t a, int32_t b) {
    return zc_hr_u32_to_i32(zc_hr_i32_to_u32(a) - zc_hr_i32_to_u32(b));
}

/* Conditional negation without branch or INT32_MIN UB (`mask` is 0 or 0xFFFFFFFF). */
static inline int32_t zc_hr_neg_if_mask(int32_t v, uint32_t mask) {
    uint32_t uv = zc_hr_i32_to_u32(v);
    return zc_hr_u32_to_i32((uv ^ mask) - mask);
}

/* ============================================================================
 * Reservoir State & Initialization
 * ============================================================================ */

typedef struct ZcHadamardReservoir256 {
    ZC_HR_ALIGNAS(64) int32_t state[2][ZC_HR256_DIM]; /* 1 KiB active ping-pong L1 state */
    uint32_t cur_idx;                                 /* Active state bank (0 or 1) */
    uint32_t in_neg_mask[ZC_HR256_DIM];               /* 0u (+1) or 0xFFFFFFFFu (-1) */
    uint8_t  in_shift[ZC_HR256_DIM];                  /* 0, 1, or 2 (gain 1, 1/2, 1/4) */
    int32_t  bias[ZC_HR256_DIM];                      /* Fixed bias in [-2048, +2047] */
    int32_t  readout_w_q16[ZC_HR256_DIM];             /* Quantized Q16 linear readout weights */
    int64_t  readout_b_q16;                           /* Quantized Q16 readout bias */
} ZcHadamardReservoir256;

static inline void zc_hr256_reset(ZcHadamardReservoir256 *r) {
    if (!r) {
        return;
    }
    memset(r->state, 0, sizeof(r->state));
    r->cur_idx = 0u;
}

static inline void zc_hr256_init(ZcHadamardReservoir256 *r, uint32_t seed) {
    if (!r) {
        return;
    }
    memset(r, 0, sizeof(*r));
    for (uint32_t i = 0u; i < ZC_HR256_DIM; ++i) {
        uint32_t h = (i + seed) * 2654435761u;
        h ^= (h >> 16u);
        r->in_neg_mask[i] = (h & 1u) ? 0xFFFFFFFFu : 0u;
        uint8_t sh = (uint8_t)((h >> 2u) & 3u);
        if (sh == 3u) {
            sh = 1u;
        }
        r->in_shift[i] = sh;
        r->bias[i] = (int32_t)((h >> 5u) & 4095u) - 2048;
    }
}

static inline const int32_t *zc_hr256_state(const ZcHadamardReservoir256 *r) {
    return r->state[r->cur_idx & 1u];
}

/* ============================================================================
 * Bit-Identical Fast Walsh-Hadamard Transform (Scalar / AVX2 / NEON)
 * ============================================================================ */

static inline void zc_hr256_fwht_scalar(int32_t a[ZC_HR256_DIM]) {
    for (uint32_t h = 1u; h < ZC_HR256_DIM; h <<= 1u) {
        uint32_t step = h << 1u;
        for (uint32_t i = 0u; i < ZC_HR256_DIM; i += step) {
            for (uint32_t j = i; j < i + h; ++j) {
                int32_t x = a[j];
                int32_t y = a[j + h];
                a[j]     = zc_hr_wrap_add32(x, y);
                a[j + h] = zc_hr_wrap_sub32(x, y);
            }
        }
    }
}

static inline void zc_hr256_fwht(int32_t a[ZC_HR256_DIM]) {
#if ZC_HR_HAS_AVX2
    /* Scalar stages h = 1, 2, 4 (within 8-lane AVX2 register) */
    for (uint32_t h = 1u; h <= 4u; h <<= 1u) {
        uint32_t step = h << 1u;
        for (uint32_t i = 0u; i < ZC_HR256_DIM; i += step) {
            for (uint32_t j = i; j < i + h; ++j) {
                int32_t x = a[j];
                int32_t y = a[j + h];
                a[j]     = zc_hr_wrap_add32(x, y);
                a[j + h] = zc_hr_wrap_sub32(x, y);
            }
        }
    }
    /* Vectorized stages h = 8, 16, 32, 64, 128 */
    for (uint32_t h = 8u; h < ZC_HR256_DIM; h <<= 1u) {
        uint32_t step = h << 1u;
        for (uint32_t i = 0u; i < ZC_HR256_DIM; i += step) {
            for (uint32_t j = i; j < i + h; j += 8u) {
                __m256i x = _mm256_loadu_si256((const __m256i *)(a + j));
                __m256i y = _mm256_loadu_si256((const __m256i *)(a + j + h));
                _mm256_storeu_si256((__m256i *)(a + j),     _mm256_add_epi32(x, y));
                _mm256_storeu_si256((__m256i *)(a + j + h), _mm256_sub_epi32(x, y));
            }
        }
    }
#elif ZC_HR_HAS_NEON
    /* Scalar stages h = 1, 2 (within 4-lane NEON register) */
    for (uint32_t h = 1u; h <= 2u; h <<= 1u) {
        uint32_t step = h << 1u;
        for (uint32_t i = 0u; i < ZC_HR256_DIM; i += step) {
            for (uint32_t j = i; j < i + h; ++j) {
                int32_t x = a[j];
                int32_t y = a[j + h];
                a[j]     = zc_hr_wrap_add32(x, y);
                a[j + h] = zc_hr_wrap_sub32(x, y);
            }
        }
    }
    /* Vectorized stages h = 4, 8, 16, 32, 64, 128 */
    for (uint32_t h = 4u; h < ZC_HR256_DIM; h <<= 1u) {
        uint32_t step = h << 1u;
        for (uint32_t i = 0u; i < ZC_HR256_DIM; i += step) {
            for (uint32_t j = i; j < i + h; j += 4u) {
                int32x4_t x = vld1q_s32(a + j);
                int32x4_t y = vld1q_s32(a + j + h);
                vst1q_s32(a + j,     vaddq_s32(x, y));
                vst1q_s32(a + j + h, vsubq_s32(x, y));
            }
        }
    }
#else
    zc_hr256_fwht_scalar(a);
#endif
}

/* ============================================================================
 * Hot Path: Zero-Copy Ping-Pong Step & Pure Integer Q16 Readout
 * ============================================================================ */

static inline void zc_hr256_step(ZcHadamardReservoir256 *r, int32_t u_q12) {
    if (!r) {
        return;
    }
    /* Clamp input to [-32768, 32767] so state stays provably within L2 bound. */
    if (u_q12 < -ZC_HR256_INPUT_CLAMP) {
        u_q12 = -ZC_HR256_INPUT_CLAMP;
    } else if (u_q12 > (ZC_HR256_INPUT_CLAMP - 1)) {
        u_q12 = ZC_HR256_INPUT_CLAMP - 1;
    }

    uint32_t cur_bank = r->cur_idx & 1u;
    uint32_t nxt_bank = cur_bank ^ 1u;
    int32_t *cur = r->state[cur_bank];
    int32_t *nxt = r->state[nxt_bank];

    zc_hr256_fwht(cur);

    for (uint32_t i = 0u; i < ZC_HR256_DIM; ++i) {
        /* Cyclic permutation + alternating sign flip breaks H^2 = I and cancels DC. */
        int32_t v = zc_hr_asr32(cur[(i + 13u) & (ZC_HR256_DIM - 1u)], 4u);
        uint32_t alt_mask = (i & 1u) ? 0xFFFFFFFFu : 0u;
        v = zc_hr_neg_if_mask(v, alt_mask);

        /* Contractive leak 0.75 (fading memory guarantee). */
        int32_t x = zc_hr_wrap_sub32(v, zc_hr_asr32(v, 2u));

        /* Signed input injection via shift (0, 1, or 2) + fixed bias (0 mults). */
        int32_t u_s = zc_hr_neg_if_mask(u_q12, r->in_neg_mask[i]);
        uint32_t sh = (uint32_t)r->in_shift[i];
        int32_t u_inj = (sh == 0u) ? u_s : zc_hr_asr32(u_s, sh);
        x = zc_hr_wrap_add32(x, zc_hr_wrap_add32(u_inj, r->bias[i]));

        /* Branchless Leaky-ReLU: x if x >= 0, x/4 if x < 0. */
        uint32_t ux = zc_hr_i32_to_u32(x);
        uint32_t neg_mask = (uint32_t)0u - (ux >> 31u);
        uint32_t ux_q = zc_hr_i32_to_u32(zc_hr_asr32(x, 2u));
        nxt[i] = zc_hr_u32_to_i32((ux & ~neg_mask) | (ux_q & neg_mask));
    }

    r->cur_idx = nxt_bank; /* Zero memcpy ping-pong swap! */
}

/* Pure integer Q16 readout: returns prediction scaled by 2^16 (zero float, zero malloc). */
static inline int64_t zc_hr256_predict_q16(const ZcHadamardReservoir256 *r) {
    if (!r) {
        return 0;
    }
    const int32_t *cur = r->state[r->cur_idx & 1u];
    uint64_t sum_q28 = 0u;
    for (uint32_t i = 0u; i < ZC_HR256_DIM; ++i) {
        int64_t prod = (int64_t)cur[i] * (int64_t)r->readout_w_q16[i];
        sum_q28 += zc_hr_i64_to_u64(prod);
    }
    int64_t dot_q16 = zc_hr_asr64(zc_hr_u64_to_i64(sum_q28), 12u);
    return zc_hr_u64_to_i64(zc_hr_i64_to_u64(r->readout_b_q16) + zc_hr_i64_to_u64(dot_q16));
}

/* ============================================================================
 * Offline Calibration Helper (Caller-Provided Scratch, Zero Malloc)
 * ============================================================================ */

static inline double zc_hr_dabs(double x) {
    return (x < 0.0) ? -x : x;
}

static inline int32_t zc_hr_clamp_q16_i32(double v) {
    double scaled = v * 65536.0;
    double rounded = (scaled >= 0.0) ? (scaled + 0.5) : (scaled - 0.5);
    if (rounded > 2147483000.0) {
        return 2147483000;
    }
    if (rounded < -2147483000.0) {
        return -2147483000;
    }
    return (int32_t)rounded;
}

static inline int64_t zc_hr_round_q16_i64(double v) {
    double scaled = v * 65536.0;
    return (int64_t)((scaled >= 0.0) ? (scaled + 0.5) : (scaled - 0.5));
}

/* Solve regularized normal equations (A + lambda*I) w = b using caller scratch
 * of at least ZC_HR256_RIDGE_SCRATCH_DOUBLES doubles, then quantize into Q16. */
static inline int zc_hr256_fit_ridge_q16(
    ZcHadamardReservoir256 *r,
    const int32_t *u_q12_seq,
    const double *y_seq,
    size_t warmup_steps,
    size_t train_steps,
    double lambda,
    double *scratch,
    size_t scratch_len
) {
    enum { D = ZC_HR256_DIM + 1u };
    if (!r || !u_q12_seq || !y_seq || !scratch || train_steps == 0u) {
        return -1;
    }
    if (scratch_len < ZC_HR256_RIDGE_SCRATCH_DOUBLES) {
        return -2;
    }

    double *A = scratch;
    double *b = A + ((size_t)D * (size_t)D);
    double *w = b + D;
    memset(A, 0, (size_t)D * (size_t)D * sizeof(double));
    memset(b, 0, (size_t)D * sizeof(double));
    memset(w, 0, (size_t)D * sizeof(double));

    zc_hr256_reset(r);
    size_t total = warmup_steps + train_steps;
    for (size_t t = 0u; t < total; ++t) {
        zc_hr256_step(r, u_q12_seq[t]);
        if (t < warmup_steps) {
            continue;
        }
        const int32_t *st = zc_hr256_state(r);
        double y = y_seq[t];
        double phi[D];
        for (uint32_t i = 0u; i < ZC_HR256_DIM; ++i) {
            phi[i] = (double)st[i] * (1.0 / 4096.0);
        }
        phi[ZC_HR256_DIM] = 1.0;

        for (uint32_t i = 0u; i < D; ++i) {
            double pi = phi[i];
            b[i] += pi * y;
            for (uint32_t j = i; j < D; ++j) {
                A[(size_t)i * (size_t)D + (size_t)j] += pi * phi[j];
            }
        }
    }
    for (uint32_t i = 0u; i < D; ++i) {
        for (uint32_t j = 0u; j < i; ++j) {
            A[(size_t)i * (size_t)D + (size_t)j] = A[(size_t)j * (size_t)D + (size_t)i];
        }
        A[(size_t)i * (size_t)D + (size_t)i] += lambda;
    }

    /* Partial-pivoting Gaussian elimination */
    for (uint32_t col = 0u; col < D; ++col) {
        uint32_t piv = col;
        double maxv = zc_hr_dabs(A[(size_t)col * (size_t)D + (size_t)col]);
        for (uint32_t row = col + 1u; row < D; ++row) {
            double v = zc_hr_dabs(A[(size_t)row * (size_t)D + (size_t)col]);
            if (v > maxv) {
                maxv = v;
                piv = row;
            }
        }
        if (piv != col) {
            for (uint32_t c = col; c < D; ++c) {
                double tmp = A[(size_t)col * (size_t)D + (size_t)c];
                A[(size_t)col * (size_t)D + (size_t)c] = A[(size_t)piv * (size_t)D + (size_t)c];
                A[(size_t)piv * (size_t)D + (size_t)c] = tmp;
            }
            double tb = b[col];
            b[col] = b[piv];
            b[piv] = tb;
        }
        double diag = A[(size_t)col * (size_t)D + (size_t)col];
        if (zc_hr_dabs(diag) < 1e-18) {
            return -3;
        }
        for (uint32_t row = col + 1u; row < D; ++row) {
            double f = A[(size_t)row * (size_t)D + (size_t)col] / diag;
            if (f == 0.0) {
                continue;
            }
            for (uint32_t c = col; c < D; ++c) {
                A[(size_t)row * (size_t)D + (size_t)c] -= f * A[(size_t)col * (size_t)D + (size_t)c];
            }
            b[row] -= f * b[col];
        }
    }
    for (int i = (int)D - 1; i >= 0; --i) {
        double s = b[i];
        for (uint32_t c = (uint32_t)i + 1u; c < D; ++c) {
            s -= A[(size_t)i * (size_t)D + (size_t)c] * w[c];
        }
        w[i] = s / A[(size_t)i * (size_t)D + (size_t)i];
    }

    for (uint32_t i = 0u; i < ZC_HR256_DIM; ++i) {
        r->readout_w_q16[i] = zc_hr_clamp_q16_i32(w[i]);
    }
    r->readout_b_q16 = zc_hr_round_q16_i64(w[ZC_HR256_DIM]);
    return 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_HADAMARD_RESERVOIR_H */
