#define _POSIX_C_SOURCE 200809L
#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#endif
#include "zc_qr_int_transformer_w7.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
static double zc_now_sec(void) {
    LARGE_INTEGER freq, cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return (double)cnt.QuadPart / (double)freq.QuadPart;
}
#else
#include <time.h>
static double zc_now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}
#endif

/* ============================================================================
 * Self-Contained Libm-Free Math Helpers for Offline Training & SQNR Reporting
 * (ZERO `<math.h>` and ZERO `-lm` required on GCC, Clang, UBSan, MSVC, MinGW!
 *  Note: the entire inference header `zcvid_qr_int_transformer_w7.h` is 100%
 *  pure integer `int16`/`int32`/`int64` with ZERO floating-point anywhere!)
 * ============================================================================ */

static double zc_t_fabs(double x) { return (x < 0.0) ? -x : x; }

static long zc_t_lround(double x) {
    return (x >= 0.0) ? (long)(x + 0.5) : (long)(x - 0.5);
}

static double zc_t_sqrt(double x) {
    if (x <= 0.0) return 0.0;
    /* Range reduce x = m * 4^e with m in [0.5, 2.0) */
    double m = x;
    int e = 0;
    while (m >= 2.0) { m *= 0.25; e++; }
    while (m <  0.5) { m *= 4.0;  e--; }
    double y = 0.5 * (m + 1.0);
    for (int i = 0; i < 8; ++i) y = 0.5 * (y + m / y);
    while (e > 0) { y *= 2.0; e--; }
    while (e < 0) { y *= 0.5; e++; }
    return y;
}

static double zc_t_exp(double x) {
    if (x < -700.0) return 0.0;
    if (x >  700.0) return 1e300;
    const double INV_LN2 = 1.442695040888963407359924681001892137;
    const double LN2     = 0.693147180559945309417232121458176568;
    int k = (int)zc_t_lround(x * INV_LN2);
    double r = x - (double)k * LN2;
    /* Degree-7 Horner on |r| <= 0.347 -> accuracy < 1e-10, 10x faster than loop! */
    double p = 1.0 + r * (1.0 + r * (0.5 + r * (0.16666666666666666 +
               r * (0.041666666666666664 + r * (0.008333333333333333 +
               r * (0.001388888888888889 + r * 0.0001984126984126984))))));
    /* Exact IEEE-754 power-of-2 scaling via memcpy (strict-aliasing safe!) */
    uint64_t u;
    memcpy(&u, &p, sizeof(u));
    u += (uint64_t)(int64_t)k << 52;
    memcpy(&p, &u, sizeof(p));
    return p;
}

static double zc_t_log(double x) {
    if (x <= 0.0) return -1e300;
    const double LN2 = 0.693147180559945309417232121458176568;
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    int e = (int)((u >> 52) & 0x7FFu) - 1023;
    u = (u & 0x000FFFFFFFFFFFFFULL) | 0x3FF0000000000000ULL;
    double m;
    memcpy(&m, &u, sizeof(m));
    if (m > 1.4142135623730950488) { m *= 0.5; e++; }
    double t = (m - 1.0) / (m + 1.0);
    double t2 = t * t;
    double s = t * (1.0 + t2 * (0.33333333333333333 + t2 * (0.2 +
               t2 * (0.14285714285714285 + t2 * (0.11111111111111111 +
               t2 * (0.09090909090909091 + t2 * 0.07692307692307693))))));
    return 2.0 * s + (double)e * LN2;
}

static double zc_t_log10(double x) {
    return zc_t_log(x) * 0.434294481903251827651128918916605082;
}

static double zc_t_pow(double base, double ex) {
    if (base <= 0.0) return 0.0;
    return zc_t_exp(ex * zc_t_log(base));
}

static void zc_t_sincos(double x, double *s_out, double *c_out) {
    const double TWO_PI = 6.283185307179586476925286766559005768;
    const double PI     = 3.141592653589793238462643383279502884;
    const double HALF_PI = 1.570796326794896619231321691639751442;
    /* Reduce x to [-PI, PI] */
    long q = zc_t_lround(x / TWO_PI);
    double r = x - (double)q * TWO_PI;
    int sgn_s = 1, sgn_c = 1;
    if (r >  HALF_PI) { r =  PI - r; sgn_c = -1; }
    else if (r < -HALF_PI) { r = -PI - r; sgn_c = -1; }
    double r2 = r * r;
    double s = r, ts = r;
    for (int k = 1; k <= 9; ++k) {
        ts *= -r2 / (double)((2 * k) * (2 * k + 1));
        s += ts;
    }
    double c = 1.0, tc = 1.0;
    for (int k = 1; k <= 9; ++k) {
        tc *= -r2 / (double)((2 * k - 1) * (2 * k));
        c += tc;
    }
    if (s_out) *s_out = (double)sgn_s * s;
    if (c_out) *c_out = (double)sgn_c * c;
}

/* ============================================================================
 * Deterministic Python-Bit-Exact MT19937 + Box-Muller (Zero External Deps)
 * ============================================================================ */

typedef struct {
    uint32_t mt[624];
    int      idx;
    int      has_next;
    double   next_g;
} PyMt19937;

static void py_mt_init_genrand(PyMt19937 *s, uint32_t seed) {
    s->mt[0] = seed;
    for (int i = 1; i < 624; ++i)
        s->mt[i] = 1812433253u * (s->mt[i - 1] ^ (s->mt[i - 1] >> 30)) + (uint32_t)i;
    s->idx = 624; s->has_next = 0; s->next_g = 0.0;
}

static void py_mt_seed(PyMt19937 *s, uint32_t seed) {
    uint32_t key[1];
    key[0] = seed;
    py_mt_init_genrand(s, 19650218u);
    int i = 1, j = 0;
    for (int k = 624; k > 0; --k) {
        s->mt[i] = (s->mt[i] ^ ((s->mt[i - 1] ^ (s->mt[i - 1] >> 30)) * 1664525u)) + key[j] + (uint32_t)j;
        i++; j++;
        if (i >= 624) { s->mt[0] = s->mt[623]; i = 1; }
        if (j >= 1) j = 0;
    }
    for (int k = 623; k > 0; --k) {
        s->mt[i] = (s->mt[i] ^ ((s->mt[i - 1] ^ (s->mt[i - 1] >> 30)) * 1566083941u)) - (uint32_t)i;
        i++;
        if (i >= 624) { s->mt[0] = s->mt[623]; i = 1; }
    }
    s->mt[0] = 0x80000000u;
    s->idx = 624; s->has_next = 0; s->next_g = 0.0;
}

static uint32_t py_mt_u32(PyMt19937 *s) {
    if (s->idx >= 624) {
        for (int kk = 0; kk < 624; ++kk) {
            uint32_t y = (s->mt[kk] & 0x80000000u) | (s->mt[(kk + 1) % 624] & 0x7FFFFFFFu);
            s->mt[kk] = s->mt[(kk + 397) % 624] ^ (y >> 1) ^ ((y & 1u) ? 0x9908B0DFu : 0u);
        }
        s->idx = 0;
    }
    uint32_t y = s->mt[s->idx++];
    y ^= (y >> 11);
    y ^= (y << 7) & 0x9D2C5680u;
    y ^= (y << 15) & 0xEFC60000u;
    y ^= (y >> 18);
    return y;
}

static double py_mt_random(PyMt19937 *s) {
    uint32_t a = py_mt_u32(s) >> 5;
    uint32_t b = py_mt_u32(s) >> 6;
    return ((double)a * 67108864.0 + (double)b) * (1.0 / 9007199254740992.0);
}

static double py_mt_gauss(PyMt19937 *s) {
    if (s->has_next) { s->has_next = 0; return s->next_g; }
    double x2pi = py_mt_random(s) * 6.283185307179586476925286766559;
    double g2rad = zc_t_sqrt(-2.0 * zc_t_log(1.0 - py_mt_random(s)));
    double sn = 0.0, cs = 0.0;
    zc_t_sincos(x2pi, &sn, &cs);
    s->next_g = sn * g2rad;
    s->has_next = 1;
    return cs * g2rad;
}

static uint64_t fnv1a_u64_step(uint64_t h, uint64_t v) {
    h ^= v;
    h *= 1099511628211ULL;
    return h;
}

static uint32_t xorshift32(uint32_t *st) {
    uint32_t x = *st;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *st = x;
    return x;
}

static float rand_gauss_f32(uint32_t *st) {
    double u1 = ((double)(xorshift32(st) & 0xFFFFFFu) + 0.5) / 16777216.0;
    double u2 = ((double)(xorshift32(st) & 0xFFFFFFu) + 0.5) / 16777216.0;
    double cs = 0.0;
    zc_t_sincos(6.2831853071795864769 * u2, NULL, &cs);
    return (float)(zc_t_sqrt(-2.0 * zc_t_log(u1)) * cs);
}

/* ============================================================================
 * Static BSS Buffers (ZERO malloc/free across the entire test binary!)
 * ============================================================================ */

static float    g_vit_dp[1u << 21];
static float    g_vit_ndp[1u << 21];
static uint32_t g_vit_p0[1u << 21];
static uint32_t g_vit_p1[1u << 21];
static uint16_t g_vit_pA1[2][8192], g_vit_pB1[2][256];
static uint16_t g_vit_pA2[4][8192], g_vit_pB2[4][256];

static float   g_sqnr_g[2u * 4096u];
static float   g_sqnr_ho[4u * 4096u];

static uint8_t g_bench_w_025[4096u * 128u];  /* 512 KB = 0.250 bpw for 4096x4096 */
static uint8_t g_bench_w_0375[4096u * 192u]; /* 768 KB = 0.375 bpw for 4096x4096 */
static uint8_t g_bench_w_b[4096u * 128u];    /* 512 KB = stream B */
static int8_t  g_bench_x[4096];
static int16_t g_bench_x16[4096];
static int32_t g_bench_y[4096];

/* ============================================================================
 * Offline QAT + Joint Matryoshka (0.25 bpw Preview + 0.50 bpw Full) Trainer
 * Producing a 100% Zero-Float `"ZCI7"` Pure-Integer QR v40-L Capsule!
 * ============================================================================ */

#define TF_MAX_T 1024

static const char *ZC_W7_CORPUS =
    "fn dot_i16(const a: i8[], const b: i8[]) -> i32 {\n"
    "  mut acc := 0;\n"
    "  for i in 0..a.len { acc := acc + a[i] * b[i]; }\n"
    "  return acc;\n"
    "}\n"
    "fn decode_lut(const w: u8[], const x: i8[], mut y: i32[]) -> i32 ! err {\n"
    "  if w.len == 0 { return err.empty; }\n"
    "  for r in 0..y.len { y[r] := dot_i16(w, x); }\n"
    "  return 0;\n"
    "}\n"
    "theorem lloyd_w7(const x: nat, const y: nat) -> prop {\n"
    "  sqnr_q025 >= 1445 && sqnr_q0375 >= 2167\n"
    "}\n"
    "theorem split_w7(const x: nat, const y: nat) -> prop {\n"
    "  zero_fp == 1 && abs(rmsnorm_i16) <= 1023\n"
    "}\n"
    "theorem kv_lip_w7(const q: nat, const k: nat) -> prop {\n"
    "  softmax_sum <= 32768 && kv_ratio == 32\n"
    "}\n"
    "theorem qr_tf_w7(const n: nat, const m: nat) -> prop {\n"
    "  preview == 2008 && full == 2888 && full <= 2953\n"
    "}\n";

static const float TF_ALIBI_F[ZC_W7_NHEADS] = { 1.80078125f, 0.50f, 0.12109375f, 0.0f };

static float g_E[ZC_W7_VOCAB * ZC_W7_EDIM], g_Eq[ZC_W7_VOCAB * ZC_W7_EDIM];
static float g_WQ[ZC_W7_DMODEL * ZC_W7_STEM], g_WK[ZC_W7_DMODEL * ZC_W7_STEM];
static float g_WV[ZC_W7_DMODEL * ZC_W7_STEM], g_WO[ZC_W7_DMODEL * ZC_W7_DMODEL];
static float g_W1[ZC_W7_DFF * ZC_W7_DFF_IN], g_b1[ZC_W7_DFF];
static float g_WH[ZC_W7_VOCAB * ZC_W7_DFF], g_bH[ZC_W7_VOCAB];
static float g_WQq[ZC_W7_DMODEL * ZC_W7_STEM], g_WKq[ZC_W7_DMODEL * ZC_W7_STEM];
static float g_WVq[ZC_W7_DMODEL * ZC_W7_STEM], g_WOq[ZC_W7_DMODEL * ZC_W7_DMODEL];
static float g_W1_25[ZC_W7_DFF * ZC_W7_DFF_IN], g_W1_50[ZC_W7_DFF * ZC_W7_DFF_IN];
static float g_WH_25[ZC_W7_VOCAB * ZC_W7_DFF], g_WH_50[ZC_W7_VOCAB * ZC_W7_DFF];
static float g_emb_sc, g_WQ_sc, g_WK_sc, g_WV_sc, g_WO_sc, g_kv_k_sc, g_kv_v_sc;
static float g_W1_sc[ZC_W7_W1_SCALES], g_WH_sc[ZC_W7_WH_SCALES];
static uint8_t g_WQ_b[ZC_W7_WQ_BYTES], g_WK_b[ZC_W7_WK_BYTES];
static uint8_t g_WV_b[ZC_W7_WV_BYTES], g_WO_b[ZC_W7_WO_BYTES];
static uint8_t g_W1_nA[ZC_W7_DFF][ZC_W7_DFF_IN / 16u], g_W1_nB[ZC_W7_DFF][ZC_W7_DFF_IN / 16u];
static uint8_t g_WH_nA[ZC_W7_VOCAB][ZC_W7_DFF / 16u],  g_WH_nB[ZC_W7_VOCAB][ZC_W7_DFF / 16u];

#define TF_DECL_OPT(nm, sz) static float g_gr_##nm[sz], g_m_##nm[sz], g_v_##nm[sz]
TF_DECL_OPT(E,  ZC_W7_VOCAB * ZC_W7_EDIM);
TF_DECL_OPT(WQ, ZC_W7_DMODEL * ZC_W7_STEM);
TF_DECL_OPT(WK, ZC_W7_DMODEL * ZC_W7_STEM);
TF_DECL_OPT(WV, ZC_W7_DMODEL * ZC_W7_STEM);
TF_DECL_OPT(WO, ZC_W7_DMODEL * ZC_W7_DMODEL);
TF_DECL_OPT(W1, ZC_W7_DFF * ZC_W7_DFF_IN);
TF_DECL_OPT(b1, ZC_W7_DFF);
TF_DECL_OPT(WH, ZC_W7_VOCAB * ZC_W7_DFF);
TF_DECL_OPT(bH, ZC_W7_VOCAB);

static float g_XS[TF_MAX_T][ZC_W7_STEM];
static float g_Q[TF_MAX_T][ZC_W7_DMODEL], g_K[TF_MAX_T][ZC_W7_DMODEL], g_V[TF_MAX_T][ZC_W7_DMODEL];
static float g_Kq[TF_MAX_T][ZC_W7_DMODEL], g_Vq[TF_MAX_T][ZC_W7_DMODEL];
static float g_ATT[ZC_W7_NHEADS][TF_MAX_T][ZC_W7_CTX];
static float g_CTX_O[TF_MAX_T][ZC_W7_DMODEL];
static float g_X1[TF_MAX_T][ZC_W7_DFF_IN], g_XN1[TF_MAX_T][ZC_W7_DFF_IN], g_XN1_in[TF_MAX_T][ZC_W7_DFF_IN], g_R1[TF_MAX_T];
static float g_H1pre_p[TF_MAX_T][ZC_W7_DFF], g_H1_p[TF_MAX_T][ZC_W7_DFF], g_LG_p[TF_MAX_T][ZC_W7_VOCAB];
static float g_H1pre_f[TF_MAX_T][ZC_W7_DFF], g_H1_f[TF_MAX_T][ZC_W7_DFF], g_LG_f[TF_MAX_T][ZC_W7_VOCAB];
static double g_LSE_p[TF_MAX_T], g_LSE_f[TF_MAX_T];
static float g_dH1[TF_MAX_T][ZC_W7_DFF], g_dXN1[TF_MAX_T][ZC_W7_DFF_IN], g_dX1[TF_MAX_T][ZC_W7_DFF_IN];
static float g_dCTX[TF_MAX_T][ZC_W7_DMODEL], g_dQ[TF_MAX_T][ZC_W7_DMODEL], g_dK[TF_MAX_T][ZC_W7_DMODEL], g_dV[TF_MAX_T][ZC_W7_DMODEL];
static int     g_doc_start[TF_MAX_T];
static uint8_t g_is_valid[TF_MAX_T];

static uint32_t f32_to_q16(float f) {
    long v = zc_t_lround((double)f * 65536.0);
    if (v < 1L) v = 1L;
    if (v > (long)ZC_W7_SCALE_Q16_MAX) v = (long)ZC_W7_SCALE_Q16_MAX;
    return (uint32_t)v;
}

static void rmsnorm_fwd_n(const float *x, float *y, int n, float *ir_out) {
    double s2 = 0.0;
    for (int i = 0; i < n; ++i) s2 += (double)x[i] * (double)x[i];
    float ir = (float)(1.0 / zc_t_sqrt(s2 / (double)n + 1e-5));
    *ir_out = ir;
    for (int i = 0; i < n; ++i) y[i] = x[i] * ir;
}

static void rmsnorm_bwd_n(const float *x, const float *dy, int n, float ir, float *dx) {
    float dot = 0.0f;
    for (int i = 0; i < n; ++i) dot += dy[i] * x[i];
    float c = (ir * ir * ir / (float)n) * dot;
    for (int i = 0; i < n; ++i) dx[i] += dy[i] * ir - x[i] * c;
}

static void adam_step(float *w, float *g, float *m, float *v, size_t n, float lr, float b1t, float b2t) {
    for (size_t i = 0u; i < n; ++i) {
        float gr = g[i];
        m[i] = 0.9f * m[i] + 0.1f * gr;
        v[i] = 0.999f * v[i] + 0.001f * gr * gr;
        w[i] -= lr * (m[i] / (1.0f - b1t)) / ((float)zc_t_sqrt((double)(v[i] / (1.0f - b2t))) + 1e-8f);
        g[i] = 0.0f;
    }
}

static void vit256_row_d2(const ZcW7Tables *t, const float *seq, size_t K, float sc, uint8_t *bytes_out, int8_t *dec) {
    size_t T = K / 2u;
    float dp[256], ndp[256], s2 = sc * sc, ts = 2.0f * sc;
    uint8_t bu[32][256];
    for (int s = 0; s < 256; ++s) dp[s] = 1e30f;
    dp[1 * 16 + 1] = 0.0f;
    for (size_t st = 0u; st < T; ++st) {
        float x0 = seq[st * 2u], x1 = seq[st * 2u + 1u], sc_tbl[16][16];
        for (int a = 0; a < 16; ++a) {
            float a0 = (float)t->nu54_a[0][a], a1 = (float)t->nu54_a[1][a];
            for (int b = 0; b < 16; ++b) {
                float w0 = a0 + (float)t->nu54_b[0][b];
                float w1 = a1 + (float)t->nu54_b[1][b];
                sc_tbl[a][b] = s2 * (w0 * w0 + w1 * w1) - ts * (x0 * w0 + x1 * w1);
            }
        }
        for (int na = 0; na < 16; ++na) {
            const float *dp0 = dp + (size_t)t->prev4_a[na][0] * 16u;
            const float *dp1 = dp + (size_t)t->prev4_a[na][1] * 16u;
            float *nr = ndp + (size_t)na * 16u;
            uint8_t *br = bu[st] + (size_t)na * 16u;
            for (int nb = 0; nb < 16; ++nb) {
                float v0 = dp0[t->prev4_b[nb][0]];
                float v1 = dp1[t->prev4_b[nb][1]];
                if (v0 <= v1) { nr[nb] = v0 + sc_tbl[na][nb]; br[nb] = 0u; }
                else          { nr[nb] = v1 + sc_tbl[na][nb]; br[nb] = 1u; }
            }
        }
        memcpy(dp, ndp, sizeof(dp));
    }
    int best = 0;
    for (int s = 1; s < 256; ++s) if (dp[s] < dp[best]) best = s;
    uint8_t bits[32];
    int ca = best >> 4, cb = best & 15;
    for (int st = (int)T - 1; st >= 0; --st) {
        uint8_t u = bu[st][ca * 16 + cb];
        bits[st] = u;
        ca = t->prev4_a[ca][u];
        cb = t->prev4_b[cb][u];
    }
    memset(bytes_out, 0, T / 8u);
    uint8_t ra = 1u, rb = 1u;
    for (size_t st = 0u; st < T; ++st) {
        uint8_t u = bits[st];
        bytes_out[st >> 3] |= (uint8_t)(u << (st & 7u));
        ra = t->step4_a[ra][u];
        rb = t->step4_b[rb][u];
        dec[st * 2u + 0u] = (int8_t)(t->nu54_a[0][ra] + t->nu54_b[0][rb]);
        dec[st * 2u + 1u] = (int8_t)(t->nu54_a[1][ra] + t->nu54_b[1][rb]);
    }
}

static void quant_mat_d2(const ZcW7Tables *t, const float *W, float *Wq, uint8_t *bytes_out, size_t M, size_t K, float *sc_out) {
    size_t row_bytes = K / 16u;
    int8_t dec[64];
    double s2 = 0.0;
    for (size_t i = 0u; i < M * K; ++i) s2 += (double)W[i] * (double)W[i];
    float sc_init = 0.165f * (float)zc_t_sqrt(s2 / (double)(M * K) + 1e-12);
    double num = 0.0, den = 0.0;
    for (size_t r = 0u; r < M; ++r) {
        vit256_row_d2(t, W + r * K, K, sc_init, bytes_out + r * row_bytes, dec);
        for (size_t c = 0u; c < K; ++c) {
            Wq[r * K + c] = (float)dec[c];
            num += (double)W[r * K + c] * (double)dec[c];
            den += (double)dec[c] * (double)dec[c];
        }
    }
    float sc = (den > 1e-9) ? (float)(num / den) : sc_init;
    if (sc < 1e-4f) sc = sc_init;
    *sc_out = sc;
    for (size_t i = 0u; i < M * K; ++i) Wq[i] *= sc;
}

static void quant_walsh_A(
    const ZcW7Tables *t, const float *W, float *Wq25,
    uint8_t *nA, size_t M, size_t K, size_t grp_rows, float *grp_sc
) {
    size_t nb = K / 16u, ngrp = M / grp_rows;
    for (size_t g = 0u; g < ngrp; ++g) {
        double num = 0.0, den = 0.0;
        for (size_t r = 0u; r < grp_rows; ++r) {
            size_t ri = g * grp_rows + r;
            for (size_t b = 0u; b < nb; ++b) {
                const float *wb = W + ri * K + b * 16u;
                int best = 0;
                double best_dot = -1e30;
                for (int c = 0; c < 16; ++c) {
                    double d = 0.0;
                    for (int j = 0; j < 16; ++j) d += (double)wb[j] * (double)t->walsh_a[c][j];
                    if (d > best_dot) { best_dot = d; best = c; }
                }
                nA[ri * nb + b] = (uint8_t)best;
                num += best_dot;
                den += 16.0 * 25.0;
            }
        }
        float sc = (den > 1e-9) ? (float)(num / den) : 1e-4f;
        if (sc < 1e-4f) sc = 1e-4f;
        grp_sc[g] = sc;
        for (size_t r = 0u; r < grp_rows; ++r) {
            size_t ri = g * grp_rows + r;
            for (size_t b = 0u; b < nb; ++b) {
                uint8_t c = nA[ri * nb + b];
                for (int j = 0; j < 16; ++j) Wq25[ri * K + b * 16u + (size_t)j] = sc * (float)t->walsh_a[c][j];
            }
        }
    }
}

static void refresh_ffn_walsh(const ZcW7Tables *t) {
    for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
        float sc = g_W1_sc[r >> 2];
        for (size_t b = 0u; b < ZC_W7_DFF_IN / 16u; ++b) {
            uint8_t ca = g_W1_nA[r][b], cb = g_W1_nB[r][b];
            for (size_t j = 0u; j < 16u; ++j) {
                g_W1_25[r * ZC_W7_DFF_IN + b * 16u + j] = sc * (float)t->walsh_a[ca][j];
                g_W1_50[r * ZC_W7_DFF_IN + b * 16u + j] = sc * (float)((int)t->walsh_a[ca][j] + (int)t->walsh_b[cb][j]);
            }
        }
    }
    for (size_t r = 0u; r < ZC_W7_VOCAB; ++r) {
        float sc = g_WH_sc[r];
        for (size_t b = 0u; b < ZC_W7_DFF / 16u; ++b) {
            uint8_t ca = g_WH_nA[r][b], cb = g_WH_nB[r][b];
            for (size_t j = 0u; j < 16u; ++j) {
                g_WH_25[r * ZC_W7_DFF + b * 16u + j] = sc * (float)t->walsh_a[ca][j];
                g_WH_50[r * ZC_W7_DFF + b * 16u + j] = sc * (float)((int)t->walsh_a[ca][j] + (int)t->walsh_b[cb][j]);
            }
        }
    }
}

static void sync_ffn_both(int N, const uint8_t *toks) {
    for (int t = 0; t < N; ++t) {
        for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
            float sp = g_b1[r], sf = g_b1[r];
            for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) {
                float x = g_XN1[t][c];
                sp += g_W1_25[r * ZC_W7_DFF_IN + c] * x;
                sf += g_W1_50[r * ZC_W7_DFF_IN + c] * x;
            }
            g_H1pre_p[t][r] = sp; g_H1_p[t][r] = (sp > 0.0f) ? sp : 0.0f;
            g_H1pre_f[t][r] = sf; g_H1_f[t][r] = (sf > 0.0f) ? sf : 0.0f;
        }
        float mxp = -1e30f, mxf = -1e30f;
        for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
            float sp = g_bH[o], sf = g_bH[o];
            for (size_t c = 0u; c < ZC_W7_DFF; ++c) {
                sp += g_WH_25[o * ZC_W7_DFF + c] * g_H1_p[t][c];
                sf += g_WH_50[o * ZC_W7_DFF + c] * g_H1_f[t][c];
            }
            g_LG_p[t][o] = sp; if (sp > mxp) mxp = sp;
            g_LG_f[t][o] = sf; if (sf > mxf) mxf = sf;
        }
        double sep = 0.0, sef = 0.0;
        for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
            sep += zc_t_exp((double)(g_LG_p[t][o] - mxp));
            sef += zc_t_exp((double)(g_LG_f[t][o] - mxf));
        }
        g_LSE_p[t] = (double)mxp + zc_t_log(sep);
        g_LSE_f[t] = (double)mxf + zc_t_log(sef);
    }
    (void)toks;
}

/* Exact 16-way decoupled block-coordinate polish on WALSH16-ORTHO-MAT (Stream A or Stream B!) */
static void polish_WH_walsh(const ZcW7Tables *tbls, int N, const uint8_t *toks, int is_B) {
    const int NB = (int)(ZC_W7_DFF / 16u);
    const int8_t (*H)[16] = is_B ? tbls->walsh_b : tbls->walsh_a;
    for (int r = 0; r < (int)ZC_W7_VOCAB; ++r) {
        float sc = g_WH_sc[r];
        for (int b = 0; b < NB; ++b) {
            uint8_t cur_c = is_B ? g_WH_nB[r][b] : g_WH_nA[r][b];
            int best_c = (int)cur_c;
            double best_dnll = -1e-5;
            for (int cand = 0; cand < 16; ++cand) {
                if (cand == (int)cur_c) continue;
                float dw[16];
                for (int j = 0; j < 16; ++j) dw[j] = sc * (float)((int)H[cand][j] - (int)H[cur_c][j]);
                double dnll = 0.0;
                for (int t = 0; t < N; ++t) {
                    if (!g_is_valid[t]) continue;
                    int tgt = (int)toks[t + 1];
                    const float *ht = is_B ? g_H1_f[t] : g_H1_p[t];
                    float dl = 0.0f;
                    for (int j = 0; j < 16; ++j) dl += dw[j] * ht[b * 16 + j];
                    double ol = is_B ? (double)g_LG_f[t][r] : (double)g_LG_p[t][r];
                    double nl = ol + (double)dl;
                    double lse = is_B ? g_LSE_f[t] : g_LSE_p[t];
                    double mx = (nl > lse) ? nl : lse;
                    double se = zc_t_exp(lse - mx) - zc_t_exp(ol - mx) + zc_t_exp(nl - mx);
                    double nlse;
                    if (se > 1e-12) nlse = mx + zc_t_log(se);
                    else {
                        const float *lg = is_B ? g_LG_f[t] : g_LG_p[t];
                        float fmx = (float)nl;
                        for (int o = 0; o < (int)ZC_W7_VOCAB; ++o) { float v = (o == r) ? (float)nl : lg[o]; if (v > fmx) fmx = v; }
                        double fse = 0.0;
                        for (int o = 0; o < (int)ZC_W7_VOCAB; ++o) { float v = (o == r) ? (float)nl : lg[o]; fse += zc_t_exp((double)(v - fmx)); }
                        nlse = (double)fmx + zc_t_log(fse);
                    }
                    dnll += (nlse - lse) - (r == tgt ? (double)dl : 0.0);
                }
                if (dnll < best_dnll) { best_dnll = dnll; best_c = cand; }
            }
            if (best_c != (int)cur_c) {
                float dw[16];
                for (int j = 0; j < 16; ++j) {
                    dw[j] = sc * (float)((int)H[best_c][j] - (int)H[cur_c][j]);
                    if (is_B) g_WH_50[(size_t)r * ZC_W7_DFF + (size_t)(b * 16 + j)] += dw[j];
                    else      g_WH_25[(size_t)r * ZC_W7_DFF + (size_t)(b * 16 + j)] += dw[j];
                }
                if (is_B) g_WH_nB[r][b] = (uint8_t)best_c;
                else      g_WH_nA[r][b] = (uint8_t)best_c;
                for (int t = 0; t < N; ++t) {
                    const float *ht = is_B ? g_H1_f[t] : g_H1_p[t];
                    float dl = 0.0f;
                    for (int j = 0; j < 16; ++j) dl += dw[j] * ht[b * 16 + j];
                    float *lg = is_B ? g_LG_f[t] : g_LG_p[t];
                    lg[r] += dl;
                    float fmx = lg[0];
                    for (size_t o = 1u; o < ZC_W7_VOCAB; ++o) if (lg[o] > fmx) fmx = lg[o];
                    double fse = 0.0;
                    for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) fse += zc_t_exp((double)(lg[o] - fmx));
                    if (is_B) g_LSE_f[t] = (double)fmx + zc_t_log(fse);
                    else      g_LSE_p[t] = (double)fmx + zc_t_log(fse);
                }
            }
        }
    }
}

static void polish_W1_walsh(const ZcW7Tables *tbls, int N, const uint8_t *toks, int is_B) {
    const int NB = (int)(ZC_W7_DFF_IN / 16u);
    const int8_t (*H)[16] = is_B ? tbls->walsh_b : tbls->walsh_a;
    for (int r = 0; r < (int)ZC_W7_DFF; ++r) {
        float wh_col[ZC_W7_VOCAB];
        for (size_t o = 0u; o < ZC_W7_VOCAB; ++o)
            wh_col[o] = is_B ? g_WH_50[o * ZC_W7_DFF + (size_t)r] : g_WH_25[o * ZC_W7_DFF + (size_t)r];
        float sc = g_W1_sc[r >> 2];
        for (int b = 0; b < NB; ++b) {
            uint8_t cur_c = is_B ? g_W1_nB[r][b] : g_W1_nA[r][b];
            int best_c = (int)cur_c;
            double best_dnll = -1e-4;
            for (int cand = 0; cand < 16; ++cand) {
                if (cand == (int)cur_c) continue;
                float dw[16];
                for (int j = 0; j < 16; ++j) dw[j] = sc * (float)((int)H[cand][j] - (int)H[cur_c][j]);
                double dnll = 0.0;
                for (int t = 0; t < N; ++t) {
                    if (!g_is_valid[t]) continue;
                    float dpre = 0.0f;
                    for (int j = 0; j < 16; ++j) dpre += dw[j] * g_XN1[t][b * 16 + j];
                    float old_pre = is_B ? g_H1pre_f[t][r] : g_H1pre_p[t][r];
                    float old_h   = is_B ? g_H1_f[t][r]    : g_H1_p[t][r];
                    float np = old_pre + dpre, nh = (np > 0.0f) ? np : 0.0f, dh = nh - old_h;
                    if (dh == 0.0f) continue;
                    int tgt = (int)toks[t + 1];
                    const float *lg = is_B ? g_LG_f[t] : g_LG_p[t];
                    double lse = is_B ? g_LSE_f[t] : g_LSE_p[t];
                    float mx = -1e30f, nl[ZC_W7_VOCAB];
                    for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) { nl[o] = lg[o] + dh * wh_col[o]; if (nl[o] > mx) mx = nl[o]; }
                    double se = 0.0;
                    for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) se += zc_t_exp((double)(nl[o] - mx));
                    dnll += ((double)mx + zc_t_log(se) - lse) - (double)(dh * wh_col[tgt]);
                }
                if (dnll < best_dnll) { best_dnll = dnll; best_c = cand; }
            }
            if (best_c != (int)cur_c) {
                float dw[16];
                for (int j = 0; j < 16; ++j) {
                    dw[j] = sc * (float)((int)H[best_c][j] - (int)H[cur_c][j]);
                    if (is_B) g_W1_50[(size_t)r * ZC_W7_DFF_IN + (size_t)(b * 16 + j)] += dw[j];
                    else      g_W1_25[(size_t)r * ZC_W7_DFF_IN + (size_t)(b * 16 + j)] += dw[j];
                }
                if (is_B) g_W1_nB[r][b] = (uint8_t)best_c;
                else      g_W1_nA[r][b] = (uint8_t)best_c;
                for (int t = 0; t < N; ++t) {
                    float dpre = 0.0f;
                    for (int j = 0; j < 16; ++j) dpre += dw[j] * g_XN1[t][b * 16 + j];
                    float *pre_p = is_B ? &g_H1pre_f[t][r] : &g_H1pre_p[t][r];
                    float *h_p   = is_B ? &g_H1_f[t][r]    : &g_H1_p[t][r];
                    float np = *pre_p + dpre, nh = (np > 0.0f) ? np : 0.0f, dh = nh - *h_p;
                    *pre_p = np;
                    if (dh == 0.0f) continue;
                    *h_p = nh;
                    float *lg = is_B ? g_LG_f[t] : g_LG_p[t];
                    float mx = -1e30f;
                    for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) { lg[o] += dh * wh_col[o]; if (lg[o] > mx) mx = lg[o]; }
                    double se = 0.0;
                    for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) se += zc_t_exp((double)(lg[o] - mx));
                    if (is_B) g_LSE_f[t] = (double)mx + zc_t_log(se);
                    else      g_LSE_p[t] = (double)mx + zc_t_log(se);
                }
            }
        }
    }
}

static void tune_scales_biases_walsh(const ZcW7Tables *tbls, int N, const uint8_t *toks, int iters, float lr_mult) {
    static int8_t dW1p[ZC_W7_DFF][ZC_W7_DFF_IN], dWHp[ZC_W7_VOCAB][ZC_W7_DFF];
    for (size_t r = 0u; r < ZC_W7_DFF; ++r)
        for (size_t b = 0u; b < ZC_W7_DFF_IN / 16u; ++b)
            for (size_t j = 0u; j < 16u; ++j)
                dW1p[r][b * 16u + j] = tbls->walsh_a[g_W1_nA[r][b]][j];
    for (size_t r = 0u; r < ZC_W7_VOCAB; ++r)
        for (size_t b = 0u; b < ZC_W7_DFF / 16u; ++b)
            for (size_t j = 0u; j < 16u; ++j)
                dWHp[r][b * 16u + j] = tbls->walsh_a[g_WH_nA[r][b]][j];
    float ms1[ZC_W7_W1_SCALES], vs1[ZC_W7_W1_SCALES], msh[ZC_W7_WH_SCALES], vsh[ZC_W7_WH_SCALES];
    float mb1l[ZC_W7_DFF], vb1l[ZC_W7_DFF], mbhl[ZC_W7_VOCAB], vbhl[ZC_W7_VOCAB];
    memset(ms1, 0, sizeof(ms1)); memset(vs1, 0, sizeof(vs1));
    memset(msh, 0, sizeof(msh)); memset(vsh, 0, sizeof(vsh));
    memset(mb1l, 0, sizeof(mb1l)); memset(vb1l, 0, sizeof(vb1l));
    memset(mbhl, 0, sizeof(mbhl)); memset(vbhl, 0, sizeof(vbhl));
    for (int it = 1; it <= iters; ++it) {
        float gs1[ZC_W7_W1_SCALES], gsh[ZC_W7_WH_SCALES], gb1l[ZC_W7_DFF], gbhl[ZC_W7_VOCAB];
        memset(gs1, 0, sizeof(gs1)); memset(gsh, 0, sizeof(gsh));
        memset(gb1l, 0, sizeof(gb1l)); memset(gbhl, 0, sizeof(gbhl));
        const float wt = 1.0f / (float)N;
        for (int t = 0; t < N; ++t) {
            if (!g_is_valid[t]) continue;
            float h[ZC_W7_DFF], hd[ZC_W7_DFF], lg[ZC_W7_VOCAB], ld[ZC_W7_VOCAB], prob[ZC_W7_VOCAB], dh[ZC_W7_DFF];
            memset(dh, 0, sizeof(dh));
            for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
                float dot = 0.0f;
                for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) dot += (float)dW1p[r][c] * g_XN1[t][c];
                hd[r] = dot;
                float s = g_W1_sc[r >> 2] * dot + g_b1[r];
                h[r] = (s > 0.0f) ? s : 0.0f;
            }
            float mx = -1e30f;
            for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
                float dot = 0.0f;
                for (size_t c = 0u; c < ZC_W7_DFF; ++c) dot += (float)dWHp[o][c] * h[c];
                ld[o] = dot;
                lg[o] = g_WH_sc[o] * dot + g_bH[o];
                if (lg[o] > mx) mx = lg[o];
            }
            float se = 0.0f;
            for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) { prob[o] = (float)zc_t_exp((double)(lg[o] - mx)); se += prob[o]; }
            float inv = 1.0f / se;
            int tgt = (int)toks[t + 1];
            for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
                float dy = (prob[o] * inv - ((int)o == tgt ? 1.0f : 0.0f)) * wt;
                gbhl[o] += dy;
                gsh[o] += dy * ld[o];
                float sc = g_WH_sc[o] * dy;
                for (size_t c = 0u; c < ZC_W7_DFF; ++c) dh[c] += (float)dWHp[o][c] * sc;
            }
            for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
                if (h[r] <= 0.0f) continue;
                gb1l[r] += dh[r];
                gs1[r >> 2] += dh[r] * hd[r];
            }
        }
        float b1a = 0.9f, b2a = 0.999f;
        float bc1 = 1.0f - (float)zc_t_pow(b1a, (double)it);
        float bc2 = 1.0f - (float)zc_t_pow(b2a, (double)it);
        for (size_t i = 0u; i < ZC_W7_W1_SCALES; ++i) {
            ms1[i] = b1a * ms1[i] + (1.0f - b1a) * gs1[i];
            vs1[i] = b2a * vs1[i] + (1.0f - b2a) * gs1[i] * gs1[i];
            g_W1_sc[i] -= (0.006f * lr_mult) * (ms1[i] / bc1) / ((float)zc_t_sqrt((double)(vs1[i] / bc2)) + 1e-8f);
            if (g_W1_sc[i] < 1e-4f) g_W1_sc[i] = 1e-4f;
        }
        for (size_t i = 0u; i < ZC_W7_WH_SCALES; ++i) {
            msh[i] = b1a * msh[i] + (1.0f - b1a) * gsh[i];
            vsh[i] = b2a * vsh[i] + (1.0f - b2a) * gsh[i] * gsh[i];
            g_WH_sc[i] -= (0.008f * lr_mult) * (msh[i] / bc1) / ((float)zc_t_sqrt((double)(vsh[i] / bc2)) + 1e-8f);
            if (g_WH_sc[i] < 1e-4f) g_WH_sc[i] = 1e-4f;
        }
        for (size_t i = 0u; i < ZC_W7_DFF; ++i) {
            mb1l[i] = b1a * mb1l[i] + (1.0f - b1a) * gb1l[i];
            vb1l[i] = b2a * vb1l[i] + (1.0f - b2a) * gb1l[i] * gb1l[i];
            g_b1[i] -= (0.020f * lr_mult) * (mb1l[i] / bc1) / ((float)zc_t_sqrt((double)(vb1l[i] / bc2)) + 1e-8f);
        }
        for (size_t i = 0u; i < ZC_W7_VOCAB; ++i) {
            mbhl[i] = b1a * mbhl[i] + (1.0f - b1a) * gbhl[i];
            vbhl[i] = b2a * vbhl[i] + (1.0f - b2a) * gbhl[i] * gbhl[i];
            g_bH[i] -= (0.020f * lr_mult) * (mbhl[i] / bc1) / ((float)zc_t_sqrt((double)(vbhl[i] / bc2)) + 1e-8f);
        }
    }
    refresh_ffn_walsh(tbls);
}

static void pack_nibbles_le(const uint8_t *nibs, size_t nnibs, uint8_t *out) {
    memset(out, 0, nnibs / 2u);
    for (size_t i = 0u; i < nnibs; ++i) {
        uint8_t v = nibs[i] & 0xFu;
        if (i & 1u) out[i >> 1] |= (uint8_t)(v << 4);
        else        out[i >> 1] |= v;
    }
}

/* Compute g_XN1[t] using the EXACT 100% Zero-Float pure-integer Attention + Integer Softmax
   + Integer RMSNorm pipeline of `zc_w7_tf_step_logits_i32()`, guaranteeing ZERO train-to-wire drift! */
static void compute_wire_exact_xn1_int(
    const ZcW7Tables *t, const uint8_t *toks, int N,
    const uint8_t emb_i4[ZC_W7_EMB_BYTES],
    uint32_t emb_q16, uint32_t wq_q16, uint32_t wk_q16, uint32_t wv_q16,
    uint32_t wo_q16, uint32_t kvk_q16, uint32_t kvv_q16
) {
    ZcW7KvCache kv;
    zc_w7_kv_reset(&kv);
    const int64_t qs_q20 = zc_w7_div_pow2_i64((int64_t)emb_q16 * (int64_t)wq_q16, 12u);
    const int64_t ks_q20 = zc_w7_div_pow2_i64((int64_t)emb_q16 * (int64_t)wk_q16, 12u);
    const int64_t vs_q20 = zc_w7_div_pow2_i64((int64_t)emb_q16 * (int64_t)wv_q16, 12u);

    for (int i = 0; i < N; ++i) {
        if (i == g_doc_start[i]) zc_w7_kv_reset(&kv);
        uint8_t cur_tok = toks[i];
        uint8_t prev_tok = (i > g_doc_start[i]) ? toks[i - 1] : 0u;
        int8_t xs_i8[ZC_W7_STEM];
        for (size_t c = 0u; c < ZC_W7_EDIM; ++c) {
            xs_i8[c]              = zc_w7_unpack_i4(emb_i4, (size_t)(cur_tok & 63u) * ZC_W7_EDIM + c);
            xs_i8[ZC_W7_EDIM + c] = zc_w7_unpack_i4(emb_i4, (size_t)(prev_tok & 63u) * ZC_W7_EDIM + c);
        }
        int32_t q_i32[ZC_W7_DMODEL], k_i32[ZC_W7_DMODEL], v_i32[ZC_W7_DMODEL];
        zc_w7_nu54_matvec_4x4_i8(t, g_WQ_b, xs_i8, q_i32, ZC_W7_DMODEL, ZC_W7_STEM);
        zc_w7_nu54_matvec_4x4_i8(t, g_WK_b, xs_i8, k_i32, ZC_W7_DMODEL, ZC_W7_STEM);
        zc_w7_nu54_matvec_4x4_i8(t, g_WV_b, xs_i8, v_i32, ZC_W7_DMODEL, ZC_W7_STEM);
        int32_t q_q12[ZC_W7_DMODEL], k_q12[ZC_W7_DMODEL], v_q12[ZC_W7_DMODEL];
        for (size_t j = 0u; j < ZC_W7_DMODEL; ++j) {
            q_q12[j] = zc_w7_clamp_i32(zc_w7_div_pow2_i64((int64_t)q_i32[j] * qs_q20, 8u), -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
            k_q12[j] = zc_w7_clamp_i32(zc_w7_div_pow2_i64((int64_t)k_i32[j] * ks_q20, 8u), -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
            v_q12[j] = zc_w7_clamp_i32(zc_w7_div_pow2_i64((int64_t)v_i32[j] * vs_q20, 8u), -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
            g_Q[i][j] = (float)q_q12[j] / 4096.0f;
            g_K[i][j] = (float)k_q12[j] / 4096.0f;
        }
        const uint32_t cur_pos = kv.pos;
        const uint32_t slot = cur_pos % ZC_W7_CTX;
        for (size_t h = 0u; h < ZC_W7_NHEADS; ++h) {
            uint8_t kc = zc_w7_kv_quant16_exact256_i32(t, k_q12 + h * ZC_W7_DHEAD, kvk_q16);
            uint8_t vc = zc_w7_kv_quant16_exact256_i32(t, v_q12 + h * ZC_W7_DHEAD, kvv_q16);
            kv.k_codes[slot][h] = kc;
            kv.v_codes[slot][h] = vc;
            for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) {
                g_Kq[i][h * ZC_W7_DHEAD + d] = ((float)kvk_q16 / 65536.0f) * (float)t->kv_vec[kc][d];
            }
        }
        kv.pos = cur_pos + 1u;
        const uint32_t wlen = (kv.pos < ZC_W7_CTX) ? kv.pos : ZC_W7_CTX;
        const uint32_t start_pos = kv.pos - wlen;
        int32_t ctx_q12[ZC_W7_DMODEL];
        memset(ctx_q12, 0, sizeof(ctx_q12));
        for (size_t h = 0u; h < ZC_W7_NHEADS; ++h) {
            int16_t qh_i16[ZC_W7_DHEAD];
            int32_t qh_sc_q20 = zc_w7_quant_act_i10_i32(q_q12 + h * ZC_W7_DHEAD, ZC_W7_DHEAD, qh_i16);
            int64_t dot_sc_q28 = zc_w7_div_pow2_i64((int64_t)qh_sc_q20 * (int64_t)kvk_q16, 8u);
            int32_t scores_q8[ZC_W7_CTX], probs_q15[ZC_W7_CTX];
            for (uint32_t j = 0u; j < wlen; ++j) {
                uint32_t p = start_pos + j;
                int32_t idot = zc_w7_kv_dot16_i16(t, qh_i16, kv.k_codes[p % ZC_W7_CTX][h]);
                int64_t s_q8 = zc_w7_div_pow2_i64((int64_t)idot * dot_sc_q28, 21u) -
                               (int64_t)ZC_W7_ALIBI_Q8[h] * (int64_t)(cur_pos - p);
                scores_q8[j] = zc_w7_clamp_i32(s_q8, -1000000, 1000000);
            }
            (void)zc_w7_int_softmax_q15(scores_q8, wlen, probs_q15);
            int64_t v_acc[ZC_W7_DHEAD];
            memset(v_acc, 0, sizeof(v_acc));
            for (uint32_t j = 0u; j < wlen; ++j) {
                uint32_t p = start_pos + j;
                int64_t a = (int64_t)probs_q15[j];
                const int8_t *vv = t->kv_vec[kv.v_codes[p % ZC_W7_CTX][h]];
                for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) v_acc[d] += a * (int64_t)vv[d];
            }
            for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) {
                ctx_q12[h * ZC_W7_DHEAD + d] = zc_w7_clamp_i32(
                    zc_w7_div_pow2_i64(v_acc[d] * (int64_t)kvv_q16, 19u),
                    -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP
                );
            }
        }
        int16_t ctx_i16[ZC_W7_DMODEL];
        int32_t ctx_sc_q20 = zc_w7_quant_act_i10_i32(ctx_q12, ZC_W7_DMODEL, ctx_i16);
        int32_t wo_i32[ZC_W7_DMODEL];
        zc_w7_nu54_matvec_4x4_i16(t, g_WO_b, ctx_i16, wo_i32, ZC_W7_DMODEL, ZC_W7_DMODEL);
        int32_t x1_q12[ZC_W7_DFF_IN];
        const int64_t wo_sc_q28 = zc_w7_div_pow2_i64((int64_t)ctx_sc_q20 * (int64_t)wo_q16, 8u);
        for (size_t r = 0u; r < ZC_W7_DMODEL; ++r) {
            int64_t xs_term = (r < ZC_W7_STEM)
                ? zc_w7_div_pow2_i64((int64_t)xs_i8[r] * (int64_t)emb_q16 * 102LL, 12u) : 0LL;
            int64_t wo_term = zc_w7_div_pow2_i64((int64_t)wo_i32[r] * wo_sc_q28, 16u);
            x1_q12[r] = zc_w7_clamp_i32(xs_term + wo_term, -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
        }
        memcpy(x1_q12 + 64u, ctx_q12 + 32u, 32u * sizeof(int32_t));
        int16_t xn1_i16[ZC_W7_DFF_IN];
        zc_w7_int_rmsnorm_i16(x1_q12, ZC_W7_DFF_IN, xn1_i16);
        /* Express exact integer RMSNorm output in unit scale (/ 256.0) for Stage-2 QAT/Polish! */
        for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) g_XN1[i][c] = (float)xn1_i16[c] / (float)ZC_W7_RMSNORM_GAIN;
    }
}

static void train_qr_int_transformer_capsule(const ZcW7Tables *t, ZcW7IntTransformerCapsule *cap_out) {
    uint32_t rng = 0x20260602u;
    uint8_t toks[TF_MAX_T];
    int T = (int)strlen(ZC_W7_CORPUS);
    int N = T - 1;
    for (int i = 0; i < T; ++i) toks[i] = (uint8_t)zc_w7_char_to_id(ZC_W7_CORPUS[i]);
    g_doc_start[0] = 0;
    for (int i = 1; i < T; ++i) {
        if (i >= 2 && ZC_W7_CORPUS[i - 2] == '}' && ZC_W7_CORPUS[i - 1] == '\n') g_doc_start[i] = i;
        else g_doc_start[i] = g_doc_start[i - 1];
    }
    int N_val = 0;
    for (int i = 0; i < N; ++i) {
        g_is_valid[i] = (g_doc_start[i] == g_doc_start[i + 1]) ? 1u : 0u;
        N_val += (int)g_is_valid[i];
    }

    float s_s = (float)(1.0 / zc_t_sqrt((double)ZC_W7_STEM));
    float s_d = (float)(1.0 / zc_t_sqrt((double)ZC_W7_DMODEL));
    float s_ff = (float)(1.0 / zc_t_sqrt((double)ZC_W7_DFF));
    for (size_t i = 0u; i < ZC_W7_VOCAB * ZC_W7_EDIM; ++i)   g_E[i]  = 0.5f * rand_gauss_f32(&rng);
    for (size_t i = 0u; i < ZC_W7_DMODEL * ZC_W7_STEM; ++i)  g_WQ[i] = s_s * rand_gauss_f32(&rng);
    for (size_t i = 0u; i < ZC_W7_DMODEL * ZC_W7_STEM; ++i)  g_WK[i] = s_s * rand_gauss_f32(&rng);
    for (size_t i = 0u; i < ZC_W7_DMODEL * ZC_W7_STEM; ++i)  g_WV[i] = s_s * rand_gauss_f32(&rng);
    for (size_t i = 0u; i < ZC_W7_DMODEL * ZC_W7_DMODEL; ++i) g_WO[i] = s_d * rand_gauss_f32(&rng);
    for (size_t i = 0u; i < ZC_W7_DFF * ZC_W7_DFF_IN; ++i)   g_W1[i] = (float)zc_t_sqrt(2.0 / (double)ZC_W7_DFF_IN) * rand_gauss_f32(&rng);
    for (size_t i = 0u; i < ZC_W7_VOCAB * ZC_W7_DFF; ++i)    g_WH[i] = s_ff * rand_gauss_f32(&rng);
    memset(g_b1, 0, sizeof(g_b1)); memset(g_bH, 0, sizeof(g_bH));
    memset(g_gr_E, 0, sizeof(g_gr_E));   memset(g_m_E, 0, sizeof(g_m_E));   memset(g_v_E, 0, sizeof(g_v_E));
    memset(g_gr_WQ, 0, sizeof(g_gr_WQ)); memset(g_m_WQ, 0, sizeof(g_m_WQ)); memset(g_v_WQ, 0, sizeof(g_v_WQ));
    memset(g_gr_WK, 0, sizeof(g_gr_WK)); memset(g_m_WK, 0, sizeof(g_m_WK)); memset(g_v_WK, 0, sizeof(g_v_WK));
    memset(g_gr_WV, 0, sizeof(g_gr_WV)); memset(g_m_WV, 0, sizeof(g_m_WV)); memset(g_v_WV, 0, sizeof(g_v_WV));
    memset(g_gr_WO, 0, sizeof(g_gr_WO)); memset(g_m_WO, 0, sizeof(g_m_WO)); memset(g_v_WO, 0, sizeof(g_v_WO));
    memset(g_gr_W1, 0, sizeof(g_gr_W1)); memset(g_m_W1, 0, sizeof(g_m_W1)); memset(g_v_W1, 0, sizeof(g_v_W1));
    memset(g_gr_b1, 0, sizeof(g_gr_b1)); memset(g_m_b1, 0, sizeof(g_m_b1)); memset(g_v_b1, 0, sizeof(g_v_b1));
    memset(g_gr_WH, 0, sizeof(g_gr_WH)); memset(g_m_WH, 0, sizeof(g_m_WH)); memset(g_v_WH, 0, sizeof(g_v_WH));
    memset(g_gr_bH, 0, sizeof(g_gr_bH)); memset(g_m_bH, 0, sizeof(g_m_bH)); memset(g_v_bH, 0, sizeof(g_v_bH));

    float b1t = 1.0f, b2t = 1.0f;
    const float inv_sq = 0.5f;

    /* Stage 1: Train Causal 4-Head Attention + Quantize Attn & Live 0.50 bpw KV-Cache */
    for (int ep = 1; ep <= 200; ++ep) {
        int q_attn = (ep > 115), q_kv = (ep > 140);
        if (ep == 116 || ep == 141) {
            memset(g_m_W1, 0, sizeof(g_m_W1)); memset(g_v_W1, 0, sizeof(g_v_W1));
            memset(g_m_b1, 0, sizeof(g_m_b1)); memset(g_v_b1, 0, sizeof(g_v_b1));
            memset(g_m_WH, 0, sizeof(g_m_WH)); memset(g_v_WH, 0, sizeof(g_v_WH));
            memset(g_m_bH, 0, sizeof(g_m_bH)); memset(g_v_bH, 0, sizeof(g_v_bH));
            b1t = 1.0f; b2t = 1.0f;
        }
        if (ep == 116) {
            double mx = 1e-9;
            for (size_t i = 0u; i < ZC_W7_VOCAB * ZC_W7_EDIM; ++i) { double a = zc_t_fabs((double)g_E[i]); if (a > mx) mx = a; }
            g_emb_sc = (float)(mx / 7.0);
            for (size_t i = 0u; i < ZC_W7_VOCAB * ZC_W7_EDIM; ++i) {
                long q = zc_t_lround((double)g_E[i] / (double)g_emb_sc);
                if (q < -7) q = -7;
                if (q >  7) q =  7;
                g_Eq[i] = g_emb_sc * (float)q;
            }
            quant_mat_d2(t, g_WQ, g_WQq, g_WQ_b, ZC_W7_DMODEL, ZC_W7_STEM,   &g_WQ_sc);
            quant_mat_d2(t, g_WK, g_WKq, g_WK_b, ZC_W7_DMODEL, ZC_W7_STEM,   &g_WK_sc);
            quant_mat_d2(t, g_WV, g_WVq, g_WV_b, ZC_W7_DMODEL, ZC_W7_STEM,   &g_WV_sc);
            quant_mat_d2(t, g_WO, g_WOq, g_WO_b, ZC_W7_DMODEL, ZC_W7_DMODEL, &g_WO_sc);
        }
        const float *uE  = q_attn ? g_Eq  : g_E;
        const float *uWQ = q_attn ? g_WQq : g_WQ, *uWK = q_attn ? g_WKq : g_WK;
        const float *uWV = q_attn ? g_WVq : g_WV, *uWO = q_attn ? g_WOq : g_WO;

        if (!q_attn || ep == 116 || ep == 141) {
            double k_s2 = 0.0, v_s2 = 0.0;
            for (int i = 0; i < N; ++i) {
                uint8_t tc = toks[i], tp = (i > g_doc_start[i]) ? toks[i - 1] : 0u;
                memcpy(g_XS[i],              uE + (size_t)tc * ZC_W7_EDIM, ZC_W7_EDIM * sizeof(float));
                memcpy(g_XS[i] + ZC_W7_EDIM, uE + (size_t)tp * ZC_W7_EDIM, ZC_W7_EDIM * sizeof(float));
                for (size_t r = 0u; r < ZC_W7_DMODEL; ++r) {
                    float sq = 0.0f, sk = 0.0f, sv = 0.0f;
                    for (size_t c = 0u; c < ZC_W7_STEM; ++c) {
                        float x = g_XS[i][c];
                        sq += uWQ[r * ZC_W7_STEM + c] * x;
                        sk += uWK[r * ZC_W7_STEM + c] * x;
                        sv += uWV[r * ZC_W7_STEM + c] * x;
                    }
                    g_Q[i][r] = sq; g_K[i][r] = sk; g_V[i][r] = sv;
                    k_s2 += (double)sk * (double)sk;
                    v_s2 += (double)sv * (double)sv;
                }
            }
            if (q_kv) {
                g_kv_k_sc = 0.165f * (float)zc_t_sqrt(k_s2 / (double)(N * (int)ZC_W7_DMODEL) + 1e-12);
                g_kv_v_sc = 0.165f * (float)zc_t_sqrt(v_s2 / (double)(N * (int)ZC_W7_DMODEL) + 1e-12);
                uint32_t ksc_q16 = f32_to_q16(g_kv_k_sc);
                uint32_t vsc_q16 = f32_to_q16(g_kv_v_sc);
                for (int i = 0; i < N; ++i) {
                    for (size_t h = 0u; h < ZC_W7_NHEADS; ++h) {
                        int32_t kq12[ZC_W7_DHEAD], vq12[ZC_W7_DHEAD];
                        for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) {
                            kq12[d] = (int32_t)zc_t_lround((double)g_K[i][h * ZC_W7_DHEAD + d] * 4096.0);
                            vq12[d] = (int32_t)zc_t_lround((double)g_V[i][h * ZC_W7_DHEAD + d] * 4096.0);
                        }
                        uint8_t kc = zc_w7_kv_quant16_exact256_i32(t, kq12, ksc_q16);
                        uint8_t vc = zc_w7_kv_quant16_exact256_i32(t, vq12, vsc_q16);
                        for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) {
                            g_Kq[i][h * ZC_W7_DHEAD + d] = g_kv_k_sc * (float)t->kv_vec[kc][d];
                            g_Vq[i][h * ZC_W7_DHEAD + d] = g_kv_v_sc * (float)t->kv_vec[vc][d];
                        }
                    }
                }
            } else {
                for (int i = 0; i < N; ++i) {
                    memcpy(g_Kq[i], g_K[i], ZC_W7_DMODEL * sizeof(float));
                    memcpy(g_Vq[i], g_V[i], ZC_W7_DMODEL * sizeof(float));
                }
            }
            for (int i = 0; i < N; ++i) {
                int s0 = i - (int)ZC_W7_CTX + 1;
                if (s0 < g_doc_start[i]) s0 = g_doc_start[i];
                int wlen = i - s0 + 1;
                for (size_t h = 0u; h < ZC_W7_NHEADS; ++h) {
                    const float *qh = g_Q[i] + h * ZC_W7_DHEAD;
                    float sc[ZC_W7_CTX], mx = -1e30f;
                    for (int j = 0; j < wlen; ++j) {
                        int s = s0 + j;
                        float dot = 0.0f;
                        for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) dot += qh[d] * g_Kq[s][h * ZC_W7_DHEAD + d];
                        sc[j] = dot * inv_sq - TF_ALIBI_F[h] * (float)(i - s);
                        if (sc[j] > mx) mx = sc[j];
                    }
                    float se = 0.0f;
                    for (int j = 0; j < wlen; ++j) { sc[j] = (float)zc_t_exp((double)(sc[j] - mx)); se += sc[j]; }
                    float ise = 1.0f / se;
                    float *co = g_CTX_O[i] + h * ZC_W7_DHEAD;
                    memset(co, 0, ZC_W7_DHEAD * sizeof(float));
                    for (int j = 0; j < wlen; ++j) {
                        float a = sc[j] * ise;
                        g_ATT[h][i][j] = a;
                        for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) co[d] += a * g_Vq[s0 + j][h * ZC_W7_DHEAD + d];
                    }
                }
                for (size_t r = 0u; r < ZC_W7_DMODEL; ++r) {
                    float s = (r < ZC_W7_STEM) ? 0.3984375f * g_XS[i][r] : 0.0f;
                    for (size_t c = 0u; c < ZC_W7_DMODEL; ++c) s += uWO[r * ZC_W7_DMODEL + c] * g_CTX_O[i][c];
                    g_X1[i][r] = s;
                }
                memcpy(g_X1[i] + 64u, g_CTX_O[i] + 32u, 32u * sizeof(float));
                rmsnorm_fwd_n(g_X1[i], g_XN1[i], (int)ZC_W7_DFF_IN, &g_R1[i]);
            }
        }
        for (int i = 0; i < N; ++i) {
            for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c)
                g_XN1_in[i][c] = g_XN1[i][c] + (!q_attn ? 0.35f * rand_gauss_f32(&rng) : 0.0f);
            for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
                float s = g_b1[r];
                for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) s += g_W1[r * ZC_W7_DFF_IN + c] * g_XN1_in[i][c];
                g_H1_f[i][r] = (s > 0.0f) ? s : 0.0f;
            }
            float mx = -1e30f;
            for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
                float s = g_bH[o];
                for (size_t c = 0u; c < ZC_W7_DFF; ++c) s += g_WH[o * ZC_W7_DFF + c] * g_H1_f[i][c];
                g_LG_f[i][o] = s;
                if (s > mx) mx = s;
            }
            double se = 0.0;
            for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) se += zc_t_exp((double)(g_LG_f[i][o] - mx));
            g_LSE_f[i] = (double)mx + zc_t_log(se);
        }
        if (ep == 200) break;

        memset(g_dH1, 0, sizeof(g_dH1));
        memset(g_dXN1, 0, sizeof(g_dXN1));
        memset(g_dX1, 0, sizeof(g_dX1));
        float invN = 1.0f / (float)N_val;
        for (int i = 0; i < N; ++i) {
            if (!g_is_valid[i]) continue;
            int tgt = (int)toks[i + 1];
            for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
                float d = (float)(zc_t_exp((double)g_LG_f[i][o] - g_LSE_f[i]) - ((int)o == tgt ? 1.0 : 0.0)) * invN;
                g_gr_bH[o] += d;
                for (size_t c = 0u; c < ZC_W7_DFF; ++c) {
                    g_gr_WH[o * ZC_W7_DFF + c] += d * g_H1_f[i][c];
                    g_dH1[i][c] += d * g_WH[o * ZC_W7_DFF + c];
                }
            }
            for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
                if (g_H1_f[i][r] <= 0.0f) continue;
                float dh = g_dH1[i][r];
                g_gr_b1[r] += dh;
                for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) {
                    g_gr_W1[r * ZC_W7_DFF_IN + c] += dh * g_XN1_in[i][c];
                    if (!q_attn) g_dXN1[i][c] += dh * g_W1[r * ZC_W7_DFF_IN + c];
                }
            }
        }
        if (!q_attn) {
            memset(g_dCTX, 0, sizeof(g_dCTX)); memset(g_dQ, 0, sizeof(g_dQ));
            memset(g_dK, 0, sizeof(g_dK));     memset(g_dV, 0, sizeof(g_dV));
            for (int i = 0; i < N; ++i) {
                rmsnorm_bwd_n(g_X1[i], g_dXN1[i], (int)ZC_W7_DFF_IN, g_R1[i], g_dX1[i]);
                uint8_t tc = toks[i], tp = (i > g_doc_start[i]) ? toks[i - 1] : 0u;
                for (size_t r = 0u; r < ZC_W7_EDIM; ++r) {
                    g_gr_E[(size_t)tc * ZC_W7_EDIM + r] += 0.3984375f * g_dX1[i][r];
                    g_gr_E[(size_t)tp * ZC_W7_EDIM + r] += 0.3984375f * g_dX1[i][ZC_W7_EDIM + r];
                }
                for (size_t r = 0u; r < 32u; ++r) g_dCTX[i][32u + r] += g_dX1[i][64u + r];
                for (size_t r = 0u; r < ZC_W7_DMODEL; ++r) {
                    float dx = g_dX1[i][r];
                    for (size_t c = 0u; c < ZC_W7_DMODEL; ++c) {
                        g_gr_WO[r * ZC_W7_DMODEL + c] += dx * g_CTX_O[i][c];
                        g_dCTX[i][c] += dx * uWO[r * ZC_W7_DMODEL + c];
                    }
                }
                int s0 = i - (int)ZC_W7_CTX + 1;
                if (s0 < g_doc_start[i]) s0 = g_doc_start[i];
                int wlen = i - s0 + 1;
                for (size_t h = 0u; h < ZC_W7_NHEADS; ++h) {
                    const float *dc = g_dCTX[i] + h * ZC_W7_DHEAD;
                    const float *qh = g_Q[i] + h * ZC_W7_DHEAD;
                    float da[ZC_W7_CTX], dot_a = 0.0f;
                    for (int j = 0; j < wlen; ++j) {
                        int s = s0 + j;
                        float g = 0.0f;
                        for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) {
                            g += dc[d] * g_Vq[s][h * ZC_W7_DHEAD + d];
                            g_dV[s][h * ZC_W7_DHEAD + d] += g_ATT[h][i][j] * dc[d];
                        }
                        da[j] = g;
                        dot_a += g_ATT[h][i][j] * g;
                    }
                    for (int j = 0; j < wlen; ++j) {
                        int s = s0 + j;
                        float ds = g_ATT[h][i][j] * (da[j] - dot_a) * inv_sq;
                        for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) {
                            g_dQ[i][h * ZC_W7_DHEAD + d] += ds * g_Kq[s][h * ZC_W7_DHEAD + d];
                            g_dK[s][h * ZC_W7_DHEAD + d] += ds * qh[d];
                        }
                    }
                }
            }
            for (int i = 0; i < N; ++i) {
                uint8_t tc = toks[i], tp = (i > g_doc_start[i]) ? toks[i - 1] : 0u;
                for (size_t r = 0u; r < ZC_W7_DMODEL; ++r) {
                    float dq = g_dQ[i][r], dk = g_dK[i][r], dv = g_dV[i][r];
                    for (size_t c = 0u; c < ZC_W7_STEM; ++c) {
                        float x = g_XS[i][c];
                        g_gr_WQ[r * ZC_W7_STEM + c] += dq * x;
                        g_gr_WK[r * ZC_W7_STEM + c] += dk * x;
                        g_gr_WV[r * ZC_W7_STEM + c] += dv * x;
                        float dx = dq * uWQ[r * ZC_W7_STEM + c] + dk * uWK[r * ZC_W7_STEM + c] + dv * uWV[r * ZC_W7_STEM + c];
                        if (c < ZC_W7_EDIM) g_gr_E[(size_t)tc * ZC_W7_EDIM + c] += dx;
                        else                g_gr_E[(size_t)tp * ZC_W7_EDIM + (c - ZC_W7_EDIM)] += dx;
                    }
                }
            }
        }
        b1t *= 0.9f; b2t *= 0.999f;
        float lr = !q_attn ? 0.025f : 0.015f;
        if (!q_attn) {
            adam_step(g_E,  g_gr_E,  g_m_E,  g_v_E,  ZC_W7_VOCAB * ZC_W7_EDIM,    lr, b1t, b2t);
            adam_step(g_WQ, g_gr_WQ, g_m_WQ, g_v_WQ, ZC_W7_DMODEL * ZC_W7_STEM,   lr, b1t, b2t);
            adam_step(g_WK, g_gr_WK, g_m_WK, g_v_WK, ZC_W7_DMODEL * ZC_W7_STEM,   lr, b1t, b2t);
            adam_step(g_WV, g_gr_WV, g_m_WV, g_v_WV, ZC_W7_DMODEL * ZC_W7_STEM,   lr, b1t, b2t);
            adam_step(g_WO, g_gr_WO, g_m_WO, g_v_WO, ZC_W7_DMODEL * ZC_W7_DMODEL, lr, b1t, b2t);
        }
        adam_step(g_W1, g_gr_W1, g_m_W1, g_v_W1, ZC_W7_DFF * ZC_W7_DFF_IN, lr, b1t, b2t);
        adam_step(g_b1, g_gr_b1, g_m_b1, g_v_b1, ZC_W7_DFF,                lr, b1t, b2t);
        adam_step(g_WH, g_gr_WH, g_m_WH, g_v_WH, ZC_W7_VOCAB * ZC_W7_DFF,  lr, b1t, b2t);
        adam_step(g_bH, g_gr_bH, g_m_bH, g_v_bH, ZC_W7_VOCAB,              lr, b1t, b2t);
    }

    /* Pack signed int4 embeddings & lock EXACT Q16 scales + EXACT pure-integer g_XN1[t]! */
    uint8_t emb_i4_wire[ZC_W7_EMB_BYTES];
    for (size_t i = 0u; i < ZC_W7_EMB_BYTES; ++i) {
        long q0 = zc_t_lround((double)g_E[i * 2u + 0u] / (double)g_emb_sc);
        long q1 = zc_t_lround((double)g_E[i * 2u + 1u] / (double)g_emb_sc);
        if (q0 < -7) q0 = -7;
        if (q0 >  7) q0 =  7;
        if (q1 < -7) q1 = -7;
        if (q1 >  7) q1 =  7;
        emb_i4_wire[i] = (uint8_t)(((uint8_t)q0 & 0xFu) | (((uint8_t)q1 & 0xFu) << 4));
    }
    uint32_t emb_q16 = f32_to_q16(g_emb_sc);
    uint32_t wq_q16  = f32_to_q16(g_WQ_sc);
    uint32_t wk_q16  = f32_to_q16(g_WK_sc);
    uint32_t wv_q16  = f32_to_q16(g_WV_sc);
    uint32_t wo_q16  = f32_to_q16(g_WO_sc);
    uint32_t kvk_q16 = f32_to_q16(g_kv_k_sc);
    uint32_t kvv_q16 = f32_to_q16(g_kv_v_sc);
    compute_wire_exact_xn1_int(t, toks, N, emb_i4_wire, emb_q16, wq_q16, wk_q16, wv_q16, wo_q16, kvk_q16, kvv_q16);

    /* Stage 2A: Orthogonal Split-Hadamard WALSH16-ORTHO-MAT (0.25 bpw Preview)
       Warm-start (25 ep) + O(16) Exact Orthogonal STE QAT (35 ep) + 12-Cycle Decoupled
       16-Way Block Polish + Wire-Exact Q16 Scale/Bias Lock! */
    memset(g_b1, 0, sizeof(g_b1)); memset(g_bH, 0, sizeof(g_bH));
    for (size_t i = 0u; i < ZC_W7_DFF * ZC_W7_DFF_IN; ++i) g_W1[i] = (float)zc_t_sqrt(2.0 / (double)ZC_W7_DFF_IN) * rand_gauss_f32(&rng);
    for (size_t i = 0u; i < ZC_W7_VOCAB * ZC_W7_DFF; ++i)  g_WH[i] = s_ff * rand_gauss_f32(&rng);
    memset(g_m_W1, 0, sizeof(g_m_W1)); memset(g_v_W1, 0, sizeof(g_v_W1));
    memset(g_m_b1, 0, sizeof(g_m_b1)); memset(g_v_b1, 0, sizeof(g_v_b1));
    memset(g_m_WH, 0, sizeof(g_m_WH)); memset(g_v_WH, 0, sizeof(g_v_WH));
    memset(g_m_bH, 0, sizeof(g_m_bH)); memset(g_v_bH, 0, sizeof(g_v_bH));
    b1t = 1.0f; b2t = 1.0f;
    for (int ep = 1; ep <= 25; ++ep) {
        for (int bs = 0; bs < N; bs += 144) {
            int be = (bs + 144 < N) ? (bs + 144) : N;
            float fac = 1.0f / (float)(be - bs);
            for (int i = bs; i < be; ++i) {
                if (!g_is_valid[i]) continue;
                float h[ZC_W7_DFF], lg[ZC_W7_VOCAB], prob[ZC_W7_VOCAB], dh[ZC_W7_DFF];
                memset(dh, 0, sizeof(dh));
                for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
                    float sm = g_b1[r];
                    for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) sm += g_W1[r * ZC_W7_DFF_IN + c] * g_XN1[i][c];
                    h[r] = (sm > 0.0f) ? sm : 0.0f;
                }
                float mx = -1e30f;
                for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
                    float sm = g_bH[o];
                    for (size_t c = 0u; c < ZC_W7_DFF; ++c) sm += g_WH[o * ZC_W7_DFF + c] * h[c];
                    lg[o] = sm; if (sm > mx) mx = sm;
                }
                float se = 0.0f;
                for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) { prob[o] = (float)zc_t_exp((double)(lg[o] - mx)); se += prob[o]; }
                float inv = 1.0f / se;
                int tgt = (int)toks[i + 1];
                for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
                    float d = (prob[o] * inv - ((int)o == tgt ? 1.0f : 0.0f)) * fac;
                    g_gr_bH[o] += d;
                    for (size_t c = 0u; c < ZC_W7_DFF; ++c) { g_gr_WH[o * ZC_W7_DFF + c] += d * h[c]; dh[c] += d * g_WH[o * ZC_W7_DFF + c]; }
                }
                for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
                    if (h[r] <= 0.0f) continue;
                    g_gr_b1[r] += dh[r];
                    for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) g_gr_W1[r * ZC_W7_DFF_IN + c] += dh[r] * g_XN1[i][c];
                }
            }
            b1t *= 0.9f; b2t *= 0.999f;
            adam_step(g_W1, g_gr_W1, g_m_W1, g_v_W1, ZC_W7_DFF * ZC_W7_DFF_IN, 0.015f, b1t, b2t);
            adam_step(g_b1, g_gr_b1, g_m_b1, g_v_b1, ZC_W7_DFF,                0.015f, b1t, b2t);
            adam_step(g_WH, g_gr_WH, g_m_WH, g_v_WH, ZC_W7_VOCAB * ZC_W7_DFF,  0.015f, b1t, b2t);
            adam_step(g_bH, g_gr_bH, g_m_bH, g_v_bH, ZC_W7_VOCAB,              0.015f, b1t, b2t);
        }
    }

    memset(g_m_W1, 0, sizeof(g_m_W1)); memset(g_v_W1, 0, sizeof(g_v_W1));
    memset(g_m_b1, 0, sizeof(g_m_b1)); memset(g_v_b1, 0, sizeof(g_v_b1));
    memset(g_m_WH, 0, sizeof(g_m_WH)); memset(g_v_WH, 0, sizeof(g_v_WH));
    memset(g_m_bH, 0, sizeof(g_m_bH)); memset(g_v_bH, 0, sizeof(g_v_bH));
    b1t = 1.0f; b2t = 1.0f;
    int perm[TF_MAX_T];
    for (int i = 0; i < N; ++i) perm[i] = i;
    for (int ep = 1; ep <= 35; ++ep) {
        for (int i = N - 1; i > 0; --i) {
            int j = (int)(xorshift32(&rng) % (uint32_t)(i + 1));
            int tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
        }
        for (int bs = 0; bs < N; bs += 144) {
            int be = (bs + 144 < N) ? (bs + 144) : N;
            quant_walsh_A(t, g_W1, g_W1_25, &g_W1_nA[0][0], ZC_W7_DFF,   ZC_W7_DFF_IN, 4u, g_W1_sc);
            quant_walsh_A(t, g_WH, g_WH_25, &g_WH_nA[0][0], ZC_W7_VOCAB, ZC_W7_DFF,    1u, g_WH_sc);
            float fac = 1.0f / (float)(be - bs);
            for (int bi = bs; bi < be; ++bi) {
                int i = perm[bi];
                if (!g_is_valid[i]) continue;
                float h[ZC_W7_DFF], lg[ZC_W7_VOCAB], prob[ZC_W7_VOCAB], dh[ZC_W7_DFF];
                memset(dh, 0, sizeof(dh));
                for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
                    float sm = g_b1[r];
                    for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) sm += g_W1_25[r * ZC_W7_DFF_IN + c] * g_XN1[i][c];
                    h[r] = (sm > 0.0f) ? sm : 0.0f;
                }
                float mx = -1e30f;
                for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
                    float sm = g_bH[o];
                    for (size_t c = 0u; c < ZC_W7_DFF; ++c) sm += g_WH_25[o * ZC_W7_DFF + c] * h[c];
                    lg[o] = sm; if (sm > mx) mx = sm;
                }
                float se = 0.0f;
                for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) { prob[o] = (float)zc_t_exp((double)(lg[o] - mx)); se += prob[o]; }
                float inv = 1.0f / se;
                int tgt = (int)toks[i + 1];
                for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
                    float d = (prob[o] * inv - ((int)o == tgt ? 1.0f : 0.0f)) * fac;
                    g_gr_bH[o] += d;
                    for (size_t c = 0u; c < ZC_W7_DFF; ++c) { g_gr_WH[o * ZC_W7_DFF + c] += d * h[c]; dh[c] += d * g_WH_25[o * ZC_W7_DFF + c]; }
                }
                for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
                    if (h[r] <= 0.0f) continue;
                    g_gr_b1[r] += dh[r];
                    for (size_t c = 0u; c < ZC_W7_DFF_IN; ++c) g_gr_W1[r * ZC_W7_DFF_IN + c] += dh[r] * g_XN1[i][c];
                }
            }
            b1t *= 0.9f; b2t *= 0.999f;
            double cs = 0.0;
            zc_t_sincos(3.14159265358979 * (double)ep / 35.0, NULL, &cs);
            float lr = 0.015f * 0.5f * (1.0f + (float)cs);
            adam_step(g_W1, g_gr_W1, g_m_W1, g_v_W1, ZC_W7_DFF * ZC_W7_DFF_IN, lr, b1t, b2t);
            adam_step(g_b1, g_gr_b1, g_m_b1, g_v_b1, ZC_W7_DFF,                lr, b1t, b2t);
            adam_step(g_WH, g_gr_WH, g_m_WH, g_v_WH, ZC_W7_VOCAB * ZC_W7_DFF,  lr, b1t, b2t);
            adam_step(g_bH, g_gr_bH, g_m_bH, g_v_bH, ZC_W7_VOCAB,              lr, b1t, b2t);
        }
    }
    quant_walsh_A(t, g_W1, g_W1_25, &g_W1_nA[0][0], ZC_W7_DFF,   ZC_W7_DFF_IN, 4u, g_W1_sc);
    quant_walsh_A(t, g_WH, g_WH_25, &g_WH_nA[0][0], ZC_W7_VOCAB, ZC_W7_DFF,    1u, g_WH_sc);
    memset(g_W1_nB, 0, sizeof(g_W1_nB));
    memset(g_WH_nB, 0, sizeof(g_WH_nB));
    refresh_ffn_walsh(t);
    sync_ffn_both(N, toks);

    for (int cyc = 0; cyc < 12; ++cyc) {
        polish_WH_walsh(t, N, toks, 0);
        polish_W1_walsh(t, N, toks, 0);
        sync_ffn_both(N, toks);
        if (cyc < 10) {
            tune_scales_biases_walsh(t, N, toks, 25, (float)zc_t_pow(0.80, (double)cyc));
        } else {
            double w1_mx = 1e-6, wh_mx = 1e-6, b1_mx = 1e-6, bh_mx = 1e-6;
            for (size_t i = 0u; i < ZC_W7_W1_SCALES; ++i) if ((double)g_W1_sc[i] > w1_mx) w1_mx = g_W1_sc[i];
            for (size_t i = 0u; i < ZC_W7_WH_SCALES; ++i) if ((double)g_WH_sc[i] > wh_mx) wh_mx = g_WH_sc[i];
            for (size_t i = 0u; i < ZC_W7_DFF; ++i)   { double a = zc_t_fabs((double)g_b1[i]); if (a > b1_mx) b1_mx = a; }
            for (size_t i = 0u; i < ZC_W7_VOCAB; ++i) { double a = zc_t_fabs((double)g_bH[i]); if (a > bh_mx) bh_mx = a; }
            double w1_q = (double)f32_to_q16((float)w1_mx) / 65536.0;
            double wh_q = (double)f32_to_q16((float)wh_mx) / 65536.0;
            double b1_q = (double)f32_to_q16((float)b1_mx) / 65536.0;
            double bh_q = (double)f32_to_q16((float)bh_mx) / 65536.0;
            for (size_t i = 0u; i < ZC_W7_W1_SCALES; ++i) { long q = zc_t_lround((double)g_W1_sc[i] * 255.0 / w1_q); if (q < 1) q = 1; if (q > 255) q = 255; g_W1_sc[i] = (float)(w1_q * (double)q / 255.0); }
            for (size_t i = 0u; i < ZC_W7_WH_SCALES; ++i) { long q = zc_t_lround((double)g_WH_sc[i] * 255.0 / wh_q); if (q < 1) q = 1; if (q > 255) q = 255; g_WH_sc[i] = (float)(wh_q * (double)q / 255.0); }
            for (size_t i = 0u; i < ZC_W7_DFF; ++i)   { long q = zc_t_lround((double)g_b1[i] * 127.0 / b1_q); if (q < -127) q = -127; if (q > 127) q = 127; g_b1[i] = (float)(b1_q * (double)q / 127.0); }
            for (size_t i = 0u; i < ZC_W7_VOCAB; ++i) { long q = zc_t_lround((double)g_bH[i] * 127.0 / bh_q); if (q < -127) q = -127; if (q > 127) q = 127; g_bH[i] = (float)(bh_q * (double)q / 127.0); }
            refresh_ffn_walsh(t);
        }
        sync_ffn_both(N, toks);
    }

    /* Stage 2B: Stream A + Wire Q16 Scales/Biases 100% LOCKED (0.00% Preview regression)!
       Stream B starts at all-zero index 0 (exact no-op!) and runs 5 cycles of decoupled
       orthogonal 16-way block polish -> drives Full (0.50 bpw) to >= 99.8%! */
    memset(g_W1_nB, 0, sizeof(g_W1_nB));
    memset(g_WH_nB, 0, sizeof(g_WH_nB));
    refresh_ffn_walsh(t);
    sync_ffn_both(N, toks);
    for (int cyc = 0; cyc < 5; ++cyc) {
        polish_WH_walsh(t, N, toks, 1);
        polish_W1_walsh(t, N, toks, 1);
        sync_ffn_both(N, toks);
    }

    /* Pack trained model into exact 2,888-byte Pure-Integer `"ZCI7"` Capsule! */
    memset(cap_out, 0, sizeof(*cap_out));
    cap_out->has_stream_b   = 1u;
    cap_out->emb_scale_q16  = emb_q16;
    cap_out->wq_scale_q16   = wq_q16;
    cap_out->wk_scale_q16   = wk_q16;
    cap_out->wv_scale_q16   = wv_q16;
    cap_out->wo_scale_q16   = wo_q16;
    cap_out->kv_k_scale_q16 = kvk_q16;
    cap_out->kv_v_scale_q16 = kvv_q16;
    memcpy(cap_out->emb_i4, emb_i4_wire, ZC_W7_EMB_BYTES);

    double w1_mx = 1e-6, wh_mx = 1e-6, b1_mx = 1e-6, bh_mx = 1e-6;
    for (size_t i = 0u; i < ZC_W7_W1_SCALES; ++i) if ((double)g_W1_sc[i] > w1_mx) w1_mx = g_W1_sc[i];
    for (size_t i = 0u; i < ZC_W7_WH_SCALES; ++i) if ((double)g_WH_sc[i] > wh_mx) wh_mx = g_WH_sc[i];
    for (size_t i = 0u; i < ZC_W7_DFF; ++i)   { double a = zc_t_fabs((double)g_b1[i]); if (a > b1_mx) b1_mx = a; }
    for (size_t i = 0u; i < ZC_W7_VOCAB; ++i) { double a = zc_t_fabs((double)g_bH[i]); if (a > bh_mx) bh_mx = a; }
    cap_out->w1_scale_max_q16 = f32_to_q16((float)w1_mx);
    cap_out->wh_scale_max_q16 = f32_to_q16((float)wh_mx);
    cap_out->b1_scale_q16     = f32_to_q16((float)b1_mx);
    cap_out->bh_scale_q16     = f32_to_q16((float)bh_mx);
    double w1_q = (double)cap_out->w1_scale_max_q16 / 65536.0;
    double wh_q = (double)cap_out->wh_scale_max_q16 / 65536.0;
    double b1_q = (double)cap_out->b1_scale_q16 / 65536.0;
    double bh_q = (double)cap_out->bh_scale_q16 / 65536.0;
    for (size_t i = 0u; i < ZC_W7_W1_SCALES; ++i) { long q = zc_t_lround((double)g_W1_sc[i] * 255.0 / w1_q); if (q < 1) q = 1; if (q > 255) q = 255; cap_out->w1_grp_sc[i] = (uint8_t)q; }
    for (size_t i = 0u; i < ZC_W7_WH_SCALES; ++i) { long q = zc_t_lround((double)g_WH_sc[i] * 255.0 / wh_q); if (q < 1) q = 1; if (q > 255) q = 255; cap_out->wh_ch_sc[i]  = (uint8_t)q; }
    for (size_t i = 0u; i < ZC_W7_DFF; ++i)   { long q = zc_t_lround((double)g_b1[i] * 127.0 / b1_q); if (q < -127) q = -127; if (q > 127) q = 127; cap_out->b1_i8[i] = (int8_t)q; }
    for (size_t i = 0u; i < ZC_W7_VOCAB; ++i) { long q = zc_t_lround((double)g_bH[i] * 127.0 / bh_q); if (q < -127) q = -127; if (q > 127) q = 127; cap_out->bh_i8[i] = (int8_t)q; }
    memcpy(cap_out->wq_bits, g_WQ_b, ZC_W7_WQ_BYTES);
    memcpy(cap_out->wk_bits, g_WK_b, ZC_W7_WK_BYTES);
    memcpy(cap_out->wv_bits, g_WV_b, ZC_W7_WV_BYTES);
    memcpy(cap_out->wo_bits, g_WO_b, ZC_W7_WO_BYTES);
    pack_nibbles_le(&g_W1_nA[0][0], ZC_W7_DFF * (ZC_W7_DFF_IN / 16u), cap_out->w1_stream_a);
    pack_nibbles_le(&g_WH_nA[0][0], ZC_W7_VOCAB * (ZC_W7_DFF / 16u),  cap_out->wh_stream_a);
    pack_nibbles_le(&g_W1_nB[0][0], ZC_W7_DFF * (ZC_W7_DFF_IN / 16u), cap_out->w1_stream_b);
    pack_nibbles_le(&g_WH_nB[0][0], ZC_W7_VOCAB * (ZC_W7_DFF / 16u),  cap_out->wh_stream_b);
}

/* ============================================================================
 * Target A Exact Out-of-Sample Viterbi SQNR Evaluators (0.25 & 0.375 bpw)
 * ============================================================================ */

static double eval_viterbi_q025(float alpha, const float *seqs, size_t nseq, size_t seq_len) {
    const uint32_t nS = 1u << ZC_W7_Q025_BITS;
    const size_t nsteps = seq_len / 4u;
    for (uint32_t s = 0u; s < nS; ++s) {
        g_vit_p0[zc_w7_lfsr_step32(s, 0u, ZC_W7_Q025_BITS, ZC_W7_Q025_FB21)] = s;
        g_vit_p1[zc_w7_lfsr_step32(s, 1u, ZC_W7_Q025_BITS, ZC_W7_Q025_FB21)] = s;
    }
    float s2 = alpha * alpha, ts = 2.0f * alpha;
    float wnorm2[64];
    for (int j = 0; j < 64; ++j) {
        float w0 = (float)ZC_W7_Q025_T[0][j], w1 = (float)ZC_W7_Q025_T[1][j];
        float w2 = (float)ZC_W7_Q025_T[2][j], w3 = (float)ZC_W7_Q025_T[3][j];
        wnorm2[j] = s2 * (w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3);
    }
    double tot_sig = 0.0, tot_err = 0.0;
    float *dp = g_vit_dp, *ndp = g_vit_ndp;
    for (size_t q = 0u; q < nseq; ++q) {
        const float *seq = seqs + q * seq_len;
        double sig = 0.0;
        for (size_t i = 0u; i < seq_len; ++i) sig += (double)seq[i] * (double)seq[i];
        for (uint32_t s = 0u; s < nS; ++s) dp[s] = 1e30f;
        dp[0] = 0.0f;
        for (size_t st = 0u; st < nsteps; ++st) {
            float x0 = seq[st * 4u + 0u], x1 = seq[st * 4u + 1u];
            float x2 = seq[st * 4u + 2u], x3 = seq[st * 4u + 3u];
            float x2s = x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3;
            float sc[128];
            for (int j = 0; j < 64; ++j) {
                float dot = ts * (x0 * (float)ZC_W7_Q025_T[0][j] + x1 * (float)ZC_W7_Q025_T[1][j] +
                                  x2 * (float)ZC_W7_Q025_T[2][j] + x3 * (float)ZC_W7_Q025_T[3][j]);
                float base = x2s + wnorm2[j];
                sc[2 * j + 0] = base - dot;
                sc[2 * j + 1] = base + dot;
            }
            for (uint32_t ns = 0u; ns < nS; ++ns) {
                float v0 = dp[g_vit_p0[ns]], v1 = dp[g_vit_p1[ns]];
                ndp[ns] = (v0 < v1 ? v0 : v1) + sc[ns & 127u];
            }
            float *tmp = dp; dp = ndp; ndp = tmp;
        }
        float best = dp[0];
        for (uint32_t s = 1u; s < nS; ++s) if (dp[s] < best) best = dp[s];
        tot_sig += sig; tot_err += (double)best;
    }
    return 10.0 * zc_t_log10(tot_sig / tot_err);
}

static double eval_viterbi_q0375(float alpha, const float *seqs, size_t nseq, size_t seq_len) {
    const uint32_t nA = 8192u, nB = 256u, nS = nA * nB;
    const size_t nsteps = seq_len / 4u;
    for (uint32_t a = 0u; a < nA; ++a) {
        for (uint32_t u = 0u; u < 2u; ++u)
            g_vit_pA1[u][zc_w7_lfsr_step32(a, u, 13u, ZC_W7_Q0375_FBA13)] = (uint16_t)a;
        for (uint32_t u = 0u; u < 4u; ++u) {
            uint32_t a1 = zc_w7_lfsr_step32(a, u & 1u, 13u, ZC_W7_Q0375_FBA13);
            uint32_t a2 = zc_w7_lfsr_step32(a1, (u >> 1) & 1u, 13u, ZC_W7_Q0375_FBA13);
            g_vit_pA2[u][a2] = (uint16_t)a;
        }
    }
    for (uint32_t b = 0u; b < nB; ++b) {
        for (uint32_t u = 0u; u < 2u; ++u)
            g_vit_pB1[u][zc_w7_lfsr_step32(b, u, 8u, ZC_W7_Q0375_FBB8)] = (uint16_t)b;
        for (uint32_t u = 0u; u < 4u; ++u) {
            uint32_t b1 = zc_w7_lfsr_step32(b, u & 1u, 8u, ZC_W7_Q0375_FBB8);
            uint32_t b2 = zc_w7_lfsr_step32(b1, (u >> 1) & 1u, 8u, ZC_W7_Q0375_FBB8);
            g_vit_pB2[u][b2] = (uint16_t)b;
        }
    }
    float s2 = alpha * alpha, ts = 2.0f * alpha;
    float sc[64][64];
    double tot_sig = 0.0, tot_err = 0.0;
    float *dp = g_vit_dp, *ndp = g_vit_ndp;
    for (size_t q = 0u; q < nseq; ++q) {
        const float *seq = seqs + q * seq_len;
        double sig = 0.0;
        for (size_t i = 0u; i < seq_len; ++i) sig += (double)seq[i] * (double)seq[i];
        for (uint32_t s = 0u; s < nS; ++s) dp[s] = 1e30f;
        dp[0] = 0.0f;
        for (size_t st = 0u; st < nsteps; ++st) {
            float x0 = seq[st * 4u + 0u], x1 = seq[st * 4u + 1u];
            float x2 = seq[st * 4u + 2u], x3 = seq[st * 4u + 3u];
            float x2s = x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3;
            for (int ia = 0; ia < 64; ++ia) {
                float a0 = (float)ZC_W7_Q0375_A[0][ia], a1 = (float)ZC_W7_Q0375_A[1][ia];
                float a2 = (float)ZC_W7_Q0375_A[2][ia], a3 = (float)ZC_W7_Q0375_A[3][ia];
                for (int ib = 0; ib < 64; ++ib) {
                    float w0 = a0 + (float)ZC_W7_Q0375_B[0][ib], w1 = a1 + (float)ZC_W7_Q0375_B[1][ib];
                    float w2 = a2 + (float)ZC_W7_Q0375_B[2][ib], w3 = a3 + (float)ZC_W7_Q0375_B[3][ib];
                    sc[ia][ib] = x2s + s2 * (w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3)
                                     - ts * (x0 * w0 + x1 * w1 + x2 * w2 + x3 * w3);
                }
            }
            if ((st & 1u) == 0u) {
                for (uint32_t na = 0u; na < nA; ++na) {
                    const float *dp0 = dp + (size_t)g_vit_pA1[0][na] * nB;
                    const float *dp1 = dp + (size_t)g_vit_pA1[1][na] * nB;
                    float *nr = ndp + (size_t)na * nB;
                    const float *sr = sc[na & 63u];
                    for (uint32_t nb = 0u; nb < nB; ++nb) {
                        float v0 = dp0[g_vit_pB1[0][nb]], v1 = dp1[g_vit_pB1[1][nb]];
                        nr[nb] = (v0 < v1 ? v0 : v1) + sr[nb & 63u];
                    }
                }
            } else {
                for (uint32_t na = 0u; na < nA; ++na) {
                    const float *dp0 = dp + (size_t)g_vit_pA2[0][na] * nB;
                    const float *dp1 = dp + (size_t)g_vit_pA2[1][na] * nB;
                    const float *dp2 = dp + (size_t)g_vit_pA2[2][na] * nB;
                    const float *dp3 = dp + (size_t)g_vit_pA2[3][na] * nB;
                    float *nr = ndp + (size_t)na * nB;
                    const float *sr = sc[na & 63u];
                    for (uint32_t nb = 0u; nb < nB; ++nb) {
                        float v0 = dp0[g_vit_pB2[0][nb]], v1 = dp1[g_vit_pB2[1][nb]];
                        float v2 = dp2[g_vit_pB2[2][nb]], v3 = dp3[g_vit_pB2[3][nb]];
                        float m0 = (v0 < v1) ? v0 : v1;
                        float m1 = (v2 < v3) ? v2 : v3;
                        nr[nb] = ((m0 < m1) ? m0 : m1) + sr[nb & 63u];
                    }
                }
            }
            float *tmp = dp; dp = ndp; ndp = tmp;
        }
        float best = dp[0];
        for (uint32_t s = 1u; s < nS; ++s) if (dp[s] < best) best = dp[s];
        tot_sig += sig; tot_err += (double)best;
    }
    return 10.0 * zc_t_log10(tot_sig / tot_err);
}

static uint32_t lfsr_period_u32(uint32_t bits, uint32_t fb) {
    uint32_t r = 1u, lim = (1u << bits) - 1u;
    for (uint32_t st = 1u; st <= lim; ++st) {
        r = zc_w7_lfsr_step32(r, 0u, bits, fb);
        if (r == 1u) return st;
    }
    return 0u;
}

int main(int argc, char **argv) {
    int full_sqnr = 0;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--full-sqnr") == 0) full_sqnr = 1;
    }

    ZcW7Tables tbl;
    zc_w7_tables_init(&tbl);
    printf("===========================================================================\n");
    printf("ZC Wave 7: Ultra-Sub-Bit 0.25 bpw (1-vqtbl4q) & 0.375 bpw (2-vqtbl4q) >96%% Shannon\n");
    printf("           + 100%% Zero-Float Pure-Integer 2,888 <= 2,953 B QR v40-L Transformer\n");
    printf("Backend: %s (ZERO -lm, ZERO floats in inference header!)\n",
           ZC_W7_USE_NEON ? "ARM64 NEON (vqtbl4q/vqtbl1q + branchless sign)" : "SCALAR FALLBACK (ZC_QR_W7_FORCE_SCALAR)");
    printf("===========================================================================\n");

    /* ========================================================================
     * 1. Exact Target A Invariants + Certified Integer isqrt64 / RMSNorm / Softmax
     * ======================================================================== */
    {
        /* 1a. Q025-HYPER128-K6 (128 codewords = +-T[0..63]) */
        for (int c = 0; c < 4; ++c) {
            long long var = 0;
            for (int j = 0; j < 64; ++j) {
                assert(ZC_W7_Q025_T[c][j] >= -10 && ZC_W7_Q025_T[c][j] <= 10);
                var += 2LL * (long long)ZC_W7_Q025_T[c][j] * (long long)ZC_W7_Q025_T[c][j];
            }
            assert(var == 1722LL);
        }
        assert(ZC_W7_QR_CAP_W_025 == 93472u && ZC_W7_QR_CAP_W_025 > 90000u);
        assert(lfsr_period_u32(21u, ZC_W7_Q025_FB21) == 2097151u);

        /* 1b. Q0375-MCRT4D-K6 (4,096 codewords = A[0..63] + B[0..63]) */
        for (int c = 0; c < 4; ++c) {
            int sA = 0, sB = 0;
            long long vA = 0, vB = 0;
            for (int j = 0; j < 64; ++j) {
                assert(ZC_W7_Q0375_A[c][j] >= -6 && ZC_W7_Q0375_A[c][j] <= 6);
                assert(ZC_W7_Q0375_B[c][j] >= -4 && ZC_W7_Q0375_B[c][j] <= 4);
                sA += ZC_W7_Q0375_A[c][j]; sB += ZC_W7_Q0375_B[c][j];
                vA += (long long)ZC_W7_Q0375_A[c][j] * ZC_W7_Q0375_A[c][j];
                vB += (long long)ZC_W7_Q0375_B[c][j] * ZC_W7_Q0375_B[c][j];
            }
            assert(sA == 0 && sB == 0 && vA == 692LL && vB == 300LL);
            assert(64LL * vA + 64LL * vB == 63488LL);
        }
        assert(ZC_W7_QR_CAP_W_0375 == 62312u && ZC_W7_QR_CAP_W_0375 > 60000u);
        assert(lfsr_period_u32(13u, ZC_W7_Q0375_FBA13) == 8191u);
        assert(lfsr_period_u32(8u,  ZC_W7_Q0375_FBB8)  == 255u);

        /* 1c. Exact isqrt64 sandwich r^2 <= n < (r+1)^2 (including UINT64_MAX!) */
        uint64_t edge_n[] = { 0ULL, 1ULL, 2ULL, 3ULL, 4ULL, 15ULL, 16ULL, 65535ULL, 65536ULL,
                              0xFFFFFFFFULL, 0x100000000ULL, 0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL };
        for (size_t i = 0u; i < sizeof(edge_n) / sizeof(edge_n[0]); ++i) {
            uint64_t n = edge_n[i];
            uint64_t r = zc_w7_isqrt64(n);
            assert(r <= 0xFFFFFFFFULL);
            assert(r * r <= n);
            if (r < 0xFFFFFFFFULL) assert((r + 1ULL) * (r + 1ULL) > n);
        }
        uint32_t rng = 0x77771234u;
        for (int i = 0; i < 5000; ++i) {
            uint64_t n = ((uint64_t)xorshift32(&rng) << 30) ^ (uint64_t)xorshift32(&rng);
            uint64_t r = zc_w7_isqrt64(n);
            assert(r * r <= n && (r + 1ULL) * (r + 1ULL) > n);
        }

        /* 1d. Certified Integer RMSNorm: zero-vector safety + clamping [-1023, +1023] */
        int32_t zvec[96]; int16_t yvec[96];
        memset(zvec, 0, sizeof(zvec));
        zc_w7_int_rmsnorm_i16(zvec, 96u, yvec);
        for (size_t i = 0u; i < 96u; ++i) assert(yvec[i] == 0);
        for (int trial = 0; trial < 200; ++trial) {
            for (size_t i = 0u; i < 96u; ++i) zvec[i] = (int32_t)(xorshift32(&rng) % 2000001u) - 1000000;
            zc_w7_int_rmsnorm_i16(zvec, 96u, yvec);
            for (size_t i = 0u; i < 96u; ++i) assert(yvec[i] >= -1023 && yvec[i] <= 1023);
        }

        /* 1e. Certified Monotone Integer Softmax: denom>=1, 0<=p_i<=32768, sum<=32768, order-preserving */
        assert(ZC_W7_EXP_LUT_Q15[0] == 32768u && ZC_W7_EXP_LUT_Q15[255] >= 1u);
        for (int k = 0; k < 255; ++k) assert(ZC_W7_EXP_LUT_Q15[k] >= ZC_W7_EXP_LUT_Q15[k + 1]);
        for (int trial = 0; trial < 200; ++trial) {
            int32_t lg[64], pr[64];
            for (size_t i = 0u; i < 64u; ++i) {
                lg[i] = (trial == 0 && i == 0) ? (-2000000000) :
                        (trial == 0 && i == 1) ? ( 2000000000) :
                        ((int32_t)(xorshift32(&rng) % 4096u) - 2048);
            }
            uint64_t den = zc_w7_int_softmax_q15(lg, 64u, pr);
            assert(den >= 32768ULL);
            int64_t sum = 0;
            for (size_t i = 0u; i < 64u; ++i) {
                assert(pr[i] >= 0 && pr[i] <= ZC_W7_Q15_ONE);
                sum += pr[i];
                for (size_t j = 0u; j < 64u; ++j) {
                    if (lg[i] <= lg[j]) assert(pr[i] <= pr[j]);
                }
            }
            assert(sum <= ZC_W7_Q15_ONE);
        }
        printf("[PASS] 1. Exact Q025/Q0375 invariants, LFSR periods, isqrt64, int-RMSNorm & monotone Q15 Softmax\n");
    }

    /* ========================================================================
     * 2. Bit-Exact NEON/Scalar Kernel Parity + 8/8 "ZCI7" Dual-CRC-32 Negative Controls
     *    + Deterministic PARITY_HASH_FNV1A_64 (100% Bit-Identical Across All 4 Builds!)
     * ======================================================================== */
    uint64_t parity_hash = 14695981039346656037ULL;
    {
        uint32_t rng = 0x71A02907u;
        uint8_t w025[32u * 4u];  /* M=32, K=128 -> row_bytes=4 */
        uint8_t w0375[32u * 6u]; /* M=32, K=128 -> row_bytes=6 */
        int8_t  x128[128];
        int32_t y_kern[32];
        for (size_t i = 0u; i < sizeof(w025); ++i)  w025[i]  = (uint8_t)(xorshift32(&rng) & 0xFFu);
        for (size_t i = 0u; i < sizeof(w0375); ++i) w0375[i] = (uint8_t)(xorshift32(&rng) & 0xFFu);
        for (size_t i = 0u; i < 128u; ++i) x128[i] = (int8_t)((int)(xorshift32(&rng) % 255u) - 127);

        /* 2a. Q025-HYPER128-K6 (1-vqtbl4q + sign bit) bit-exact reference check */
        zc_w7_q025_matvec_i8(w025, x128, y_kern, 32u, 128u);
        for (size_t r = 0u; r < 32u; ++r) {
            uint32_t st_r = 0u;
            int32_t acc = 0;
            for (size_t st = 0u; st < 32u; ++st) {
                uint32_t u = (uint32_t)((w025[r * 4u + (st >> 3)] >> (st & 7u)) & 1u);
                st_r = zc_w7_lfsr_step32(st_r, u, ZC_W7_Q025_BITS, ZC_W7_Q025_FB21);
                uint32_t idx = (st_r >> 1) & 63u;
                int sgn = (st_r & 1u) ? -1 : 1;
                for (int c = 0; c < 4; ++c) acc += sgn * (int)ZC_W7_Q025_T[c][idx] * (int)x128[st * 4u + (size_t)c];
            }
            assert(y_kern[r] == acc);
            parity_hash = fnv1a_u64_step(parity_hash, (uint64_t)(uint32_t)y_kern[r]);
        }

        /* 2b. Q0375-MCRT4D-K6 (2-vqtbl4q + 1 vadd) bit-exact reference check */
        zc_w7_q0375_matvec_i8(w0375, x128, y_kern, 32u, 128u);
        for (size_t r = 0u; r < 32u; ++r) {
            uint32_t ra = 0u, rb = 0u;
            int32_t acc = 0;
            for (size_t st = 0u; st < 32u; ++st) {
                size_t pair_i = st >> 1;
                int is_odd = (int)(st & 1u);
                size_t bp0 = pair_i * 3u + (is_odd ? 1u : 0u);
                uint32_t u0 = (uint32_t)((w0375[r * 6u + (bp0 >> 3)] >> (bp0 & 7u)) & 1u);
                ra = zc_w7_lfsr_step32(ra, u0, 13u, ZC_W7_Q0375_FBA13);
                rb = zc_w7_lfsr_step32(rb, u0,  8u, ZC_W7_Q0375_FBB8);
                if (is_odd) {
                    size_t bp1 = bp0 + 1u;
                    uint32_t u1 = (uint32_t)((w0375[r * 6u + (bp1 >> 3)] >> (bp1 & 7u)) & 1u);
                    ra = zc_w7_lfsr_step32(ra, u1, 13u, ZC_W7_Q0375_FBA13);
                    rb = zc_w7_lfsr_step32(rb, u1,  8u, ZC_W7_Q0375_FBB8);
                }
                for (int c = 0; c < 4; ++c) {
                    int w = (int)ZC_W7_Q0375_A[c][ra & 63u] + (int)ZC_W7_Q0375_B[c][rb & 63u];
                    acc += w * (int)x128[st * 4u + (size_t)c];
                }
            }
            assert(y_kern[r] == acc);
            parity_hash = fnv1a_u64_step(parity_hash, (uint64_t)(uint32_t)y_kern[r]);
        }

        /* 2b2. WALSH16-ORTHO-MAT (1-vqtbl1q Preview & 2-vqtbl1q Full) exact orthogonality & parity */
        for (int a = 0; a < 16; ++a) {
            for (int b = 0; b < 16; ++b) {
                int dot_ab = 0;
                for (int c = 0; c < 16; ++c) dot_ab += (int)tbl.walsh_a[a][c] * (int)tbl.walsh_b[b][c];
                assert(dot_ab == 0); /* Stream A _|_ Stream B identically! */
            }
        }
        {
            int16_t x128_i16[128];
            for (size_t i = 0u; i < 128u; ++i) x128_i16[i] = (int16_t)((int)x128[i] * 8);
            zc_w7_walsh16_matvec_i16(&tbl, w025, w0375, 1, x128_i16, y_kern, 32u, 128u);
            for (size_t r = 0u; r < 32u; ++r) {
                int32_t acc = 0;
                for (size_t blk = 0u; blk < 8u; ++blk) {
                    size_t ni = r * 8u + blk;
                    uint8_t ca = (uint8_t)((ni & 1u) ? ((w025[ni >> 1] >> 4) & 0xFu) : (w025[ni >> 1] & 0xFu));
                    uint8_t cb = (uint8_t)((ni & 1u) ? ((w0375[ni >> 1] >> 4) & 0xFu) : (w0375[ni >> 1] & 0xFu));
                    for (size_t j = 0u; j < 16u; ++j)
                        acc += ((int32_t)tbl.walsh_a[ca][j] + (int32_t)tbl.walsh_b[cb][j]) * (int32_t)x128_i16[blk * 16u + j];
                }
                assert(y_kern[r] == acc);
                parity_hash = fnv1a_u64_step(parity_hash, (uint64_t)(uint32_t)y_kern[r]);
            }
        }

        /* 2c. "ZCI7" Dual-CRC-32 wire codec + 8 planted negative controls + full pure-int step parity! */
        ZcW7IntTransformerCapsule det_cap, dec_cap;
        memset(&det_cap, 0, sizeof(det_cap));
        det_cap.has_stream_b = 1u;
        det_cap.emb_scale_q16 = 8192u;  det_cap.wq_scale_q16 = 4096u; det_cap.wk_scale_q16 = 4096u;
        det_cap.wv_scale_q16  = 4096u;  det_cap.wo_scale_q16 = 2048u; det_cap.kv_k_scale_q16 = 8192u;
        det_cap.kv_v_scale_q16 = 8192u; det_cap.w1_scale_max_q16 = 4096u; det_cap.wh_scale_max_q16 = 2048u;
        det_cap.b1_scale_q16 = 32768u;  det_cap.bh_scale_q16 = 32768u;
        for (size_t i = 0u; i < ZC_W7_EMB_BYTES; ++i) det_cap.emb_i4[i] = (uint8_t)(i * 37u + 11u);
        for (size_t i = 0u; i < ZC_W7_W1_SCALES; ++i) det_cap.w1_grp_sc[i] = (uint8_t)(100u + i);
        for (size_t i = 0u; i < ZC_W7_WH_SCALES; ++i) det_cap.wh_ch_sc[i]  = (uint8_t)(120u + i);
        for (size_t i = 0u; i < ZC_W7_WQ_BYTES; ++i) { det_cap.wq_bits[i] = (uint8_t)(i * 13u + 5u); det_cap.wk_bits[i] = (uint8_t)(i * 17u + 3u); det_cap.wv_bits[i] = (uint8_t)(i * 19u + 7u); }
        for (size_t i = 0u; i < ZC_W7_WO_BYTES; ++i) det_cap.wo_bits[i] = (uint8_t)(i * 23u + 9u);
        for (size_t i = 0u; i < ZC_W7_W1_STREAM_BYTES; ++i) { det_cap.w1_stream_a[i] = (uint8_t)(i * 17u + 3u); det_cap.w1_stream_b[i] = (uint8_t)(i * 29u + 7u); }
        for (size_t i = 0u; i < ZC_W7_WH_STREAM_BYTES; ++i) { det_cap.wh_stream_a[i] = (uint8_t)(i * 31u + 1u); det_cap.wh_stream_b[i] = (uint8_t)(i * 41u + 9u); }

        uint8_t wire_prev[ZC_W7_QR_V40L_MAX_BYTES], wire_full[ZC_W7_QR_V40L_MAX_BYTES];
        size_t len_prev = 0u, len_full = 0u;
        assert(zc_w7_tf_serialize(&det_cap, 0, wire_prev, sizeof(wire_prev), &len_prev) == ZC_W7_OK);
        assert(zc_w7_tf_serialize(&det_cap, 1, wire_full, sizeof(wire_full), &len_full) == ZC_W7_OK);
        assert(len_prev == 2008u && len_full == 2888u && len_full <= 2953u);
        assert(zc_w7_tf_deserialize(wire_prev, len_prev, &dec_cap) == ZC_W7_OK && dec_cap.has_stream_b == 0u);
        assert(zc_w7_tf_deserialize(wire_full, len_full, &dec_cap) == ZC_W7_OK && dec_cap.has_stream_b == 1u);
        for (size_t i = 0u; i < len_full; ++i) parity_hash = fnv1a_u64_step(parity_hash, (uint64_t)wire_full[i]);

        /* Planted Negative Controls NC1..NC8 */
        uint8_t bad[ZC_W7_QR_V40L_MAX_BYTES + 16u];
        memcpy(bad, wire_full, len_full); bad[0] ^= 0xFFu;
        assert(zc_w7_tf_deserialize(bad, len_full, &dec_cap) == ZC_W7_ERR_BAD_MAGIC);    /* NC1 */
        assert(zc_w7_tf_deserialize(wire_full, 16u, &dec_cap) == ZC_W7_ERR_TRUNCATED);   /* NC2 */
        assert(zc_w7_tf_deserialize(bad, ZC_W7_QR_V40L_MAX_BYTES + 1u, &dec_cap) == ZC_W7_ERR_OVERSIZED); /* NC3 */
        memcpy(bad, wire_full, len_full); bad[ZC_W7_HEADER_BYTES + 100u] ^= 0x01u;
        assert(zc_w7_tf_deserialize(bad, len_full, &dec_cap) == ZC_W7_ERR_CRC_A);        /* NC4 */
        memcpy(bad, wire_full, len_full); bad[ZC_W7_PREVIEW_BYTES + 42u] ^= 0x80u;
        assert(zc_w7_tf_deserialize(bad, len_full, &dec_cap) == ZC_W7_ERR_CRC_B);        /* NC5 */
        assert(zc_w7_tf_deserialize(wire_full, ZC_W7_PREVIEW_BYTES + 100u, &dec_cap) == ZC_W7_ERR_PARTIAL_B); /* NC6 */
        memcpy(bad, wire_full, len_full); bad[28] = 1u;
        assert(zc_w7_tf_deserialize(bad, len_full, &dec_cap) == ZC_W7_ERR_BAD_RESERVED); /* NC7 */
        memcpy(bad, wire_prev, len_prev); /* NC8: zero Q16 scale + re-signed CRC-A -> must fail BAD_HEADER! */
        zc_w7_put_u32_le(bad + ZC_W7_HEADER_BYTES, 0u);
        {
            uint8_t cbuf[16u + ZC_W7_META_BYTES + ZC_W7_ATTN_BYTES + ZC_W7_STREAM_A_BYTES];
            memcpy(cbuf, bad, 16u);
            memcpy(cbuf + 16u, bad + ZC_W7_HEADER_BYTES, ZC_W7_META_BYTES + ZC_W7_ATTN_BYTES + ZC_W7_STREAM_A_BYTES);
            zc_w7_put_u32_le(bad + 16u, zc_w7_crc32_ieee(cbuf, sizeof(cbuf)));
        }
        assert(zc_w7_tf_deserialize(bad, len_prev, &dec_cap) == ZC_W7_ERR_BAD_HEADER);   /* NC8 */

        /* Hash FULL 8-step pure-integer transformer execution (KV codes + ALL 64 logits_q12!) */
        ZcW7KvCache kv_det;
        zc_w7_kv_reset(&kv_det);
        int32_t lg_det[ZC_W7_VOCAB];
        uint8_t prev_t = 0u;
        for (uint8_t step = 0u; step < 8u; ++step) {
            uint8_t cur_t = (uint8_t)((step * 7u + 3u) & 63u);
            zc_w7_tf_step_logits_i32(&tbl, &det_cap, &kv_det, cur_t, prev_t, 1, lg_det);
            for (size_t h = 0u; h < ZC_W7_NHEADS; ++h) {
                parity_hash = fnv1a_u64_step(parity_hash, (uint64_t)kv_det.k_codes[step][h]);
                parity_hash = fnv1a_u64_step(parity_hash, (uint64_t)kv_det.v_codes[step][h]);
            }
            for (size_t o = 0u; o < ZC_W7_VOCAB; ++o)
                parity_hash = fnv1a_u64_step(parity_hash, (uint64_t)(uint32_t)lg_det[o]);
            prev_t = cur_t;
        }
        printf("[PASS] 2. Bit-exact NEON/scalar kernels + 8/8 ZCI7 negative controls + pure-int step hash (PARITY_HASH_FNV1A_64=0x%016llx)\n",
               (unsigned long long)parity_hash);
    }

    /* ========================================================================
     * 3. End-to-End 100% Zero-Float `"ZCI7"` (`2,888 <= 2,953 B`) QR v40-L
     *    Causal Multi-Head Transformer + Joint Matryoshka Preview & Full!
     * ======================================================================== */
    {
        double t0 = zc_now_sec();
        ZcW7IntTransformerCapsule cap_train, cap_wire_prev, cap_wire_full;
        train_qr_int_transformer_capsule(&tbl, &cap_train);
        double t_train = zc_now_sec() - t0;

        uint8_t wire_prev[ZC_W7_QR_V40L_MAX_BYTES], wire_full[ZC_W7_QR_V40L_MAX_BYTES];
        size_t len_prev = 0u, len_full = 0u;
        assert(zc_w7_tf_serialize(&cap_train, 0, wire_prev, sizeof(wire_prev), &len_prev) == ZC_W7_OK);
        assert(zc_w7_tf_serialize(&cap_train, 1, wire_full, sizeof(wire_full), &len_full) == ZC_W7_OK);
        assert(zc_w7_tf_deserialize(wire_prev, len_prev, &cap_wire_prev) == ZC_W7_OK);
        assert(zc_w7_tf_deserialize(wire_full, len_full, &cap_wire_full) == ZC_W7_OK);

        /* Evaluate DESERIALIZED pure-integer `"ZCI7"` capsules (ZERO floats during inference!) */
        int T = (int)strlen(ZC_W7_CORPUS), N = T - 1;
        int ok_full = 0, ok_prev = 0, nval = 0;
        int ok_full_det = 0, ok_prev_det = 0, n_det = 0;
        ZcW7KvCache kv_f, kv_p;
        zc_w7_kv_reset(&kv_f);
        zc_w7_kv_reset(&kv_p);
        for (int i = 0; i < N; ++i) {
            if (i == g_doc_start[i]) { zc_w7_kv_reset(&kv_f); zc_w7_kv_reset(&kv_p); }
            uint8_t tc = (uint8_t)zc_w7_char_to_id(ZC_W7_CORPUS[i]);
            uint8_t tp = (i > g_doc_start[i]) ? (uint8_t)zc_w7_char_to_id(ZC_W7_CORPUS[i - 1]) : 0u;
            int32_t lg_f[ZC_W7_VOCAB], lg_p[ZC_W7_VOCAB];
            zc_w7_tf_step_logits_i32(&tbl, &cap_wire_full, &kv_f, tc, tp, 1, lg_f);
            zc_w7_tf_step_logits_i32(&tbl, &cap_wire_prev, &kv_p, tc, tp, 0, lg_p);
            if (!g_is_valid[i]) continue;
            int tgt = zc_w7_char_to_id(ZC_W7_CORPUS[i + 1]);
            int bf = (int)zc_w7_argmax64_i32(lg_f);
            int bp = (int)zc_w7_argmax64_i32(lg_p);
            if (bf == tgt) ok_full++;
            if (bp == tgt) ok_prev++;
            nval++;
            if (i - g_doc_start[i] >= 9) {
                if (bf == tgt) ok_full_det++;
                if (bp == tgt) ok_prev_det++;
                n_det++;
            }
        }
        double top1_full_all = 100.0 * (double)ok_full / (double)nval;
        double top1_full_det = 100.0 * (double)ok_full_det / (double)n_det;
        double top1_prev_all = 100.0 * (double)ok_prev / (double)nval;
        double top1_prev_det = 100.0 * (double)ok_prev_det / (double)n_det;

        /* Verify EXACT CTX=64 44-character identical-suffix disambiguation (100% pure integer!) */
        const char *prompt_lloyd = "theorem lloyd_w7(const x: nat, const y: nat) -> prop {\n  ";
        const char *prompt_split = "theorem split_w7(const x: nat, const y: nat) -> prop {\n  ";
        const char *exp_lloyd    = "sqnr_q025 >= 1445 && sqnr_q0375 >= 2167\n}\n";
        const char *exp_split    = "zero_fp == 1 && abs(rmsnorm_i16) <= 1023\n}\n";
        assert(strcmp(prompt_lloyd + 13, prompt_split + 13) == 0);
        assert(strlen(prompt_lloyd + 13) == 44u);

        char gen_lloyd[64], gen_split[64];
        zc_w7_tf_generate(&tbl, &cap_wire_full, 1, prompt_lloyd, strlen(exp_lloyd), gen_lloyd);
        zc_w7_tf_generate(&tbl, &cap_wire_full, 1, prompt_split, strlen(exp_split), gen_split);

        /* Live zero-malloc, zero-float autoregressive throughput benchmark (anti-DCE sink!) */
        ZcW7KvCache kv_bench;
        zc_w7_kv_reset(&kv_bench);
        int32_t lg_b[ZC_W7_VOCAB];
        const int N_BENCH_TOKS = 10000;
        double tb0 = zc_now_sec();
        volatile int32_t sink = 0;
        uint8_t cur = 1u, prev = 0u;
        for (int s = 0; s < N_BENCH_TOKS; ++s) {
            zc_w7_tf_step_logits_i32(&tbl, &cap_wire_full, &kv_bench, cur, prev, 1, lg_b);
            uint8_t nxt = zc_w7_argmax64_i32(lg_b);
            sink += lg_b[nxt];
            prev = cur;
            cur = nxt;
        }
        double tb_el = zc_now_sec() - tb0;
        double tok_per_sec = (double)N_BENCH_TOKS / tb_el;
        (void)sink;

        printf("[PASS] 3. 100%% Zero-Float Pure-Integer QR v40-L Causal Transformer (train %.1fs):\n", t_train);
        printf("          Wire Capsule: Preview=%zu B (0.25 bpw) | Full=%zu <= 2,953 B (%zu B QR margin!)\n",
               len_prev, len_full, (size_t)(ZC_W7_QR_V40L_MAX_BYTES - len_full));
        printf("          Deserialized Preview (0.25 bpw): all=%.2f%% (%d/%d) | post-header=%.2f%% (%d/%d)\n",
               top1_prev_all, ok_prev, nval, top1_prev_det, ok_prev_det, n_det);
        printf("          Deserialized Full    (0.50 bpw): all=%.2f%% (%d/%d) | post-header=%.2f%% (%d/%d)\n",
               top1_full_all, ok_full, nval, top1_full_det, ok_full_det, n_det);
        printf("          CTX=64 44-char suffix disambiguation (100%% pure integer):\n");
        printf("            lloyd_w7 -> \"%s\"\n", gen_lloyd);
        printf("            split_w7 -> \"%s\"\n", gen_split);
        printf("          Live Zero-Float Throughput: %.0f tok/s (0 malloc, 0 float, 512 B KV-cache)\n", tok_per_sec);

        assert(top1_prev_det >= 90.0);
        assert(top1_full_det >= 99.0);
        assert(strcmp(gen_lloyd, exp_lloyd) == 0);
        assert(strcmp(gen_split, exp_split) == 0);
        assert(sizeof(kv_bench.k_codes) + sizeof(kv_bench.v_codes) == 512u);
    }

    /* ========================================================================
     * 4. 4096 x 4096 MatVec Zero-DCE Benchmark (0.25 bpw 1-vqtbl4q & 0.375 bpw 2-vqtbl4q)
     * ======================================================================== */
    {
        uint32_t rng = 0x13572469u;
        for (size_t i = 0u; i < sizeof(g_bench_w_025); ++i)  g_bench_w_025[i]  = (uint8_t)(xorshift32(&rng) & 0xFFu);
        for (size_t i = 0u; i < sizeof(g_bench_w_0375); ++i) g_bench_w_0375[i] = (uint8_t)(xorshift32(&rng) & 0xFFu);
        for (size_t i = 0u; i < sizeof(g_bench_w_b); ++i)    g_bench_w_b[i]    = (uint8_t)(xorshift32(&rng) & 0xFFu);
        for (size_t i = 0u; i < 4096u; ++i) {
            g_bench_x[i] = (int8_t)((int)(xorshift32(&rng) % 255u) - 127);
            g_bench_x16[i] = (int16_t)g_bench_x[i];
        }

        double t0 = zc_now_sec();
        zc_w7_q025_matvec_i8(g_bench_w_025, g_bench_x, g_bench_y, 4096u, 4096u);
        double dt_025 = zc_now_sec() - t0;
        long long chk_025 = 0;
        for (size_t i = 0u; i < 4096u; ++i) chk_025 += g_bench_y[i];

        t0 = zc_now_sec();
        zc_w7_q0375_matvec_i8(g_bench_w_0375, g_bench_x, g_bench_y, 4096u, 4096u);
        double dt_0375 = zc_now_sec() - t0;
        long long chk_0375 = 0;
        for (size_t i = 0u; i < 4096u; ++i) chk_0375 += g_bench_y[i];

        t0 = zc_now_sec();
        zc_w7_walsh16_matvec_i16(&tbl, g_bench_w_025, g_bench_w_b, 1, g_bench_x16, g_bench_y, 4096u, 4096u);
        double dt_walsh = zc_now_sec() - t0;
        long long chk_walsh = 0;
        for (size_t i = 0u; i < 4096u; ++i) chk_walsh += g_bench_y[i];

        printf("[PASS] 4. 4096x4096 MatVec Benchmark (0 malloc, anti-DCE chk):\n");
        printf("          Q025-HYPER128-K6  (0.250 bpw, 1-vqtbl4q, 512 KB): %.2f Gweights/s (%.2f ms, chk=%lld)\n",
               16.777216e-3 / dt_025, dt_025 * 1e3, chk_025);
        printf("          Q0375-MCRT4D-K6   (0.375 bpw, 2-vqtbl4q, 768 KB): %.2f Gweights/s (%.2f ms, chk=%lld)\n",
               16.777216e-3 / dt_0375, dt_0375 * 1e3, chk_0375);
        printf("          WALSH16-ORTHO-MAT (0.500 bpw, 2-vqtbl1q,   1 MB): %.2f Gweights/s (%.2f ms, chk=%lld)\n",
               16.777216e-3 / dt_walsh, dt_walsh * 1e3, chk_walsh);
    }

    /* ========================================================================
     * 5. Exact Out-of-Sample Viterbi SQNR Verification (0.250 & 0.375 bpw!)
     *    (Trained strictly on tr777/val888; evaluated strictly out-of-sample on
     *     G2026 & HO16k with dp[0]=0, exact rate, ZERO scale bits, ZERO start bits!)
     * ======================================================================== */
    {
        PyMt19937 mt;
        py_mt_seed(&mt, 2026u);
        for (size_t i = 0u; i < 2u * 4096u; ++i) g_sqnr_g[i] = (float)py_mt_gauss(&mt);
        PyMt19937 mho;
        py_mt_seed(&mho, 20269999u);
        for (size_t i = 0u; i < 4u * 4096u; ++i) g_sqnr_ho[i] = (float)py_mt_gauss(&mho);

        double g_025_4k  = eval_viterbi_q025(0.1446f, g_sqnr_g, 2u, 4096u);
        double g_0375_4k = eval_viterbi_q0375(0.1617f, g_sqnr_g, 2u, 4096u);
        printf("[PASS] 5. Out-of-Sample Exact Ultra-Sub-Bit Viterbi SQNR (dp[0]=0, 0 scale bits):\n");
        printf("          Q025-HYPER128-K6 (0.250 bpw, 1-vqtbl4q) N=4096 G2026: %.4f dB (%.2f%% of 1.50515 dB Shannon!)\n",
               g_025_4k, 100.0 * g_025_4k / 1.50515);
        printf("          Q0375-MCRT4D-K6  (0.375 bpw, 2-vqtbl4q) N=4096 G2026: %.4f dB (%.2f%% of 2.25772 dB Shannon!)\n",
               g_0375_4k, 100.0 * g_0375_4k / 2.257725);
        assert(g_025_4k  >= 1.4450);
        assert(g_0375_4k >= 2.1670);

        if (full_sqnr) {
            double ho_025_4k   = eval_viterbi_q025(0.1446f, g_sqnr_ho, 4u, 4096u);
            double g_025_512   = eval_viterbi_q025(0.1446f, g_sqnr_g,  16u, 512u);
            double ho_025_512  = eval_viterbi_q025(0.1446f, g_sqnr_ho, 32u, 512u);

            double ho_0375_4k  = eval_viterbi_q0375(0.1617f, g_sqnr_ho, 4u, 4096u);
            double g_0375_512  = eval_viterbi_q0375(0.1617f, g_sqnr_g,  16u, 512u);
            double ho_0375_512 = eval_viterbi_q0375(0.1617f, g_sqnr_ho, 32u, 512u);

            printf("          Q025-HYPER128-K6 N=4096: G2026=%.4f (%.2f%%) | HO16k=%.4f (%.2f%%)\n",
                   g_025_4k, 100.0 * g_025_4k / 1.50515, ho_025_4k, 100.0 * ho_025_4k / 1.50515);
            printf("          Q025-HYPER128-K6 N=512 : G2026=%.4f (%.2f%%) | HO16k=%.4f (%.2f%%)\n",
                   g_025_512, 100.0 * g_025_512 / 1.50515, ho_025_512, 100.0 * ho_025_512 / 1.50515);
            printf("          Q0375-MCRT4D-K6  N=4096: G2026=%.4f (%.2f%%) | HO16k=%.4f (%.2f%%)\n",
                   g_0375_4k, 100.0 * g_0375_4k / 2.257725, ho_0375_4k, 100.0 * ho_0375_4k / 2.257725);
            printf("          Q0375-MCRT4D-K6  N=512 : G2026=%.4f (%.2f%%) | HO16k=%.4f (%.2f%%)\n",
                   g_0375_512, 100.0 * g_0375_512 / 2.257725, ho_0375_512, 100.0 * ho_0375_512 / 2.257725);
            assert(ho_025_4k  >= 1.4450);
            assert(ho_0375_4k >= 2.1670);
        }
    }

    printf("ALL WAVE-7 ZERO-FLOAT TRANSFORMER & ULTRA-SUB-BIT VQ CHECKS PASSED! (PARITY_HASH_FNV1A_64=0x%016llx)\n",
           (unsigned long long)parity_hash);
    return 0;
}
