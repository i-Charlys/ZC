/*
 * zc_ntt_conv.h — ZC Exact 3-Prime NTT + Garner CRT Integer Convolution Engine (Pure C11)
 *
 * Implements ZC Wave 6 APA Class 1f:
 *   Automatic complexity lift of O(N * M) exact integer convolution loops
 *     for i in 0..n { for j in 0..m { c[i + j] += a[i] * b[j]; } }
 *   to O((N + M) log (N + M)) exact modular arithmetic using 3 NTT-friendly primes:
 *     p1 =  998244353 (119 * 2^23 + 1, primitive root g = 3)
 *     p2 = 1004535809 (479 * 2^21 + 1, primitive root g = 3)
 *     p3 =  469762049 (  7 * 2^26 + 1, primitive root g = 3)
 *   Product M = p1 * p2 * p3 = 471,105,651,148,144,117,120,257 > 2^88 > 2^64.
 *
 * Zero floating point, zero UB, portable Pure ISO C11 (GCC/Clang/MSVC/MinGW).
 * Exactness invariant:
 *   - For small sizes (n * m < 4096) OR when max_abs(a) * max_abs(b) * min(n, m)
 *     cannot be guaranteed strictly below M / 2, falls back transparently to
 *     the exact naive O(N * M) wrapping loop (100% bit-exact for ALL 64-bit inputs!).
 */
#ifndef ZC_NTT_CONV_H
#define ZC_NTT_CONV_H

#if !defined(_WIN32)
#  if !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#    define _DEFAULT_SOURCE
#  endif
#endif

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <sys/mman.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_NTT_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_NTT_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_NTT_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zc_ntt_conv.h: MAP_ANONYMOUS / MAP_ANON unavailable; define _DEFAULT_SOURCE before system headers"
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

static inline void *zc_ntt_vmem_alloc(size_t bytes) {
    if (bytes == 0u) return NULL;
#if defined(_WIN32)
    return VirtualAlloc(NULL, bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
#else
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | ZC_NTT_MAP_ANON, -1, 0);
    return (p == MAP_FAILED) ? NULL : p;
#endif
}

static inline void zc_ntt_vmem_free(void *ptr, size_t bytes) {
    if (!ptr) return;
#if defined(_WIN32)
    (void)bytes;
    VirtualFree(ptr, 0u, MEM_RELEASE);
#else
    if (bytes > 0u) {
        munmap(ptr, bytes);
    }
#endif
}

#define ZC_NTT_P1 UINT64_C(998244353)
#define ZC_NTT_P2 UINT64_C(1004535809)
#define ZC_NTT_P3 UINT64_C(469762049)
#define ZC_NTT_G  UINT64_C(3)
/* Maximum FFT size supported by all 3 primes (p2 - 1 = 479 * 2^21). */
#define ZC_NTT_MAX_LEN ((size_t)1u << 21)

/* Portable 64x64 -> 128 modular multiply (used only for Garner CRT step if needed). */
static inline uint64_t zc_ntt_mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    /* All three primes are < 2^30, so a * b < 2^60 fits directly in uint64_t! */
    return (a * b) % mod;
}

static inline uint64_t zc_ntt_pow_mod(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1u;
    base %= mod;
    while (exp > 0u) {
        if (exp & 1u) {
            res = zc_ntt_mul_mod(res, base, mod);
        }
        base = zc_ntt_mul_mod(base, base, mod);
        exp >>= 1u;
    }
    return res;
}

/* Iterative Cooley-Tukey radix-2 NTT (zero recursion, zero floats). */
static inline void zc_ntt_inplace(uint64_t *a, size_t n, uint64_t mod, int invert) {
    for (size_t i = 1u, j = 0u; i < n; ++i) {
        size_t bit = n >> 1u;
        for (; j & bit; bit >>= 1u) {
            j ^= bit;
        }
        j ^= bit;
        if (i < j) {
            uint64_t tmp = a[i];
            a[i] = a[j];
            a[j] = tmp;
        }
    }

    for (size_t len = 2u; len <= n; len <<= 1u) {
        uint64_t wlen = zc_ntt_pow_mod(ZC_NTT_G, (mod - 1u) / (uint64_t)len, mod);
        if (invert) {
            wlen = zc_ntt_pow_mod(wlen, mod - 2u, mod);
        }
        size_t half = len >> 1u;
        for (size_t i = 0u; i < n; i += len) {
            uint64_t w = 1u;
            for (size_t j = 0u; j < half; ++j) {
                uint64_t u = a[i + j];
                uint64_t v = (a[i + j + half] * w) % mod;
                uint64_t s = u + v;
                if (s >= mod) s -= mod;
                uint64_t d = (u >= v) ? (u - v) : (u + mod - v);
                a[i + j] = s;
                a[i + j + half] = d;
                w = (w * wlen) % mod;
            }
        }
    }

    if (invert) {
        uint64_t inv_n = zc_ntt_pow_mod((uint64_t)n, mod - 2u, mod);
        for (size_t i = 0u; i < n; ++i) {
            a[i] = (a[i] * inv_n) % mod;
        }
    }
}

static inline int zc_ntt_conv_single_prime(
    uint64_t *out,
    const uint64_t *a,
    size_t n,
    const uint64_t *b,
    size_t m,
    size_t fft_n,
    uint64_t mod,
    uint64_t *fa,
    uint64_t *fb
) {
    for (size_t i = 0u; i < n; ++i) fa[i] = a[i] % mod;
    if (fft_n > n) memset(fa + n, 0, (fft_n - n) * sizeof(uint64_t));
    for (size_t j = 0u; j < m; ++j) fb[j] = b[j] % mod;
    if (fft_n > m) memset(fb + m, 0, (fft_n - m) * sizeof(uint64_t));

    zc_ntt_inplace(fa, fft_n, mod, 0);
    zc_ntt_inplace(fb, fft_n, mod, 0);
    for (size_t i = 0u; i < fft_n; ++i) {
        fa[i] = (fa[i] * fb[i]) % mod;
    }
    zc_ntt_inplace(fa, fft_n, mod, 1);

    size_t out_len = n + m - 1u;
    memcpy(out, fa, out_len * sizeof(uint64_t));
    return 1;
}

/*
 * Exact 3-prime Garner CRT reconstruction mod 2^64 (unsigned) or signed int64_t.
 *   x = r1 + p1 * (x1 + p2 * x2)
 * where:
 *   x1 = (r2 - r1) * inv(p1, p2) mod p2
 *   x2 = (r3 - (r1 + p1 * x1) mod p3) * inv(p1 * p2, p3) mod p3
 * Note: p1 < 2^30, p2 < 2^30, p3 < 2^29, so p1 * p2 < 2^60 fits in uint64_t!
 * For signed reconstruction when `is_signed != 0`, values >= M / 2 are shifted by -M mod 2^64,
 * which equals the exact two's-complement negative integer mod 2^64.
 */
static inline uint64_t zc_ntt_garner_mod64(
    uint64_t r1,
    uint64_t r2,
    uint64_t r3,
    uint64_t inv_p1_p2,
    uint64_t inv_p1p2_p3,
    int is_signed
) {
    uint64_t t1 = (r2 >= r1 % ZC_NTT_P2) ? (r2 - r1 % ZC_NTT_P2) : (r2 + ZC_NTT_P2 - r1 % ZC_NTT_P2);
    uint64_t x1 = (t1 * inv_p1_p2) % ZC_NTT_P2;

    uint64_t p1_mod_p3 = ZC_NTT_P1 % ZC_NTT_P3;
    uint64_t cur_mod_p3 = (r1 % ZC_NTT_P3 + (p1_mod_p3 * (x1 % ZC_NTT_P3)) % ZC_NTT_P3) % ZC_NTT_P3;
    uint64_t t2 = (r3 >= cur_mod_p3) ? (r3 - cur_mod_p3) : (r3 + ZC_NTT_P3 - cur_mod_p3);
    uint64_t x2 = (t2 * inv_p1p2_p3) % ZC_NTT_P3;

    /* Unsigned value mod 2^64: r1 + p1 * x1 + (p1 * p2) * x2 (all natural wrapping mod 2^64). */
    const uint64_t p1p2_u64 = ZC_NTT_P1 * ZC_NTT_P2; /* exact, < 2^60 */
    uint64_t val_u64 = r1 + ZC_NTT_P1 * x1 + p1p2_u64 * x2;

    if (is_signed) {
        /* Exact negative check: x >= M / 2 iff x2 > (p3 - 1) / 2 (since M = p1*p2*p3, p3 odd). */
        if (x2 > (ZC_NTT_P3 >> 1u)) {
            /* Compute M mod 2^64 = (p1 * p2) * p3 (natural uint64_t wrap). */
            const uint64_t m_mod64 = p1p2_u64 * ZC_NTT_P3;
            val_u64 -= m_mod64;
        }
    }
    return val_u64;
}

static inline void zc_ntt_conv_add_u64_naive(
    uint64_t *c,
    size_t c_len,
    const uint64_t *a,
    size_t n,
    const uint64_t *b,
    size_t m
) {
    if (!c || !a || !b || n == 0u || m == 0u) return;
    if (n + m - 1u > c_len) return;
    for (size_t i = 0u; i < n; ++i) {
        uint64_t ai = a[i];
        for (size_t j = 0u; j < m; ++j) {
            c[i + j] += ai * b[j];
        }
    }
}

/*
 * Check if exact integer product sum stays strictly below M / 2 (~ 2.35 * 10^26).
 * Safe bound: max_a <= UINT32_MAX, max_b <= UINT32_MAX, min(n, m) <= 2^21
 * gives max_a * max_b * min(n, m) <= 2^85 < M / 2 (~ 2^87.6).
 */
static inline int zc_ntt_u64_in_3prime_range(const uint64_t *a, size_t n, const uint64_t *b, size_t m) {
    uint64_t max_a = 0u;
    uint64_t max_b = 0u;
    for (size_t i = 0u; i < n; ++i) {
        if (a[i] > max_a) max_a = a[i];
    }
    for (size_t j = 0u; j < m; ++j) {
        if (b[j] > max_b) max_b = b[j];
    }
    if (max_a == 0u || max_b == 0u) return 1;
    if (max_a <= (uint64_t)UINT32_MAX && max_b <= (uint64_t)UINT32_MAX) return 1;
    /* General exact check: if max_a * max_b < 2^64, check against 2^86 / min_nm safely. */
    size_t min_nm = (n < m) ? n : m;
    if (max_a <= (UINT64_C(1) << 40) && max_b <= (UINT64_C(1) << 40)) {
        /* Safe check without __uint128_t: bit-length estimate */
        unsigned ba = 0u, bb = 0u, bm = 0u;
        uint64_t ta = max_a, tb = max_b;
        size_t tm = min_nm;
        while (ta > 0u) { ba++; ta >>= 1u; }
        while (tb > 0u) { bb++; tb >>= 1u; }
        while (tm > 0u) { bm++; tm >>= 1u; }
        if (ba + bb + bm <= 86u) return 1;
    }
    return 0;
}

static inline void zc_ntt_conv_add_u64(
    uint64_t *c,
    size_t c_len,
    const uint64_t *a,
    size_t n,
    const uint64_t *b,
    size_t m
) {
    if (!c || !a || !b || n == 0u || m == 0u) return;
    size_t out_len = n + m - 1u;
    if (out_len > c_len) return;

    size_t fft_n = 1u;
    while (fft_n < out_len) fft_n <<= 1u;

    /* Fast path threshold & exactness guard */
    if (n * m < 4096u || fft_n > ZC_NTT_MAX_LEN || !zc_ntt_u64_in_3prime_range(a, n, b, m)) {
        zc_ntt_conv_add_u64_naive(c, c_len, a, n, b, m);
        return;
    }

    if (out_len > SIZE_MAX / 3u || fft_n > (SIZE_MAX / 2u) ||
        2u * fft_n > SIZE_MAX - 3u * out_len ||
        (2u * fft_n + 3u * out_len) > SIZE_MAX / sizeof(uint64_t)) {
        zc_ntt_conv_add_u64_naive(c, c_len, a, n, b, m);
        return;
    }

    size_t scratch_bytes = (2u * fft_n + 3u * out_len) * sizeof(uint64_t);
    uint64_t *scratch = (uint64_t *)zc_ntt_vmem_alloc(scratch_bytes);
    if (!scratch) {
        zc_ntt_conv_add_u64_naive(c, c_len, a, n, b, m);
        return;
    }
    uint64_t *fa = scratch;
    uint64_t *fb = fa + fft_n;
    uint64_t *r1 = fb + fft_n;
    uint64_t *r2 = r1 + out_len;
    uint64_t *r3 = r2 + out_len;

    zc_ntt_conv_single_prime(r1, a, n, b, m, fft_n, ZC_NTT_P1, fa, fb);
    zc_ntt_conv_single_prime(r2, a, n, b, m, fft_n, ZC_NTT_P2, fa, fb);
    zc_ntt_conv_single_prime(r3, a, n, b, m, fft_n, ZC_NTT_P3, fa, fb);

    const uint64_t inv_p1_p2 = zc_ntt_pow_mod(ZC_NTT_P1, ZC_NTT_P2 - 2u, ZC_NTT_P2);
    const uint64_t p1p2_mod_p3 = ((ZC_NTT_P1 % ZC_NTT_P3) * (ZC_NTT_P2 % ZC_NTT_P3)) % ZC_NTT_P3;
    const uint64_t inv_p1p2_p3 = zc_ntt_pow_mod(p1p2_mod_p3, ZC_NTT_P3 - 2u, ZC_NTT_P3);

    for (size_t i = 0u; i < out_len; ++i) {
        c[i] += zc_ntt_garner_mod64(r1[i], r2[i], r3[i], inv_p1_p2, inv_p1p2_p3, 0);
    }

    zc_ntt_vmem_free(scratch, scratch_bytes);
}

static inline void zc_ntt_conv_add_i64(
    int64_t *c,
    size_t c_len,
    const int64_t *a,
    size_t n,
    const int64_t *b,
    size_t m
) {
    if (!c || !a || !b || n == 0u || m == 0u) return;
    size_t out_len = n + m - 1u;
    if (out_len > c_len) return;

    size_t fft_n = 1u;
    while (fft_n < out_len) fft_n <<= 1u;

    /* Check signed magnitude bounds: |a[i]|, |b[j]| fit safely in 3-prime signed range (-M/2, M/2). */
    int safe = (n * m >= 4096u && fft_n <= ZC_NTT_MAX_LEN);
    if (safe) {
        uint64_t max_a = 0u, max_b = 0u;
        for (size_t i = 0u; i < n; ++i) {
            uint64_t mag = (a[i] < 0) ? (uint64_t)(0ULL - (uint64_t)a[i]) : (uint64_t)a[i];
            if (mag > max_a) max_a = mag;
        }
        for (size_t j = 0u; j < m; ++j) {
            uint64_t mag = (b[j] < 0) ? (uint64_t)(0ULL - (uint64_t)b[j]) : (uint64_t)b[j];
            if (mag > max_b) max_b = mag;
        }
        unsigned ba = 0u, bb = 0u, bm = 0u;
        uint64_t ta = max_a, tb = max_b;
        size_t tm = (n < m) ? n : m;
        while (ta > 0u) { ba++; ta >>= 1u; }
        while (tb > 0u) { bb++; tb >>= 1u; }
        while (tm > 0u) { bm++; tm >>= 1u; }
        if (max_a > 0u && max_b > 0u && (ba + bb + bm > 86u)) {
            safe = 0;
        }
    }

    if (!safe) {
        for (size_t i = 0u; i < n; ++i) {
            uint64_t ai = (uint64_t)a[i];
            for (size_t j = 0u; j < m; ++j) {
                uint64_t acc = (uint64_t)c[i + j] + ai * (uint64_t)b[j];
                c[i + j] = (int64_t)acc;
            }
        }
        return;
    }

    uint64_t *scratch = NULL;
    size_t scratch_bytes = 0u;
    if (n <= SIZE_MAX - m &&
        out_len <= SIZE_MAX / 3u &&
        fft_n <= SIZE_MAX / 2u &&
        (n + m) <= SIZE_MAX - 2u * fft_n &&
        (n + m + 2u * fft_n) <= SIZE_MAX - 3u * out_len &&
        (n + m + 2u * fft_n + 3u * out_len) <= SIZE_MAX / sizeof(uint64_t)) {
        scratch_bytes = (n + m + 2u * fft_n + 3u * out_len) * sizeof(uint64_t);
        scratch = (uint64_t *)zc_ntt_vmem_alloc(scratch_bytes);
    }
    if (!scratch) {
        for (size_t i = 0u; i < n; ++i) {
            uint64_t ai = (uint64_t)a[i];
            for (size_t j = 0u; j < m; ++j) {
                uint64_t acc = (uint64_t)c[i + j] + ai * (uint64_t)b[j];
                c[i + j] = (int64_t)acc;
            }
        }
        return;
    }

    uint64_t *au = scratch;
    uint64_t *bu = au + n;
    uint64_t *fa = bu + m;
    uint64_t *fb = fa + fft_n;
    uint64_t *r1 = fb + fft_n;
    uint64_t *r2 = r1 + out_len;
    uint64_t *r3 = r2 + out_len;

    /* Map signed int64_t into [0, p_k) via exact two's-complement reduction. */
    const uint64_t primes[3] = { ZC_NTT_P1, ZC_NTT_P2, ZC_NTT_P3 };
    uint64_t *rs[3] = { r1, r2, r3 };
    for (int k = 0; k < 3; ++k) {
        uint64_t mod = primes[k];
        for (size_t i = 0u; i < n; ++i) {
            if (a[i] >= 0) {
                au[i] = (uint64_t)a[i] % mod;
            } else {
                uint64_t mag = (uint64_t)(0ULL - (uint64_t)a[i]) % mod;
                au[i] = (mag == 0u) ? 0u : (mod - mag);
            }
        }
        for (size_t j = 0u; j < m; ++j) {
            if (b[j] >= 0) {
                bu[j] = (uint64_t)b[j] % mod;
            } else {
                uint64_t mag = (uint64_t)(0ULL - (uint64_t)b[j]) % mod;
                bu[j] = (mag == 0u) ? 0u : (mod - mag);
            }
        }
        zc_ntt_conv_single_prime(rs[k], au, n, bu, m, fft_n, mod, fa, fb);
    }

    const uint64_t inv_p1_p2 = zc_ntt_pow_mod(ZC_NTT_P1, ZC_NTT_P2 - 2u, ZC_NTT_P2);
    const uint64_t p1p2_mod_p3 = ((ZC_NTT_P1 % ZC_NTT_P3) * (ZC_NTT_P2 % ZC_NTT_P3)) % ZC_NTT_P3;
    const uint64_t inv_p1p2_p3 = zc_ntt_pow_mod(p1p2_mod_p3, ZC_NTT_P3 - 2u, ZC_NTT_P3);

    for (size_t i = 0u; i < out_len; ++i) {
        uint64_t delta = zc_ntt_garner_mod64(r1[i], r2[i], r3[i], inv_p1_p2, inv_p1p2_p3, 1);
        c[i] = (int64_t)((uint64_t)c[i] + delta);
    }

    zc_ntt_vmem_free(scratch, scratch_bytes);
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_NTT_CONV_H */
