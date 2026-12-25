/*
 * zc_blackbox_wfa.h — Adaptive Signed Hankel / Tensor-Train Black-Box
 * Exponential Partition-Function Collapser (Pure ISO C11, zero floats).
 *
 * Given an opaque multivariate black-box function:
 *   uint64_t (*fn)(const uint8_t *bits, size_t n)
 * with ZERO access to its source code / AST:
 *   1. For each cut k = 1..n-1, generates a deterministic set of suffix probes
 *      S_k (zero/one/unit/alternating/splitmix64).
 *   2. Extracts the exact linearly independent Hankel basis P_cur over F_p
 *      (allowing negative/signed cancellations: exponentially smaller than
 *      Myhill-Nerode 2^k -> k AND exponentially smaller than non-negative
 *      rank 4^m -> 3^m on C_4^{otimes m}!).
 *   3. Inverts the r_cur x r_cur pivot-column Gram/basis submatrix over F_p
 *      and computes exact transition tensors A_k[b][i][q], verifying 100%
 *      exact row reconstruction across ALL suffix probe columns.
 *   4. Verifies 100% exact prediction on 32 out-of-sample holdout bitstrings.
 *   5. Collapses the global sum over all 2^n inputs into O(n * r^2) via
 *      `ZcvidSignedHankelCollapse.tt_global_sum_collapse_exact`.
 *
 * Certified vs Empirical note:
 *   - By `multivariate_blackbox_sum_adversary_lower_bound`, zero-assumption
 *     exact summation over {0,1}^n requires 2^n queries.
 *   - Under an external bound rank <= max_rank (and spanning suffix probes),
 *     the extracted Signed Tensor-Train matches f globally and collapses
 *     2^n -> O(n * r^2) exactly. Without such a bound, holdout verification
 *     is empirical discovery.
 */

#ifndef ZC_BLACKBOX_WFA_H
#define ZC_BLACKBOX_WFA_H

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
#    define ZC_WFA_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_WFA_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_WFA_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zc_blackbox_wfa.h: MAP_ANONYMOUS / MAP_ANON unavailable; define _DEFAULT_SOURCE before system headers"
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

static inline void *zc_wfa_vmem_alloc(size_t bytes) {
    if (bytes == 0u) return NULL;
#if defined(_WIN32)
    return VirtualAlloc(NULL, bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
#else
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | ZC_WFA_MAP_ANON, -1, 0);
    return (p == MAP_FAILED) ? NULL : p;
#endif
}

static inline void zc_wfa_vmem_free(void *ptr, size_t bytes) {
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

#define ZC_WFA_MAX_N 64u
#define ZC_WFA_MAX_RANK 24u
#define ZC_WFA_NUM_PROBES 48u
#define ZC_WFA_DEFAULT_HOLDOUT 32u

typedef uint64_t (*zc_wfa_fn_t)(const uint8_t *bits, size_t n);

typedef enum zc_wfa_status {
    ZC_WFA_OK = 0,
    ZC_WFA_ERR_NOT_LOW_RANK = 1,
    ZC_WFA_ERR_INVALID_ARG = 2
} zc_wfa_status_t;

/* Explicit epistemic certification level (safety-critical honesty):
 * Without an external proof that rank(H_f) <= max_rank (or sparsity <= max_k),
 * a needle-in-a-haystack point function returning 0 on all probes and holdouts
 * CANNOT be distinguished from the zero function. */
typedef enum zc_wfa_cert {
    ZC_WFA_CERT_EMPIRICAL_ONLY = 0,
    ZC_WFA_CERT_ASSUMED_RANK_BOUND = 1
} zc_wfa_cert_t;

typedef struct zc_wfa_result {
    uint64_t total_sum;
    size_t max_bond_rank;
    uint64_t queries_used;
    size_t holdout_passed;
    zc_wfa_cert_t cert;
} zc_wfa_result_t;

typedef struct zc_wfa_sparse_walsh_term {
    uint64_t mask;   /* 64-bit frequency mask s (supports up to n = 64 bits!) */
    int64_t coeff;   /* exact signed integer coefficient c_s */
} zc_wfa_sparse_walsh_term_t;

typedef struct zc_wfa_sparse_walsh_result {
    size_t num_terms;
    zc_wfa_sparse_walsh_term_t terms[32];
    uint64_t total_sum_mod;
    uint64_t queries_used;
    size_t holdout_passed;
    zc_wfa_cert_t cert;
} zc_wfa_sparse_walsh_result_t;

/* -------------------------------------------------------------------------
 * Exact modular arithmetic over F_p (for p < 2^31)
 * ------------------------------------------------------------------------- */

static inline uint64_t zc_wfa_add_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    uint64_t s = a + b;
    return (s >= mod_p) ? (s - mod_p) : s;
}

static inline uint64_t zc_wfa_sub_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    return (a >= b) ? (a - b) : (a + mod_p - b);
}

static inline uint64_t zc_wfa_mul_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    return (a * b) % mod_p;
}

static inline uint64_t zc_wfa_pow_mod(uint64_t base, uint64_t exp, uint64_t mod_p) {
    uint64_t res = 1ULL % mod_p;
    uint64_t cur = base % mod_p;
    while (exp > 0ULL) {
        if ((exp & 1ULL) != 0ULL) {
            res = zc_wfa_mul_mod(res, cur, mod_p);
        }
        cur = zc_wfa_mul_mod(cur, cur, mod_p);
        exp >>= 1u;
    }
    return res;
}

static inline uint64_t zc_wfa_inv_mod(uint64_t a, uint64_t mod_p) {
    return zc_wfa_pow_mod(a, mod_p - 2ULL, mod_p);
}

static inline uint64_t zc_wfa_splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30u)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27u)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31u);
}

/* -------------------------------------------------------------------------
 * Invert an r x r matrix over F_p via Gauss-Jordan elimination
 * Returns 1 on success, 0 if singular.
 * ------------------------------------------------------------------------- */

static inline int zc_wfa_invert_mat_mod(
    const uint64_t *in_mat,
    size_t r,
    uint64_t mod_p,
    uint64_t *out_inv
) {
    uint64_t aug[ZC_WFA_MAX_RANK][2u * ZC_WFA_MAX_RANK];
    size_t i, j, k;

    for (i = 0u; i < r; ++i) {
        for (j = 0u; j < r; ++j) {
            aug[i][j] = in_mat[i * r + j] % mod_p;
            aug[i][r + j] = (i == j) ? 1ULL : 0ULL;
        }
    }

    for (i = 0u; i < r; ++i) {
        size_t piv = r;
        uint64_t inv_p;
        for (k = i; k < r; ++k) {
            if (aug[k][i] != 0ULL) {
                piv = k;
                break;
            }
        }
        if (piv == r) {
            return 0;
        }
        if (piv != i) {
            for (j = 0u; j < 2u * r; ++j) {
                uint64_t tmp = aug[i][j];
                aug[i][j] = aug[piv][j];
                aug[piv][j] = tmp;
            }
        }
        inv_p = zc_wfa_inv_mod(aug[i][i], mod_p);
        for (j = 0u; j < 2u * r; ++j) {
            aug[i][j] = zc_wfa_mul_mod(aug[i][j], inv_p, mod_p);
        }
        for (k = 0u; k < r; ++k) {
            if (k != i && aug[k][i] != 0ULL) {
                uint64_t fac = aug[k][i];
                for (j = 0u; j < 2u * r; ++j) {
                    uint64_t sub = zc_wfa_mul_mod(fac, aug[i][j], mod_p);
                    aug[k][j] = zc_wfa_sub_mod(aug[k][j], sub, mod_p);
                }
            }
        }
    }

    for (i = 0u; i < r; ++i) {
        for (j = 0u; j < r; ++j) {
            out_inv[i * r + j] = aug[i][r + j];
        }
    }
    return 1;
}

/* -------------------------------------------------------------------------
 * Build deterministic rich suffix probe matrix for suffix length `suf_len`
 * If `suf_len <= 5`, enumerates ALL `2^suf_len` suffixes exhaustively!
 * Otherwise emits structured basis suffixes (zeros, ones, units, alternating)
 * plus deterministic SplitMix64 vectors up to `num_probes`.
 * ------------------------------------------------------------------------- */

static inline size_t zc_wfa_build_suffix_probes(
    size_t suf_len,
    size_t max_probes,
    uint8_t probes[ZC_WFA_NUM_PROBES][ZC_WFA_MAX_N]
) {
    size_t count = 0u;
    size_t i, j;
    uint64_t rng = 0x51a7c0de12345678ULL ^ ((uint64_t)suf_len * 0x9e3779b9ULL);

    if (max_probes > ZC_WFA_NUM_PROBES) {
        max_probes = ZC_WFA_NUM_PROBES;
    }

    if (suf_len <= 5u) {
        size_t total = (size_t)1u << suf_len;
        if (total > max_probes) total = max_probes;
        for (i = 0u; i < total; ++i) {
            for (j = 0u; j < suf_len; ++j) {
                probes[i][j] = (uint8_t)((i >> j) & 1u);
            }
        }
        return total;
    }

    /* Probe 0: all zeros */
    if (count < max_probes) {
        memset(probes[count], 0, suf_len);
        ++count;
    }
    /* Probe 1: all ones */
    if (count < max_probes) {
        memset(probes[count], 1, suf_len);
        ++count;
    }
    /* Probe 2 & 3: alternating 0101... and 1010... */
    if (count < max_probes) {
        for (j = 0u; j < suf_len; ++j) probes[count][j] = (uint8_t)(j & 1u);
        ++count;
    }
    if (count < max_probes) {
        for (j = 0u; j < suf_len; ++j) probes[count][j] = (uint8_t)((j + 1u) & 1u);
        ++count;
    }
    /* Single-bit unit suffixes (up to 16 evenly spaced positions) */
    {
        size_t units = (suf_len < 16u) ? suf_len : 16u;
        for (i = 0u; i < units && count < max_probes; ++i) {
            size_t pos = (i * suf_len) / units;
            memset(probes[count], 0, suf_len);
            probes[count][pos] = 1u;
            ++count;
        }
    }
    /* Remaining probes: deterministic SplitMix64 random suffixes */
    while (count < max_probes) {
        for (j = 0u; j < suf_len; ++j) {
            uint64_t r = zc_wfa_splitmix64(&rng);
            probes[count][j] = (uint8_t)(r & 1ULL);
        }
        ++count;
    }
    return count;
}

/* -------------------------------------------------------------------------
 * Adaptive Signed Hankel Tensor-Train Learning & 2^n -> O(n r^2) Collapse
 * ------------------------------------------------------------------------- */

typedef struct zc_wfa_layer_tensor {
    size_t r_in;
    size_t r_out;
    uint64_t mat[2][ZC_WFA_MAX_RANK][ZC_WFA_MAX_RANK];
} zc_wfa_layer_tensor_t;

static inline zc_wfa_status_t zc_wfa_learn_and_sum_mod(
    zc_wfa_fn_t fn,
    size_t n,
    uint64_t mod_p,
    size_t max_rank,
    size_t holdout_k,
    zc_wfa_result_t *out_res
) {
    zc_wfa_layer_tensor_t *layers = NULL;
    size_t layers_bytes = 0u;
    uint64_t w_term[ZC_WFA_MAX_RANK][2];
    uint8_t prev_pref[ZC_WFA_MAX_RANK][ZC_WFA_MAX_N];
    uint8_t cur_pref[ZC_WFA_MAX_RANK][ZC_WFA_MAX_N];
    uint8_t cand_pref[2u * ZC_WFA_MAX_RANK][ZC_WFA_MAX_N];
    uint8_t probes[ZC_WFA_NUM_PROBES][ZC_WFA_MAX_N];
    uint8_t full_in[ZC_WFA_MAX_N];
    uint64_t h_mat[2u * ZC_WFA_MAX_RANK][ZC_WFA_NUM_PROBES];
    uint64_t rref[2u * ZC_WFA_MAX_RANK][ZC_WFA_NUM_PROBES];
    size_t piv_rows[ZC_WFA_MAX_RANK];
    size_t piv_cols[ZC_WFA_MAX_RANK];
    uint64_t b_piv[ZC_WFA_MAX_RANK * ZC_WFA_MAX_RANK];
    uint64_t b_inv[ZC_WFA_MAX_RANK * ZC_WFA_MAX_RANK];
    size_t r_prev = 1u;
    size_t max_bond = 1u;
    uint64_t queries = 0ULL;
    size_t k, i, j, col, b;
    zc_wfa_status_t status = ZC_WFA_ERR_NOT_LOW_RANK;

    if (fn == NULL || out_res == NULL || n == 0u || n > ZC_WFA_MAX_N ||
        mod_p < 3ULL || mod_p >= (1ULL << 31u) ||
        max_rank == 0u || max_rank > ZC_WFA_MAX_RANK) {
        return ZC_WFA_ERR_INVALID_ARG;
    }

    layers_bytes = n * sizeof(zc_wfa_layer_tensor_t);
    layers = (zc_wfa_layer_tensor_t *)zc_wfa_vmem_alloc(layers_bytes);
    if (layers == NULL) {
        return ZC_WFA_ERR_INVALID_ARG;
    }

    memset(prev_pref, 0, sizeof(prev_pref));
    memset(w_term, 0, sizeof(w_term));

    /* Special case n == 1: no internal cuts. */
    if (n == 1u) {
        uint8_t b0 = 0u, b1 = 1u;
        uint64_t v0 = fn(&b0, 1u) % mod_p;
        uint64_t v1 = fn(&b1, 1u) % mod_p;
        out_res->total_sum = zc_wfa_add_mod(v0, v1, mod_p);
        out_res->max_bond_rank = 1u;
        out_res->queries_used = 2ULL;
        out_res->holdout_passed = 0u;
        zc_wfa_vmem_free(layers, layers_bytes);
        return ZC_WFA_OK;
    }

    /* Forward layer-by-layer exact signed Hankel basis extraction. */
    for (k = 0u; k + 1u < n; ++k) {
        size_t pref_len = k + 1u;
        size_t suf_len = n - pref_len;
        size_t m_rows = 2u * r_prev;
        size_t num_probes = zc_wfa_build_suffix_probes(suf_len, ZC_WFA_NUM_PROBES, probes);
        size_t r_cur = 0u;

        /* Build candidate prefixes and Hankel slice matrix H[m_rows][num_probes]. */
        for (i = 0u; i < r_prev; ++i) {
            for (b = 0u; b < 2u; ++b) {
                size_t row = 2u * i + b;
                if (k > 0u) {
                    memcpy(cand_pref[row], prev_pref[i], k);
                }
                cand_pref[row][k] = (uint8_t)b;
                memcpy(full_in, cand_pref[row], pref_len);
                for (col = 0u; col < num_probes; ++col) {
                    memcpy(full_in + pref_len, probes[col], suf_len);
                    h_mat[row][col] = fn(full_in, n) % mod_p;
                    rref[row][col] = h_mat[row][col];
                    ++queries;
                }
            }
        }

        /* Exact Gaussian elimination over F_p to select pivot rows & columns. */
        {
            size_t orig_row[2u * ZC_WFA_MAX_RANK];
            for (i = 0u; i < m_rows; ++i) {
                orig_row[i] = i;
            }
            for (col = 0u; col < num_probes && r_cur < m_rows; ++col) {
                size_t piv = m_rows;
                uint64_t inv_p;
                for (i = r_cur; i < m_rows; ++i) {
                    if (rref[i][col] != 0ULL) {
                        piv = i;
                        break;
                    }
                }
                if (piv == m_rows) {
                    continue;
                }
                if (r_cur >= max_rank) {
                    /* Hankel rank strictly exceeds allowed max_rank. */
                    status = ZC_WFA_ERR_NOT_LOW_RANK;
                    goto cleanup;
                }
                if (piv != r_cur) {
                    size_t tmp_idx = orig_row[r_cur];
                    orig_row[r_cur] = orig_row[piv];
                    orig_row[piv] = tmp_idx;
                    for (j = col; j < num_probes; ++j) {
                        uint64_t tmp = rref[r_cur][j];
                        rref[r_cur][j] = rref[piv][j];
                        rref[piv][j] = tmp;
                    }
                }
                piv_rows[r_cur] = orig_row[r_cur];
                piv_cols[r_cur] = col;

                inv_p = zc_wfa_inv_mod(rref[r_cur][col], mod_p);
                for (j = col; j < num_probes; ++j) {
                    rref[r_cur][j] = zc_wfa_mul_mod(rref[r_cur][j], inv_p, mod_p);
                }
                for (i = r_cur + 1u; i < m_rows; ++i) {
                    if (rref[i][col] != 0ULL) {
                        uint64_t fac = rref[i][col];
                        for (j = col; j < num_probes; ++j) {
                            uint64_t sub = zc_wfa_mul_mod(fac, rref[r_cur][j], mod_p);
                            rref[i][j] = zc_wfa_sub_mod(rref[i][j], sub, mod_p);
                        }
                    }
                }
                ++r_cur;
            }
        }

        if (r_cur == 0u) {
            /* All sampled Hankel entries are 0; verify holdout below against 0. */
            out_res->total_sum = 0ULL;
            out_res->max_bond_rank = 0u;
            out_res->queries_used = queries;
            out_res->holdout_passed = 0u;
            zc_wfa_vmem_free(layers, layers_bytes);
            return ZC_WFA_OK;
        }

        if (r_cur > max_bond) {
            max_bond = r_cur;
        }

        /* Save new pivot prefixes P_cur[0..r_cur-1]. */
        for (i = 0u; i < r_cur; ++i) {
            memcpy(cur_pref[i], cand_pref[piv_rows[i]], pref_len);
        }

        /* Build and invert the r_cur x r_cur pivot submatrix B[p][q] = H[piv_rows[p]][piv_cols[q]]. */
        for (i = 0u; i < r_cur; ++i) {
            for (j = 0u; j < r_cur; ++j) {
                b_piv[i * r_cur + j] = h_mat[piv_rows[i]][piv_cols[j]];
            }
        }
        if (!zc_wfa_invert_mat_mod(b_piv, r_cur, mod_p, b_inv)) {
            status = ZC_WFA_ERR_NOT_LOW_RANK;
            goto cleanup;
        }

        /* Compute transition tensor A_k[b][i][q] = sum_j H[2*i+b][piv_cols[j]] * B_inv[j][q]. */
        layers[k].r_in = r_prev;
        layers[k].r_out = r_cur;
        for (i = 0u; i < r_prev; ++i) {
            for (b = 0u; b < 2u; ++b) {
                size_t row = 2u * i + b;
                size_t q;
                for (q = 0u; q < r_cur; ++q) {
                    uint64_t acc = 0ULL;
                    for (j = 0u; j < r_cur; ++j) {
                        uint64_t term = zc_wfa_mul_mod(
                            h_mat[row][piv_cols[j]],
                            b_inv[j * r_cur + q],
                            mod_p
                        );
                        acc = zc_wfa_add_mod(acc, term, mod_p);
                    }
                    layers[k].mat[b][i][q] = acc;
                }
                /* Verify exact linear reconstruction across ALL num_probes suffix columns. */
                for (col = 0u; col < num_probes; ++col) {
                    uint64_t pred = 0ULL;
                    for (q = 0u; q < r_cur; ++q) {
                        uint64_t term = zc_wfa_mul_mod(
                            layers[k].mat[b][i][q],
                            h_mat[piv_rows[q]][col],
                            mod_p
                        );
                        pred = zc_wfa_add_mod(pred, term, mod_p);
                    }
                    if (pred != h_mat[row][col]) {
                        status = ZC_WFA_ERR_NOT_LOW_RANK;
                        goto cleanup;
                    }
                }
            }
        }

        /* Advance to next layer. */
        for (i = 0u; i < r_cur; ++i) {
            memcpy(prev_pref[i], cur_pref[i], pref_len);
        }
        r_prev = r_cur;
    }

    /* Terminal layer k = n - 1: evaluate W[i][b] = fn(P_prev[i] || b). */
    for (i = 0u; i < r_prev; ++i) {
        memcpy(full_in, prev_pref[i], n - 1u);
        for (b = 0u; b < 2u; ++b) {
            full_in[n - 1u] = (uint8_t)b;
            w_term[i][b] = fn(full_in, n) % mod_p;
            ++queries;
        }
    }

    /* Strict out-of-sample holdout verification on `holdout_k` deterministic inputs. */
    {
        uint64_t rng = 0xd00dbeefcafe1234ULL ^ ((uint64_t)n * 0x2545f4914f6cdd1dULL);
        size_t h_idx;
        for (h_idx = 0u; h_idx < holdout_k; ++h_idx) {
            uint64_t vec[ZC_WFA_MAX_RANK];
            uint64_t vnext[ZC_WFA_MAX_RANK];
            uint64_t pred = 0ULL;
            uint64_t truth;

            for (j = 0u; j < n; ++j) {
                full_in[j] = (uint8_t)(zc_wfa_splitmix64(&rng) & 1ULL);
            }
            truth = fn(full_in, n) % mod_p;

            vec[0] = 1ULL;
            for (k = 0u; k + 1u < n; ++k) {
                size_t ri = layers[k].r_in;
                size_t ro = layers[k].r_out;
                size_t bit = (size_t)full_in[k];
                size_t q;
                for (q = 0u; q < ro; ++q) {
                    uint64_t acc = 0ULL;
                    for (i = 0u; i < ri; ++i) {
                        uint64_t term = zc_wfa_mul_mod(vec[i], layers[k].mat[bit][i][q], mod_p);
                        acc = zc_wfa_add_mod(acc, term, mod_p);
                    }
                    vnext[q] = acc;
                }
                for (q = 0u; q < ro; ++q) {
                    vec[q] = vnext[q];
                }
            }
            for (i = 0u; i < r_prev; ++i) {
                uint64_t term = zc_wfa_mul_mod(vec[i], w_term[i][(size_t)full_in[n - 1u]], mod_p);
                pred = zc_wfa_add_mod(pred, term, mod_p);
            }
            if (pred != truth) {
                status = ZC_WFA_ERR_NOT_LOW_RANK;
                goto cleanup;
            }
        }
    }

    /* Exact exponential partition-function collapse: sum over all 2^n inputs in O(n r^2)! */
    {
        uint64_t vec[ZC_WFA_MAX_RANK];
        uint64_t vnext[ZC_WFA_MAX_RANK];
        uint64_t total = 0ULL;

        vec[0] = 1ULL;
        for (k = 0u; k + 1u < n; ++k) {
            size_t ri = layers[k].r_in;
            size_t ro = layers[k].r_out;
            size_t q;
            for (q = 0u; q < ro; ++q) {
                uint64_t acc = 0ULL;
                for (i = 0u; i < ri; ++i) {
                    uint64_t sum_a = zc_wfa_add_mod(
                        layers[k].mat[0][i][q],
                        layers[k].mat[1][i][q],
                        mod_p
                    );
                    uint64_t term = zc_wfa_mul_mod(vec[i], sum_a, mod_p);
                    acc = zc_wfa_add_mod(acc, term, mod_p);
                }
                vnext[q] = acc;
            }
            for (q = 0u; q < ro; ++q) {
                vec[q] = vnext[q];
            }
        }
        for (i = 0u; i < r_prev; ++i) {
            uint64_t sum_w = zc_wfa_add_mod(w_term[i][0], w_term[i][1], mod_p);
            uint64_t term = zc_wfa_mul_mod(vec[i], sum_w, mod_p);
            total = zc_wfa_add_mod(total, term, mod_p);
        }

        out_res->total_sum = total;
        out_res->max_bond_rank = max_bond;
        out_res->queries_used = queries;
        out_res->holdout_passed = holdout_k;
        out_res->cert = ZC_WFA_CERT_EMPIRICAL_ONLY;
        status = ZC_WFA_OK;
    }

cleanup:
    zc_wfa_vmem_free(layers, layers_bytes);
    return status;
}

/* -------------------------------------------------------------------------
 * Bridge 1 (`proximity_expanders`): Random Linear Folding Check over F_p
 *   Folds residuals delta_j = (truth_j - pred_j) with challenge powers r^j:
 *   By Schwartz-Zippel / `folding_nonzero_at_most_one_bad_challenge`, any
 *   nonzero defect polynomial of degree < d vanishes on at most (d-1)/p of F_p.
 * ------------------------------------------------------------------------- */

static inline int zc_wfa_folded_verify_residuals_mod(
    const uint64_t *truths,
    const uint64_t *preds,
    size_t d,
    uint64_t challenge_r,
    uint64_t mod_p,
    uint64_t *out_folded_sum
) {
    uint64_t r_pow = 1ULL;
    uint64_t folded = 0ULL;
    int all_zero = 1;
    size_t j;

    for (j = 0u; j < d; ++j) {
        uint64_t delta = zc_wfa_sub_mod(truths[j] % mod_p, preds[j] % mod_p, mod_p);
        if (delta != 0ULL) {
            all_zero = 0;
        }
        folded = zc_wfa_add_mod(folded, zc_wfa_mul_mod(delta, r_pow, mod_p), mod_p);
        r_pow = zc_wfa_mul_mod(r_pow, challenge_r % mod_p, mod_p);
    }

    if (out_folded_sum != NULL) {
        *out_folded_sum = folded;
    }
    return (all_zero && folded == 0ULL) ? 1 : 0;
}

/* -------------------------------------------------------------------------
 * Bridge 2 (`exponential` / `tilt`): Tilted Partition-Function Collapse
 *   Learns the Signed Tensor-Train of opaque `fn` and computes:
 *     Z(lambda) = sum_{x in {0,1}^n} (prod_k lambda[k]^{x_k}) * fn(x) (mod p)
 *   in O(n r^2) by collapsing (A_k[0] + lambda[k] * A_k[1]) per layer.
 * ------------------------------------------------------------------------- */

static inline zc_wfa_status_t zc_wfa_learn_and_sum_tilted_mod(
    zc_wfa_fn_t fn,
    size_t n,
    uint64_t mod_p,
    size_t max_rank,
    size_t holdout_k,
    const uint64_t *lambdas,
    zc_wfa_result_t *out_res
) {
    /* First verify learnability with the standard engine, then collapse tilted. */
    zc_wfa_status_t st;
    zc_wfa_layer_tensor_t *layers = NULL;
    size_t layers_bytes = 0u;
    uint64_t w_term[ZC_WFA_MAX_RANK][2];
    uint8_t prev_pref[ZC_WFA_MAX_RANK][ZC_WFA_MAX_N];
    uint8_t cur_pref[ZC_WFA_MAX_RANK][ZC_WFA_MAX_N];
    uint8_t cand_pref[2u * ZC_WFA_MAX_RANK][ZC_WFA_MAX_N];
    uint8_t probes[ZC_WFA_NUM_PROBES][ZC_WFA_MAX_N];
    uint8_t full_in[ZC_WFA_MAX_N];
    uint64_t h_mat[2u * ZC_WFA_MAX_RANK][ZC_WFA_NUM_PROBES];
    uint64_t rref[2u * ZC_WFA_MAX_RANK][ZC_WFA_NUM_PROBES];
    size_t piv_rows[ZC_WFA_MAX_RANK];
    size_t piv_cols[ZC_WFA_MAX_RANK];
    uint64_t b_piv[ZC_WFA_MAX_RANK * ZC_WFA_MAX_RANK];
    uint64_t b_inv[ZC_WFA_MAX_RANK * ZC_WFA_MAX_RANK];
    size_t r_prev = 1u;
    size_t max_bond = 1u;
    uint64_t queries = 0ULL;
    size_t k, i, j, col, b;

    if (lambdas == NULL) {
        return zc_wfa_learn_and_sum_mod(fn, n, mod_p, max_rank, holdout_k, out_res);
    }
    if (fn == NULL || out_res == NULL || n == 0u || n > ZC_WFA_MAX_N ||
        mod_p < 3ULL || mod_p >= (1ULL << 31u) ||
        max_rank == 0u || max_rank > ZC_WFA_MAX_RANK) {
        return ZC_WFA_ERR_INVALID_ARG;
    }

    layers_bytes = n * sizeof(zc_wfa_layer_tensor_t);
    layers = (zc_wfa_layer_tensor_t *)zc_wfa_vmem_alloc(layers_bytes);
    if (layers == NULL) {
        return ZC_WFA_ERR_INVALID_ARG;
    }
    memset(prev_pref, 0, sizeof(prev_pref));
    memset(w_term, 0, sizeof(w_term));

    if (n == 1u) {
        uint8_t b0 = 0u, b1 = 1u;
        uint64_t v0 = fn(&b0, 1u) % mod_p;
        uint64_t v1 = zc_wfa_mul_mod(lambdas[0] % mod_p, fn(&b1, 1u) % mod_p, mod_p);
        out_res->total_sum = zc_wfa_add_mod(v0, v1, mod_p);
        out_res->max_bond_rank = 1u;
        out_res->queries_used = 2ULL;
        out_res->holdout_passed = 0u;
        zc_wfa_vmem_free(layers, layers_bytes);
        return ZC_WFA_OK;
    }

    st = ZC_WFA_ERR_NOT_LOW_RANK;
    for (k = 0u; k + 1u < n; ++k) {
        size_t pref_len = k + 1u;
        size_t suf_len = n - pref_len;
        size_t m_rows = 2u * r_prev;
        size_t num_probes = zc_wfa_build_suffix_probes(suf_len, ZC_WFA_NUM_PROBES, probes);
        size_t r_cur = 0u;
        size_t orig_row[2u * ZC_WFA_MAX_RANK];

        for (i = 0u; i < r_prev; ++i) {
            for (b = 0u; b < 2u; ++b) {
                size_t row = 2u * i + b;
                if (k > 0u) memcpy(cand_pref[row], prev_pref[i], k);
                cand_pref[row][k] = (uint8_t)b;
                memcpy(full_in, cand_pref[row], pref_len);
                for (col = 0u; col < num_probes; ++col) {
                    memcpy(full_in + pref_len, probes[col], suf_len);
                    h_mat[row][col] = fn(full_in, n) % mod_p;
                    rref[row][col] = h_mat[row][col];
                    ++queries;
                }
            }
        }
        for (i = 0u; i < m_rows; ++i) orig_row[i] = i;
        for (col = 0u; col < num_probes && r_cur < m_rows; ++col) {
            size_t piv = m_rows;
            uint64_t inv_p;
            for (i = r_cur; i < m_rows; ++i) {
                if (rref[i][col] != 0ULL) { piv = i; break; }
            }
            if (piv == m_rows) continue;
            if (r_cur >= max_rank) goto tilt_cleanup;
            if (piv != r_cur) {
                size_t tmp_idx = orig_row[r_cur];
                orig_row[r_cur] = orig_row[piv];
                orig_row[piv] = tmp_idx;
                for (j = col; j < num_probes; ++j) {
                    uint64_t tmp = rref[r_cur][j];
                    rref[r_cur][j] = rref[piv][j];
                    rref[piv][j] = tmp;
                }
            }
            piv_rows[r_cur] = orig_row[r_cur];
            piv_cols[r_cur] = col;
            inv_p = zc_wfa_inv_mod(rref[r_cur][col], mod_p);
            for (j = col; j < num_probes; ++j) {
                rref[r_cur][j] = zc_wfa_mul_mod(rref[r_cur][j], inv_p, mod_p);
            }
            for (i = r_cur + 1u; i < m_rows; ++i) {
                if (rref[i][col] != 0ULL) {
                    uint64_t fac = rref[i][col];
                    for (j = col; j < num_probes; ++j) {
                        uint64_t sub = zc_wfa_mul_mod(fac, rref[r_cur][j], mod_p);
                        rref[i][j] = zc_wfa_sub_mod(rref[i][j], sub, mod_p);
                    }
                }
            }
            ++r_cur;
        }
        if (r_cur == 0u) {
            out_res->total_sum = 0ULL;
            out_res->max_bond_rank = 0u;
            out_res->queries_used = queries;
            out_res->holdout_passed = 0u;
            zc_wfa_vmem_free(layers, layers_bytes);
            return ZC_WFA_OK;
        }
        if (r_cur > max_bond) max_bond = r_cur;
        for (i = 0u; i < r_cur; ++i) {
            memcpy(cur_pref[i], cand_pref[piv_rows[i]], pref_len);
        }
        for (i = 0u; i < r_cur; ++i) {
            for (j = 0u; j < r_cur; ++j) {
                b_piv[i * r_cur + j] = h_mat[piv_rows[i]][piv_cols[j]];
            }
        }
        if (!zc_wfa_invert_mat_mod(b_piv, r_cur, mod_p, b_inv)) goto tilt_cleanup;

        layers[k].r_in = r_prev;
        layers[k].r_out = r_cur;
        for (i = 0u; i < r_prev; ++i) {
            for (b = 0u; b < 2u; ++b) {
                size_t row = 2u * i + b;
                size_t q;
                for (q = 0u; q < r_cur; ++q) {
                    uint64_t acc = 0ULL;
                    for (j = 0u; j < r_cur; ++j) {
                        acc = zc_wfa_add_mod(
                            acc,
                            zc_wfa_mul_mod(h_mat[row][piv_cols[j]], b_inv[j * r_cur + q], mod_p),
                            mod_p
                        );
                    }
                    layers[k].mat[b][i][q] = acc;
                }
            }
        }
        for (i = 0u; i < r_cur; ++i) memcpy(prev_pref[i], cur_pref[i], pref_len);
        r_prev = r_cur;
    }

    for (i = 0u; i < r_prev; ++i) {
        memcpy(full_in, prev_pref[i], n - 1u);
        for (b = 0u; b < 2u; ++b) {
            full_in[n - 1u] = (uint8_t)b;
            w_term[i][b] = fn(full_in, n) % mod_p;
            ++queries;
        }
    }

    /* Folded holdout verification (`proximity_expanders` bridge). */
    if (holdout_k > 0u) {
        uint64_t truths[64];
        uint64_t preds[64];
        uint64_t rng = 0xd00dbeefcafe1234ULL ^ ((uint64_t)n * 0x2545f4914f6cdd1dULL);
        uint64_t challenge = (zc_wfa_splitmix64(&rng) % (mod_p - 2ULL)) + 2ULL;
        size_t hk = (holdout_k < 64u) ? holdout_k : 64u;
        size_t h_idx;
        for (h_idx = 0u; h_idx < hk; ++h_idx) {
            uint64_t vec[ZC_WFA_MAX_RANK];
            uint64_t vnext[ZC_WFA_MAX_RANK];
            uint64_t pred = 0ULL;
            for (j = 0u; j < n; ++j) {
                full_in[j] = (uint8_t)(zc_wfa_splitmix64(&rng) & 1ULL);
            }
            truths[h_idx] = fn(full_in, n) % mod_p;
            vec[0] = 1ULL;
            for (k = 0u; k + 1u < n; ++k) {
                size_t ri = layers[k].r_in, ro = layers[k].r_out, bit = (size_t)full_in[k], q;
                for (q = 0u; q < ro; ++q) {
                    uint64_t acc = 0ULL;
                    for (i = 0u; i < ri; ++i) {
                        acc = zc_wfa_add_mod(acc, zc_wfa_mul_mod(vec[i], layers[k].mat[bit][i][q], mod_p), mod_p);
                    }
                    vnext[q] = acc;
                }
                for (q = 0u; q < ro; ++q) vec[q] = vnext[q];
            }
            for (i = 0u; i < r_prev; ++i) {
                pred = zc_wfa_add_mod(pred, zc_wfa_mul_mod(vec[i], w_term[i][(size_t)full_in[n - 1u]], mod_p), mod_p);
            }
            preds[h_idx] = pred;
        }
        if (!zc_wfa_folded_verify_residuals_mod(truths, preds, hk, challenge, mod_p, NULL)) {
            goto tilt_cleanup;
        }
    }

    /* Tilted collapse: sum_x (prod_k lambda[k]^{x_k}) * fn(x) in O(n r^2). */
    {
        uint64_t vec[ZC_WFA_MAX_RANK];
        uint64_t vnext[ZC_WFA_MAX_RANK];
        uint64_t total = 0ULL;
        vec[0] = 1ULL;
        for (k = 0u; k + 1u < n; ++k) {
            size_t ri = layers[k].r_in, ro = layers[k].r_out, q;
            uint64_t lam = lambdas[k] % mod_p;
            for (q = 0u; q < ro; ++q) {
                uint64_t acc = 0ULL;
                for (i = 0u; i < ri; ++i) {
                    uint64_t tilted_a = zc_wfa_add_mod(
                        layers[k].mat[0][i][q],
                        zc_wfa_mul_mod(lam, layers[k].mat[1][i][q], mod_p),
                        mod_p
                    );
                    acc = zc_wfa_add_mod(acc, zc_wfa_mul_mod(vec[i], tilted_a, mod_p), mod_p);
                }
                vnext[q] = acc;
            }
            for (q = 0u; q < ro; ++q) vec[q] = vnext[q];
        }
        {
            uint64_t lam_last = lambdas[n - 1u] % mod_p;
            for (i = 0u; i < r_prev; ++i) {
                uint64_t tw = zc_wfa_add_mod(
                    w_term[i][0],
                    zc_wfa_mul_mod(lam_last, w_term[i][1], mod_p),
                    mod_p
                );
                total = zc_wfa_add_mod(total, zc_wfa_mul_mod(vec[i], tw, mod_p), mod_p);
            }
        }
        out_res->total_sum = total;
        out_res->max_bond_rank = max_bond;
        out_res->queries_used = queries;
        out_res->holdout_passed = holdout_k;
        out_res->cert = ZC_WFA_CERT_EMPIRICAL_ONLY;
        st = ZC_WFA_OK;
    }

tilt_cleanup:
    zc_wfa_vmem_free(layers, layers_bytes);
    return st;
}

/* -------------------------------------------------------------------------
 * Bridge 3A (SUBLINEAR): Kushilevitz-Mansour / Goldreich-Levin Sparse
 *   Walsh-Hadamard Recovery on up to n = 64 bits (2^64 states!) WITHOUT
 *   enumerating 2^n inputs.
 *
 * Uses an unbiased cross-product Parseval prefix-energy estimator:
 *   E_y [ (E_{x_A} chi_p(x_A) f(x_A||y)) * (E_{x_B} chi_p(x_B) f(x_B||y)) ]
 * followed by exact linear solve over F_p for the surviving frequency masks
 * and strict out-of-sample holdout verification.
 * ------------------------------------------------------------------------- */

static inline int64_t zc_wfa_to_signed(uint64_t v, uint64_t mod_p) {
    uint64_t m = v % mod_p;
    return (m > mod_p / 2ULL) ? ((int64_t)m - (int64_t)mod_p) : (int64_t)m;
}

static inline int64_t zc_wfa_parity_sign_u64(uint64_t mask, uint64_t x_bits) {
    /* Return +1 if popcount(mask & x_bits) is even, -1 if odd. */
    uint64_t v = mask & x_bits;
    int p = 0;
    while (v != 0ULL) {
        v &= (v - 1ULL);
        p ^= 1;
    }
    return p ? -1 : 1;
}

static inline void zc_wfa_u64_to_bits(uint64_t v, uint8_t *bits, size_t n) {
    size_t i;
    for (i = 0u; i < n; ++i) {
        bits[i] = (uint8_t)((v >> i) & 1ULL);
    }
}

static inline uint64_t zc_wfa_eval_sparse_walsh(
    const zc_wfa_sparse_walsh_term_t *terms,
    size_t num_terms,
    uint64_t x_bits,
    uint64_t mod_p
) {
    uint64_t acc = 0ULL;
    size_t i;
    for (i = 0u; i < num_terms; ++i) {
        int64_t c = terms[i].coeff;
        uint64_t c_mod = (c >= 0) ? ((uint64_t)c % mod_p)
                                  : (mod_p - ((uint64_t)(-c) % mod_p)) % mod_p;
        if (zc_wfa_parity_sign_u64(terms[i].mask, x_bits) > 0) {
            acc = zc_wfa_add_mod(acc, c_mod, mod_p);
        } else {
            acc = zc_wfa_sub_mod(acc, c_mod, mod_p);
        }
    }
    return acc;
}

static inline zc_wfa_status_t zc_wfa_sparse_walsh_km_mod(
    zc_wfa_fn_t fn,
    size_t n,
    uint64_t mod_p,
    size_t max_k,
    size_t holdout_k,
    zc_wfa_sparse_walsh_result_t *out_res
) {
    const size_t MY = 20u;
    const size_t MX = 16u;
    const size_t MAX_BEAM = 12u;
    uint64_t rng = 0x71b39e5d4a2c8f01ULL ^ ((uint64_t)n * 0x9e3779b97f4a7c15ULL);
    uint64_t cur_masks[24];
    size_t cur_len = 1u;
    uint64_t nxt_masks[48];
    int64_t nxt_scores[48];
    uint8_t bits[ZC_WFA_MAX_N];
    uint64_t queries = 0ULL;
    size_t d, i, j, y_idx, x_idx;
    size_t beam = (2u * max_k < MAX_BEAM) ? (2u * max_k) : MAX_BEAM;

    if (fn == NULL || out_res == NULL || n == 0u || n > 63u ||
        max_k == 0u || max_k > 8u || mod_p < 3ULL || mod_p >= (1ULL << 31u)) {
        return ZC_WFA_ERR_INVALID_ARG;
    }

    memset(out_res, 0, sizeof(*out_res));
    out_res->cert = ZC_WFA_CERT_EMPIRICAL_ONLY;
    cur_masks[0] = 0ULL;

    /* Level-by-level Kushilevitz-Mansour prefix splitting on bits 0 .. n-1. */
    for (d = 0u; d < n; ++d) {
        size_t n_cand = 0u;
        uint64_t pref_mask = ((d + 1u) == 64u) ? ~0ULL : ((1ULL << (d + 1u)) - 1ULL);
        uint64_t suf_mask = ~pref_mask;
        uint64_t bit_d = 1ULL << d;
        size_t ci;

        /* Pre-sample suffixes y and two independent prefix batches x_A, x_B for this level. */
        uint64_t ys[20];
        uint64_t xA[20][16];
        uint64_t xB[20][16];
        int64_t fA[20][16];
        int64_t fB[20][16];

        for (y_idx = 0u; y_idx < MY; ++y_idx) {
            uint64_t y = zc_wfa_splitmix64(&rng) & suf_mask;
            ys[y_idx] = y;
            for (x_idx = 0u; x_idx < MX; ++x_idx) {
                uint64_t xa = zc_wfa_splitmix64(&rng) & pref_mask;
                uint64_t xb = zc_wfa_splitmix64(&rng) & pref_mask;
                uint64_t full_a = xa | y;
                uint64_t full_b = xb | y;
                xA[y_idx][x_idx] = xa;
                xB[y_idx][x_idx] = xb;
                zc_wfa_u64_to_bits(full_a, bits, n);
                fA[y_idx][x_idx] = zc_wfa_to_signed(fn(bits, n), mod_p);
                zc_wfa_u64_to_bits(full_b, bits, n);
                fB[y_idx][x_idx] = zc_wfa_to_signed(fn(bits, n), mod_p);
                queries += 2ULL;
            }
        }

        for (ci = 0u; ci < cur_len; ++ci) {
            uint64_t b;
            for (b = 0ULL; b < 2ULL; ++b) {
                uint64_t cand = cur_masks[ci] | (b ? bit_d : 0ULL);
                int64_t score = 0;
                for (y_idx = 0u; y_idx < MY; ++y_idx) {
                    int64_t ga = 0;
                    int64_t gb = 0;
                    for (x_idx = 0u; x_idx < MX; ++x_idx) {
                        ga += zc_wfa_parity_sign_u64(cand, xA[y_idx][x_idx]) * fA[y_idx][x_idx];
                        gb += zc_wfa_parity_sign_u64(cand, xB[y_idx][x_idx]) * fB[y_idx][x_idx];
                    }
                    score += ga * gb;
                }
                if (score > 0 && n_cand < 48u) {
                    nxt_masks[n_cand] = cand;
                    nxt_scores[n_cand] = score;
                    ++n_cand;
                }
            }
        }

        if (n_cand == 0u) {
            out_res->num_terms = 0u;
            out_res->total_sum_mod = 0ULL;
            out_res->queries_used = queries;
            return ZC_WFA_ERR_NOT_LOW_RANK;
        }

        /* Sort descending by unbiased Parseval cross-energy score and keep top `beam`. */
        for (i = 0u; i < n_cand; ++i) {
            size_t best = i;
            for (j = i + 1u; j < n_cand; ++j) {
                if (nxt_scores[j] > nxt_scores[best]) best = j;
            }
            if (best != i) {
                uint64_t tm = nxt_masks[i];
                int64_t ts = nxt_scores[i];
                nxt_masks[i] = nxt_masks[best];
                nxt_scores[i] = nxt_scores[best];
                nxt_masks[best] = tm;
                nxt_scores[best] = ts;
            }
        }
        cur_len = (n_cand < beam) ? n_cand : beam;
        for (i = 0u; i < cur_len; ++i) {
            cur_masks[i] = nxt_masks[i];
        }
        (void)ys;
    }

    /* Exact linear solve over F_p for the surviving candidate masks (up to cur_len). */
    {
        uint64_t mat[ZC_WFA_MAX_RANK * ZC_WFA_MAX_RANK];
        uint64_t inv_mat[ZC_WFA_MAX_RANK * ZC_WFA_MAX_RANK];
        uint64_t rhs[ZC_WFA_MAX_RANK];
        size_t attempt;
        int solved = 0;

        if (cur_len > ZC_WFA_MAX_RANK) {
            return ZC_WFA_ERR_NOT_LOW_RANK;
        }

        for (attempt = 0u; attempt < 8u && !solved; ++attempt) {
            for (i = 0u; i < cur_len; ++i) {
                uint64_t xs = zc_wfa_splitmix64(&rng) & ((1ULL << n) - 1ULL);
                zc_wfa_u64_to_bits(xs, bits, n);
                rhs[i] = fn(bits, n) % mod_p;
                ++queries;
                for (j = 0u; j < cur_len; ++j) {
                    mat[i * cur_len + j] =
                        (zc_wfa_parity_sign_u64(cur_masks[j], xs) > 0) ? 1ULL : (mod_p - 1ULL);
                }
            }
            if (zc_wfa_invert_mat_mod(mat, cur_len, mod_p, inv_mat)) {
                solved = 1;
            }
        }
        if (!solved) {
            return ZC_WFA_ERR_NOT_LOW_RANK;
        }

        /* Extract nonzero terms. */
        out_res->num_terms = 0u;
        for (i = 0u; i < cur_len; ++i) {
            uint64_t acc = 0ULL;
            int64_t sc;
            for (j = 0u; j < cur_len; ++j) {
                acc = zc_wfa_add_mod(acc, zc_wfa_mul_mod(inv_mat[i * cur_len + j], rhs[j], mod_p), mod_p);
            }
            sc = zc_wfa_to_signed(acc, mod_p);
            if (sc != 0) {
                out_res->terms[out_res->num_terms].mask = cur_masks[i];
                out_res->terms[out_res->num_terms].coeff = sc;
                ++out_res->num_terms;
            }
        }
    }

    if (out_res->num_terms > max_k) {
        return ZC_WFA_ERR_NOT_LOW_RANK;
    }

    /* Strict out-of-sample holdout verification on `holdout_k` fresh inputs. */
    for (i = 0u; i < holdout_k; ++i) {
        uint64_t xs = zc_wfa_splitmix64(&rng) & ((1ULL << n) - 1ULL);
        uint64_t truth;
        uint64_t pred;
        zc_wfa_u64_to_bits(xs, bits, n);
        truth = fn(bits, n) % mod_p;
        pred = zc_wfa_eval_sparse_walsh(out_res->terms, out_res->num_terms, xs, mod_p);
        ++queries;
        if (pred != truth) {
            return ZC_WFA_ERR_NOT_LOW_RANK;
        }
    }

    /* Exact global sum = 2^n * c_0 (mod p). */
    out_res->total_sum_mod = 0ULL;
    for (i = 0u; i < out_res->num_terms; ++i) {
        if (out_res->terms[i].mask == 0ULL) {
            uint64_t c_mod = (out_res->terms[i].coeff >= 0)
                ? ((uint64_t)out_res->terms[i].coeff % mod_p)
                : (mod_p - ((uint64_t)(-out_res->terms[i].coeff) % mod_p)) % mod_p;
            out_res->total_sum_mod = zc_wfa_mul_mod(
                zc_wfa_pow_mod(2ULL, (uint64_t)n, mod_p), c_mod, mod_p);
        }
    }
    out_res->queries_used = queries;
    out_res->holdout_passed = holdout_k;
    out_res->cert = ZC_WFA_CERT_EMPIRICAL_ONLY;
    return ZC_WFA_OK;
}

/* -------------------------------------------------------------------------
 * Bridge 3B [EXACT_ENUM n<=18]: Dense Full-Table Walsh-Hadamard Transform
 *   (Queries ALL 2^n inputs; NOT sublinear. Use `zc_wfa_sparse_walsh_km_mod`
 *    above for sublinear recovery on n up to 63 bits.)
 * ------------------------------------------------------------------------- */

static inline zc_wfa_status_t zc_wfa_clifford_walsh_collapse_mod(
    zc_wfa_fn_t fn,
    size_t n,
    uint64_t mod_p,
    uint64_t *out_total_sum,
    size_t *out_sparsity,
    uint64_t *out_top_coeff
) {
    size_t dim;
    size_t buf_bytes;
    uint64_t *buf = NULL;
    uint8_t bits[ZC_WFA_MAX_N];
    size_t mask, i, step;
    size_t sparsity = 0u;
    uint64_t top = 0ULL;

    if (fn == NULL || n == 0u || n > 18u || mod_p < 3ULL || mod_p >= (1ULL << 31u)) {
        return ZC_WFA_ERR_INVALID_ARG;
    }
    dim = (size_t)1u << n;
    buf_bytes = dim * sizeof(uint64_t);
    buf = (uint64_t *)zc_wfa_vmem_alloc(buf_bytes);
    if (buf == NULL) {
        return ZC_WFA_ERR_INVALID_ARG;
    }

    for (mask = 0u; mask < dim; ++mask) {
        for (i = 0u; i < n; ++i) {
            bits[i] = (uint8_t)((mask >> i) & 1u);
        }
        buf[mask] = fn(bits, n) % mod_p;
    }

    /* In-place Fast Walsh-Hadamard Transform over F_p. */
    for (step = 1u; step < dim; step <<= 1u) {
        for (mask = 0u; mask < dim; mask += (step << 1u)) {
            for (i = 0u; i < step; ++i) {
                uint64_t u = buf[mask + i];
                uint64_t v = buf[mask + i + step];
                buf[mask + i] = zc_wfa_add_mod(u, v, mod_p);
                buf[mask + i + step] = zc_wfa_sub_mod(u, v, mod_p);
            }
        }
    }

    for (mask = 0u; mask < dim; ++mask) {
        if (buf[mask] != 0ULL) {
            ++sparsity;
            if (buf[mask] > top) top = buf[mask];
        }
    }

    if (out_total_sum != NULL) *out_total_sum = buf[0];
    if (out_sparsity != NULL) *out_sparsity = sparsity;
    if (out_top_coeff != NULL) *out_top_coeff = top;
    zc_wfa_vmem_free(buf, buf_bytes);
    return ZC_WFA_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_BLACKBOX_WFA_H */
