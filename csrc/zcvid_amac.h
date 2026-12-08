/*
 * ZC 5.1 — Wall 1 AMAC (Asynchronous Memory Access Chaining) Prefetch Engine
 *          (`csrc/zcvid_amac.h`)
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free, no <stdlib.h>)
 *   - ZERO binary floating-point types or operations (exact integer math only)
 *   - Strict-aliasing safe under -O3 -Wall -Wextra -Werror -Wpedantic & UBSan
 *     (all heterogeneous byte-buffer reads use memcpy)
 *   - Little's Law optimal interleaving depth K = 16 (saturates 10–22 L1D MSHRs
 *     hiding 80–100 ns DRAM cache-miss latency; certified by
 *     `ZcvidAmdahlTieredRing.little_law_zero_stall` & `little_law_minimal`)
 *
 * Engines:
 *   1. `zc_smap_get_batch_amac`     — 3-stage decoupled FSM for `ZcSwissMap`
 *      (`STAGE_INIT` hash+prefetch `ctrl` -> `STAGE_CTRL` 16B H2 match+prefetch `slot`
 *       -> `STAGE_SLOT` key verify, immediately recycling finished slots with 0 bubbles!)
 *   2. `zc_csr_relax_batch_amac`    — K-way software-pipelined edge-target prefetch
 *      for `ZcCsrGraph` tropical `(min, +)` relaxation (`dist_out[v]`)
 *   3. `zc_csr_relax_frontier_amac` — AMAC frontier-vertex batch relaxation
 *   4. `zc_vmem_gather_amac_{u64,i64,u32}` — K-ahead indirect table gathers
 */

#ifndef ZCVID_AMAC_H
#define ZCVID_AMAC_H

#include "zcvid_vmem.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_MSC_VER) && !defined(__clang__)
#  if defined(_M_X64) || defined(_M_IX86)
#    include <xmmintrin.h>
#  elif defined(_M_ARM64)
#    include <arm64intr.h>
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Portable Software Prefetch Macros & Little's Law Constants
 * ============================================================================ */

#ifndef ZC_AMAC_K
#  define ZC_AMAC_K 16u
#endif

#define ZC_AMAC_MAX_K           32u
#define ZC_AMAC_L2_BYPASS_BYTES ((size_t)(256u * 1024u))

static inline void zc_amac_prefetch_r(const void *ptr) {
#if defined(__GNUC__) || defined(__clang__)
    __builtin_prefetch(ptr, 0, 3);
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    _mm_prefetch((const char *)ptr, _MM_HINT_T0);
#elif defined(_MSC_VER) && defined(_M_ARM64)
    __prefetch(ptr);
#else
    (void)ptr;
#endif
}

static inline void zc_amac_prefetch_w(const void *ptr) {
#if defined(__GNUC__) || defined(__clang__)
    __builtin_prefetch(ptr, 1, 3);
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    _mm_prefetch((const char *)ptr, _MM_HINT_T0);
#elif defined(_MSC_VER) && defined(_M_ARM64)
    __prefetch(ptr);
#else
    (void)ptr;
#endif
}

#define ZC_AMAC_PREFETCH_R(p) zc_amac_prefetch_r((const void *)(p))
#define ZC_AMAC_PREFETCH_W(p) zc_amac_prefetch_w((const void *)(p))

/* ============================================================================
 * Engine 1: Decoupled 3-Stage AMAC FSM Batch Lookup for `ZcSwissMap`
 * ============================================================================ */

typedef enum ZcAmacSmapStage {
    ZC_AMAC_STAGE_EMPTY = 0,
    ZC_AMAC_STAGE_CTRL  = 1,
    ZC_AMAC_STAGE_SLOT  = 2
} ZcAmacSmapStage;

typedef struct ZcAmacSmapFsm {
    uint64_t key;
    size_t   req_idx;
    size_t   group;
    size_t   step;
    size_t   base_slot;
    size_t   cand_idx;
    uint32_t h2_mask;
    uint8_t  h2;
    uint8_t  stage;
    uint8_t  pad[2];
} ZcAmacSmapFsm;

static inline void zc_amac_smap_load_req(
    const ZcSwissMap *m,
    size_t group_mask,
    ZcAmacSmapFsm *st,
    uint64_t key,
    size_t req_idx
) {
    uint64_t h = zc_vmem_hash64(key);
    st->key       = key;
    st->req_idx   = req_idx;
    st->h2        = (uint8_t)(h & UINT64_C(0x7F));
    st->group     = (size_t)((h >> 7u) & (uint64_t)group_mask);
    st->step      = 0u;
    st->base_slot = st->group * ZC_SWISS_GROUP_WIDTH;
    st->cand_idx  = 0u;
    st->h2_mask   = 0u;
    st->stage     = (uint8_t)ZC_AMAC_STAGE_CTRL;
    ZC_AMAC_PREFETCH_R(m->ctrl.base + st->base_slot);
}

static inline ZcVmemStatus zc_smap_get_batch_amac_k(
    const ZcSwissMap *m,
    const uint64_t *keys,
    uint64_t *out_vals,
    uint8_t *out_found,
    size_t count,
    uint32_t k_depth,
    bool force_amac
) {
    if (m == NULL || m->ctrl.base == NULL || m->slots.base == NULL || m->capacity == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (count == 0u) {
        return ZC_VMEM_OK;
    }
    if (keys == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }

    /* Auto-bypass to scalar fast path when map fits comfortably inside L2 cache */
    size_t est_bytes = m->capacity * (sizeof(uint8_t) + sizeof(ZcSwissSlot));
    if (!force_amac && (count < 8u || est_bytes <= ZC_AMAC_L2_BYPASS_BYTES)) {
        for (size_t i = 0u; i < count; ++i) {
            uint64_t v = 0u;
            ZcVmemStatus st = zc_smap_get(m, keys[i], &v);
            if (st == ZC_VMEM_OK) {
                if (out_vals != NULL) {
                    out_vals[i] = v;
                }
                if (out_found != NULL) {
                    out_found[i] = 1u;
                }
            } else {
                if (out_vals != NULL) {
                    out_vals[i] = 0u;
                }
                if (out_found != NULL) {
                    out_found[i] = 0u;
                }
            }
        }
        return ZC_VMEM_OK;
    }

    uint32_t K = (k_depth == 0u) ? ZC_AMAC_K : k_depth;
    if (K > ZC_AMAC_MAX_K) {
        K = ZC_AMAC_MAX_K;
    }
    if ((size_t)K > count) {
        K = (uint32_t)count;
    }

    size_t num_groups = m->capacity / ZC_SWISS_GROUP_WIDTH;
    size_t group_mask = num_groups - 1u;

    ZcAmacSmapFsm ring[ZC_AMAC_MAX_K];
    memset(ring, 0, sizeof(ring));

    size_t next_in = 0u;
    uint32_t active = 0u;

    for (uint32_t i = 0u; i < K; ++i) {
        zc_amac_smap_load_req(m, group_mask, &ring[i], keys[next_in], next_in);
        next_in += 1u;
        active += 1u;
    }

    while (active > 0u) {
        for (uint32_t i = 0u; i < K; ++i) {
            ZcAmacSmapFsm *st = &ring[i];
            if (st->stage == (uint8_t)ZC_AMAC_STAGE_EMPTY) {
                continue;
            }

            if (st->stage == (uint8_t)ZC_AMAC_STAGE_CTRL) {
                const uint8_t *cg = m->ctrl.base + st->base_slot;
                uint32_t h2_mask = zc_smap_match_byte16(cg, st->h2);

                if (h2_mask != 0u) {
                    uint32_t lane = zc_smap_ctz16(h2_mask);
                    st->h2_mask   = h2_mask & (h2_mask - 1u);
                    st->cand_idx  = st->base_slot + (size_t)lane;
                    st->stage     = (uint8_t)ZC_AMAC_STAGE_SLOT;
                    ZC_AMAC_PREFETCH_R(m->slots.base + st->cand_idx * sizeof(ZcSwissSlot));
                    continue;
                }

                uint32_t empty_mask = zc_smap_match_byte16(cg, ZC_SWISS_CTRL_EMPTY);
                if (empty_mask != 0u || st->step + 1u >= num_groups) {
                    /* Definitively absent: immediately emit & recycle slot! */
                    if (out_vals != NULL) {
                        out_vals[st->req_idx] = 0u;
                    }
                    if (out_found != NULL) {
                        out_found[st->req_idx] = 0u;
                    }
                    if (next_in < count) {
                        zc_amac_smap_load_req(m, group_mask, st, keys[next_in], next_in);
                        next_in += 1u;
                    } else {
                        st->stage = (uint8_t)ZC_AMAC_STAGE_EMPTY;
                        active -= 1u;
                    }
                    continue;
                }

                /* Advance quadratic probe group & prefetch next control group */
                st->group     = (st->group + st->step + 1u) & group_mask;
                st->step     += 1u;
                st->base_slot = st->group * ZC_SWISS_GROUP_WIDTH;
                ZC_AMAC_PREFETCH_R(m->ctrl.base + st->base_slot);
                continue;
            }

            /* ZC_AMAC_STAGE_SLOT: verify prefetched slot key (strict-aliasing memcpy) */
            ZcSwissSlot slot_copy;
            memcpy(&slot_copy,
                   m->slots.base + st->cand_idx * sizeof(ZcSwissSlot),
                   sizeof(ZcSwissSlot));
            if (slot_copy.key == st->key) {
                /* Hit: immediately emit & recycle slot! */
                if (out_vals != NULL) {
                    out_vals[st->req_idx] = slot_copy.val;
                }
                if (out_found != NULL) {
                    out_found[st->req_idx] = 1u;
                }
                if (next_in < count) {
                    zc_amac_smap_load_req(m, group_mask, st, keys[next_in], next_in);
                    next_in += 1u;
                } else {
                    st->stage = (uint8_t)ZC_AMAC_STAGE_EMPTY;
                    active -= 1u;
                }
                continue;
            }

            /* False H2 collision: inspect remaining candidate lanes in same group */
            if (st->h2_mask != 0u) {
                uint32_t lane = zc_smap_ctz16(st->h2_mask);
                st->h2_mask &= (st->h2_mask - 1u);
                st->cand_idx = st->base_slot + (size_t)lane;
                ZC_AMAC_PREFETCH_R(m->slots.base + st->cand_idx * sizeof(ZcSwissSlot));
                continue;
            }

            /* Group exhausted: defer EMPTY check until all H2 candidates miss */
            uint32_t empty_mask = zc_smap_match_byte16(
                m->ctrl.base + st->base_slot, ZC_SWISS_CTRL_EMPTY);
            if (empty_mask != 0u || st->step + 1u >= num_groups) {
                if (out_vals != NULL) {
                    out_vals[st->req_idx] = 0u;
                }
                if (out_found != NULL) {
                    out_found[st->req_idx] = 0u;
                }
                if (next_in < count) {
                    zc_amac_smap_load_req(m, group_mask, st, keys[next_in], next_in);
                    next_in += 1u;
                } else {
                    st->stage = (uint8_t)ZC_AMAC_STAGE_EMPTY;
                    active -= 1u;
                }
                continue;
            }

            st->group     = (st->group + st->step + 1u) & group_mask;
            st->step     += 1u;
            st->base_slot = st->group * ZC_SWISS_GROUP_WIDTH;
            st->stage     = (uint8_t)ZC_AMAC_STAGE_CTRL;
            ZC_AMAC_PREFETCH_R(m->ctrl.base + st->base_slot);
        }
    }

    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_smap_get_batch_amac(
    const ZcSwissMap *m,
    const uint64_t *keys,
    uint64_t *out_vals,
    uint8_t *out_found,
    size_t count
) {
    return zc_smap_get_batch_amac_k(m, keys, out_vals, out_found, count, ZC_AMAC_K, false);
}

/* ============================================================================
 * Engine 2: K-Way AMAC Prefetch Tropical (min, +) Relaxation for `ZcCsrGraph`
 *
 * Software-pipelines `dist_out[v]` target prefetches K = 16 edges ahead while
 * relaxing edges in canonical order -> 100% bit-exact identical to scalar
 * `zc_csr_tropical_relax_step` for both out-of-place and in-place buffers!
 * ============================================================================ */

static inline ZcVmemStatus zc_csr_relax_batch_amac_k(
    const ZcCsrGraph *g,
    const int64_t *dist_in,
    int64_t *dist_out,
    bool *out_changed,
    uint32_t k_depth
) {
    if (g == NULL || dist_in == NULL || dist_out == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (g->built_verts != g->num_verts) {
        return ZC_VMEM_ERR_STATE;
    }
    if (dist_out != dist_in) {
        memcpy(dist_out, dist_in, (size_t)g->num_verts * sizeof(int64_t));
    }

    uint32_t K = (k_depth == 0u) ? ZC_AMAC_K : k_depth;
    if (K > ZC_AMAC_MAX_K) {
        K = ZC_AMAC_MAX_K;
    }

    const uint8_t *col_base = g->col_targets.base;
    const uint8_t *wgt_base = g->edge_weights.base;
    uint32_t total_edges    = g->num_edges;
    uint64_t changed_acc    = 0u;

    for (uint32_t u = 0u; u < g->num_verts; ++u) {
        int64_t du = dist_in[u];
        uint32_t rbeg = zc_csr_row_begin(g, u);
        uint32_t rend = zc_csr_row_end(g, u);
        if (rend > total_edges) {
            return ZC_VMEM_ERR_BOUNDS;
        }
        if (du >= ZC_CSR_INF || rbeg >= rend) {
            continue;
        }
        uint64_t u_du = (uint64_t)du;

        /* Prime initial K prefetches across row boundary into global edge array */
        uint32_t prime_end = rbeg + K;
        if (prime_end > rend) {
            prime_end = rend;
        }
        for (uint32_t pe = rbeg; pe < prime_end; ++pe) {
            uint32_t pv = 0u;
            memcpy(&pv, col_base + (size_t)pe * sizeof(uint32_t), sizeof(uint32_t));
            ZC_AMAC_PREFETCH_W(&dist_out[pv]);
        }

        for (uint32_t e = rbeg; e < rend; ++e) {
            uint32_t pf_e = e + K;
            if (pf_e < total_edges) {
                uint32_t pv = 0u;
                memcpy(&pv, col_base + (size_t)pf_e * sizeof(uint32_t), sizeof(uint32_t));
                ZC_AMAC_PREFETCH_W(&dist_out[pv]);
            }

            uint32_t v = 0u;
            int64_t  w = 0;
            memcpy(&v, col_base + (size_t)e * sizeof(uint32_t), sizeof(uint32_t));
            memcpy(&w, wgt_base + (size_t)e * sizeof(int64_t), sizeof(int64_t));

            uint64_t u_cand = u_du + (uint64_t)w;
            int64_t  cand   = 0;
            memcpy(&cand, &u_cand, sizeof(cand));

            int64_t  cur         = dist_out[v];
            uint64_t better      = (uint64_t)(cand < cur);
            uint64_t better_mask = (uint64_t)0u - better;
            uint64_t next_u      = (better_mask & (uint64_t)cand) | (~better_mask & (uint64_t)cur);
            int64_t  next_v      = 0;
            memcpy(&next_v, &next_u, sizeof(next_v));
            dist_out[v]          = next_v;
            changed_acc         |= better;
        }
    }

    if (out_changed != NULL) {
        *out_changed = (changed_acc != 0u);
    }
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_csr_relax_batch_amac(
    const ZcCsrGraph *g,
    const int64_t *dist_in,
    int64_t *dist_out,
    bool *out_changed
) {
    return zc_csr_relax_batch_amac_k(g, dist_in, dist_out, out_changed, ZC_AMAC_K);
}

/* Decoupled K-way AMAC frontier relaxation over an explicit active vertex list */
typedef struct ZcAmacCsrFsm {
    uint32_t u;
    uint32_t e;
    uint32_t rend;
    uint32_t target_v;
    int64_t  du;
    int64_t  weight;
    uint8_t  stage; /* 0 = empty, 1 = row/dist prefetched, 2 = target prefetched */
    uint8_t  pad[7];
} ZcAmacCsrFsm;

static inline ZcVmemStatus zc_csr_relax_frontier_amac(
    const ZcCsrGraph *g,
    const uint32_t *active_verts,
    size_t active_count,
    const int64_t *dist_in,
    int64_t *dist_out,
    bool *out_changed
) {
    if (g == NULL || dist_in == NULL || dist_out == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    if (g->built_verts != g->num_verts) {
        return ZC_VMEM_ERR_STATE;
    }
    if (active_count == 0u) {
        if (out_changed != NULL) {
            *out_changed = false;
        }
        return ZC_VMEM_OK;
    }
    if (active_verts == NULL) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }

    uint32_t K = ((size_t)ZC_AMAC_K < active_count) ? ZC_AMAC_K : (uint32_t)active_count;
    ZcAmacCsrFsm ring[ZC_AMAC_K];
    memset(ring, 0, sizeof(ring));

    const uint8_t *col_base = g->col_targets.base;
    const uint8_t *wgt_base = g->edge_weights.base;
    uint64_t changed_acc = 0u;
    size_t next_in = 0u;
    uint32_t live = 0u;

    for (uint32_t i = 0u; i < K; ++i) {
        uint32_t u = active_verts[next_in++];
        if (u >= g->num_verts) {
            return ZC_VMEM_ERR_BOUNDS;
        }
        ring[i].u     = u;
        ring[i].stage = 1u;
        ZC_AMAC_PREFETCH_R(&dist_in[u]);
        ZC_AMAC_PREFETCH_R(g->row_offsets.base + (size_t)u * sizeof(uint32_t));
        live += 1u;
    }

    while (live > 0u) {
        for (uint32_t i = 0u; i < K; ++i) {
            ZcAmacCsrFsm *st = &ring[i];
            if (st->stage == 0u) {
                continue;
            }
            if (st->stage == 1u) {
                int64_t du = dist_in[st->u];
                uint32_t rb = zc_csr_row_begin(g, st->u);
                uint32_t re = zc_csr_row_end(g, st->u);
                if (re > g->num_edges) {
                    return ZC_VMEM_ERR_BOUNDS;
                }
                if (du >= ZC_CSR_INF || rb >= re) {
                    if (next_in < active_count) {
                        uint32_t nu = active_verts[next_in++];
                        if (nu >= g->num_verts) {
                            return ZC_VMEM_ERR_BOUNDS;
                        }
                        st->u = nu;
                        ZC_AMAC_PREFETCH_R(&dist_in[nu]);
                        ZC_AMAC_PREFETCH_R(g->row_offsets.base + (size_t)nu * sizeof(uint32_t));
                    } else {
                        st->stage = 0u;
                        live -= 1u;
                    }
                    continue;
                }
                st->du   = du;
                st->e    = rb;
                st->rend = re;
                uint32_t v = 0u;
                int64_t  w = 0;
                memcpy(&v, col_base + (size_t)rb * sizeof(uint32_t), sizeof(uint32_t));
                memcpy(&w, wgt_base + (size_t)rb * sizeof(int64_t), sizeof(int64_t));
                st->target_v = v;
                st->weight   = w;
                st->stage    = 2u;
                ZC_AMAC_PREFETCH_W(&dist_out[v]);
                continue;
            }

            /* Stage 2: relax prefetched target_v & advance to next edge or next vertex */
            uint64_t u_cand = (uint64_t)st->du + (uint64_t)st->weight;
            int64_t  cand   = 0;
            memcpy(&cand, &u_cand, sizeof(cand));
            int64_t  cur         = dist_out[st->target_v];
            uint64_t better      = (uint64_t)(cand < cur);
            uint64_t better_mask = (uint64_t)0u - better;
            uint64_t next_u      = (better_mask & (uint64_t)cand) | (~better_mask & (uint64_t)cur);
            int64_t  next_v      = 0;
            memcpy(&next_v, &next_u, sizeof(next_v));
            dist_out[st->target_v] = next_v;
            changed_acc |= better;

            st->e += 1u;
            if (st->e < st->rend) {
                uint32_t v = 0u;
                int64_t  w = 0;
                memcpy(&v, col_base + (size_t)st->e * sizeof(uint32_t), sizeof(uint32_t));
                memcpy(&w, wgt_base + (size_t)st->e * sizeof(int64_t), sizeof(int64_t));
                st->target_v = v;
                st->weight   = w;
                ZC_AMAC_PREFETCH_W(&dist_out[v]);
            } else if (next_in < active_count) {
                uint32_t nu = active_verts[next_in++];
                if (nu >= g->num_verts) {
                    return ZC_VMEM_ERR_BOUNDS;
                }
                st->u     = nu;
                st->stage = 1u;
                ZC_AMAC_PREFETCH_R(&dist_in[nu]);
                ZC_AMAC_PREFETCH_R(g->row_offsets.base + (size_t)nu * sizeof(uint32_t));
            } else {
                st->stage = 0u;
                live -= 1u;
            }
        }
    }

    if (out_changed != NULL) {
        *out_changed = (changed_acc != 0u);
    }
    return ZC_VMEM_OK;
}

/* ============================================================================
 * Engine 3: K-Ahead Software-Pipelined Indirect Table Gathers
 * ============================================================================ */

static inline ZcVmemStatus zc_vmem_gather_amac_u64(
    const uint64_t *table,
    size_t table_len,
    const uint32_t *indices,
    uint64_t *out,
    size_t count
) {
    if (count == 0u) {
        return ZC_VMEM_OK;
    }
    if (table == NULL || indices == NULL || out == NULL || table_len == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    const size_t K = (size_t)ZC_AMAC_K;
    size_t prime = (count < K) ? count : K;
    for (size_t i = 0u; i < prime; ++i) {
        uint32_t idx = indices[i];
        if ((size_t)idx < table_len) {
            ZC_AMAC_PREFETCH_R(&table[idx]);
        }
    }
    for (size_t i = 0u; i < count; ++i) {
        if (i + K < count) {
            uint32_t pf_idx = indices[i + K];
            if ((size_t)pf_idx < table_len) {
                ZC_AMAC_PREFETCH_R(&table[pf_idx]);
            }
        }
        uint32_t idx = indices[i];
        if ((size_t)idx >= table_len) {
            return ZC_VMEM_ERR_BOUNDS;
        }
        out[i] = table[idx];
    }
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_vmem_gather_amac_i64(
    const int64_t *table,
    size_t table_len,
    const uint32_t *indices,
    int64_t *out,
    size_t count
) {
    if (count == 0u) {
        return ZC_VMEM_OK;
    }
    if (table == NULL || indices == NULL || out == NULL || table_len == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    const size_t K = (size_t)ZC_AMAC_K;
    size_t prime = (count < K) ? count : K;
    for (size_t i = 0u; i < prime; ++i) {
        uint32_t idx = indices[i];
        if ((size_t)idx < table_len) {
            ZC_AMAC_PREFETCH_R(&table[idx]);
        }
    }
    for (size_t i = 0u; i < count; ++i) {
        if (i + K < count) {
            uint32_t pf_idx = indices[i + K];
            if ((size_t)pf_idx < table_len) {
                ZC_AMAC_PREFETCH_R(&table[pf_idx]);
            }
        }
        uint32_t idx = indices[i];
        if ((size_t)idx >= table_len) {
            return ZC_VMEM_ERR_BOUNDS;
        }
        out[i] = table[idx];
    }
    return ZC_VMEM_OK;
}

static inline ZcVmemStatus zc_vmem_gather_amac_u32(
    const uint32_t *table,
    size_t table_len,
    const uint32_t *indices,
    uint32_t *out,
    size_t count
) {
    if (count == 0u) {
        return ZC_VMEM_OK;
    }
    if (table == NULL || indices == NULL || out == NULL || table_len == 0u) {
        return ZC_VMEM_ERR_INVALID_ARG;
    }
    const size_t K = (size_t)ZC_AMAC_K;
    size_t prime = (count < K) ? count : K;
    for (size_t i = 0u; i < prime; ++i) {
        uint32_t idx = indices[i];
        if ((size_t)idx < table_len) {
            ZC_AMAC_PREFETCH_R(&table[idx]);
        }
    }
    for (size_t i = 0u; i < count; ++i) {
        if (i + K < count) {
            uint32_t pf_idx = indices[i + K];
            if ((size_t)pf_idx < table_len) {
                ZC_AMAC_PREFETCH_R(&table[pf_idx]);
            }
        }
        uint32_t idx = indices[i];
        if ((size_t)idx >= table_len) {
            return ZC_VMEM_ERR_BOUNDS;
        }
        out[i] = table[idx];
    }
    return ZC_VMEM_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_AMAC_H */
