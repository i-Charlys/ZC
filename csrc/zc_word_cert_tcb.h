/*
 * zc_word_cert_tcb.h — Word-Packed 64-bit Certificate & E-Graph Explanation TCB
 *
 * Pure ISO C11, zero malloc, zero <stdlib.h>, zero floating-point,
 * strict-aliasing safe, portable ARM64 + x86-64.
 *
 * Design lineage:
 *   - pequalnp.com: `checkW_sound` word-packed 64-bit bitmask verifier and
 *     `tBudgetNoneDisables` fail-closed guard discipline.
 *   - teorth/equational_theories (MagmaEgg): linear-time O(n) union-find /
 *     rewrite explanation chain verifier with `closed` / `closedRefutation`.
 */

#ifndef ZC_WORD_CERT_TCB_H
#define ZC_WORD_CERT_TCB_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Guard flags & certificate status codes
 * ========================================================================= */

#define ZC_CERT_GUARD_ACTIVE UINT32_C(0x00000001)

typedef enum ZcCertStatus {
    ZC_CERT_CLOSED             = 0, /* Valid certificate / closed proof chain */
    ZC_CERT_REFUTATION         = 1, /* Overlap detected or broken E-graph chain */
    ZC_CERT_ERR_DISABLED_GUARD = 2, /* Guard bit unset: fail closed */
    ZC_CERT_ERR_NULL           = 3  /* Null pointer input */
} ZcCertStatus;

typedef enum ZcEgraphReason {
    ZC_EGRAPH_OK                  = 0,
    ZC_EGRAPH_ERR_STEP_LINK       = 1, /* step[k].lhs != current node */
    ZC_EGRAPH_ERR_TARGET_MISMATCH = 2, /* final node != target_node */
    ZC_EGRAPH_ERR_INVALID_RULE    = 3, /* rule_id >= max_rule_id (when bounded) */
    ZC_EGRAPH_ERR_DISABLED_GUARD  = 4, /* ZC_CERT_GUARD_ACTIVE not set */
    ZC_EGRAPH_ERR_NULL            = 5  /* Null expl or null steps with count > 0 */
} ZcEgraphReason;

/* =========================================================================
 * Part A: 64-bit Word-Packed Disjoint-Region Certificate (`ZcWordCert`)
 * ========================================================================= */

typedef struct ZcWordCert {
    uint64_t w_a;
    uint64_t w_b;
    uint32_t flags;
    uint32_t reserved;
} ZcWordCert;

/*
 * Fast 64-bit word-packed disjoint-region verification.
 * Fail-closed: if ZC_CERT_GUARD_ACTIVE is not set, always returns
 * ZC_CERT_ERR_DISABLED_GUARD regardless of w_a and w_b.
 */
static inline ZcCertStatus zc_word_cert_verify(const ZcWordCert *cert) {
    if (cert == NULL) {
        return ZC_CERT_ERR_NULL;
    }
    if ((cert->flags & ZC_CERT_GUARD_ACTIVE) == UINT32_C(0)) {
        return ZC_CERT_ERR_DISABLED_GUARD;
    }
    if ((cert->w_a & cert->w_b) != UINT64_C(0)) {
        return ZC_CERT_REFUTATION;
    }
    return ZC_CERT_CLOSED;
}

/*
 * Detailed 64-bit word-packed check returning the exact overlap bitmask
 * in *out_overlap (if non-NULL).
 */
static inline ZcCertStatus zc_word_cert_check(const ZcWordCert *cert,
                                              uint64_t *out_overlap) {
    if (out_overlap != NULL) {
        *out_overlap = UINT64_C(0);
    }
    if (cert == NULL) {
        return ZC_CERT_ERR_NULL;
    }
    if ((cert->flags & ZC_CERT_GUARD_ACTIVE) == UINT32_C(0)) {
        return ZC_CERT_ERR_DISABLED_GUARD;
    }
    const uint64_t overlap = cert->w_a & cert->w_b;
    if (overlap != UINT64_C(0)) {
        if (out_overlap != NULL) {
            *out_overlap = overlap;
        }
        return ZC_CERT_REFUTATION;
    }
    return ZC_CERT_CLOSED;
}

/*
 * Multi-word (64 * n_words bits) disjoint-region check.
 * Guard-enabled check is enforced first (fail-closed).
 */
static inline ZcCertStatus zc_word_cert_check_multi(const uint64_t *w_a,
                                                    const uint64_t *w_b,
                                                    size_t n_words,
                                                    uint32_t flags,
                                                    size_t *out_word_idx,
                                                    uint64_t *out_overlap) {
    if (out_word_idx != NULL) {
        *out_word_idx = 0u;
    }
    if (out_overlap != NULL) {
        *out_overlap = UINT64_C(0);
    }
    if ((flags & ZC_CERT_GUARD_ACTIVE) == UINT32_C(0)) {
        return ZC_CERT_ERR_DISABLED_GUARD;
    }
    if (n_words > 0u && (w_a == NULL || w_b == NULL)) {
        return ZC_CERT_ERR_NULL;
    }
    for (size_t i = 0u; i < n_words; ++i) {
        const uint64_t overlap = w_a[i] & w_b[i];
        if (overlap != UINT64_C(0)) {
            if (out_word_idx != NULL) {
                *out_word_idx = i;
            }
            if (out_overlap != NULL) {
                *out_overlap = overlap;
            }
            return ZC_CERT_REFUTATION;
        }
    }
    return ZC_CERT_CLOSED;
}

/*
 * Strict-aliasing-safe, endian-independent little-endian decoder for a
 * 24-byte packed ZcWordCert buffer (no raw struct pointer casts).
 */
static inline uint64_t zc_word_cert_load_u64_le(const uint8_t p[8]) {
    return ((uint64_t)p[0])       |
           ((uint64_t)p[1] << 8)  |
           ((uint64_t)p[2] << 16) |
           ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) |
           ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48) |
           ((uint64_t)p[7] << 56);
}

static inline uint32_t zc_word_cert_load_u32_le(const uint8_t p[4]) {
    return ((uint32_t)p[0])       |
           ((uint32_t)p[1] << 8)  |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static inline bool zc_word_cert_decode_le(const uint8_t buf[24],
                                          ZcWordCert *out_cert) {
    if (buf == NULL || out_cert == NULL) {
        return false;
    }
    out_cert->w_a      = zc_word_cert_load_u64_le(buf + 0);
    out_cert->w_b      = zc_word_cert_load_u64_le(buf + 8);
    out_cert->flags    = zc_word_cert_load_u32_le(buf + 16);
    out_cert->reserved = zc_word_cert_load_u32_le(buf + 20);
    return true;
}

/* =========================================================================
 * Part B: Linear-Time O(n) E-Graph Rewrite Explanation Verifier
 * ========================================================================= */

typedef struct ZcEgraphStep {
    uint64_t lhs;
    uint64_t rhs;
    uint32_t rule_id;
    uint32_t flags;
} ZcEgraphStep;

typedef struct ZcEgraphExpl {
    uint64_t            start_node;
    uint64_t            target_node;
    const ZcEgraphStep *steps;
    size_t              step_count;
    uint32_t            flags;       /* Must have ZC_CERT_GUARD_ACTIVE */
    uint32_t            max_rule_id; /* 0 = unbounded; else require rule_id < max_rule_id */
} ZcEgraphExpl;

typedef struct ZcEgraphRefutation {
    size_t   fail_step;     /* Failing step index [0..step_count-1], or step_count on target mismatch */
    uint64_t expected_node; /* Expected node ID at failure point */
    uint64_t actual_node;   /* Observed node ID at failure point */
    uint32_t bad_rule_id;   /* Rule ID associated with failing step (or 0) */
    uint32_t reason;        /* ZcEgraphReason */
} ZcEgraphRefutation;

static inline void zc_egraph_refutation_clear(ZcEgraphRefutation *ref) {
    if (ref != NULL) {
        memset(ref, 0, sizeof(*ref));
    }
}

/*
 * Verify an E-graph explanation chain in strictly O(step_count) time and O(1) space.
 *
 * Returns:
 *   - ZC_CERT_ERR_NULL           if expl == NULL or (step_count > 0 && steps == NULL)
 *   - ZC_CERT_ERR_DISABLED_GUARD if (expl->flags & ZC_CERT_GUARD_ACTIVE) == 0
 *   - ZC_CERT_REFUTATION         if any step fails to link, has an out-of-range rule_id,
 *                                or the final node != target_node (populates *out_ref)
 *   - ZC_CERT_CLOSED             if the chain validly links start_node -> target_node
 */
static inline ZcCertStatus zc_egraph_expl_verify(const ZcEgraphExpl *expl,
                                                 ZcEgraphRefutation *out_ref) {
    zc_egraph_refutation_clear(out_ref);

    if (expl == NULL) {
        if (out_ref != NULL) {
            out_ref->reason = (uint32_t)ZC_EGRAPH_ERR_NULL;
        }
        return ZC_CERT_ERR_NULL;
    }

    if ((expl->flags & ZC_CERT_GUARD_ACTIVE) == UINT32_C(0)) {
        if (out_ref != NULL) {
            out_ref->reason = (uint32_t)ZC_EGRAPH_ERR_DISABLED_GUARD;
        }
        return ZC_CERT_ERR_DISABLED_GUARD;
    }

    if (expl->step_count > 0u && expl->steps == NULL) {
        if (out_ref != NULL) {
            out_ref->reason = (uint32_t)ZC_EGRAPH_ERR_NULL;
        }
        return ZC_CERT_ERR_NULL;
    }

    uint64_t cur = expl->start_node;
    const uint32_t max_rule = expl->max_rule_id;

    for (size_t k = 0u; k < expl->step_count; ++k) {
        const ZcEgraphStep step = expl->steps[k];

        if (step.lhs != cur) {
            if (out_ref != NULL) {
                out_ref->fail_step     = k;
                out_ref->expected_node = cur;
                out_ref->actual_node   = step.lhs;
                out_ref->bad_rule_id   = step.rule_id;
                out_ref->reason        = (uint32_t)ZC_EGRAPH_ERR_STEP_LINK;
            }
            return ZC_CERT_REFUTATION;
        }

        if (max_rule != UINT32_C(0) && step.rule_id >= max_rule) {
            if (out_ref != NULL) {
                out_ref->fail_step     = k;
                out_ref->expected_node = cur;
                out_ref->actual_node   = step.lhs;
                out_ref->bad_rule_id   = step.rule_id;
                out_ref->reason        = (uint32_t)ZC_EGRAPH_ERR_INVALID_RULE;
            }
            return ZC_CERT_REFUTATION;
        }

        cur = step.rhs;
    }

    if (cur != expl->target_node) {
        if (out_ref != NULL) {
            out_ref->fail_step     = expl->step_count;
            out_ref->expected_node = expl->target_node;
            out_ref->actual_node   = cur;
            out_ref->bad_rule_id   = UINT32_C(0);
            out_ref->reason        = (uint32_t)ZC_EGRAPH_ERR_TARGET_MISMATCH;
        }
        return ZC_CERT_REFUTATION;
    }

    return ZC_CERT_CLOSED;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_WORD_CERT_TCB_H */
