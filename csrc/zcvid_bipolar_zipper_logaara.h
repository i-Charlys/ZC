/*
 * zcvid_bipolar_zipper_logaara.h - Brique 6: BipolarStack, RingBuffer FIFO S^1,
 *                                  Split-Stack Succinct Zipper O(1) &
 *                                  Closed Integer Logarithmic Basis {H(n), B(n)}
 *                                  (Strict Header-Only ISO C11, Zero Heap, Zero UB)
 *
 * Mirrors `lean4/ZcvidBipolarZipperLogAara.lean` and integrates directly with
 * Brique 2 (`csrc/zcvid_aara_stack.h`) LP / Farkas verifiers:
 *   1. `ZcBipolarStack`: two opposing LIFO stacks in a single contiguous `[0, cap)`
 *      buffer (`top_l <= top_r`, ratio 1.000, O(1) push/pop, explicit outlives
 *      verifier `rho_dst >= rho_src`, overlap-graph 2-coloring rejecting K_3).
 *   2. `ZcRingBuf`: FIFO S^1 circular buffer (`(head + i) % cap`, memcpy-only
 *      strict-aliasing safe, ratio 1.000, O(1) enqueue/dequeue).
 *   3. `ZcBitZipper`: opposing left/right bit-stacks around cursor `p` + `ones_l`
 *      in `C_max + 3*H(C_max)` bits with O(1) `move_left`, `move_right`,
 *      `flip_at_cursor`, `flip_left`, `insert_right`, `insert_left`,
 *      `delete_right`, `delete_left`, `rank1(p)`, `prefix_parity(p)`,
 *      and BP Euler-tour `excess(p)`, `bp_insert_leaf`, `bp_delete_leaf`;
 *      plus `ZcBlockParity` vs `ZcBlockPrefixParity` global trade-off.
 *   4. Closed integer logarithmic basis `{H(n), B(n)}` with overflow-checked
 *      arithmetic and direct Brique 2 LP/Farkas certificate hooks.
 */

#ifndef ZCVID_BIPOLAR_ZIPPER_LOGAARA_H
#define ZCVID_BIPOLAR_ZIPPER_LOGAARA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zcvid_aara_stack.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef enum {
    ZC_B6_OK = 0,
    ZC_B6_ERR_INVALID_ARG = 1,
    ZC_B6_ERR_OOM = 2,
    ZC_B6_ERR_EMPTY = 3,
    ZC_B6_ERR_OUTLIVES_VIOLATION = 4,
    ZC_B6_ERR_NOT_2COLORABLE = 5,
    ZC_B6_ERR_BP_INVALID = 6,
    ZC_B6_ERR_OVERFLOW = 7
} ZcB6Status;

/* =========================================================================
 * 1. BipolarStack (chi(O(I)) <= 2, Ratio 1.000, Outlives Poset, K_3 Check)
 * ========================================================================= */

#define ZC_BIP_MAX_FRAMES 256u

typedef enum {
    ZC_BIP_LEFT = 0,
    ZC_BIP_RIGHT = 1
} ZcBipSide;

typedef struct {
    uint32_t id;
    uint32_t off;    /* Relative byte offset inside buffer [0, cap) */
    uint32_t size;
    uint32_t birth;
    uint32_t death;
} ZcBipFrameMeta;

typedef struct {
    int32_t off;     /* Opaque typed relative offset (no raw T*!) */
    uint32_t size;
    uint32_t id;
    ZcBipSide side;
} ZcBipHandle;

typedef struct {
    uint8_t *buf;
    uint32_t cap;
    uint32_t top_l;
    uint32_t top_r;
    uint32_t peak_live;
    uint32_t n_left;
    uint32_t n_right;
    ZcBipFrameMeta left_meta[ZC_BIP_MAX_FRAMES];
    ZcBipFrameMeta right_meta[ZC_BIP_MAX_FRAMES];
} ZcBipolarStack;

static inline ZcB6Status zc_bip_init(ZcBipolarStack *bs, uint8_t *buf, uint32_t cap) {
    if (bs == NULL || (cap > 0u && buf == NULL) || cap > (uint32_t)INT32_MAX) {
        return ZC_B6_ERR_INVALID_ARG;
    }
    memset(bs, 0, sizeof(*bs));
    bs->buf = buf;
    bs->cap = cap;
    bs->top_l = 0u;
    bs->top_r = cap;
    bs->peak_live = 0u;
    return ZC_B6_OK;
}

static inline uint32_t zc_bip_live_bytes(const ZcBipolarStack *bs) {
    if (bs == NULL) return 0u;
    return bs->top_l + (bs->cap - bs->top_r);
}

static inline uint32_t zc_bip_free_bytes(const ZcBipolarStack *bs) {
    if (bs == NULL) return 0u;
    return bs->top_r - bs->top_l;
}

static inline ZcB6Status zc_bip_push_left(
    ZcBipolarStack *bs, uint32_t id, uint32_t size,
    uint32_t birth, uint32_t death, const void *init_data, ZcBipHandle *out_h) {
    if (bs == NULL || out_h == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (bs->n_left >= ZC_BIP_MAX_FRAMES) return ZC_B6_ERR_OOM;
    if (size > bs->top_r - bs->top_l) return ZC_B6_ERR_OOM;

    uint32_t off = bs->top_l;
    if (size > 0u && init_data != NULL) {
        memcpy(bs->buf + off, init_data, size);
    } else if (size > 0u) {
        memset(bs->buf + off, 0, size);
    }

    bs->top_l += size;
    ZcBipFrameMeta *m = &bs->left_meta[bs->n_left++];
    m->id = id;
    m->off = off;
    m->size = size;
    m->birth = birth;
    m->death = death;

    uint32_t live = zc_bip_live_bytes(bs);
    if (live > bs->peak_live) bs->peak_live = live;

    out_h->off = (int32_t)off;
    out_h->size = size;
    out_h->id = id;
    out_h->side = ZC_BIP_LEFT;
    return ZC_B6_OK;
}

static inline ZcB6Status zc_bip_push_right(
    ZcBipolarStack *bs, uint32_t id, uint32_t size,
    uint32_t birth, uint32_t death, const void *init_data, ZcBipHandle *out_h) {
    if (bs == NULL || out_h == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (bs->n_right >= ZC_BIP_MAX_FRAMES) return ZC_B6_ERR_OOM;
    if (size > bs->top_r - bs->top_l) return ZC_B6_ERR_OOM;

    bs->top_r -= size;
    uint32_t off = bs->top_r;
    if (size > 0u && init_data != NULL) {
        memcpy(bs->buf + off, init_data, size);
    } else if (size > 0u) {
        memset(bs->buf + off, 0, size);
    }

    ZcBipFrameMeta *m = &bs->right_meta[bs->n_right++];
    m->id = id;
    m->off = off;
    m->size = size;
    m->birth = birth;
    m->death = death;

    uint32_t live = zc_bip_live_bytes(bs);
    if (live > bs->peak_live) bs->peak_live = live;

    out_h->off = (int32_t)off;
    out_h->size = size;
    out_h->id = id;
    out_h->side = ZC_BIP_RIGHT;
    return ZC_B6_OK;
}

static inline ZcB6Status zc_bip_pop_left(ZcBipolarStack *bs, uint32_t *out_id) {
    if (bs == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (bs->n_left == 0u) return ZC_B6_ERR_EMPTY;
    ZcBipFrameMeta m = bs->left_meta[--bs->n_left];
    bs->top_l -= m.size;
    if (out_id != NULL) *out_id = m.id;
    return ZC_B6_OK;
}

static inline ZcB6Status zc_bip_pop_right(ZcBipolarStack *bs, uint32_t *out_id) {
    if (bs == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (bs->n_right == 0u) return ZC_B6_ERR_EMPTY;
    ZcBipFrameMeta m = bs->right_meta[--bs->n_right];
    bs->top_r += m.size;
    if (out_id != NULL) *out_id = m.id;
    return ZC_B6_OK;
}

static inline ZcB6Status zc_bip_read(
    const ZcBipolarStack *bs, ZcBipHandle h, void *out_data, uint32_t len) {
    if (bs == NULL || out_data == NULL || h.off < 0 || len > h.size ||
        (len > 0u && bs->buf == NULL)) {
        return ZC_B6_ERR_INVALID_ARG;
    }
    uint32_t uoff = (uint32_t)h.off;
    if (h.side == ZC_BIP_LEFT) {
        if (len > bs->top_l || uoff > bs->top_l - len) return ZC_B6_ERR_OUTLIVES_VIOLATION;
    } else if (h.side == ZC_BIP_RIGHT) {
        if (uoff < bs->top_r || uoff > bs->cap || len > bs->cap - uoff) {
            return ZC_B6_ERR_OUTLIVES_VIOLATION;
        }
    } else {
        return ZC_B6_ERR_INVALID_ARG;
    }
    if (len > 0u) memcpy(out_data, bs->buf + uoff, len);
    return ZC_B6_OK;
}

typedef struct {
    uint32_t birth;
    uint32_t death;
} ZcInterval;

/* Explicit outlives check: rho_dst >= rho_src iff dst.birth <= src.birth && src.death <= dst.death */
static inline bool zc_bip_outlives(ZcInterval dst, ZcInterval src) {
    return (dst.birth <= src.birth) && (src.death <= dst.death);
}

static inline bool zc_bip_overlaps(ZcInterval a, ZcInterval b) {
    return (a.birth < b.birth && b.birth < a.death && a.death < b.death) ||
           (b.birth < a.birth && a.birth < b.death && b.death < a.death);
}

/* Iterative O(n^2) BFS 2-coloring of the overlap graph O(I) (rejects K_3 / odd cycles). */
static inline ZcB6Status zc_bip_2color_intervals(
    const ZcInterval *ivs, uint32_t n, uint8_t *out_colors) {
    if (ivs == NULL || out_colors == NULL || n > ZC_BIP_MAX_FRAMES) {
        return ZC_B6_ERR_INVALID_ARG;
    }
    for (uint32_t i = 0u; i < n; ++i) {
        if (ivs[i].birth >= ivs[i].death) return ZC_B6_ERR_INVALID_ARG;
        out_colors[i] = 2u; /* uncolored */
    }
    uint32_t queue[ZC_BIP_MAX_FRAMES];
    for (uint32_t start = 0u; start < n; ++start) {
        if (out_colors[start] != 2u) continue;
        out_colors[start] = 0u;
        uint32_t qh = 0u, qt = 0u;
        queue[qt++] = start;
        while (qh < qt) {
            uint32_t u = queue[qh++];
            uint8_t cu = out_colors[u];
            uint8_t next_c = (uint8_t)(1u - cu);
            for (uint32_t v = 0u; v < n; ++v) {
                if (v == u) continue;
                if (!zc_bip_overlaps(ivs[u], ivs[v])) continue;
                if (out_colors[v] == 2u) {
                    out_colors[v] = next_c;
                    queue[qt++] = v;
                } else if (out_colors[v] == cu) {
                    return ZC_B6_ERR_NOT_2COLORABLE;
                }
            }
        }
    }
    return ZC_B6_OK;
}

/* Verify a cross-side edge (src -> dst): enforces explicit outlives rho_dst >= rho_src. */
static inline ZcB6Status zc_bip_check_cross_edge(ZcInterval dst, ZcInterval src) {
    return zc_bip_outlives(dst, src) ? ZC_B6_OK : ZC_B6_ERR_OUTLIVES_VIOLATION;
}

/* =========================================================================
 * 2. RingBuffer FIFO S^1 (Exact Ratio 1.000, O(1), Strict-Aliasing Safe)
 * ========================================================================= */

typedef struct {
    uint8_t *buf;
    uint32_t cap;        /* capacity in elements */
    uint32_t elem_size;  /* bytes per element */
    uint32_t head;
    uint32_t len;
    uint32_t peak_len;
} ZcRingBuf;

static inline ZcB6Status zc_ring_init(
    ZcRingBuf *rb, uint8_t *buf, uint32_t cap, uint32_t elem_size) {
    if (rb == NULL || buf == NULL || cap == 0u || elem_size == 0u) {
        return ZC_B6_ERR_INVALID_ARG;
    }
    rb->buf = buf;
    rb->cap = cap;
    rb->elem_size = elem_size;
    rb->head = 0u;
    rb->len = 0u;
    rb->peak_len = 0u;
    return ZC_B6_OK;
}

static inline uint32_t zc_ring_slot_add(uint32_t head, uint32_t off, uint32_t cap) {
    uint32_t rem = cap - head;
    return (off < rem) ? (head + off) : (off - rem);
}

static inline ZcB6Status zc_ring_push_back(ZcRingBuf *rb, const void *elem) {
    if (rb == NULL || elem == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (rb->len >= rb->cap) return ZC_B6_ERR_OOM;
    uint32_t slot = zc_ring_slot_add(rb->head, rb->len, rb->cap);
    memcpy(rb->buf + (size_t)slot * rb->elem_size, elem, rb->elem_size);
    rb->len += 1u;
    if (rb->len > rb->peak_len) rb->peak_len = rb->len;
    return ZC_B6_OK;
}

static inline ZcB6Status zc_ring_pop_front(ZcRingBuf *rb, void *out_elem) {
    if (rb == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (rb->len == 0u) return ZC_B6_ERR_EMPTY;
    if (out_elem != NULL) {
        memcpy(out_elem, rb->buf + (size_t)rb->head * rb->elem_size, rb->elem_size);
    }
    rb->head = (rb->head + 1u == rb->cap) ? 0u : (rb->head + 1u);
    rb->len -= 1u;
    return ZC_B6_OK;
}

static inline ZcB6Status zc_ring_peek_at(const ZcRingBuf *rb, uint32_t idx, void *out_elem) {
    if (rb == NULL || out_elem == NULL || idx >= rb->len) return ZC_B6_ERR_INVALID_ARG;
    uint32_t slot = zc_ring_slot_add(rb->head, idx, rb->cap);
    memcpy(out_elem, rb->buf + (size_t)slot * rb->elem_size, rb->elem_size);
    return ZC_B6_OK;
}

/* =========================================================================
 * 3. Closed Integer Logarithmic Basis {H(n), B(n)}
 * ========================================================================= */

/* H(n) = bitlen(n) = ceil(log2(n + 1)): H(0)=0, H(n)=H(n/2)+1 for n>=1. */
static inline uint32_t zc_logaara_H(uint64_t n) {
    if (n == 0u) {
        return 0u;
    }
#if defined(__GNUC__) || defined(__clang__)
    return (uint32_t)(64 - __builtin_clzll(n));
#else
    uint32_t h = 0u;
    while (n > 0u) {
        n >>= 1u;
        h += 1u;
    }
    return h;
#endif
}

/* Exact closed-form O(1) B(n) = sum_{k=1}^n ceil(log2 k) = sum_{j=0}^{n-1} H(j):
 * For n == 0: 0.
 * For n >= 1 with h = H(n - 1) (>= 0):
 *   sum_{j=0}^{n-1} H(j) = sum_{b=1}^{h-1} b * 2^{b-1} + h * (n - 2^{h-1})
 *                        = (h - 2)*2^{h-1} + 1 + h * (n - 2^{h-1})
 *                        = h * n - 2^h + 1  (for h >= 1, and 0 for n <= 1)!
 * Check:
 *   n=1: h=H(0)=0 -> 0
 *   n=2: h=H(1)=1 -> 1*2 - 2 + 1 = 1
 *   n=3: h=H(2)=2 -> 2*3 - 4 + 1 = 3
 *   n=4: h=H(3)=2 -> 2*4 - 4 + 1 = 5
 *   n=5: h=H(4)=3 -> 3*5 - 8 + 1 = 8
 *   n=8: h=H(7)=3 -> 3*8 - 8 + 1 = 17
 *   n=16: h=H(15)=4 -> 4*16 - 16 + 1 = 49!
 */
static inline bool zc_logaara_B(uint64_t n, uint64_t *out) {
    if (out == NULL) return false;
    if (n <= 1u) {
        *out = 0u;
        return true;
    }
    if (n == 2u) {
        *out = 1u;
        return true;
    }
    /* Exact overflow-tight decomposition (zero false-positive overflow):
     *   h = H(n - 1) in [2, 64], half = 2^{h-1} <= n - 1 < n <= 2^h.
     *   B(n) = (h - 2) * 2^{h-1} + 1 + h * (n - 2^{h-1}) = h * n - 2^h + 1.
     * Both additive terms are <= B(n), so this succeeds iff true B(n) <= UINT64_MAX. */
    uint32_t h = zc_logaara_H(n - 1u);
    uint64_t half = 1ULL << (h - 1u);
    uint64_t base = 0u, rem = 0u, sum = 0u;
    if (!zc_aara_mul_u64((uint64_t)(h - 2u), half, &base)) return false;
    if (!zc_aara_add_u64(base, 1u, &base)) return false;
    if (!zc_aara_mul_u64((uint64_t)h, n - half, &rem)) return false;
    if (!zc_aara_add_u64(base, rem, &sum)) return false;
    *out = sum;
    return true;
}

/* Evaluate closed basis potential Phi(n) = c0 + c1*n + cH*H(n) + cB*B(n) overflow-checked. */
static inline bool zc_logaara_phi(
    uint64_t c0, uint64_t c1, uint64_t cH, uint64_t cB, uint64_t n, uint64_t *out) {
    if (out == NULL) return false;
    uint64_t b_val = 0u;
    if (!zc_logaara_B(n, &b_val)) return false;
    uint64_t t1 = 0u, tH = 0u, tB = 0u, s = c0;
    if (!zc_aara_mul_u64(c1, n, &t1)) return false;
    if (!zc_aara_mul_u64(cH, (uint64_t)zc_logaara_H(n), &tH)) return false;
    if (!zc_aara_mul_u64(cB, b_val, &tB)) return false;
    if (!zc_aara_add_u64(s, t1, &s)) return false;
    if (!zc_aara_add_u64(s, tH, &s)) return false;
    if (!zc_aara_add_u64(s, tB, &s)) return false;
    *out = s;
    return true;
}

/* =========================================================================
 * 4. Split-Stack Succinct Bit Zipper O(1) + BP Euler-Tour + Global Parity
 * ========================================================================= */

/* Opposing bit-stacks inside a single packed `uint8_t bits[(cap + 7)/8]` array:
 *   - Left stack bits `0 .. pos-1` live at physical bit indices `0 .. pos-1`
 *     (top of left stack = bit `pos - 1`).
 *   - Right stack bits (head = bit `p`, tail = bit `n-1`) live reversed at
 *     physical bit indices `cap - rlen .. cap - 1`
 *     (top of right stack = bit `cap - rlen`, growing downward toward `pos`!).
 *   - Invariant: `pos + rlen <= cap`, `ones_l == popcount(bits[0..pos-1])`.
 *   - Metadata: 3 counters `(pos, rlen, ones_l)` in `[0, cap]`, fitting in
 *     `3 * H(cap)` bits => total `cap + 3 * H(cap)` bits!
 */
typedef struct {
    uint8_t *bits;
    uint32_t cap;     /* C_max in bits */
    uint32_t pos;     /* left stack size p */
    uint32_t rlen;    /* right stack size n - p */
    uint32_t ones_l;  /* popcount of left stack = rank1(p) */
} ZcBitZipper;

static inline uint8_t zc_bit_get(const uint8_t *arr, uint32_t idx) {
    return (uint8_t)((arr[idx >> 3u] >> (idx & 7u)) & 1u);
}

static inline void zc_bit_set(uint8_t *arr, uint32_t idx, uint8_t val) {
    uint8_t mask = (uint8_t)(1u << (idx & 7u));
    if (val & 1u) {
        arr[idx >> 3u] |= mask;
    } else {
        arr[idx >> 3u] &= (uint8_t)(~mask);
    }
}

static inline ZcB6Status zc_zip_init(ZcBitZipper *z, uint8_t *bits_buf, uint32_t cap_bits) {
    if (z == NULL || (cap_bits > 0u && bits_buf == NULL)) return ZC_B6_ERR_INVALID_ARG;
    z->bits = bits_buf;
    z->cap = cap_bits;
    z->pos = 0u;
    z->rlen = 0u;
    z->ones_l = 0u;
    if (cap_bits > 0u) memset(bits_buf, 0, ((size_t)cap_bits + 7u) >> 3u);
    return ZC_B6_OK;
}

static inline uint32_t zc_zip_len(const ZcBitZipper *z) {
    return (z == NULL) ? 0u : (z->pos + z->rlen);
}

static inline uint64_t zc_zip_space_bits(const ZcBitZipper *z) {
    if (z == NULL) return 0u;
    return (uint64_t)z->cap + 3ULL * (uint64_t)zc_logaara_H(z->cap);
}

/* O(1) cursor rank1(p) */
static inline uint32_t zc_zip_rank1_cursor(const ZcBitZipper *z) {
    return (z == NULL) ? 0u : z->ones_l;
}

/* O(1) cursor prefix_parity(p) */
static inline uint8_t zc_zip_prefix_parity_cursor(const ZcBitZipper *z) {
    return (z == NULL) ? 0u : (uint8_t)(z->ones_l & 1u);
}

/* O(1) BP Euler-tour excess at cursor: 2 * ones_l - pos */
static inline int64_t zc_zip_bp_excess_cursor(const ZcBitZipper *z) {
    if (z == NULL) return 0;
    return 2 * (int64_t)z->ones_l - (int64_t)z->pos;
}

/* Checked logical bit access at index i in [0, pos + rlen) (O(1)) */
static inline ZcB6Status zc_zip_try_get_logical(
    const ZcBitZipper *z, uint32_t idx, uint8_t *out_b) {
    if (z == NULL || z->bits == NULL || out_b == NULL || idx >= z->pos + z->rlen) {
        return ZC_B6_ERR_INVALID_ARG;
    }
    if (idx < z->pos) {
        *out_b = zc_bit_get(z->bits, idx);
        return ZC_B6_OK;
    }
    uint32_t offset_from_rtop = idx - z->pos;
    uint32_t phys = (z->cap - z->rlen) + offset_from_rtop;
    *out_b = zc_bit_get(z->bits, phys);
    return ZC_B6_OK;
}

/* Logical bit access at index i in [0, pos + rlen) (O(1), bounds-safe: returns 0 if OOB) */
static inline uint8_t zc_zip_get_logical(const ZcBitZipper *z, uint32_t idx) {
    uint8_t b = 0u;
    (void)zc_zip_try_get_logical(z, idx, &b);
    return b;
}

/* O(1) move cursor right: pop top of right stack (`cap - rlen`), push onto left (`pos`) */
static inline ZcB6Status zc_zip_move_right(ZcBitZipper *z) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->rlen == 0u) return ZC_B6_ERR_EMPTY;
    uint32_t rtop = z->cap - z->rlen;
    uint8_t b = zc_bit_get(z->bits, rtop);
    zc_bit_set(z->bits, z->pos, b);
    z->pos += 1u;
    z->rlen -= 1u;
    z->ones_l += (uint32_t)b;
    return ZC_B6_OK;
}

/* O(1) move cursor left: pop top of left stack (`pos - 1`), push onto right (`cap - rlen - 1`) */
static inline ZcB6Status zc_zip_move_left(ZcBitZipper *z) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->pos == 0u) return ZC_B6_ERR_EMPTY;
    uint8_t b = zc_bit_get(z->bits, z->pos - 1u);
    z->pos -= 1u;
    z->rlen += 1u;
    z->ones_l -= (uint32_t)b;
    zc_bit_set(z->bits, z->cap - z->rlen, b);
    return ZC_B6_OK;
}

/* O(1) flip bit at cursor (head of right stack) */
static inline ZcB6Status zc_zip_flip_cursor(ZcBitZipper *z) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->rlen == 0u) return ZC_B6_ERR_EMPTY;
    uint32_t rtop = z->cap - z->rlen;
    uint8_t b = zc_bit_get(z->bits, rtop);
    zc_bit_set(z->bits, rtop, (uint8_t)(b ^ 1u));
    return ZC_B6_OK;
}

/* O(1) flip bit immediately left of cursor (head of left stack) */
static inline ZcB6Status zc_zip_flip_left(ZcBitZipper *z) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->pos == 0u) return ZC_B6_ERR_EMPTY;
    uint32_t ltop = z->pos - 1u;
    uint8_t b = zc_bit_get(z->bits, ltop);
    zc_bit_set(z->bits, ltop, (uint8_t)(b ^ 1u));
    if (b) z->ones_l -= 1u;
    else   z->ones_l += 1u;
    return ZC_B6_OK;
}

/* O(1) insert bit at cursor (pushes onto right stack, cursor stays at p) */
static inline ZcB6Status zc_zip_insert_right(ZcBitZipper *z, uint8_t b) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->pos + z->rlen >= z->cap) return ZC_B6_ERR_OOM;
    z->rlen += 1u;
    zc_bit_set(z->bits, z->cap - z->rlen, (uint8_t)(b & 1u));
    return ZC_B6_OK;
}

/* O(1) insert bit immediately left of cursor (pushes onto left stack, cursor advances) */
static inline ZcB6Status zc_zip_insert_left(ZcBitZipper *z, uint8_t b) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->pos + z->rlen >= z->cap) return ZC_B6_ERR_OOM;
    uint8_t bit = (uint8_t)(b & 1u);
    zc_bit_set(z->bits, z->pos, bit);
    z->pos += 1u;
    z->ones_l += (uint32_t)bit;
    return ZC_B6_OK;
}

/* O(1) delete bit at cursor (pops from right stack) */
static inline ZcB6Status zc_zip_delete_right(ZcBitZipper *z, uint8_t *out_b) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->rlen == 0u) return ZC_B6_ERR_EMPTY;
    uint8_t b = zc_bit_get(z->bits, z->cap - z->rlen);
    z->rlen -= 1u;
    if (out_b != NULL) *out_b = b;
    return ZC_B6_OK;
}

/* O(1) delete bit immediately left of cursor (pops from left stack) */
static inline ZcB6Status zc_zip_delete_left(ZcBitZipper *z, uint8_t *out_b) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->pos == 0u) return ZC_B6_ERR_EMPTY;
    uint8_t b = zc_bit_get(z->bits, z->pos - 1u);
    z->pos -= 1u;
    z->ones_l -= (uint32_t)b;
    if (out_b != NULL) *out_b = b;
    return ZC_B6_OK;
}

/* O(1) local BP Euler-tour leaf insertion `()` at cursor */
static inline ZcB6Status zc_zip_bp_insert_leaf(ZcBitZipper *z) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->cap - (z->pos + z->rlen) < 2u) return ZC_B6_ERR_OOM;
    /* Push ')' then '(' onto right stack so head of right is '(' followed by ')' */
    zc_zip_insert_right(z, 0u);
    zc_zip_insert_right(z, 1u);
    return ZC_B6_OK;
}

/* O(1) local BP Euler-tour leaf deletion `()` at cursor */
static inline ZcB6Status zc_zip_bp_delete_leaf(ZcBitZipper *z) {
    if (z == NULL) return ZC_B6_ERR_INVALID_ARG;
    if (z->rlen < 2u) return ZC_B6_ERR_BP_INVALID;
    uint32_t rtop = z->cap - z->rlen;
    uint8_t b0 = zc_bit_get(z->bits, rtop);
    uint8_t b1 = zc_bit_get(z->bits, rtop + 1u);
    if (b0 != 1u || b1 != 0u) return ZC_B6_ERR_BP_INVALID;
    z->rlen -= 2u;
    return ZC_B6_OK;
}

/* Global Parity Trade-Off Stores:
 *   Scheme A (`ZcBlockParity`): stores K block parities (`u = 2`, `q <= K + B`).
 *   Scheme B (`ZcBlockPrefixParity`): stores K cumulative prefix parities (`q <= 1 + B`, `u <= 1 + K`).
 */
typedef struct {
    uint8_t *data_bits;
    uint8_t *meta_bits;
    uint32_t n_bits;
    uint32_t block_size;
    uint32_t n_blocks;
} ZcGlobalParityStore;

static inline ZcB6Status zc_gpar_init(
    ZcGlobalParityStore *s, uint8_t *data_bits, uint8_t *meta_bits,
    uint32_t n_bits, uint32_t block_size) {
    if (s == NULL || data_bits == NULL || meta_bits == NULL ||
        n_bits == 0u || block_size == 0u) {
        return ZC_B6_ERR_INVALID_ARG;
    }
    s->data_bits = data_bits;
    s->meta_bits = meta_bits;
    s->n_bits = n_bits;
    s->block_size = block_size;
    s->n_blocks = 1u + (n_bits - 1u) / block_size;
    memset(data_bits, 0, ((size_t)n_bits + 7u) >> 3u);
    memset(meta_bits, 0, ((size_t)s->n_blocks + 7u) >> 3u);
    return ZC_B6_OK;
}

/* Scheme A (Block Parities): flip updates exactly 2 bits (data + 1 block parity).
 * Returns 0 on invalid/out-of-bounds arguments. */
static inline uint32_t zc_gpar_block_flip(ZcGlobalParityStore *s, uint32_t i) {
    if (s == NULL || i >= s->n_bits) return 0u;
    uint8_t old_b = zc_bit_get(s->data_bits, i);
    zc_bit_set(s->data_bits, i, (uint8_t)(old_b ^ 1u));
    uint32_t blk = i / s->block_size;
    uint8_t old_p = zc_bit_get(s->meta_bits, blk);
    zc_bit_set(s->meta_bits, blk, (uint8_t)(old_p ^ 1u));
    return 2u; /* exact bit writes */
}

static inline uint8_t zc_gpar_block_prefix_query(
    const ZcGlobalParityStore *s, uint32_t j, uint32_t *out_probes) {
    if (s == NULL || j > s->n_bits) {
        if (out_probes != NULL) *out_probes = 0u;
        return 0u;
    }
    uint32_t full_blocks = j / s->block_size;
    uint32_t rem = j % s->block_size;
    uint8_t acc = 0u;
    uint32_t probes = 0u;
    for (uint32_t b = 0u; b < full_blocks; ++b) {
        acc ^= zc_bit_get(s->meta_bits, b);
        probes += 1u;
    }
    uint32_t base = full_blocks * s->block_size;
    for (uint32_t t = 0u; t < rem; ++t) {
        acc ^= zc_bit_get(s->data_bits, base + t);
        probes += 1u;
    }
    if (out_probes != NULL) *out_probes = probes;
    return acc;
}

/* Scheme B (Block Prefix Parities): meta[b] = XOR_{u <= b} block_par(u) for b in [0, n_blocks).
 * Uses EXACTLY n_blocks metadata bits (same redundancy r = K as Scheme A; empty prefix b=0 is 0).
 * Returns 0 on invalid/out-of-bounds arguments. */
static inline uint32_t zc_gpar_prefix_flip(ZcGlobalParityStore *s, uint32_t i) {
    if (s == NULL || i >= s->n_bits) return 0u;
    uint8_t old_b = zc_bit_get(s->data_bits, i);
    zc_bit_set(s->data_bits, i, (uint8_t)(old_b ^ 1u));
    uint32_t blk = i / s->block_size;
    uint32_t writes = 1u;
    for (uint32_t b = blk; b < s->n_blocks; ++b) {
        uint8_t old_p = zc_bit_get(s->meta_bits, b);
        zc_bit_set(s->meta_bits, b, (uint8_t)(old_p ^ 1u));
        writes += 1u;
    }
    return writes;
}

static inline uint8_t zc_gpar_prefix_query(
    const ZcGlobalParityStore *s, uint32_t j, uint32_t *out_probes) {
    if (s == NULL || j > s->n_bits) {
        if (out_probes != NULL) *out_probes = 0u;
        return 0u;
    }
    uint32_t full_blocks = j / s->block_size;
    uint32_t rem = j % s->block_size;
    uint8_t acc = 0u;
    uint32_t probes = 0u;
    if (full_blocks > 0u) {
        acc = zc_bit_get(s->meta_bits, full_blocks - 1u);
        probes = 1u;
    }
    uint32_t base = full_blocks * s->block_size;
    for (uint32_t t = 0u; t < rem; ++t) {
        acc ^= zc_bit_get(s->data_bits, base + t);
        probes += 1u;
    }
    if (out_probes != NULL) *out_probes = probes;
    return acc;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_BIPOLAR_ZIPPER_LOGAARA_H */
