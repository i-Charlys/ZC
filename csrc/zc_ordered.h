/*
 * zc_ordered.h - ordered set and ordered map of i64 keys, as a B+tree.
 *
 * A node is ZC_ORD_NODE bytes (eight cache lines). Keys sit together at the
 * start of the node and unused key slots hold INT64_MAX, so finding a position
 * is counting the smaller keys: one key in eight picks a run of eight, with no
 * branch on the data. Every key (and value) lives in a leaf; leaves are linked
 * for in-order walks.
 * Nodes are numbered with 32 bits inside one reserved region.
 *
 * A node that drops under a third of its capacity is merged with a neighbour
 * or shares its keys with it. Appending past the greatest key leaves the full
 * node behind, so keys inserted in order fill their nodes.
 *
 * Not thread-safe. No heap allocator: memory comes from mmap / VirtualAlloc.
 * Figures: benchmarks/ensemble_ordonne/LISEZMOI.md.
 */
#ifndef ZC_ORDERED_H
#define ZC_ORDERED_H

#if !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <sys/mman.h>
#  if !defined(MAP_ANONYMOUS) && defined(MAP_ANON)
#    define MAP_ANONYMOUS MAP_ANON
#  endif
#  ifndef MAP_NORESERVE
#    define MAP_NORESERVE 0
#  endif
#endif

#ifndef ZC_ORD_NODE
#  define ZC_ORD_NODE 512u
#endif
/* The last 16 bytes of a node: key count, next and previous leaf. */
#define ZC_ORD_META (ZC_ORD_NODE - 16u)
#define ZC_ORD_SET_CAP (ZC_ORD_META / 8u)        /* keys of a set leaf */
#define ZC_ORD_MAP_CAP (ZC_ORD_META / 16u)       /* pairs of a map leaf */
#define ZC_ORD_INNER_CAP ((ZC_ORD_META - 4u) / 12u) /* separators; one more child */
/* The node search counts a run of eight keys. */
typedef char zc_ord_node_holds_eight[ZC_ORD_MAP_CAP >= 8u ? 1 : -1];
#define ZC_ORD_MAX_KEYS ((uint64_t)1 << 32)
#define ZC_ORD_DEPTH 24

#define ZC_ORD_OK 0
#define ZC_ORD_ENOENT (-2)
#define ZC_ORD_EINVAL (-22)
#define ZC_ORD_ENOMEM (-12)
#define ZC_ORD_EFULL (-28)

#if defined(__GNUC__) || defined(__clang__)
#  define ZC_ORD_FN static inline __attribute__((unused))
#  define ZC_ORD_INLINE static inline __attribute__((always_inline, unused))
#else
#  define ZC_ORD_FN static inline
#  define ZC_ORD_INLINE static __forceinline
#endif

typedef struct ZcOrd {
    uint8_t *mem;       /* node n is at mem + n * ZC_ORD_NODE; node 0 is "none" */
    size_t map_len;
    uint64_t len, max_keys;
    uint32_t root, height; /* height 1: the root is a leaf */
    uint32_t used;         /* nodes ever taken, node 0 included */
    uint32_t free_head;
    uint32_t nodes;        /* nodes reserved */
    uint32_t cap;          /* keys of a leaf: ZC_ORD_SET_CAP or ZC_ORD_MAP_CAP */
#if defined(_WIN32)
    size_t committed;
#endif
} ZcOrd;

ZC_ORD_INLINE int64_t *zc_ord_keys(const ZcOrd *t, uint32_t n) {
    return (int64_t *)(void *)(t->mem + (size_t)n * ZC_ORD_NODE);
}
ZC_ORD_INLINE uint32_t *zc_ord_meta(const ZcOrd *t, uint32_t n) {
    return (uint32_t *)(void *)(t->mem + (size_t)n * ZC_ORD_NODE + ZC_ORD_META);
}
#define ZC_ORD_COUNT(t, n) (zc_ord_meta((t), (n))[0])
#define ZC_ORD_NEXT(t, n) (zc_ord_meta((t), (n))[1])
#define ZC_ORD_PREV(t, n) (zc_ord_meta((t), (n))[2])
ZC_ORD_INLINE uint32_t *zc_ord_child(const ZcOrd *t, uint32_t n) {
    return (uint32_t *)(void *)(zc_ord_keys(t, n) + ZC_ORD_INNER_CAP);
}
ZC_ORD_INLINE int64_t *zc_ord_vals(const ZcOrd *t, uint32_t n) {
    return zc_ord_keys(t, n) + ZC_ORD_MAP_CAP;
}

/* Keys of the node strictly below `x`: every eighth key picks a run of eight,
 * which is counted. Keys are in order and the free slots hold INT64_MAX. */
ZC_ORD_INLINE uint32_t zc_ord_below(const int64_t *k, uint32_t cap, int64_t x) {
    uint32_t j = 0u;
    for (uint32_t i = 7u; i < cap; i += 8u) j += k[i] < x;
    uint32_t r = j * 8u < cap - 8u ? j * 8u : cap - 8u;
    const int64_t *run = k + r;
    for (uint32_t i = 0u; i < 8u; ++i) r += run[i] < x;
    return r;
}
ZC_ORD_INLINE uint32_t zc_ord_upto(const int64_t *k, uint32_t cap, uint32_t count, int64_t x) {
    /* A free slot is never below a bound. */
    return x == INT64_MAX ? count : zc_ord_below(k, cap, x + 1);
}

ZC_ORD_INLINE void zc_ord_pad(int64_t *k, uint32_t from, uint32_t to) {
    for (uint32_t i = from; i < to; ++i) k[i] = INT64_MAX;
}

/* Make sure `more` nodes can be taken without a failure. */
ZC_ORD_FN int zc_ord_ensure(ZcOrd *t, uint32_t more) {
    if ((uint64_t)t->used + more > t->nodes) return ZC_ORD_ENOMEM;
#if defined(_WIN32)
    size_t need = (size_t)(t->used + more) * ZC_ORD_NODE;
    if (need > t->committed) {
        size_t grown = (need + 0xFFFFu) & ~(size_t)0xFFFFu;
        if (grown > t->map_len) grown = t->map_len;
        if (VirtualAlloc(t->mem + t->committed, grown - t->committed, MEM_COMMIT,
                         PAGE_READWRITE) == NULL) {
            return ZC_ORD_ENOMEM;
        }
        t->committed = grown;
    }
#endif
    return ZC_ORD_OK;
}

/* A node with no key. `zc_ord_ensure` came first. */
ZC_ORD_FN uint32_t zc_ord_take(ZcOrd *t) {
    uint32_t n = t->free_head;
    if (n != 0u) {
        t->free_head = ZC_ORD_NEXT(t, n);
    } else {
        n = t->used++;
    }
    zc_ord_meta(t, n)[0] = 0u;
    zc_ord_meta(t, n)[1] = 0u;
    zc_ord_meta(t, n)[2] = 0u;
    return n;
}

ZC_ORD_FN void zc_ord_give(ZcOrd *t, uint32_t n) {
    ZC_ORD_NEXT(t, n) = t->free_head;
    t->free_head = n;
}

ZC_ORD_FN void zc_ord_close(ZcOrd *t) {
    if (t->mem != NULL) {
#if defined(_WIN32)
        VirtualFree(t->mem, 0, MEM_RELEASE);
#else
        (void)munmap(t->mem, t->map_len);
#endif
    }
    memset(t, 0, sizeof(*t));
}

/* Room for `max_keys` keys. `with_values` makes a map. Only address space is taken. */
ZC_ORD_FN int zc_ord_open(ZcOrd *t, uint64_t max_keys, bool with_values) {
    memset(t, 0, sizeof(*t));
    if (max_keys == 0u || max_keys > ZC_ORD_MAX_KEYS) return ZC_ORD_EINVAL;
    t->cap = with_values ? ZC_ORD_MAP_CAP : ZC_ORD_SET_CAP;
    /* Every node but the rightmost of its level holds a third of its capacity. */
    uint64_t nodes = 2u * (max_keys / (t->cap / 3u)) + 64u;
    if (nodes > UINT32_MAX || nodes > SIZE_MAX / ZC_ORD_NODE) return ZC_ORD_EINVAL;
    size_t len = (size_t)nodes * ZC_ORD_NODE;
#if defined(_WIN32)
    uint8_t *m = (uint8_t *)VirtualAlloc(NULL, len, MEM_RESERVE, PAGE_NOACCESS);
    if (m == NULL) return ZC_ORD_ENOMEM;
#else
    void *raw = mmap(NULL, len, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (raw == MAP_FAILED) return ZC_ORD_ENOMEM;
    uint8_t *m = (uint8_t *)raw;
#endif
    t->mem = m;
    t->map_len = len;
    t->nodes = (uint32_t)nodes;
    t->max_keys = max_keys;
    t->used = 1u;
    if (zc_ord_ensure(t, 1u) != ZC_ORD_OK) {
        zc_ord_close(t);
        return ZC_ORD_ENOMEM;
    }
    t->root = zc_ord_take(t);
    t->height = 1u;
    zc_ord_pad(zc_ord_keys(t, t->root), 0u, t->cap);
    return ZC_ORD_OK;
}

/* Bytes of the nodes ever taken: what the tree keeps in memory. */
ZC_ORD_FN uint64_t zc_ord_bytes(const ZcOrd *t) {
    return (uint64_t)t->used * ZC_ORD_NODE;
}

/* The leaf where `x` is or would go. */
ZC_ORD_INLINE uint32_t zc_ord_leaf(const ZcOrd *t, int64_t x) {
    uint32_t n = t->root;
    for (uint32_t d = 1u; d < t->height; ++d) {
        n = zc_ord_child(t, n)[zc_ord_upto(zc_ord_keys(t, n), ZC_ORD_INNER_CAP,
                                           ZC_ORD_COUNT(t, n), x)];
    }
    return n;
}

/* `cap` is t->cap, passed as a constant so the node scan is a fixed loop. */
ZC_ORD_INLINE bool zc_ord_find(const ZcOrd *t, int64_t x, uint32_t cap, uint32_t *leaf,
                               uint32_t *pos) {
    uint32_t n = zc_ord_leaf(t, x);
    uint32_t i = zc_ord_below(zc_ord_keys(t, n), cap, x);
    *leaf = n;
    *pos = i;
    return i < ZC_ORD_COUNT(t, n) && zc_ord_keys(t, n)[i] == x;
}

/* Insert separator `sep` and the node `right` after child `i` of inner node `p`. */
ZC_ORD_FN void zc_ord_inner_put(ZcOrd *t, uint32_t p, uint32_t i, int64_t sep, uint32_t right) {
    int64_t *k = zc_ord_keys(t, p);
    uint32_t *c = zc_ord_child(t, p);
    uint32_t count = ZC_ORD_COUNT(t, p);
    memmove(k + i + 1u, k + i, (size_t)(count - i) * sizeof(*k));
    memmove(c + i + 2u, c + i + 1u, (size_t)(count - i) * sizeof(*c));
    k[i] = sep;
    c[i + 1u] = right;
    ZC_ORD_COUNT(t, p) = count + 1u;
}

/* 1: added; 0: the key was there (a map takes the new value); < 0: error. */
ZC_ORD_INLINE int zc_ord_insert_cap(ZcOrd *t, int64_t x, int64_t v, uint32_t cap) {
    uint32_t path[ZC_ORD_DEPTH], slot[ZC_ORD_DEPTH];
    const bool map = cap == ZC_ORD_MAP_CAP;
    uint32_t n = t->root;
    for (uint32_t d = 0u; d + 1u < t->height; ++d) {
        uint32_t i = zc_ord_upto(zc_ord_keys(t, n), ZC_ORD_INNER_CAP, ZC_ORD_COUNT(t, n), x);
        path[d] = n;
        slot[d] = i;
        n = zc_ord_child(t, n)[i];
    }
    int64_t *k = zc_ord_keys(t, n);
    uint32_t count = ZC_ORD_COUNT(t, n);
    uint32_t pos = zc_ord_below(k, cap, x);
    if (pos < count && k[pos] == x) {
        if (map) zc_ord_vals(t, n)[pos] = v;
        return 0;
    }
    if (t->len >= t->max_keys) return ZC_ORD_EFULL;

    uint32_t right = 0u;
    bool append = false;
    if (count == cap) {
        /* One node per level and a new root at most. */
        if (t->height >= ZC_ORD_DEPTH || zc_ord_ensure(t, t->height + 1u) != ZC_ORD_OK) {
            return ZC_ORD_ENOMEM;
        }
        right = zc_ord_take(t);
        append = pos == cap && ZC_ORD_NEXT(t, n) == 0u;
        uint32_t keep = append ? cap : cap / 2u;
        uint32_t moved = cap - keep;
        int64_t *rk = zc_ord_keys(t, right);
        memcpy(rk, k + keep, (size_t)moved * sizeof(*k));
        zc_ord_pad(rk, moved, cap);
        zc_ord_pad(k, keep, cap);
        if (map) {
            memcpy(zc_ord_vals(t, right), zc_ord_vals(t, n) + keep, (size_t)moved * sizeof(v));
        }
        ZC_ORD_COUNT(t, n) = keep;
        ZC_ORD_COUNT(t, right) = moved;
        ZC_ORD_NEXT(t, right) = ZC_ORD_NEXT(t, n);
        ZC_ORD_PREV(t, right) = n;
        if (ZC_ORD_NEXT(t, n) != 0u) ZC_ORD_PREV(t, ZC_ORD_NEXT(t, n)) = right;
        ZC_ORD_NEXT(t, n) = right;
    }

    uint32_t into = n;
    if (right != 0u && (append || pos > ZC_ORD_COUNT(t, n))) {
        into = right;
        pos -= ZC_ORD_COUNT(t, n);
        k = zc_ord_keys(t, right);
    }
    count = ZC_ORD_COUNT(t, into);
    memmove(k + pos + 1u, k + pos, (size_t)(count - pos) * sizeof(*k));
    k[pos] = x;
    if (map) {
        int64_t *vals = zc_ord_vals(t, into);
        memmove(vals + pos + 1u, vals + pos, (size_t)(count - pos) * sizeof(v));
        vals[pos] = v;
    }
    ZC_ORD_COUNT(t, into) = count + 1u;
    t->len++;
    if (right == 0u) return 1;

    /* Hand the new node to the parents, splitting the full ones. */
    int64_t sep = zc_ord_keys(t, right)[0];
    for (uint32_t d = t->height - 1u; d-- > 0u;) {
        uint32_t p = path[d], i = slot[d];
        if (ZC_ORD_COUNT(t, p) < ZC_ORD_INNER_CAP) {
            zc_ord_inner_put(t, p, i, sep, right);
            return 1;
        }
        int64_t *pk = zc_ord_keys(t, p);
        uint32_t *pc = zc_ord_child(t, p);
        int64_t keys[ZC_ORD_INNER_CAP + 1u];
        uint32_t child[ZC_ORD_INNER_CAP + 2u];
        memcpy(keys, pk, (size_t)i * sizeof(*pk));
        keys[i] = sep;
        memcpy(keys + i + 1u, pk + i, (size_t)(ZC_ORD_INNER_CAP - i) * sizeof(*pk));
        memcpy(child, pc, (size_t)(i + 1u) * sizeof(*pc));
        child[i + 1u] = right;
        memcpy(child + i + 2u, pc + i + 1u, (size_t)(ZC_ORD_INNER_CAP - i) * sizeof(*pc));

        uint32_t keep = append ? ZC_ORD_INNER_CAP - 1u : (ZC_ORD_INNER_CAP + 1u) / 2u;
        uint32_t moved = ZC_ORD_INNER_CAP - keep;
        uint32_t q = zc_ord_take(t);
        int64_t *qk = zc_ord_keys(t, q);
        memcpy(pk, keys, (size_t)keep * sizeof(*pk));
        zc_ord_pad(pk, keep, ZC_ORD_INNER_CAP);
        memcpy(pc, child, (size_t)(keep + 1u) * sizeof(*pc));
        memcpy(qk, keys + keep + 1u, (size_t)moved * sizeof(*qk));
        zc_ord_pad(qk, moved, ZC_ORD_INNER_CAP);
        memcpy(zc_ord_child(t, q), child + keep + 1u, (size_t)(moved + 1u) * sizeof(*pc));
        ZC_ORD_COUNT(t, p) = keep;
        ZC_ORD_COUNT(t, q) = moved;
        sep = keys[keep];
        right = q;
    }
    uint32_t root = zc_ord_take(t);
    zc_ord_pad(zc_ord_keys(t, root), 0u, ZC_ORD_INNER_CAP);
    zc_ord_keys(t, root)[0] = sep;
    zc_ord_child(t, root)[0] = t->root;
    zc_ord_child(t, root)[1] = right;
    ZC_ORD_COUNT(t, root) = 1u;
    t->root = root;
    t->height++;
    return 1;
}

/* Drop separator `s` and child `s + 1` of inner node `p`. */
ZC_ORD_FN void zc_ord_inner_drop(ZcOrd *t, uint32_t p, uint32_t s) {
    int64_t *k = zc_ord_keys(t, p);
    uint32_t *c = zc_ord_child(t, p);
    uint32_t count = ZC_ORD_COUNT(t, p);
    memmove(k + s, k + s + 1u, (size_t)(count - s - 1u) * sizeof(*k));
    memmove(c + s + 1u, c + s + 2u, (size_t)(count - s - 1u) * sizeof(*c));
    k[count - 1u] = INT64_MAX;
    ZC_ORD_COUNT(t, p) = count - 1u;
}

/* Leaves `s` and `s + 1` of `p`: one of them is short. True when they merged. */
ZC_ORD_FN bool zc_ord_even_leaves(ZcOrd *t, uint32_t p, uint32_t s) {
    const bool map = t->cap == ZC_ORD_MAP_CAP;
    uint32_t l = zc_ord_child(t, p)[s], r = zc_ord_child(t, p)[s + 1u];
    int64_t *lk = zc_ord_keys(t, l), *rk = zc_ord_keys(t, r);
    int64_t *lv = zc_ord_vals(t, l), *rv = zc_ord_vals(t, r);
    uint32_t nl = ZC_ORD_COUNT(t, l), nr = ZC_ORD_COUNT(t, r), total = nl + nr;
    if (total <= t->cap) {
        memcpy(lk + nl, rk, (size_t)nr * sizeof(*lk));
        if (map) memcpy(lv + nl, rv, (size_t)nr * sizeof(*lv));
        ZC_ORD_COUNT(t, l) = total;
        ZC_ORD_NEXT(t, l) = ZC_ORD_NEXT(t, r);
        if (ZC_ORD_NEXT(t, r) != 0u) ZC_ORD_PREV(t, ZC_ORD_NEXT(t, r)) = l;
        zc_ord_give(t, r);
        zc_ord_inner_drop(t, p, s);
        return true;
    }
    uint32_t want = total / 2u;
    if (nl < want) {
        uint32_t m = want - nl;
        memcpy(lk + nl, rk, (size_t)m * sizeof(*lk));
        memmove(rk, rk + m, (size_t)(nr - m) * sizeof(*rk));
        zc_ord_pad(rk, nr - m, nr);
        if (map) {
            memcpy(lv + nl, rv, (size_t)m * sizeof(*lv));
            memmove(rv, rv + m, (size_t)(nr - m) * sizeof(*rv));
        }
    } else {
        uint32_t m = nl - want;
        memmove(rk + m, rk, (size_t)nr * sizeof(*rk));
        memcpy(rk, lk + want, (size_t)m * sizeof(*rk));
        zc_ord_pad(lk, want, nl);
        if (map) {
            memmove(rv + m, rv, (size_t)nr * sizeof(*rv));
            memcpy(rv, lv + want, (size_t)m * sizeof(*rv));
        }
    }
    ZC_ORD_COUNT(t, l) = want;
    ZC_ORD_COUNT(t, r) = total - want;
    zc_ord_keys(t, p)[s] = rk[0];
    return false;
}

/* The same for two inner nodes, whose separator in `p` moves through. */
ZC_ORD_FN bool zc_ord_even_inners(ZcOrd *t, uint32_t p, uint32_t s) {
    uint32_t l = zc_ord_child(t, p)[s], r = zc_ord_child(t, p)[s + 1u];
    int64_t *lk = zc_ord_keys(t, l), *rk = zc_ord_keys(t, r);
    uint32_t *lc = zc_ord_child(t, l), *rc = zc_ord_child(t, r);
    uint32_t nl = ZC_ORD_COUNT(t, l), nr = ZC_ORD_COUNT(t, r), total = nl + 1u + nr;
    int64_t sep = zc_ord_keys(t, p)[s];
    if (total <= ZC_ORD_INNER_CAP) {
        lk[nl] = sep;
        memcpy(lk + nl + 1u, rk, (size_t)nr * sizeof(*lk));
        memcpy(lc + nl + 1u, rc, (size_t)(nr + 1u) * sizeof(*lc));
        ZC_ORD_COUNT(t, l) = total;
        zc_ord_give(t, r);
        zc_ord_inner_drop(t, p, s);
        return true;
    }
    int64_t keys[2u * ZC_ORD_INNER_CAP + 1u];
    uint32_t child[2u * ZC_ORD_INNER_CAP + 2u];
    memcpy(keys, lk, (size_t)nl * sizeof(*keys));
    keys[nl] = sep;
    memcpy(keys + nl + 1u, rk, (size_t)nr * sizeof(*keys));
    memcpy(child, lc, (size_t)(nl + 1u) * sizeof(*child));
    memcpy(child + nl + 1u, rc, (size_t)(nr + 1u) * sizeof(*child));
    uint32_t want = total / 2u, rest = total - want - 1u;
    memcpy(lk, keys, (size_t)want * sizeof(*keys));
    zc_ord_pad(lk, want, ZC_ORD_INNER_CAP);
    memcpy(lc, child, (size_t)(want + 1u) * sizeof(*child));
    memcpy(rk, keys + want + 1u, (size_t)rest * sizeof(*keys));
    zc_ord_pad(rk, rest, ZC_ORD_INNER_CAP);
    memcpy(rc, child + want + 1u, (size_t)(rest + 1u) * sizeof(*child));
    ZC_ORD_COUNT(t, l) = want;
    ZC_ORD_COUNT(t, r) = rest;
    zc_ord_keys(t, p)[s] = keys[want];
    return false;
}

/* 1: removed; 0: the key was not there. */
ZC_ORD_INLINE int zc_ord_remove_cap(ZcOrd *t, int64_t x, uint32_t cap) {
    uint32_t path[ZC_ORD_DEPTH], slot[ZC_ORD_DEPTH];
    uint32_t n = t->root;
    for (uint32_t d = 0u; d + 1u < t->height; ++d) {
        uint32_t i = zc_ord_upto(zc_ord_keys(t, n), ZC_ORD_INNER_CAP, ZC_ORD_COUNT(t, n), x);
        path[d] = n;
        slot[d] = i;
        n = zc_ord_child(t, n)[i];
    }
    int64_t *k = zc_ord_keys(t, n);
    uint32_t count = ZC_ORD_COUNT(t, n);
    uint32_t pos = zc_ord_below(k, cap, x);
    if (pos >= count || k[pos] != x) return 0;
    memmove(k + pos, k + pos + 1u, (size_t)(count - pos - 1u) * sizeof(*k));
    k[count - 1u] = INT64_MAX;
    if (cap == ZC_ORD_MAP_CAP) {
        int64_t *vals = zc_ord_vals(t, n);
        memmove(vals + pos, vals + pos + 1u, (size_t)(count - pos - 1u) * sizeof(*vals));
    }
    ZC_ORD_COUNT(t, n) = --count;
    t->len--;
    if (t->height == 1u || count >= cap / 3u) return 1;

    for (uint32_t d = t->height - 1u; d-- > 0u;) {
        uint32_t p = path[d];
        uint32_t s = slot[d] > 0u ? slot[d] - 1u : 0u;
        bool merged = d + 2u == t->height ? zc_ord_even_leaves(t, p, s)
                                          : zc_ord_even_inners(t, p, s);
        if (!merged || ZC_ORD_COUNT(t, p) >= ZC_ORD_INNER_CAP / 3u) break;
    }
    if (ZC_ORD_COUNT(t, t->root) == 0u && t->height > 1u) {
        uint32_t old = t->root;
        t->root = zc_ord_child(t, old)[0];
        t->height--;
        zc_ord_give(t, old);
    }
    return 1;
}

/* Least key at or above `x`, and its place. */
ZC_ORD_INLINE bool zc_ord_ceil_cap(const ZcOrd *t, int64_t x, uint32_t cap, uint32_t *leaf,
                                   uint32_t *pos) {
    uint32_t n = zc_ord_leaf(t, x);
    uint32_t i = zc_ord_below(zc_ord_keys(t, n), cap, x);
    if (i >= ZC_ORD_COUNT(t, n)) {
        n = ZC_ORD_NEXT(t, n);
        i = 0u;
    }
    *leaf = n;
    *pos = i;
    return n != 0u && i < ZC_ORD_COUNT(t, n);
}

/* Greatest key at or below `x`, and its place. */
ZC_ORD_INLINE bool zc_ord_floor_cap(const ZcOrd *t, int64_t x, uint32_t cap, uint32_t *leaf,
                                    uint32_t *pos) {
    uint32_t n = zc_ord_leaf(t, x);
    uint32_t i = zc_ord_upto(zc_ord_keys(t, n), cap, ZC_ORD_COUNT(t, n), x);
    if (i == 0u) {
        n = ZC_ORD_PREV(t, n);
        if (n == 0u) return false;
        i = ZC_ORD_COUNT(t, n);
    }
    *leaf = n;
    *pos = i - 1u;
    return true;
}

/*
 * Keys of [lo, hi] in order, at most `room`, into `keys` (and their values into
 * `vals` for a map). Returns how many. To go on, start again above the last one.
 */
ZC_ORD_INLINE uint64_t zc_ord_range_cap(const ZcOrd *t, int64_t lo, int64_t hi, uint32_t cap,
                                        int64_t *keys, int64_t *vals, uint64_t room) {
    uint32_t n, i;
    uint64_t done = 0u;
    if (room == 0u || lo > hi || !zc_ord_ceil_cap(t, lo, cap, &n, &i)) return 0u;
    while (n != 0u && done < room) {
        uint32_t count = ZC_ORD_COUNT(t, n);
        uint32_t end = zc_ord_upto(zc_ord_keys(t, n), cap, count, hi);
        if (end <= i) break;
        uint64_t take = end - i < room - done ? end - i : room - done;
        memcpy(keys + done, zc_ord_keys(t, n) + i, (size_t)take * sizeof(*keys));
        if (cap == ZC_ORD_MAP_CAP && vals != NULL) {
            memcpy(vals + done, zc_ord_vals(t, n) + i, (size_t)take * sizeof(*vals));
        }
        done += take;
        if (end < count) break;
        n = ZC_ORD_NEXT(t, n);
        i = 0u;
    }
    return done;
}

#endif /* ZC_ORDERED_H */
