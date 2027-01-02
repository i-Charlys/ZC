/*
 * Random operations on zc_ordered.h against a sorted array, with the shape of
 * the tree checked along the way.
 *   gcc -std=c11 -O1 -g -fsanitize=address,undefined csrc/test_ordered.c
 * Add -DZC_ORD_NODE=144 (the smallest nodes) for deep trees on few keys.
 */
#include "zc_ordered.h"

#include <stdio.h>
#include <stdlib.h>

static int fails;
#define CHECK(c) do { if (!(c)) { if (fails++ < 10) \
    printf("FAIL line %d: %s\n", __LINE__, #c); } } while (0)

/* The model: keys in order, each with its value. */
#define ROOM 60000
static int64_t mk[ROOM], mv[ROOM];
static size_t mn;

static size_t model_at(int64_t x) {
    size_t lo = 0, hi = mn;
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        if (mk[mid] < x) lo = mid + 1; else hi = mid;
    }
    return lo;
}

static uint64_t seed;
static uint64_t next(void) {
    seed = seed * 6364136223846793005u + 1442695040888963407u;
    return seed >> 31;
}

static uint32_t cap_of(const ZcOrd *t) { return t->cap; }

static uint64_t seen_keys;
static uint32_t last_leaf;

/* Keys of the subtree are in [low, high); `edge`: on the rightmost path. */
static void walk(const ZcOrd *t, uint32_t n, uint32_t depth, int64_t low, int64_t high,
                 bool has_high, bool edge) {
    bool leaf = depth + 1 == t->height;
    uint32_t cap = leaf ? cap_of(t) : ZC_ORD_INNER_CAP;
    uint32_t count = ZC_ORD_COUNT(t, n);
    const int64_t *k = zc_ord_keys(t, n);
    CHECK(count <= cap);
    if (n != t->root && !edge) CHECK(count >= cap / 3u);
    if (n != t->root) CHECK(count >= 1u);
    if (!leaf) CHECK(count >= 1u);
    for (uint32_t i = 0; i < count; i++) {
        CHECK(k[i] >= low);
        CHECK(!has_high || k[i] < high);
        if (i) CHECK(k[i - 1] < k[i]);
    }
    for (uint32_t i = count; i < cap; i++) CHECK(k[i] == INT64_MAX);
    if (leaf) {
        CHECK(ZC_ORD_PREV(t, n) == last_leaf);
        if (last_leaf) CHECK(ZC_ORD_NEXT(t, last_leaf) == n);
        last_leaf = n;
        seen_keys += count;
        return;
    }
    const uint32_t *c = zc_ord_child(t, n);
    for (uint32_t i = 0; i <= count; i++) {
        walk(t, c[i], depth + 1, i ? k[i - 1] : low, i < count ? k[i] : high,
             i < count || has_high, edge && i == count);
    }
}

static void check_shape(const ZcOrd *t) {
    seen_keys = 0;
    last_leaf = 0;
    walk(t, t->root, 0, INT64_MIN, 0, false, true);
    CHECK(ZC_ORD_NEXT(t, last_leaf) == 0u);
    CHECK(seen_keys == t->len);
    CHECK(t->len == mn);
    CHECK(t->used <= t->nodes);
}

/* One operation of each family on both, at the fixed capacity of the tree. */
#define RUN(NAME, CAP, MAP)                                                              \
static void NAME(ZcOrd *t, unsigned op, int64_t x, int64_t v) {                          \
    size_t at = model_at(x);                                                             \
    bool has = at < mn && mk[at] == x;                                                   \
    uint32_t leaf = 0, pos = 0;                                                          \
    if (op == 0) {                                                                       \
        int rc = zc_ord_insert_cap(t, x, v, CAP);                                        \
        if (!has && mn >= t->max_keys) { CHECK(rc == ZC_ORD_EFULL); return; }            \
        CHECK(rc == (has ? 0 : 1));                                                      \
        if (!has) {                                                                      \
            memmove(mk + at + 1, mk + at, (mn - at) * 8);                                \
            memmove(mv + at + 1, mv + at, (mn - at) * 8);                                \
            mk[at] = x;                                                                  \
            mn++;                                                                        \
        }                                                                                \
        mv[at] = v;                                                                      \
    } else if (op == 1) {                                                                \
        CHECK(zc_ord_remove_cap(t, x, CAP) == (has ? 1 : 0));                            \
        if (has) {                                                                       \
            memmove(mk + at, mk + at + 1, (mn - at - 1) * 8);                            \
            memmove(mv + at, mv + at + 1, (mn - at - 1) * 8);                            \
            mn--;                                                                        \
        }                                                                                \
    } else if (op == 2) {                                                                \
        CHECK(zc_ord_find(t, x, CAP, &leaf, &pos) == has);                               \
        if (has && MAP) CHECK(zc_ord_vals(t, leaf)[pos] == mv[at]);                      \
    } else if (op == 3) {                                                                \
        bool got = zc_ord_ceil_cap(t, x, CAP, &leaf, &pos);                              \
        CHECK(got == (at < mn));                                                         \
        if (got && at < mn) CHECK(zc_ord_keys(t, leaf)[pos] == mk[at]);                  \
    } else if (op == 4) {                                                                \
        size_t end = has ? at + 1 : at;                                                  \
        bool got = zc_ord_floor_cap(t, x, CAP, &leaf, &pos);                             \
        CHECK(got == (end > 0));                                                         \
        if (got && end > 0) CHECK(zc_ord_keys(t, leaf)[pos] == mk[end - 1]);             \
    } else {                                                                             \
        static int64_t ok[ROOM], ov[ROOM];                                               \
        int64_t hi = x >= INT64_MAX - 400 || x <= INT64_MIN + 400 || (next() & 7) == 0                          \
                         ? INT64_MAX                                                     \
                         : x + (int64_t)(next() % 400) - 20;                             \
        uint64_t room = (next() & 3) == 0 ? ROOM : next() % 200;                         \
        uint64_t got = zc_ord_range_cap(t, x, hi, CAP, ok, MAP ? ov : NULL, room);       \
        uint64_t want = 0;                                                               \
        while (want < room && at + want < mn && mk[at + want] <= hi) want++;             \
        CHECK(got == want);                                                              \
        for (uint64_t i = 0; i < got && i < want; i++) {                                 \
            CHECK(ok[i] == mk[at + i]);                                                  \
            if (MAP) CHECK(ov[i] == mv[at + i]);                                         \
        }                                                                                \
    }                                                                                    \
}
RUN(set_op, ZC_ORD_SET_CAP, 0)
RUN(map_op, ZC_ORD_MAP_CAP, 1)

/* Phases that grow and shrink the tree; `shape` picks how keys come. */
static void run(bool map, uint64_t s, int64_t span, unsigned shape, int ops) {
    ZcOrd t;
    seed = s;
    mn = 0;
    CHECK(zc_ord_open(&t, ROOM - 1, map) == ZC_ORD_OK);
    int64_t up = -span;
    for (int i = 0; i < ops; i++) {
        unsigned phase = (unsigned)(i / (ops / 8)) & 1u;
        unsigned r = (unsigned)(next() % 16);
        unsigned op = r < 6 ? (phase ? 1u : 0u) : r < 8 ? (phase ? 0u : 1u)
                    : r < 10 ? 2u : r < 11 ? 3u : r < 12 ? 4u : r < 13 ? 5u
                    : (unsigned)(next() & 1);
        int64_t x = (int64_t)(next() % (uint64_t)(2 * span)) - span;
        if (shape == 1 && op == 0) x = up++;                     /* in order */
        if (shape == 2 && op == 0) x = -(up++);                  /* backwards */
        if (shape == 3 && (next() & 15) == 0) {                  /* the ends of i64 */
            x = (next() & 1) ? INT64_MAX - (int64_t)(next() % 3)
                             : INT64_MIN + (int64_t)(next() % 3);
        }
        if (map) map_op(&t, op, x, (int64_t)next());
        else set_op(&t, op, x, 0);
        if (i % (ops / 64) == 0) check_shape(&t);
        if (fails) break;
    }
    check_shape(&t);
    /* Empty it, from either end. */
    while (mn && !fails) {
        int64_t x = (s & 1) ? mk[0] : mk[mn - 1];
        if (map) map_op(&t, 1, x, 0);
        else set_op(&t, 1, x, 0);
        if (mn % 997 == 0) check_shape(&t);
    }
    check_shape(&t);
    CHECK(t.height == 1u);
    zc_ord_close(&t);
}

int main(void) {
    static const int64_t spans[] = {8, 100, 3000, 25000};
    for (int map = 0; map < 2; map++) {
        for (unsigned shape = 0; shape < 4; shape++) {
            for (unsigned i = 0; i < 4; i++) {
                run(map != 0, 1 + i + 10 * shape + 100 * (unsigned)map, spans[i], shape,
                    i == 3 ? 120000 : 40000);
                if (fails) {
                    printf("FAIL: map=%d shape=%u span=%lld\n", map, shape,
                           (long long)spans[i]);
                    return 1;
                }
            }
        }
    }
    /* A full tree refuses a new key and still takes a new value. */
    ZcOrd t;
    CHECK(zc_ord_open(&t, 100, true) == ZC_ORD_OK);
    for (int i = 0; i < 100; i++) CHECK(zc_ord_insert_cap(&t, i, i, ZC_ORD_MAP_CAP) == 1);
    CHECK(zc_ord_insert_cap(&t, 100, 0, ZC_ORD_MAP_CAP) == ZC_ORD_EFULL);
    CHECK(zc_ord_insert_cap(&t, 7, 70, ZC_ORD_MAP_CAP) == 0);
    CHECK(t.len == 100);
    zc_ord_close(&t);
    CHECK(zc_ord_open(&t, 0, false) == ZC_ORD_EINVAL);
    CHECK(zc_ord_open(&t, ZC_ORD_MAX_KEYS + 1, false) == ZC_ORD_EINVAL);
    /* Keys in order leave full leaves behind. */
    CHECK(zc_ord_open(&t, 100000, false) == ZC_ORD_OK);
    for (int i = 0; i < 100000; i++) zc_ord_insert_cap(&t, i, 0, ZC_ORD_SET_CAP);
    CHECK(zc_ord_bytes(&t) < 100000u / ZC_ORD_SET_CAP * ZC_ORD_NODE * 5u / 4u + 8u * ZC_ORD_NODE);
    zc_ord_close(&t);

    if (fails) {
        printf("FAIL: %d checks\n", fails);
        return 1;
    }
    printf("PASS: zc_ordered.h (node %u bytes)\n", (unsigned)ZC_ORD_NODE);
    return 0;
}
