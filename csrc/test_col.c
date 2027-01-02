/* test_col.c - zc_col.h against a plain array. */
#include "zc_col.h"

#include <inttypes.h>
#include <stdio.h>

#define ROWS (ZC_COL_BLOCK * 4u + 123u)
static int64_t shadow[ROWS];
static uint64_t rng_s = 1u;

static uint64_t rng(void) {
    rng_s ^= rng_s << 13;
    rng_s ^= rng_s >> 7;
    rng_s ^= rng_s << 17;
    return rng_s;
}

static int64_t any_value(void) {
    uint64_t r = rng();
    switch (r % 8u) {
    case 0: return (int64_t)((r >> 8) % 200u);
    case 1: return (int64_t)((r >> 8) % 70000u) - 35000;
    case 2: return 1000000 + (int64_t)((r >> 8) % 300u);
    case 3: return (int64_t)(rng() >> 31) - ((int64_t)1 << 32);
    case 4: return INT64_MAX - (int64_t)((r >> 8) % 3u);
    case 5: return INT64_MIN + (int64_t)((r >> 8) % 3u);
    case 6: return (int64_t)rng();
    default: return (int64_t)((r >> 8) % 3u) - 1;
    }
}

#define CHECK(cond)                                                                   \
    do {                                                                              \
        if (!(cond)) {                                                                \
            fprintf(stderr, "FAIL %s:%d seed %d: %s\n", __FILE__, __LINE__, seed, #cond); \
            return 1;                                                                 \
        }                                                                             \
    } while (0)

/* The per-chunk answers a compiled loop relies on. */
static int check_chunks(ZcCol *c, int seed, int64_t t) {
    for (uint64_t first = 0u; first < c->len; first += ZC_COL_CHUNK) {
        uint32_t n = c->len - first < ZC_COL_CHUNK ? (uint32_t)(c->len - first) : ZC_COL_CHUNK;
        int64_t lo = rng() % 2u ? t : shadow[first + rng() % n];
        int64_t hi = rng() % 3u == 0u ? lo : rng() % 2u ? INT64_MAX : shadow[first + rng() % n];
        if (rng() % 3u == 0u) lo = INT64_MIN;
        const ZcColMeta *m = &c->meta[first >> ZC_COL_BLOCK_LOG2];
        if (m->width < 8u && rng() % 2u) { /* the edges of the window */
            int64_t top_value = (int64_t)((uint64_t)m->base + zc_col_mask(m->width));
            if (rng() % 2u) hi = (int64_t)((uint64_t)top_value - rng() % 2u);
            else lo = (int64_t)((uint64_t)m->base + rng() % 2u);
            if (rng() % 2u && m->width > 0u) { /* a row on each edge */
                int64_t edge = rng() % 2u ? top_value : m->base;
                uint64_t k = first + rng() % n;
                if (zc_col_set(c, k, edge) != ZC_COL_OK) return 1;
                shadow[k] = edge;
            }
        }
        uint64_t count = 0u, sum = 0u, bits = zc_col_bits(c, first, n);
        uint64_t top = bits;
        top |= top >> 1; top |= top >> 2; top |= top >> 4;
        top |= top >> 8; top |= top >> 16; top |= top >> 32;
        top -= top >> 1;
        if (top == 0u) top = 1u;
        for (uint32_t k = 0u; k < n; ++k) {
            int64_t v = shadow[first + k];
            count += v >= lo && v <= hi;
            sum += (uint64_t)v;
            CHECK((v < 0 ? 0u - (uint64_t)v : (uint64_t)v) <= top);
        }
        CHECK(zc_col_count_in(c, first, n, lo, hi) == count);
        int how = zc_col_match(c, first, lo, hi);
        if (how == 0) CHECK(count == 0u);
        if (how == 1) CHECK(count == n);
        CHECK(zc_col_sum_chunk(c, first, n) == sum);
        uint64_t both_bits = 0u;
        CHECK(zc_col_sum_bits(c, first, n, &both_bits) == sum && both_bits == bits);
        /* every comparison, with a value taken from the chunk or its window */
        int64_t k_value = rng() % 4u == 0u ? (rng() % 2u ? INT64_MIN : INT64_MAX) : rng() % 2u ? lo : hi;
        for (int op = ZC_COL_EQ; op <= ZC_COL_GE; ++op) {
            ZcColRange r = zc_col_range(op, k_value);
            uint64_t kept = 0u;
            for (uint32_t k = 0u; k < n; ++k) {
                int64_t v = shadow[first + k];
                bool want = op == ZC_COL_EQ ? v == k_value : op == ZC_COL_NE ? v != k_value
                          : op == ZC_COL_LT ? v < k_value : op == ZC_COL_LE ? v <= k_value
                          : op == ZC_COL_GT ? v > k_value : v >= k_value;
                CHECK(zc_col_in(r, v) == want);
                kept += want;
            }
            CHECK(zc_col_count_range(c, first, n, r) == kept);
            int verdict = zc_col_match_range(c, first, r);
            if (verdict == 0) CHECK(kept == 0u);
            if (verdict == 1) CHECK(kept == n);
        }
    }
    return 0;
}

static int check_all(const ZcCol *c, int seed, int64_t t) {
    uint64_t count = 0u;
    int64_t sum = 0;
    bool overflow = false;
    for (uint64_t i = 0u; i < c->len; ++i) {
        int64_t v;
        CHECK(zc_col_get(c, i, &v) == ZC_COL_OK && v == shadow[i]);
        count += shadow[i] > t;
        overflow |= !zc_col_add_i64(sum, shadow[i], &sum);
    }
    CHECK(zc_col_count_gt(c, t) == count);
    int64_t got;
    int rc = zc_col_sum(c, &got);
    /* The per-block check may succeed where a row-by-row total would have
     * overflowed and come back; it must never return a wrong total. */
    if (rc == ZC_COL_OK && !overflow) CHECK(got == sum);
    return 0;
}

/* Two columns: sums picked by the other column; in-place adds on wide blocks. */
static int64_t in_profile(int64_t base, unsigned spread) {
    static const uint64_t spreads[] = {1u, 2u, 200u, 256u, 60000u, 65536u, 1u << 20, 1ull << 33, 0u};
    uint64_t sp = spreads[spread];
    return (int64_t)((uint64_t)base + (sp == 0u ? rng() : rng() % sp));
}

static int check_pairs(void) {
    static const int64_t bases[] = {0, 0, 5, -100, 1ll << 31, 1ll << 40, INT64_MAX - 70000, INT64_MIN + 3, INT64_MAX - 100};
    static int64_t other[ROWS];
    for (int seed = 1; seed <= 40; ++seed) {
        rng_s = 0x9E3779B97F4A7C15ull * (uint64_t)seed;
        ZcCol x, y;
        CHECK(zc_col_open(&x, ROWS) == ZC_COL_OK && zc_col_open(&y, ROWS) == ZC_COL_OK);
        uint64_t rows = ZC_COL_BLOCK * 5u + rng() % ZC_COL_BLOCK;
        if (rows > ROWS) rows = ROWS;
        int64_t bx = 0, by = 0;
        unsigned sx = 0u, sy = 0u;
        for (uint64_t i = 0u; i < rows; ++i) {
            if ((i & (ZC_COL_BLOCK - 1u)) == 0u) {
                bx = bases[rng() % 9u]; sx = (unsigned)(rng() % 9u);
                by = bases[rng() % 9u]; sy = (unsigned)(rng() % 9u);
            }
            shadow[i] = in_profile(bx, sx);
            other[i] = in_profile(by, sy);
            CHECK(zc_col_push(&x, shadow[i]) == ZC_COL_OK && zc_col_push(&y, other[i]) == ZC_COL_OK);
        }
        for (uint64_t first = 0u; first < rows; first += ZC_COL_CHUNK) {
            uint32_t n = rows - first < ZC_COL_CHUNK ? (uint32_t)(rows - first) : ZC_COL_CHUNK;
            int64_t buf[ZC_COL_CHUNK], buf2[ZC_COL_CHUNK];
            const int64_t *px = zc_col_rows(&x, first, n, buf);
            const int64_t *py = zc_col_rows(&y, first, n, buf2);
            for (uint32_t k = 0u; k < n; ++k) CHECK(px[k] == shadow[first + k] && py[k] == other[first + k]);
            for (int op = ZC_COL_EQ; op <= ZC_COL_GE; ++op) {
                int64_t k_value = rng() % 5u == 0u ? (rng() % 2u ? INT64_MIN : INT64_MAX)
                                : rng() % 2u ? shadow[first + rng() % n]
                                             : (int64_t)((uint64_t)shadow[first + rng() % n] + rng() % 5u - 2u);
                ZcColRange r = zc_col_range(op, k_value);
                uint64_t want = 0u, count = 0u, hits = 0u, bits = 0u;
                for (uint32_t k = 0u; k < n; ++k) {
                    if (zc_col_in(r, shadow[first + k])) { want += (uint64_t)other[first + k]; ++count; }
                }
                CHECK(zc_col_narrow(&x, first) == (x.meta[first >> ZC_COL_BLOCK_LOG2].width < 8u));
                if (!zc_col_narrow(&x, first) || !zc_col_narrow(&y, first)) continue;
                CHECK(zc_col_sum_where(&x, r, &y, first, n, &hits, &bits) == want && hits == count);
                uint64_t top = bits;
                top |= top >> 1; top |= top >> 2; top |= top >> 4; top |= top >> 8; top |= top >> 16; top |= top >> 32;
                top -= top >> 1;
                for (uint32_t k = 0u; k < n; ++k) {
                    int64_t v = other[first + k];
                    CHECK((v < 0 ? 0u - (uint64_t)v : (uint64_t)v) <= (top ? top : 1u));
                }
            }
        }
        zc_col_close(&x);
        zc_col_close(&y);
    }
    return 0;
}

/* `+= d` on whole blocks, checked and wrapping, for each column type. */
static int check_adds(void) {
    static const int64_t limits[3][2] = {{INT64_MIN, INT64_MAX}, {INT32_MIN, INT32_MAX}, {0, UINT32_MAX}};
    for (int seed = 0; seed < 240; ++seed) {
        rng_s = 0x9E3779B97F4A7C15ull * (uint64_t)(seed + 1) + 1u;
        int type = seed % 3, kind = (seed / 3) % 5;
        int64_t tmin = limits[type][0], tmax = limits[type][1];
        uint64_t span = (uint64_t)tmax - (uint64_t)tmin; /* 2^bits - 1 */
        ZcCol c;
        CHECK(zc_col_open(&c, ROWS) == ZC_COL_OK);
        if (type) zc_col_limit(&c, tmin, tmax);
        uint64_t rows = seed % 2 ? 1u + rng() % (2u * ZC_COL_BLOCK) : ZC_COL_BLOCK + 100u;
        int64_t centre = rng() % 2u ? (rng() % 2u ? tmin : tmax) : 0;
        for (uint64_t i = 0u; i < rows; ++i) {
            /* a value of the type: around a centre, or anywhere */
            uint64_t off = kind == 0 ? 0u : kind == 1 ? rng() % 200u : kind == 2 ? rng() % 60000u
                         : kind == 3 ? rng() % 3000000u : rng();
            int64_t v = (int64_t)((uint64_t)centre + (rng() % 2u ? off : 0u - off));
            if (type == 1) v = (int32_t)(uint32_t)(uint64_t)v;
            if (type == 2) v = (int64_t)(uint32_t)(uint64_t)v;
            CHECK(zc_col_push(&c, v) == ZC_COL_OK);
            shadow[i] = v;
        }
        for (int op = 0; op < 60; ++op) {
            uint64_t first = rng() % ((rows + ZC_COL_BLOCK - 1u) / ZC_COL_BLOCK) * ZC_COL_BLOCK;
            uint64_t end = first + ZC_COL_BLOCK < rows ? first + ZC_COL_BLOCK : rows;
            uint64_t pick = rng() % 6u;
            int64_t d = pick < 3u ? (int64_t)(rng() % 2001u) - 1000
                      : pick == 3u ? (int64_t)(rng() % span)
                      : pick == 4u ? -(int64_t)(rng() % span)
                                   : (rng() % 2u ? tmax : tmin);
            if (rng() % 4u == 0u && type) {
                /* land the block's extreme value on a limit, or just past it */
                bool up = rng() % 2u;
                int64_t edge = shadow[first];
                for (uint64_t k = first; k < end; ++k) {
                    if (up ? shadow[k] > edge : shadow[k] < edge) edge = shadow[k];
                }
                d = up ? tmax - edge + (int64_t)(rng() % 2u) : tmin - edge - (int64_t)(rng() % 2u);
            }
            switch (rng() % 4u) {
            case 0:
            case 1: {
                /* checked: all rows or none */
                bool fits = true;
                for (uint64_t k = first; k < end; ++k) {
                    int64_t r = 0;
                    fits &= zc_col_add_i64(shadow[k], d, &r) && r >= tmin && r <= tmax;
                }
                int how = zc_col_try_add(&c, first, d);
                /* 32-bit bounds are exact; an i64 window may refuse early */
                if (type) CHECK(how == (fits ? 1 : 0));
                if (how) CHECK(fits);
                if (how && rng() % 4u == 0u) {
                    zc_col_add_undo(&c, first, d, how);
                } else if (how) {
                    zc_col_add_commit(&c, first, d, how);
                    for (uint64_t k = first; k < end; ++k) shadow[k] += d;
                }
                break;
            }
            case 2:
                CHECK(zc_col_wrap_add(&c, first, d));
                for (uint64_t k = first; k < end; ++k) {
                    uint64_t r = (uint64_t)shadow[k] + (uint64_t)d;
                    shadow[k] = type == 1 ? (int64_t)(int32_t)(uint32_t)r
                              : type == 2 ? (int64_t)(uint32_t)r : (int64_t)r;
                }
                break;
            default: {
                uint64_t i = first + rng() % (end - first);
                int64_t v = rng() % 2u ? shadow[first + rng() % (end - first)] : rng() % 2u ? tmin : tmax;
                CHECK(zc_col_set(&c, i, v) == ZC_COL_OK);
                shadow[i] = v;
                break;
            }
            }
            for (uint64_t k = first; k < end; ++k) {
                int64_t v;
                CHECK(zc_col_get(&c, k, &v) == ZC_COL_OK && v == shadow[k]);
            }
            if (type) CHECK(c.meta[first >> ZC_COL_BLOCK_LOG2].width <= 4u);
        }
        zc_col_close(&c);
    }
    /* a 32-bit window that shifts then misses is re-based, never widened */
    for (int seed = 1; seed < 3; ++seed) {
        int type = seed;
        int64_t tmin = limits[type][0], tmax = limits[type][1];
        ZcCol c;
        CHECK(zc_col_open(&c, ROWS) == ZC_COL_OK);
        zc_col_limit(&c, tmin, tmax);
        CHECK(zc_col_push(&c, tmin + 100) == ZC_COL_OK && zc_col_push(&c, tmax - 100) == ZC_COL_OK);
        for (int turn = 0; turn < 20; ++turn) {
            int how = zc_col_try_add(&c, 0u, 50);
            CHECK(how == 1);
            zc_col_add_commit(&c, 0u, 50, how);
            CHECK(zc_col_set(&c, 0u, tmin) == ZC_COL_OK && zc_col_set(&c, 0u, tmin + 100) == ZC_COL_OK);
            CHECK(zc_col_set(&c, 1u, tmax - 100) == ZC_COL_OK && c.meta[0].width == 4u);
        }
        zc_col_close(&c);
    }
    return 0;
}

int main(void) {
    if (check_pairs() != 0 || check_adds() != 0) return 1;
    for (int seed = 1; seed <= 60; ++seed) {
        rng_s = 0x1234567ull * (uint64_t)seed + 1u;
        ZcCol c;
        CHECK(zc_col_open(&c, ROWS) == ZC_COL_OK);
        int kind = (int)(rng() % 7u);
        uint64_t rows = seed % 4 == 0 ? 1u + rng() % ROWS : ROWS;
        for (uint64_t i = 0u; i < rows; ++i) {
            int64_t v = kind == 0 ? 5
                      : kind == 1 ? (int64_t)(rng() % 200u)
                      : kind == 2 ? 1000000 + (int64_t)(rng() % 100u)
                      : kind == 3 ? (int64_t)i * 3
                      : kind == 4 ? -(int64_t)i * 7
                      : kind == 5 ? any_value()
                      : (int64_t)(rng() % 60000u);
            CHECK(zc_col_push(&c, v) == ZC_COL_OK);
            shadow[i] = v;
        }
        CHECK(check_all(&c, seed, 100) == 0);
        for (int op = 0; op < 120; ++op) {
            uint64_t i = rng() % rows;
            switch (rng() % 8u) {
            case 6: {
                int64_t t = rng() % 2u ? shadow[i] : any_value();
                if (rng() % 4u == 0u) CHECK(check_chunks(&c, seed, t) == 0);
                break;
            }
            case 7: {
                /* a loop that adds a constant to every row moves bases */
                int64_t d = rng() % 3u ? (int64_t)(rng() % 2001u) - 1000 : any_value();
                for (uint64_t first = 0u; first < rows; first += ZC_COL_BLOCK) {
                    uint64_t end = first + ZC_COL_BLOCK < rows ? first + ZC_COL_BLOCK : rows;
                    bool fits = true;
                    for (uint64_t k = first; k < end; ++k) {
                        int64_t x;
                        fits &= zc_col_add_i64(shadow[k], d, &x);
                    }
                    if (!zc_col_can_shift(&c, first, d)) continue;
                    CHECK(fits);
                    zc_col_shift(&c, first, d);
                    for (uint64_t k = first; k < end; ++k) shadow[k] += d;
                }
                break;
            }
            case 5: {
                /* a compiled loop: take a chunk, change it, put it back */
                uint64_t first = i / ZC_COL_CHUNK * ZC_COL_CHUNK;
                uint32_t n = rows - first < ZC_COL_CHUNK ? (uint32_t)(rows - first) : ZC_COL_CHUNK;
                int64_t buf[ZC_COL_CHUNK];
                zc_col_load(&c, first, n, buf);
                for (uint32_t k = 0u; k < n; ++k) CHECK(buf[k] == shadow[first + k]);
                int how = (int)(rng() % 3u);
                for (uint32_t k = 0u; k < n; ++k) {
                    if (how == 0) buf[k] = (int64_t)((uint64_t)buf[k] + rng() % 3u - 1u);
                    else if (how == 1 && rng() % 100u == 0u) buf[k] = any_value();
                    shadow[first + k] = buf[k];
                }
                CHECK(zc_col_save(&c, first, n, buf) == ZC_COL_OK);
                for (uint32_t k = 0u; k < n; ++k) {
                    int64_t v;
                    CHECK(zc_col_get(&c, first + k, &v) == ZC_COL_OK && v == buf[k]);
                }
                break;
            }
            case 0: {
                int64_t v = rng() % 20u ? (int64_t)((uint64_t)shadow[i] + rng() % 100u - 50u) : any_value();
                CHECK(zc_col_set(&c, i, v) == ZC_COL_OK);
                shadow[i] = v;
                break;
            }
            case 1:
            case 2: {
                int64_t step = rng() % 2u ? 1 : -1;
                for (int k = 0; k < 600; ++k) {
                    shadow[i] = (int64_t)((uint64_t)shadow[i] + (uint64_t)step);
                    CHECK(zc_col_set(&c, i, shadow[i]) == ZC_COL_OK);
                }
                break;
            }
            case 3: {
                if (rng() % 4u != 0u) break;
                int64_t d = rng() % 3u ? (int64_t)(rng() % 2001u) - 1000 : any_value();
                bool fits = true;
                for (uint64_t k = 0u; k < rows; ++k) {
                    int64_t x;
                    fits &= zc_col_add_i64(shadow[k], d, &x);
                }
                CHECK(zc_col_add_all(&c, d) == (fits ? ZC_COL_OK : ZC_COL_EOVERFLOW));
                if (fits) {
                    for (uint64_t k = 0u; k < rows; ++k) shadow[k] += d;
                }
                CHECK(check_all(&c, seed, 0) == 0);
                break;
            }
            default: {
                /* thresholds around a value, and around a block's window edge */
                const ZcColMeta *m = &c.meta[i >> ZC_COL_BLOCK_LOG2];
                uint64_t around = rng() % 2u ? (uint64_t)shadow[i]
                                             : (uint64_t)m->base + zc_col_mask(m->width);
                int64_t t = (int64_t)(around + rng() % 5u - 3u);
                if (rng() % 2u && m->width > 0u && m->width < 8u) {
                    shadow[i] = (int64_t)((uint64_t)m->base + zc_col_mask(m->width));
                    CHECK(zc_col_set(&c, i, shadow[i]) == ZC_COL_OK);
                    t = shadow[i] - 1;
                }
                if (rng() % 3u == 0u) CHECK(check_all(&c, seed, t) == 0);
                break;
            }
            }
            int64_t v;
            CHECK(zc_col_get(&c, i, &v) == ZC_COL_OK && v == shadow[i]);
        }
        CHECK(check_all(&c, seed, 30000) == 0);
        zc_col_close(&c);
    }

    int seed = 0;
    ZcCol c;
    CHECK(zc_col_open(&c, 0u) == ZC_COL_EINVAL);
    CHECK(zc_col_open(&c, 3u) == ZC_COL_OK);
    int64_t v;
    CHECK(zc_col_get(&c, 0u, &v) == ZC_COL_EBOUNDS);
    CHECK(zc_col_set(&c, 0u, 1) == ZC_COL_EBOUNDS);
    CHECK(zc_col_push(&c, 7) == ZC_COL_OK && zc_col_push(&c, 7) == ZC_COL_OK);
    CHECK(zc_col_bytes(&c) == 0u); /* a constant block stores nothing */
    CHECK(zc_col_push(&c, 8) == ZC_COL_OK);
    CHECK(zc_col_push(&c, 9) == ZC_COL_EFULL);
    CHECK(zc_col_bytes(&c) == ZC_COL_BLOCK);
    zc_col_close(&c);

    puts("[PASS] zc_col matches a plain array");
    return 0;
}
