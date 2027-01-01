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

int main(void) {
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
            switch (rng() % 6u) {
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
