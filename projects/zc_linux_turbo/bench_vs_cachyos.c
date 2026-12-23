/* Honest Head-to-Head Host Benchmark: Stock Linux C (-O2) vs CachyOS-Tuned C
 * (-O3 -march=native -flto -funroll-loops) vs ZC Sovereign Turbo (.zc -> C11).
 *
 * Build modes (selected via -DBENCH_MODE=0|1|2):
 *   0 = Stock Linux C baselines (linear 64-prio scan + div64 vruntime, atomic
 *       spinlock-guarded freelist slab, byte-by-byte CRC32, O(N) telemetry loop)
 *   1 = CachyOS-tuned C (BOTH the exact same baselines under -O3 -march=native
 *       -flto -funroll-loops AND fair hand-written C turbo algo-parity comparators)
 *   2 = ZC Sovereign Turbo (compiled from zc_turbo_kernel.zc via bin/zc --strict-syntax)
 *
 * Strict parity: every workload computes an exact integer checksum; build_and_bench.py
 * asserts bit-exact equality across all 4 binaries. Zero floating point decisions in
 * kernels (double used solely for reporting ns/op).
 */

#define _POSIX_C_SOURCE 200809L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef BENCH_MODE
#  define BENCH_MODE 0
#endif

#ifndef BENCH_LABEL
#  define BENCH_LABEL "unknown"
#endif

#if BENCH_MODE == 2
#  define main zc_turbo_unused_main
int zc_turbo_unused_main(void);
#  include "zc_turbo_kernel_gen.c"
#  undef main
#else
#  include <stdatomic.h>
#endif

#define RUNS 7
#define SCHED_ITERS 200000
#define SLAB_ITERS  200000
#define CRC_BUF_LEN 65536u
#define CRC_ITERS   2000
#define TEL_STEPS   4096u
#define TEL_ITERS   50000
#define IPC_ITERS   20000
#define SWARM_ITERS 4000
#define SWARM_PAIRS 32u
#define FILTER_MOD  UINT64_C(1000000007)

static volatile uint64_t g_sink = 0u;

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static double median_ns_per_op(uint64_t samples[RUNS], uint64_t ops) {
    qsort(samples, RUNS, sizeof(samples[0]), cmp_u64);
    return (double)samples[RUNS / 2] / (double)ops;
}

/* Anti-LICM barrier: mutates one byte identically across all implementations so
 * GCC/Clang -O3 -flto cannot hoist pure CRC32 calls out of the timed loop. */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void bench_perturb_buf(uint8_t *buf, uint32_t iter) {
    uint32_t idx = (iter * UINT32_C(131)) & (CRC_BUF_LEN - 1u);
    buf[idx] ^= (uint8_t)((iter & 0xFEu) | 1u);
}

static void fill_crc_buf(uint8_t *buf, uint32_t len) {
    uint32_t s = UINT32_C(0x13579BDF);
    for (uint32_t i = 0; i < len; ++i) {
        s = s * UINT32_C(1664525) + UINT32_C(1013904223);
        buf[i] = (uint8_t)(s >> 24);
    }
}

#if BENCH_MODE == 0 || BENCH_MODE == 1

static const uint32_t C_NICE_TO_WEIGHT[40] = {
    88761u, 71755u, 56483u, 46273u, 36291u, 29154u, 23254u, 18705u,
    14949u, 11916u,  9548u,  7620u,  6100u,  4904u,  3906u,  3121u,
     2501u,  1991u,  1586u,  1277u,  1024u,   820u,   655u,   526u,
      423u,   335u,   272u,   215u,   172u,   137u,   110u,    87u,
       70u,    56u,    45u,    36u,    29u,    23u,    18u,    15u
};

#if BENCH_MODE == 1
static const uint64_t C_INV_WEIGHT_S56[40] = {
    UINT64_C(811815933101), UINT64_C(1004217044638), UINT64_C(1275739497512), UINT64_C(1557227628162),
    UINT64_C(1985549972113), UINT64_C(2471619470328), UINT64_C(3098718243654), UINT64_C(3852317243408),
    UINT64_C(4820228379018), UINT64_C(6047129409024), UINT64_C(7546878303093), UINT64_C(9456377170332),
    UINT64_C(11812720334087), UINT64_C(14693636630899), UINT64_C(18447924740893), UINT64_C(23087982710006),
    UINT64_C(28811513009968), UINT64_C(36191659486654), UINT64_C(45433539746487), UINT64_C(56427246701589),
    UINT64_C(70368744177664), UINT64_C(87875114680400), UINT64_C(110011593951036), UINT64_C(136991623646251),
    UINT64_C(170348922075480), UINT64_C(215097295635606), UINT64_C(264917625139441), UINT64_C(335151600176410),
    UINT64_C(418939500220512), UINT64_C(525967839692905), UINT64_C(655069036708436), UINT64_C(828248207332506),
    UINT64_C(1029394200541828), UINT64_C(1286742750677285), UINT64_C(1601279867509510), UINT64_C(2001599834386888),
    UINT64_C(2484744621997516), UINT64_C(3132938871214259), UINT64_C(4003199668773775), UINT64_C(4803839602528530)
};
#endif

/* --- 1. Scheduler Baseline (linear 64-prio scan + div64 vruntime) --- */
typedef struct {
    int32_t next;
    uint32_t active, prio, nice_idx;
    uint64_t vruntime, exec_ns;
} CTask;

typedef struct {
    uint64_t bitmap;
    int32_t head[64], tail[64];
    CTask tasks[256];
    uint32_t count;
    uint64_t min_vruntime;
} CRq;

static void c_rq_init(CRq *rq) {
    rq->bitmap = 0u; rq->count = 0u; rq->min_vruntime = 0u;
    for (int p = 0; p < 64; ++p) { rq->head[p] = -1; rq->tail[p] = -1; }
    for (int i = 0; i < 256; ++i) {
        rq->tasks[i].next = -1; rq->tasks[i].active = 0u;
        rq->tasks[i].prio = 0u; rq->tasks[i].nice_idx = 20u;
        rq->tasks[i].vruntime = 0u; rq->tasks[i].exec_ns = 0u;
    }
}

static uint32_t c_rq_enq(CRq *rq, uint32_t tid, uint32_t prio, uint32_t nice_idx) {
    if (tid >= 256u || prio >= 64u || rq->tasks[tid].active) return 0u;
    if (nice_idx >= 40u) nice_idx = 20u;
    rq->tasks[tid].next = -1; rq->tasks[tid].active = 1u;
    rq->tasks[tid].prio = prio; rq->tasks[tid].nice_idx = nice_idx;
    int32_t tl = rq->tail[prio];
    if (tl < 0) {
        rq->head[prio] = (int32_t)tid; rq->tail[prio] = (int32_t)tid;
        rq->bitmap |= (UINT64_C(1) << prio);
    } else {
        rq->tasks[tl].next = (int32_t)tid; rq->tail[prio] = (int32_t)tid;
    }
    rq->count++;
    return 1u;
}

static int32_t c_rq_pick_linear(CRq *rq) {
    if (!rq->bitmap) return -1;
    uint32_t prio = 64u;
    for (uint32_t p = 0u; p < 64u; ++p) {
        if ((rq->bitmap >> p) & UINT64_C(1)) { prio = p; break; }
    }
    if (prio >= 64u) return -1;
    int32_t tid = rq->head[prio];
    int32_t nxt = rq->tasks[tid].next;
    rq->head[prio] = nxt;
    if (nxt < 0) { rq->tail[prio] = -1; rq->bitmap &= ~(UINT64_C(1) << prio); }
    rq->tasks[tid].next = -1; rq->tasks[tid].active = 0u; rq->count--;
    return tid;
}

static uint64_t c_rq_acct_div64(CRq *rq, uint32_t tid, uint64_t delta_ns) {
    uint32_t ni = rq->tasks[tid].nice_idx;
    uint64_t dv = (ni == 20u) ? delta_ns : (delta_ns * UINT64_C(1024)) / (uint64_t)C_NICE_TO_WEIGHT[ni];
    rq->tasks[tid].exec_ns += delta_ns;
    uint64_t nv = rq->tasks[tid].vruntime + dv;
    rq->tasks[tid].vruntime = nv;
    if (nv > rq->min_vruntime) rq->min_vruntime = nv;
    return nv;
}

static uint64_t run_sched_linear_div64(uint64_t *out_chk) {
    CRq rq;
    c_rq_init(&rq);
    uint64_t chk = 0u;
    for (uint32_t i = 0; i < (uint32_t)SCHED_ITERS; ++i) {
        uint32_t tid = i & 255u;
        uint32_t prio = ((i * 37u) + 17u) & 63u;
        uint32_t nice_idx = (i * 13u) % 40u;
        uint64_t delta = UINT64_C(100000) + (uint64_t)((i * 977u) & 0xFFFFFu);
        c_rq_enq(&rq, tid, prio, nice_idx);
        if ((i & 3u) == 3u || rq.count >= 64u) {
            int32_t p = c_rq_pick_linear(&rq);
            if (p >= 0) {
                uint64_t vr = c_rq_acct_div64(&rq, (uint32_t)p, delta);
                chk = chk * UINT64_C(1315423911) + (uint64_t)p + vr;
            }
        }
    }
    while (rq.count > 0u) {
        int32_t p = c_rq_pick_linear(&rq);
        if (p >= 0) chk = chk * UINT64_C(1315423911) + (uint64_t)p + rq.tasks[p].vruntime;
    }
    *out_chk = chk;
    return (uint64_t)SCHED_ITERS;
}

/* --- 2. Slab Baseline (atomic spinlock-guarded generational freelist) --- */
typedef struct { uint32_t idx, gen; } CHandle;
typedef struct { uint32_t gen, alive; uint64_t val, tag; } CSlot;
typedef struct {
    atomic_flag lock;
    CSlot slots[256];
    uint32_t freelist[256];
    uint32_t top, live_count, uaf_rejected, retired_count;
} CLockedSlab;

static inline void c_lock(CLockedSlab *s) {
    while (atomic_flag_test_and_set_explicit(&s->lock, memory_order_acquire)) {}
}
static inline void c_unlock(CLockedSlab *s) {
    atomic_flag_clear_explicit(&s->lock, memory_order_release);
}

static void c_lslab_init(CLockedSlab *s) {
    atomic_flag_clear(&s->lock);
    s->top = 256u; s->live_count = 0u; s->uaf_rejected = 0u; s->retired_count = 0u;
    for (uint32_t i = 0; i < 256u; ++i) {
        s->slots[i].gen = 1u; s->slots[i].alive = 0u; s->slots[i].val = 0u; s->slots[i].tag = 0u;
        s->freelist[i] = 255u - i;
    }
}

static CHandle c_lslab_alloc(CLockedSlab *s, uint64_t v) {
    c_lock(s);
    if (!s->top) { c_unlock(s); return (CHandle){ UINT32_MAX, 0u }; }
    uint32_t idx = s->freelist[--s->top];
    uint32_t g = s->slots[idx].gen;
    s->slots[idx].alive = 1u; s->slots[idx].val = v; s->slots[idx].tag = (uint64_t)g ^ v;
    s->live_count++;
    c_unlock(s);
    return (CHandle){ idx, g };
}

static uint32_t c_lslab_read(CLockedSlab *s, CHandle h, uint64_t *out) {
    c_lock(s);
    if (h.idx >= 256u || !s->slots[h.idx].alive || s->slots[h.idx].gen != h.gen) {
        s->uaf_rejected++; c_unlock(s); return 0u;
    }
    *out = s->slots[h.idx].val;
    c_unlock(s);
    return 1u;
}

static uint32_t c_lslab_write(CLockedSlab *s, CHandle h, uint64_t v) {
    c_lock(s);
    if (h.idx >= 256u || !s->slots[h.idx].alive || s->slots[h.idx].gen != h.gen) {
        s->uaf_rejected++; c_unlock(s); return 0u;
    }
    s->slots[h.idx].val = v; s->slots[h.idx].tag = (uint64_t)h.gen ^ v;
    c_unlock(s);
    return 1u;
}

static uint32_t c_lslab_free(CLockedSlab *s, CHandle h) {
    c_lock(s);
    if (h.idx >= 256u || !s->slots[h.idx].alive || s->slots[h.idx].gen != h.gen) {
        s->uaf_rejected++; c_unlock(s); return 0u;
    }
    uint32_t g = s->slots[h.idx].gen;
    s->slots[h.idx].alive = 0u; s->slots[h.idx].val = 0u; s->slots[h.idx].tag = 0u;
    s->live_count--;
    if (g == UINT32_MAX) { s->retired_count++; }
    else { s->slots[h.idx].gen = g + 1u; s->freelist[s->top++] = h.idx; }
    c_unlock(s);
    return 1u;
}

static uint64_t run_slab_locked(uint64_t *out_chk) {
    CLockedSlab pool;
    c_lslab_init(&pool);
    CHandle live[64];
    for (int k = 0; k < 64; ++k) live[k] = (CHandle){ UINT32_MAX, 0u };
    uint64_t chk = 0u;
    for (uint32_t i = 0; i < (uint32_t)SLAB_ITERS; ++i) {
        uint32_t slot = i & 63u;
        CHandle old = live[slot];
        if (old.idx != UINT32_MAX) {
            uint64_t v = 0u;
            c_lslab_write(&pool, old, (uint64_t)i * UINT64_C(2654435761));
            if (c_lslab_read(&pool, old, &v)) chk ^= v + (uint64_t)old.gen;
            c_lslab_free(&pool, old);
            /* Attempt stale UAF read on every 8th op to verify live rejection */
            if ((i & 7u) == 0u) {
                uint64_t bad = 0u;
                chk += (uint64_t)c_lslab_read(&pool, old, &bad);
            }
        }
        live[slot] = c_lslab_alloc(&pool, (uint64_t)i + UINT64_C(17));
    }
    chk += (uint64_t)pool.uaf_rejected;
    *out_chk = chk;
    return (uint64_t)SLAB_ITERS;
}

/* --- 3. CRC32 Baseline (IEEE 0xEDB88320 byte-by-byte table lookup) --- */
static uint32_t g_crc_t[8][256];
static void c_crc_init(void) {
    for (uint32_t i = 0; i < 256u; ++i) {
        uint32_t c = i;
        for (int k = 0; k < 8; ++k) c = (c & 1u) ? ((c >> 1) ^ UINT32_C(0xEDB88320)) : (c >> 1);
        g_crc_t[0][i] = c;
    }
    for (int t = 1; t < 8; ++t) {
        for (uint32_t i = 0; i < 256u; ++i) {
            uint32_t c = g_crc_t[t - 1][i];
            g_crc_t[t][i] = (c >> 8) ^ g_crc_t[0][c & 0xFFu];
        }
    }
}

static uint32_t c_crc32_byte(const uint8_t *buf, uint32_t len) {
    uint32_t crc = UINT32_C(0xFFFFFFFF);
    for (uint32_t i = 0; i < len; ++i) {
        crc = (crc >> 8) ^ g_crc_t[0][(crc ^ buf[i]) & 0xFFu];
    }
    return crc ^ UINT32_C(0xFFFFFFFF);
}

/* --- 4. Telemetry Baseline (O(N) sequential loop) --- */
static uint64_t c_telemetry_linear(uint64_t alpha, uint64_t beta, uint64_t x0, uint64_t steps) {
    uint64_t x = x0 % FILTER_MOD;
    uint64_t a = alpha % FILTER_MOD;
    uint64_t b = beta % FILTER_MOD;
    for (uint64_t i = 0; i < steps; ++i) {
        x = (a * x + b) % FILTER_MOD;
    }
    return x;
}

#if BENCH_MODE == 1
/* --- Fair Algorithm-Parity C Comparators (compiled with -O3 -march=native -flto -funroll-loops) --- */
static inline uint64_t c_mul_u64_shr46(uint64_t a, uint64_t b) {
    uint64_t a0 = a & UINT64_C(0xFFFFFFFF), a1 = a >> 32;
    uint64_t b0 = b & UINT64_C(0xFFFFFFFF), b1 = b >> 32;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & UINT64_C(0xFFFFFFFF)) + (p10 & UINT64_C(0xFFFFFFFF));
    uint64_t lo = (p00 & UINT64_C(0xFFFFFFFF)) | (mid << 32);
    uint64_t hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return (lo >> 46) | (hi << 18);
}

static uint64_t run_sched_turbo_c(uint64_t *out_chk) {
    CRq rq;
    c_rq_init(&rq);
    uint64_t chk = 0u;
    for (uint32_t i = 0; i < (uint32_t)SCHED_ITERS; ++i) {
        uint32_t tid = i & 255u;
        uint32_t prio = ((i * 37u) + 17u) & 63u;
        uint32_t nice_idx = (i * 13u) % 40u;
        uint64_t delta = UINT64_C(100000) + (uint64_t)((i * 977u) & 0xFFFFFu);
        c_rq_enq(&rq, tid, prio, nice_idx);
        if ((i & 3u) == 3u || rq.count >= 64u) {
            if (rq.bitmap) {
                uint32_t pr = (uint32_t)__builtin_ctzll((unsigned long long)rq.bitmap);
                int32_t p = rq.head[pr];
                int32_t nxt = rq.tasks[p].next;
                rq.head[pr] = nxt;
                if (nxt < 0) { rq.tail[pr] = -1; rq.bitmap &= ~(UINT64_C(1) << pr); }
                rq.tasks[p].next = -1; rq.tasks[p].active = 0u; rq.count--;
                uint32_t ni = rq.tasks[p].nice_idx;
                uint64_t dv = (ni == 20u) ? delta : c_mul_u64_shr46(delta, C_INV_WEIGHT_S56[ni]);
                rq.tasks[p].exec_ns += delta;
                uint64_t nv = rq.tasks[p].vruntime + dv;
                rq.tasks[p].vruntime = nv;
                if (nv > rq.min_vruntime) rq.min_vruntime = nv;
                chk = chk * UINT64_C(1315423911) + (uint64_t)p + nv;
            }
        }
    }
    while (rq.count > 0u) {
        uint32_t pr = (uint32_t)__builtin_ctzll((unsigned long long)rq.bitmap);
        int32_t p = rq.head[pr];
        int32_t nxt = rq.tasks[p].next;
        rq.head[pr] = nxt;
        if (nxt < 0) { rq.tail[pr] = -1; rq.bitmap &= ~(UINT64_C(1) << pr); }
        rq.tasks[p].next = -1; rq.tasks[p].active = 0u; rq.count--;
        chk = chk * UINT64_C(1315423911) + (uint64_t)p + rq.tasks[p].vruntime;
    }
    *out_chk = chk;
    return (uint64_t)SCHED_ITERS;
}

typedef struct {
    CSlot slots[256];
    uint32_t freelist[256];
    uint32_t top, live_count, uaf_rejected, retired_count;
} CFastSlab;

static uint64_t run_slab_turbo_c(uint64_t *out_chk) {
    CFastSlab s;
    s.top = 256u; s.live_count = 0u; s.uaf_rejected = 0u; s.retired_count = 0u;
    for (uint32_t i = 0; i < 256u; ++i) {
        s.slots[i].gen = 1u; s.slots[i].alive = 0u; s.slots[i].val = 0u; s.slots[i].tag = 0u;
        s.freelist[i] = 255u - i;
    }
    CHandle live[64];
    for (int k = 0; k < 64; ++k) live[k] = (CHandle){ UINT32_MAX, 0u };
    uint64_t chk = 0u;
    for (uint32_t i = 0; i < (uint32_t)SLAB_ITERS; ++i) {
        uint32_t slot = i & 63u;
        CHandle old = live[slot];
        if (old.idx != UINT32_MAX) {
            if (old.idx < 256u && s.slots[old.idx].alive && s.slots[old.idx].gen == old.gen) {
                uint64_t nv = (uint64_t)i * UINT64_C(2654435761);
                s.slots[old.idx].val = nv; s.slots[old.idx].tag = (uint64_t)old.gen ^ nv;
            } else s.uaf_rejected++;
            if (old.idx < 256u && s.slots[old.idx].alive && s.slots[old.idx].gen == old.gen) {
                chk ^= s.slots[old.idx].val + (uint64_t)old.gen;
            } else s.uaf_rejected++;
            if (old.idx < 256u && s.slots[old.idx].alive && s.slots[old.idx].gen == old.gen) {
                uint32_t g = s.slots[old.idx].gen;
                s.slots[old.idx].alive = 0u; s.slots[old.idx].val = 0u; s.slots[old.idx].tag = 0u;
                s.live_count--;
                if (g == UINT32_MAX) s.retired_count++;
                else { s.slots[old.idx].gen = g + 1u; s.freelist[s.top++] = old.idx; }
            } else s.uaf_rejected++;
            if ((i & 7u) == 0u) {
                if (old.idx < 256u && s.slots[old.idx].alive && s.slots[old.idx].gen == old.gen) {
                    chk += 1u;
                } else s.uaf_rejected++;
            }
        }
        uint32_t idx = s.freelist[--s.top];
        uint32_t g = s.slots[idx].gen;
        s.slots[idx].alive = 1u; s.slots[idx].val = (uint64_t)i + UINT64_C(17);
        s.slots[idx].tag = (uint64_t)g ^ s.slots[idx].val;
        s.live_count++;
        live[slot] = (CHandle){ idx, g };
    }
    chk += (uint64_t)s.uaf_rejected;
    *out_chk = chk;
    return (uint64_t)SLAB_ITERS;
}

static uint32_t c_crc32_slice8(const uint8_t *buf, uint32_t len) {
    uint32_t crc = UINT32_C(0xFFFFFFFF);
    uint32_t i = 0u;
    while (i + 8u <= len) {
        uint32_t w0 = (uint32_t)buf[i] | ((uint32_t)buf[i + 1u] << 8) | ((uint32_t)buf[i + 2u] << 16) | ((uint32_t)buf[i + 3u] << 24);
        uint32_t w1 = (uint32_t)buf[i + 4u] | ((uint32_t)buf[i + 5u] << 8) | ((uint32_t)buf[i + 6u] << 16) | ((uint32_t)buf[i + 7u] << 24);
        uint32_t one = w0 ^ crc;
        crc = g_crc_t[7][one & 0xFFu] ^ g_crc_t[6][(one >> 8) & 0xFFu] ^
              g_crc_t[5][(one >> 16) & 0xFFu] ^ g_crc_t[4][(one >> 24) & 0xFFu] ^
              g_crc_t[3][w1 & 0xFFu] ^ g_crc_t[2][(w1 >> 8) & 0xFFu] ^
              g_crc_t[1][(w1 >> 16) & 0xFFu] ^ g_crc_t[0][(w1 >> 24) & 0xFFu];
        i += 8u;
    }
    while (i < len) {
        crc = (crc >> 8) ^ g_crc_t[0][(crc ^ buf[i]) & 0xFFu];
        ++i;
    }
    return crc ^ UINT32_C(0xFFFFFFFF);
}

static uint64_t c_telemetry_ologn(uint64_t alpha, uint64_t beta, uint64_t x0, uint64_t steps) {
    uint64_t aa = 1u, ab = 0u;
    uint64_t ba = alpha % FILTER_MOD, bb = beta % FILTER_MOD;
    uint64_t n = steps;
    while (n > 0u) {
        if (n & 1u) {
            uint64_t na = (aa * ba) % FILTER_MOD;
            uint64_t nb = (aa * bb + ab) % FILTER_MOD;
            aa = na; ab = nb;
        }
        uint64_t na = (ba * ba) % FILTER_MOD;
        uint64_t nb = (ba * bb + bb) % FILTER_MOD;
        ba = na; bb = nb;
        n >>= 1;
    }
    return (aa * (x0 % FILTER_MOD) + ab) % FILTER_MOD;
}
#endif /* BENCH_MODE == 1 */

static uint64_t c_ipc_fnv_u64(uint64_t h, uint64_t v) {
    for (int b = 0; b < 8; ++b) {
        h ^= (v >> (b * 8)) & UINT64_C(0xFF);
        h *= UINT64_C(1099511628211);
    }
    return h;
}

static uint64_t c_ipc_seal_u64(uint64_t op_tag, uint64_t payload, uint64_t steps, uint32_t region_id, uint32_t gen) {
    uint64_t h = UINT64_C(14695981039346656037);
    h = c_ipc_fnv_u64(h, op_tag);
    h = c_ipc_fnv_u64(h, payload);
    h = c_ipc_fnv_u64(h, steps);
    return c_ipc_fnv_u64(h, ((uint64_t)region_id << 32u) | (uint64_t)gen);
}

/* Baseline IPC: 16-hop locked ping-pong with atomic spinlock + 64B memcpy + TOCTOU verify per hop. */
static uint64_t run_ipc_pingpong_locked(uint64_t *out_chk) {
    _Atomic uint32_t lock = 0u;
    uint8_t frame_a[64], frame_b[64];
    memset(frame_a, 0, sizeof(frame_a));
    memset(frame_b, 0, sizeof(frame_b));
    uint64_t chk = 0u;
    for (uint32_t i = 0u; i < (uint32_t)IPC_ITERS; ++i) {
        uint64_t op_tag = UINT64_C(0x42);
        uint64_t seed = (uint64_t)i + 1u;
        uint32_t gen = (i % 65534u) + 1u;
        int64_t sender_bal = 1000 - 250;
        uint32_t abort_sim = ((i & 7u) == 0u) ? 1u : 0u;
        uint64_t acc = seed;
        uint32_t ok = 0u;
        if (abort_sim != 0u) {
            sender_bal += 250;
        } else {
            for (uint64_t hop = 0u; hop < 16u; ++hop) {
                uint32_t expected = 0u;
                while (!atomic_compare_exchange_weak_explicit(&lock, &expected, 1u, memory_order_acquire, memory_order_relaxed)) {
                    expected = 0u;
                }
                memcpy(frame_a, &acc, sizeof(acc));
                memcpy(frame_b, frame_a, sizeof(frame_b));
                g_sink ^= c_ipc_seal_u64(op_tag, acc, hop, 7u, gen);
                memcpy(&acc, frame_b, sizeof(acc));
                acc = (acc * UINT64_C(6364136223846793005)) + UINT64_C(1442695040888963407) + op_tag;
                atomic_store_explicit(&lock, 0u, memory_order_release);
            }
            acc ^= c_ipc_seal_u64(op_tag, seed, 16u, 7u, gen);
            ok = 1u;
        }
        chk = (chk * UINT64_C(1315423911)) ^ acc ^ (uint64_t)sender_bal ^ (uint64_t)ok;
    }
    *out_chk = chk;
    return (uint64_t)IPC_ITERS;
}

/* Baseline Swarm: lock-guarded indirect queue per active-pair step. */
static uint64_t run_swarm_locked_queue(uint64_t *out_chk) {
    _Atomic uint32_t lock = 0u;
    uint64_t vals[SWARM_PAIRS * 2u];
    uint32_t q_lhs[SWARM_PAIRS], q_rhs[SWARM_PAIRS];
    uint64_t chk = 0u;
    for (uint32_t it = 0u; it < (uint32_t)SWARM_ITERS; ++it) {
        for (uint32_t i = 0u; i < SWARM_PAIRS * 2u; ++i) {
            vals[i] = (uint64_t)it + (uint64_t)i * UINT64_C(17) + 1u;
        }
        for (uint32_t p = 0u; p < SWARM_PAIRS; ++p) {
            q_lhs[p] = p * 2u;
            q_rhs[p] = p * 2u + 1u;
        }
        uint64_t round_chk = 0u;
        for (uint32_t p = 0u; p < SWARM_PAIRS; ++p) {
            for (uint32_t s = 0u; s < 4u; ++s) {
                uint32_t expected = 0u;
                while (!atomic_compare_exchange_weak_explicit(&lock, &expected, 1u, memory_order_acquire, memory_order_relaxed)) {
                    expected = 0u;
                }
                uint32_t ia = q_lhs[p], ib = q_rhs[p];
                uint64_t a = vals[ia], b = vals[ib];
                uint64_t na = (a * UINT64_C(131)) ^ (b + UINT64_C(17));
                uint64_t nb = (b * UINT64_C(131)) ^ (a + UINT64_C(17));
                vals[ia] = na;
                vals[ib] = nb;
                atomic_store_explicit(&lock, 0u, memory_order_release);
            }
            round_chk ^= vals[q_lhs[p]] ^ vals[q_rhs[p]];
        }
        chk ^= round_chk + (uint64_t)it;
    }
    *out_chk = chk;
    return (uint64_t)SWARM_ITERS;
}

#if BENCH_MODE == 1
static uint64_t run_ipc_turbo_c(uint64_t *out_chk) {
    uint64_t chk = 0u;
    for (uint32_t i = 0u; i < (uint32_t)IPC_ITERS; ++i) {
        uint64_t op_tag = UINT64_C(0x42);
        uint64_t seed = (uint64_t)i + 1u;
        uint32_t gen = (i % 65534u) + 1u;
        int64_t sender_bal = 1000 - 250;
        uint64_t acc = seed;
        uint32_t ok = 0u;
        if (gen == 0u || ((i & 7u) == 0u)) {
            sender_bal += 250;
        } else {
            uint64_t seal = c_ipc_seal_u64(op_tag, seed, 16u, 7u, gen);
            for (uint64_t s = 0u; s < 16u; ++s) {
                acc = (acc * UINT64_C(6364136223846793005)) + UINT64_C(1442695040888963407) + op_tag;
            }
            acc ^= seal;
            ok = 1u;
        }
        chk = (chk * UINT64_C(1315423911)) ^ acc ^ (uint64_t)sender_bal ^ (uint64_t)ok;
    }
    *out_chk = chk;
    return (uint64_t)IPC_ITERS;
}

static uint64_t run_swarm_turbo_c(uint64_t *out_chk) {
    uint64_t vals[SWARM_PAIRS * 2u];
    uint64_t chk = 0u;
    for (uint32_t it = 0u; it < (uint32_t)SWARM_ITERS; ++it) {
        for (uint32_t i = 0u; i < SWARM_PAIRS * 2u; ++i) {
            vals[i] = (uint64_t)it + (uint64_t)i * UINT64_C(17) + 1u;
        }
        uint64_t round_chk = 0u;
        for (uint32_t p = 0u; p < SWARM_PAIRS; ++p) {
            uint64_t a = vals[p * 2u], b = vals[p * 2u + 1u];
            for (uint32_t s = 0u; s < 4u; ++s) {
                uint64_t na = (a * UINT64_C(131)) ^ (b + UINT64_C(17));
                uint64_t nb = (b * UINT64_C(131)) ^ (a + UINT64_C(17));
                a = na; b = nb;
            }
            vals[p * 2u] = a;
            vals[p * 2u + 1u] = b;
            round_chk ^= a ^ b;
        }
        chk ^= round_chk + (uint64_t)it;
    }
    *out_chk = chk;
    return (uint64_t)SWARM_ITERS;
}
#endif

#else /* BENCH_MODE == 2 (ZC Sovereign Turbo) */

static uint64_t run_sched_zc(uint64_t *out_chk) {
    ZcStruct_ZcSchedRq rq;
    zc_fn_zc_turbo_sched_init(&rq);
    uint64_t chk = 0u;
    for (uint32_t i = 0; i < (uint32_t)SCHED_ITERS; ++i) {
        uint32_t tid = i & 255u;
        uint32_t prio = ((i * 37u) + 17u) & 63u;
        uint32_t nice_idx = (i * 13u) % 40u;
        uint64_t delta = UINT64_C(100000) + (uint64_t)((i * 977u) & 0xFFFFFu);
        zc_fn_zc_turbo_sched_enqueue(&rq, tid, prio, nice_idx);
        if ((i & 3u) == 3u || rq.count >= 64u) {
            int32_t p = zc_fn_zc_turbo_sched_pick_next(&rq);
            if (p >= 0) {
                uint64_t vr = zc_fn_zc_turbo_sched_account_exec(&rq, (uint32_t)p, delta);
                chk = chk * UINT64_C(1315423911) + (uint64_t)p + vr;
            }
        }
    }
    while (rq.count > 0u) {
        int32_t p = zc_fn_zc_turbo_sched_pick_next(&rq);
        if (p >= 0) chk = chk * UINT64_C(1315423911) + (uint64_t)p + rq.tasks.data[p].vruntime;
    }
    *out_chk = chk;
    return (uint64_t)SCHED_ITERS;
}

static uint64_t run_slab_zc(uint64_t *out_chk) {
    ZcStruct_ZcSlabPool pool;
    zc_fn_zc_turbo_slab_init(&pool);
    ZcStruct_ZcSlabHandle live[64];
    for (int k = 0; k < 64; ++k) live[k] = zc_fn_zc_slab_null_handle();
    uint64_t chk = 0u;
    for (uint32_t i = 0; i < (uint32_t)SLAB_ITERS; ++i) {
        uint32_t slot = i & 63u;
        ZcStruct_ZcSlabHandle old = live[slot];
        if (old.idx != UINT32_MAX) {
            zc_fn_zc_turbo_slab_write(&pool, old, (uint64_t)i * UINT64_C(2654435761));
            ZcStruct_ZcSlabReadRes rr = zc_fn_zc_turbo_slab_read(&pool, old);
            if (rr.ok) chk ^= rr.val + (uint64_t)old.gen;
            zc_fn_zc_turbo_slab_free(&pool, old);
            if ((i & 7u) == 0u) {
                ZcStruct_ZcSlabReadRes bad = zc_fn_zc_turbo_slab_read(&pool, old);
                chk += (uint64_t)bad.ok;
            }
        }
        live[slot] = zc_fn_zc_turbo_slab_alloc(&pool, (uint64_t)i + UINT64_C(17));
    }
    chk += (uint64_t)pool.uaf_rejected;
    *out_chk = chk;
    return (uint64_t)SLAB_ITERS;
}

static uint32_t zc_crc32_wrap(uint8_t *buf, uint32_t len) {
    Zc_SLRW_R_P_u8 sl = { buf, len };
    return zc_fn_zc_turbo_crc32(sl);
}

static uint64_t run_ipc_zc(uint64_t *out_chk) {
    uint64_t chk = 0u;
    for (uint32_t i = 0u; i < (uint32_t)IPC_ITERS; ++i) {
        uint64_t seed = (uint64_t)i + 1u;
        uint32_t gen = (i % 65534u) + 1u;
        uint32_t abort_sim = ((i & 7u) == 0u) ? 1u : 0u;
        ZcStruct_ZcIpcRes r = zc_fn_zc_turbo_ipc_1way(UINT64_C(0x42), seed, 16u, 7u, gen, 250, abort_sim);
        chk = (chk * UINT64_C(1315423911)) ^ r.out_val ^ (uint64_t)r.sender_bal ^ (uint64_t)r.ok;
    }
    *out_chk = chk;
    return (uint64_t)IPC_ITERS;
}

static uint64_t run_swarm_zc(uint64_t *out_chk) {
    uint64_t vals[SWARM_PAIRS * 2u];
    uint64_t chk = 0u;
    for (uint32_t it = 0u; it < (uint32_t)SWARM_ITERS; ++it) {
        for (uint32_t i = 0u; i < SWARM_PAIRS * 2u; ++i) {
            vals[i] = (uint64_t)it + (uint64_t)i * UINT64_C(17) + 1u;
        }
        Zc_SLRW_R_P_u64 sl = { (uint8_t *)vals, vals, SWARM_PAIRS * 2u };
        chk ^= zc_fn_zc_turbo_swarm_pairs(sl, SWARM_PAIRS, 4u) + (uint64_t)it;
    }
    *out_chk = chk;
    return (uint64_t)SWARM_ITERS;
}

#endif /* BENCH_MODE */

int main(void) {
    /* Shared 150 ms CPU DVFS warmup for ALL modes so short ~0.5 ms loops measure steady-state clock. */
    {
        uint64_t t_end = now_ns() + UINT64_C(150000000);
        uint64_t x = UINT64_C(1);
        while (now_ns() < t_end) {
            x = x * UINT64_C(6364136223846793005) + UINT64_C(1);
        }
        g_sink ^= x;
    }
    static uint8_t buf[CRC_BUF_LEN];
    fill_crc_buf(buf, CRC_BUF_LEN);
#if BENCH_MODE != 2
    c_crc_init();
#endif

    uint8_t vec1[9] = { '1','2','3','4','5','6','7','8','9' };
    uint8_t vec2[9] = { 'Z','C','-','O','S','-','2','.','0' };
#if BENCH_MODE == 2
    uint32_t crc_v1 = zc_crc32_wrap(vec1, 9u);
    uint32_t crc_v2 = zc_crc32_wrap(vec2, 9u);
#else
    uint32_t crc_v1 = c_crc32_byte(vec1, 9u);
    uint32_t crc_v2 = c_crc32_byte(vec2, 9u);
#endif
    if (crc_v1 != UINT32_C(0xCBF43926) || crc_v2 != UINT32_C(0xD1D9302B)) {
        fprintf(stderr, "CRC vector mismatch: 0x%08x 0x%08x\n", crc_v1, crc_v2);
        return 10;
    }

    uint64_t t[RUNS], chk = 0u;
    double sched_ns = 0.0, slab_ns = 0.0, crc_ns = 0.0, tel_ns = 0.0, ipc_ns = 0.0, swarm_ns = 0.0;
    uint64_t sched_chk = 0u, slab_chk = 0u, crc_chk = 0u, tel_chk = 0u, ipc_chk = 0u, swarm_chk = 0u;

    /* Warmup + measure primary mode */
#if BENCH_MODE == 2
    (void)run_sched_zc(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_sched_zc(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    sched_ns = median_ns_per_op(t, SCHED_ITERS); sched_chk = chk;

    (void)run_slab_zc(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_slab_zc(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    slab_ns = median_ns_per_op(t, SLAB_ITERS); slab_chk = chk;

    uint32_t c0 = 0u;
    for (int i = 0; i < 64; ++i) c0 ^= zc_crc32_wrap(buf, CRC_BUF_LEN);
    g_sink ^= c0;
    for (int r = 0; r < RUNS; ++r) {
        fill_crc_buf(buf, CRC_BUF_LEN);
        uint32_t acc = 0u;
        uint64_t s = now_ns();
        for (int i = 0; i < CRC_ITERS; ++i) {
            bench_perturb_buf(buf, (uint32_t)i);
            acc ^= zc_crc32_wrap(buf, CRC_BUF_LEN);
        }
        t[r] = now_ns() - s; g_sink ^= acc; crc_chk = acc;
    }
    crc_ns = median_ns_per_op(t, CRC_ITERS);

    uint64_t t0 = 0u;
    for (int i = 0; i < 1000; ++i) t0 ^= zc_fn_zc_turbo_telemetry_ologn(48271u + (uint64_t)(i & 31), 12345u, (uint64_t)i, TEL_STEPS + (uint64_t)(i & 31));
    g_sink ^= t0;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t acc = 0u;
        uint64_t s = now_ns();
        for (int i = 0; i < TEL_ITERS; ++i) {
            uint64_t a_i = 48271u + (uint64_t)(i & 31);
            uint64_t st_i = TEL_STEPS + (uint64_t)(i & 31);
            acc ^= zc_fn_zc_turbo_telemetry_ologn(a_i, 12345u, (uint64_t)i, st_i);
        }
        t[r] = now_ns() - s; g_sink ^= acc; tel_chk = acc;
    }
    tel_ns = median_ns_per_op(t, TEL_ITERS);

    (void)run_ipc_zc(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_ipc_zc(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    ipc_ns = median_ns_per_op(t, IPC_ITERS); ipc_chk = chk;

    (void)run_swarm_zc(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_swarm_zc(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    swarm_ns = median_ns_per_op(t, SWARM_ITERS); swarm_chk = chk;
#else
    (void)run_sched_linear_div64(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_sched_linear_div64(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    sched_ns = median_ns_per_op(t, SCHED_ITERS); sched_chk = chk;

    (void)run_slab_locked(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_slab_locked(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    slab_ns = median_ns_per_op(t, SLAB_ITERS); slab_chk = chk;

    uint32_t c0 = 0u;
    for (int i = 0; i < 64; ++i) c0 ^= c_crc32_byte(buf, CRC_BUF_LEN);
    g_sink ^= c0;
    for (int r = 0; r < RUNS; ++r) {
        fill_crc_buf(buf, CRC_BUF_LEN);
        uint32_t acc = 0u;
        uint64_t s = now_ns();
        for (int i = 0; i < CRC_ITERS; ++i) {
            bench_perturb_buf(buf, (uint32_t)i);
            acc ^= c_crc32_byte(buf, CRC_BUF_LEN);
        }
        t[r] = now_ns() - s; g_sink ^= acc; crc_chk = acc;
    }
    crc_ns = median_ns_per_op(t, CRC_ITERS);

    uint64_t t0 = 0u;
    for (int i = 0; i < 100; ++i) t0 ^= c_telemetry_linear(48271u + (uint64_t)(i & 31), 12345u, (uint64_t)i, TEL_STEPS + (uint64_t)(i & 31));
    g_sink ^= t0;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t acc = 0u;
        uint64_t s = now_ns();
        for (int i = 0; i < TEL_ITERS; ++i) {
            uint64_t a_i = 48271u + (uint64_t)(i & 31);
            uint64_t st_i = TEL_STEPS + (uint64_t)(i & 31);
            acc ^= c_telemetry_linear(a_i, 12345u, (uint64_t)i, st_i);
        }
        t[r] = now_ns() - s; g_sink ^= acc; tel_chk = acc;
    }
    tel_ns = median_ns_per_op(t, TEL_ITERS);

    (void)run_ipc_pingpong_locked(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_ipc_pingpong_locked(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    ipc_ns = median_ns_per_op(t, IPC_ITERS); ipc_chk = chk;

    (void)run_swarm_locked_queue(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_swarm_locked_queue(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    swarm_ns = median_ns_per_op(t, SWARM_ITERS); swarm_chk = chk;
#endif

    printf("{\"label\":\"%s\",\"crc_123456789\":\"0x%08x\",\"crc_zcos2\":\"0x%08x\","
           "\"sched_ns_op\":%.3f,\"sched_chk\":\"0x%016llx\","
           "\"slab_ns_op\":%.3f,\"slab_chk\":\"0x%016llx\","
           "\"crc64k_ns_op\":%.3f,\"crc64k_chk\":\"0x%08llx\","
           "\"tel4k_ns_op\":%.3f,\"tel4k_chk\":\"0x%016llx\","
           "\"ipc_ns_op\":%.3f,\"ipc_chk\":\"0x%016llx\","
           "\"swarm_ns_op\":%.3f,\"swarm_chk\":\"0x%016llx\"}\n",
           BENCH_LABEL, crc_v1, crc_v2,
           sched_ns, (unsigned long long)sched_chk,
           slab_ns, (unsigned long long)slab_chk,
           crc_ns, (unsigned long long)crc_chk,
           tel_ns, (unsigned long long)tel_chk,
           ipc_ns, (unsigned long long)ipc_chk,
           swarm_ns, (unsigned long long)swarm_chk);

#if BENCH_MODE == 1
    /* Also emit fair algorithm-parity C comparators under identical CachyOS flags */
    double p_sched_ns, p_slab_ns, p_crc_ns, p_tel_ns, p_ipc_ns, p_swarm_ns;
    uint64_t p_sched_chk, p_slab_chk, p_crc_chk, p_tel_chk, p_ipc_chk, p_swarm_chk;

    (void)run_sched_turbo_c(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_sched_turbo_c(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    p_sched_ns = median_ns_per_op(t, SCHED_ITERS); p_sched_chk = chk;

    (void)run_slab_turbo_c(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_slab_turbo_c(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    p_slab_ns = median_ns_per_op(t, SLAB_ITERS); p_slab_chk = chk;

    c0 = 0u;
    for (int i = 0; i < 64; ++i) c0 ^= c_crc32_slice8(buf, CRC_BUF_LEN);
    g_sink ^= c0;
    for (int r = 0; r < RUNS; ++r) {
        fill_crc_buf(buf, CRC_BUF_LEN);
        uint32_t acc = 0u;
        uint64_t s = now_ns();
        for (int i = 0; i < CRC_ITERS; ++i) {
            bench_perturb_buf(buf, (uint32_t)i);
            acc ^= c_crc32_slice8(buf, CRC_BUF_LEN);
        }
        t[r] = now_ns() - s; g_sink ^= acc; p_crc_chk = acc;
    }
    p_crc_ns = median_ns_per_op(t, CRC_ITERS);

    t0 = 0u;
    for (int i = 0; i < 1000; ++i) t0 ^= c_telemetry_ologn(48271u + (uint64_t)(i & 31), 12345u, (uint64_t)i, TEL_STEPS + (uint64_t)(i & 31));
    g_sink ^= t0;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t acc = 0u;
        uint64_t s = now_ns();
        for (int i = 0; i < TEL_ITERS; ++i) {
            uint64_t a_i = 48271u + (uint64_t)(i & 31);
            uint64_t st_i = TEL_STEPS + (uint64_t)(i & 31);
            acc ^= c_telemetry_ologn(a_i, 12345u, (uint64_t)i, st_i);
        }
        t[r] = now_ns() - s; g_sink ^= acc; p_tel_chk = acc;
    }
    p_tel_ns = median_ns_per_op(t, TEL_ITERS);

    (void)run_ipc_turbo_c(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_ipc_turbo_c(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    p_ipc_ns = median_ns_per_op(t, IPC_ITERS); p_ipc_chk = chk;

    (void)run_swarm_turbo_c(&chk); g_sink ^= chk;
    for (int r = 0; r < RUNS; ++r) {
        uint64_t s = now_ns(); (void)run_swarm_turbo_c(&chk); t[r] = now_ns() - s; g_sink ^= chk;
    }
    p_swarm_ns = median_ns_per_op(t, SWARM_ITERS); p_swarm_chk = chk;

    printf("{\"label\":\"cachyos_o3_algo_parity\",\"crc_123456789\":\"0x%08x\",\"crc_zcos2\":\"0x%08x\","
           "\"sched_ns_op\":%.3f,\"sched_chk\":\"0x%016llx\","
           "\"slab_ns_op\":%.3f,\"slab_chk\":\"0x%016llx\","
           "\"crc64k_ns_op\":%.3f,\"crc64k_chk\":\"0x%08llx\","
           "\"tel4k_ns_op\":%.3f,\"tel4k_chk\":\"0x%016llx\","
           "\"ipc_ns_op\":%.3f,\"ipc_chk\":\"0x%016llx\","
           "\"swarm_ns_op\":%.3f,\"swarm_chk\":\"0x%016llx\"}\n",
           c_crc32_slice8(vec1, 9u), c_crc32_slice8(vec2, 9u),
           p_sched_ns, (unsigned long long)p_sched_chk,
           p_slab_ns, (unsigned long long)p_slab_chk,
           p_crc_ns, (unsigned long long)p_crc_chk,
           p_tel_ns, (unsigned long long)p_tel_chk,
           p_ipc_ns, (unsigned long long)p_ipc_chk,
           p_swarm_ns, (unsigned long long)p_swarm_chk);
#endif
    return 0;
}
