/*
 * zc_split.h — choose, before running a wave, which rows go to a second device.
 *
 * A wave is a set of groups that do not depend on each other. Each group is a
 * row range run by one kernel. One pass looks at all of them, sends the device
 * its share without waiting, runs the CPU shares, then collects.
 *
 * For one group of n rows, with A and B the work already given to the CPU and
 * to the device by the other groups of the wave, k device rows finish at
 *
 *     max(A + (n - k) * cpu_row,  B + launch + k * go_row)  +  k * return_row
 *
 * "go" is sending the rows and computing them, which overlaps the CPU. The
 * return is the copy back inside collect: it runs on the caller's thread after
 * the CPU part, so it adds to the wave. The crossing of the two sides is the
 * same closed form as in zc_hetero_mda.h; list scheduling of split tasks is the
 * idea of Qilin, StarPU and HEFT.
 *
 * The first call of a kernel measures inside the call, on rows that have to be
 * done anyway: 1/128 of them on the CPU, then two device runs of different
 * sizes, which separate the price of a launch from the price of a row. The
 * rest of that same call already takes the faster side alone.
 *
 * Both sides may disturb each other, which no linear model sees. So for a wave
 * of one group the three ways are compared by measured time: CPU, device, both.
 * Both is only tried once the model says it would win, and is kept only if the
 * clock agrees (every 64th call the model is believed again, so that a way that
 * got better is found). In a wave of several groups the model decides, and a split that
 * keeps losing goes back to the CPU. Costs are measured again every 256 calls.
 * A group too small to pay for a launch stays on the CPU. Integers only, no
 * allocation.
 *
 * Only the host clock is used: a real board reported 50 us for runs of
 * milliseconds. A probe is waited for, so both parts are exact. Later, the
 * return is exact every time, and "go" is exact when the CPU had to wait.
 * Otherwise it is only known to be shorter than the CPU part, so the estimate
 * is lowered a little and the next turn sends more.
 *
 * Every device run starts at a multiple of `align` rows past the first one, so a
 * kernel whose start must be a multiple of its workgroup size is fine.
 *
 * Requirement on kernels: rows are independent, and the CPU and the device
 * compute the same bits. The result then does not depend on the cut.
 */
#ifndef ZC_SPLIT_H
#define ZC_SPLIT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <time.h>

/* The second device. One instance serves all groups. */
typedef struct ZcDevice {
    void *ctx;
    /* Start rows [first, first + count) without waiting. 0 = refused. */
    uint64_t (*submit)(void *ctx, uint32_t group, uint64_t first, uint64_t count);
    /* Non-blocking. */
    bool (*done)(void *ctx, uint64_t ticket);
    /* Block, write the results in place. false = failed; the CPU then redoes
     * these rows, so nothing the kernel reads may be left half written. The
     * two times are for the caller's own logs, the split does not use them. */
    bool (*collect)(void *ctx, uint64_t ticket, uint64_t *transfer_ns, uint64_t *compute_ns);
} ZcDevice;

typedef void (*ZcSplitRows)(void *ctx, uint64_t first, uint64_t count);

/* One kernel. Set the first three fields, zero the rest, keep it across turns. */
typedef struct ZcSplitGroup {
    ZcSplitRows cpu;
    void *cpu_ctx;
    uint32_t device_group; /* number the device knows this kernel by */
    /* learned, in picoseconds */
    uint64_t cpu_row_ps;
    uint64_t alone_row_ps; /* CPU cost measured with the device idle */
    uint64_t launch_ps;
    uint64_t go_row_ps;
    uint64_t back_row_ps;
    uint64_t dev_row_ps; /* whole call on the device alone, per row */
    uint64_t duo_row_ps; /* whole call on both, per row */
    /* state */
    uint32_t turns; /* calls since the costs were measured */
    uint8_t known;  /* the device costs above are measured */
    uint8_t losses; /* split waves in a row slower than the CPU alone */
} ZcSplitGroup;

typedef struct ZcSplitWork {
    ZcSplitGroup *group;
    uint64_t rows;
    uint64_t device_rows; /* out: how many of the rows left after measuring went to the device */
    uint64_t first;       /* first row */
    uint64_t lo, hi;      /* set by the library: the rows left to place */
} ZcSplitWork;

typedef struct ZcSplit {
    const ZcDevice *device;  /* NULL = CPU only */
    uint64_t (*now_ns)(void *ctx); /* NULL = the system clock */
    void *clock_ctx;
    uint64_t min_cpu_ns;     /* below this a group never probes the device; 0 = 200 us */
    uint32_t margin_permille; /* required gain to use the device; 0 = 50 */
    uint32_t align;           /* rows per device workgroup; 0 = 256 */
} ZcSplit;

static inline uint64_t zc_split_mul(uint64_t a, uint64_t b) {
    return (a != 0u && b > UINT64_MAX / a) ? UINT64_MAX : a * b;
}

static inline uint64_t zc_split_add(uint64_t a, uint64_t b) {
    return b > UINT64_MAX - a ? UINT64_MAX : a + b;
}

static inline uint64_t zc_split_now(const ZcSplit *s) {
    if (s->now_ns != NULL) {
        return s->now_ns(s->clock_ctx);
    }
    struct timespec t;
#if defined(CLOCK_MONOTONIC) && !defined(_WIN32)
    (void)clock_gettime(CLOCK_MONOTONIC, &t);
#else
    (void)timespec_get(&t, TIME_UTC);
#endif
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

/* Picoseconds between two readings; 0 if the clock stepped back. */
static inline uint64_t zc_split_ps(uint64_t from_ns, uint64_t to_ns) {
    return to_ns > from_ns ? zc_split_mul(to_ns - from_ns, 1000u) : 0u;
}

/* Running average that moves a quarter of the way to each new sample. */
static inline uint64_t zc_split_learn(uint64_t old, uint64_t sample) {
    if (sample == 0u) {
        sample = 1u;
    }
    if (old == 0u) {
        return sample;
    }
    return old - old / 4u + sample / 4u;
}

/* Finish time of k device rows out of n. */
static inline uint64_t zc_split_finish(const ZcSplitGroup *g, uint64_t n, uint64_t k,
                                       uint64_t cpu_busy, uint64_t dev_busy) {
    uint64_t cpu = zc_split_add(cpu_busy, zc_split_mul(n - k, g->cpu_row_ps));
    uint64_t dev = dev_busy;
    if (k != 0u) {
        dev = zc_split_add(dev, zc_split_add(g->launch_ps, zc_split_mul(k, g->go_row_ps)));
    }
    return zc_split_add(cpu > dev ? cpu : dev, zc_split_mul(k, g->back_row_ps));
}

/* Best number of device rows for a calibrated group; 0 unless it clearly pays. */
static inline uint64_t zc_split_cut(const ZcSplitGroup *g, uint64_t n, uint64_t cpu_busy,
                                    uint64_t dev_busy, uint32_t margin_permille) {
    uint64_t alone = zc_split_finish(g, n, 0u, cpu_busy, dev_busy);
    uint64_t best_k = 0u;
    uint64_t best = alone;
    uint64_t cpu_all = zc_split_add(cpu_busy, zc_split_mul(n, g->cpu_row_ps));
    uint64_t start = zc_split_add(dev_busy, g->launch_ps);
    uint64_t rate = zc_split_add(g->cpu_row_ps, g->go_row_ps);
    uint64_t cross = (cpu_all > start && rate != 0u) ? (cpu_all - start) / rate : 0u;
    if (cross > n) {
        cross = n;
    }
    uint64_t candidates[3];
    candidates[0] = cross;
    candidates[1] = cross < n ? cross + 1u : n;
    candidates[2] = n;
    for (int i = 0; i < 3; ++i) {
        uint64_t t = zc_split_finish(g, n, candidates[i], cpu_busy, dev_busy);
        if (t < best) {
            best = t;
            best_k = candidates[i];
        }
    }
    if (best > alone - zc_split_mul(alone / 1000u, margin_permille)) {
        return 0u;
    }
    return best_k;
}

/*
 * Fill device_rows for every group of a wave of several groups. The device takes
 * one submission at a time, so at most one group gets rows: the one whose finish
 * time improves the most.
 */
static inline uint64_t zc_split_min_ps(const ZcSplit *s) {
    return zc_split_mul(s->min_cpu_ns != 0u ? s->min_cpu_ns : UINT64_C(200000), 1000u);
}

static inline void zc_split_plan(const ZcSplit *s, ZcSplitWork *w, size_t count) {
    uint64_t min_ps = zc_split_min_ps(s);
    uint32_t margin = s->margin_permille != 0u ? s->margin_permille : 50u;
    uint64_t cpu_total = 0u;
    uint64_t best_gain = 0u;
    uint64_t best_rows = 0u;
    size_t chosen = count;

    for (size_t i = 0u; i < count; ++i) {
        w[i].device_rows = 0u;
        cpu_total = zc_split_add(cpu_total, zc_split_mul(w[i].hi - w[i].lo, w[i].group->cpu_row_ps));
    }
    for (size_t i = 0u; i < count; ++i) {
        ZcSplitGroup *g = w[i].group;
        uint64_t n = w[i].hi - w[i].lo;
        uint64_t mine = zc_split_mul(n, g->cpu_row_ps);
        if (g->known == 0u || mine < min_ps) {
            continue;
        }
        /* The other groups keep the CPU busy meanwhile. */
        uint64_t others = cpu_total > mine ? cpu_total - mine : 0u;
        uint64_t k = zc_split_cut(g, n, others, 0u, margin);
        if (k == 0u) {
            continue;
        }
        uint64_t gain = zc_split_finish(g, n, 0u, others, 0u) - zc_split_finish(g, n, k, others, 0u);
        if (gain > best_gain) {
            best_gain = gain;
            best_rows = k;
            chosen = i;
        }
    }
    if (chosen != count) {
        w[chosen].device_rows = best_rows;
    }
}

/* One group alone in its wave: CPU, device or both, whichever the measured
 * times favour; the model stands in for a way that has not been timed. */
static inline void zc_split_choose(const ZcSplit *s, ZcSplitWork *w) {
    ZcSplitGroup *g = w->group;
    uint64_t n = w->hi - w->lo;
    uint32_t margin = s->margin_permille != 0u ? s->margin_permille : 50u;
    w->device_rows = 0u;
    if (g->known == 0u || zc_split_mul(n, g->cpu_row_ps) < zc_split_min_ps(s)) {
        return;
    }
    uint64_t cpu = zc_split_mul(n, g->alone_row_ps);
    uint64_t limit = cpu - zc_split_mul(cpu / 1000u, margin);
    /* Now and then the model speaks again: a way not run is not timed. */
    bool timed = g->turns % 64u != 63u;
    uint64_t dev = timed && g->dev_row_ps != 0u
                       ? zc_split_mul(n, g->dev_row_ps)
                       : zc_split_add(g->launch_ps, zc_split_mul(n, zc_split_add(g->go_row_ps, g->back_row_ps)));
    uint64_t best = cpu;
    if (dev < limit) {
        best = dev;
        w->device_rows = n;
    }
    /* The first choice after measuring is between the two sides alone. */
    uint64_t k = g->turns != 0u ? zc_split_cut(g, n, 0u, 0u, margin) : 0u;
    if (k != 0u && k < n) {
        uint64_t duo = timed && g->duo_row_ps != 0u ? zc_split_mul(n, g->duo_row_ps)
                                                    : zc_split_finish(g, n, k, 0u, 0u);
        if (duo < limit && zc_split_add(duo, zc_split_mul(duo / 1000u, margin)) < best) {
            w->device_rows = k;
        }
    }
}

static inline void zc_split_run_cpu(const ZcSplit *s, ZcSplitWork *item, bool device_busy) {
    ZcSplitGroup *g = item->group;
    uint64_t first = item->lo + item->device_rows;
    uint64_t count = item->hi - first;
    if (count == 0u) {
        return;
    }
    /* A group known to be tiny is not worth two clock reads every time. It is
     * never measured on the device, so turns is free to count these calls. */
    if (g->cpu_row_ps != 0u && zc_split_mul(count, g->cpu_row_ps) < zc_split_min_ps(s) / 16u &&
        g->known == 0u && (++g->turns & 63u) != 0u) {
        g->cpu(g->cpu_ctx, first, count);
        return;
    }
    uint64_t t0 = zc_split_now(s);
    g->cpu(g->cpu_ctx, first, count);
    uint64_t t1 = zc_split_now(s);
    uint64_t sample = zc_split_ps(t0, t1) / count;
    g->cpu_row_ps = zc_split_learn(g->cpu_row_ps, sample);
    if (!device_busy) {
        g->alone_row_ps = zc_split_learn(g->alone_row_ps, sample);
    }
}

/* A device that cannot take this kernel: stay away until the next measure. */
static inline void zc_split_give_up(ZcSplitGroup *g) {
    g->known = 1u;
    g->launch_ps = 0u;
    g->go_row_ps = UINT64_MAX / 4u;
    g->back_row_ps = 0u;
    g->dev_row_ps = 0u;
    g->duo_row_ps = 0u;
    g->turns = 0u;
}

/* Wait for the submission sent at sent_ns and collect it. go = until the device
 * was ready (exact if *waited, else an upper bound), back = the copy back.
 * false = the device failed and the rows are still to be done. */
static inline bool zc_split_trip(const ZcSplit *s, ZcSplitGroup *g, uint64_t ticket, uint64_t sent_ns,
                                 uint64_t *go, uint64_t *back, bool *waited) {
    uint64_t transfer = 0u;
    uint64_t compute = 0u;
    uint64_t ready_ns = zc_split_now(s);
    *waited = false;
    /* Polling separates the wait from the copy back. After a second, collect
     * is left to block or to report the failure. */
    while (!s->device->done(s->device->ctx, ticket)) {
        *waited = true;
        ready_ns = zc_split_now(s);
        if (ready_ns - sent_ns > UINT64_C(1000000000)) {
            break;
        }
    }
    if (*waited) {
        ready_ns = zc_split_now(s);
    }
    if (!s->device->collect(s->device->ctx, ticket, &transfer, &compute)) {
        zc_split_give_up(g);
        return false;
    }
    *back = zc_split_ps(ready_ns, zc_split_now(s));
    *go = zc_split_ps(sent_ns, ready_ns);
    return true;
}

/* A device run timed on its own, the CPU idle. */
static inline bool zc_split_probe(const ZcSplit *s, ZcSplitGroup *g, uint64_t first, uint64_t count,
                                  uint64_t *go, uint64_t *back) {
    bool waited;
    uint64_t sent_ns = zc_split_now(s);
    uint64_t ticket = s->device->submit(s->device->ctx, g->device_group, first, count);
    if (ticket == 0u) {
        zc_split_give_up(g);
        return false;
    }
    return zc_split_trip(s, g, ticket, sent_ns, go, back, &waited);
}

/* Measure a kernel on the first rows it has to do: w->lo and w->hi shrink. */
static inline void zc_split_measure(const ZcSplit *s, ZcSplitWork *w) {
    ZcSplitGroup *g = w->group;
    uint64_t align = s->align != 0u ? s->align : 256u;
    uint64_t n = w->hi - w->lo;
    uint64_t min_ps = zc_split_min_ps(s);
    if (s->device == NULL || g->known != 0u || n / 64u < align ||
        (g->cpu_row_ps != 0u && zc_split_mul(n, g->cpu_row_ps) < min_ps)) {
        return;
    }
    uint64_t b = n / 128u / align * align;
    if (b == 0u) {
        b = align;
    }
    uint64_t t0 = zc_split_now(s);
    g->cpu(g->cpu_ctx, w->hi - b, b);
    uint64_t cpu = zc_split_ps(t0, zc_split_now(s)) / b;
    w->hi -= b;
    g->cpu_row_ps = g->alone_row_ps = cpu != 0u ? cpu : 1u;
    if (zc_split_mul(n, g->cpu_row_ps) < min_ps) {
        return;
    }
    uint64_t go_a, back_a, go_b, back_b;
    if (!zc_split_probe(s, g, w->lo, b, &go_a, &back_a)) {
        return;
    }
    w->lo += b;
    if (!zc_split_probe(s, g, w->lo, 4u * b, &go_b, &back_b)) {
        return;
    }
    w->lo += 4u * b;
    uint64_t row = go_b > go_a ? (go_b - go_a) / (3u * b) : go_b / (4u * b);
    uint64_t of_a = zc_split_mul(b, row);
    g->go_row_ps = row != 0u ? row : 1u;
    g->launch_ps = go_a > of_a ? go_a - of_a : 0u;
    g->back_row_ps = back_b / (4u * b);
    g->dev_row_ps = 0u;
    g->duo_row_ps = 0u;
    g->turns = 0u;
    g->known = 1u;
}

/* Run one wave of independent groups. */
static inline void zc_split_wave(const ZcSplit *s, ZcSplitWork *w, size_t count) {
    ZcSplitWork *item = NULL;
    uint64_t ticket = 0u;
    uint64_t sent_ns = 0u;

    for (size_t i = 0u; i < count; ++i) {
        w[i].lo = w[i].first;
        w[i].hi = w[i].first + w[i].rows;
        w[i].device_rows = 0u;
        zc_split_measure(s, &w[i]);
    }
    uint64_t start_ns = count == 1u && w[0].group->known != 0u ? zc_split_now(s) : 0u;
    if (s->device != NULL) {
        if (count == 1u) {
            zc_split_choose(s, &w[0]);
        } else {
            zc_split_plan(s, w, count);
        }
    }
    /* Send first: the device starts while the CPU works. */
    for (size_t i = 0u; i < count; ++i) {
        if (w[i].device_rows != 0u) {
            sent_ns = zc_split_now(s);
            ticket = s->device->submit(s->device->ctx, w[i].group->device_group, w[i].lo, w[i].device_rows);
            if (ticket == 0u) {
                zc_split_give_up(w[i].group);
                w[i].device_rows = 0u;
            } else {
                item = &w[i];
            }
        }
    }
    for (size_t i = 0u; i < count; ++i) {
        zc_split_run_cpu(s, &w[i], item != NULL);
    }
    if (item != NULL) {
        ZcSplitGroup *g = item->group;
        uint64_t k = item->device_rows;
        uint64_t go, back;
        bool waited;
        if (!zc_split_trip(s, g, ticket, sent_ns, &go, &back, &waited)) {
            g->cpu(g->cpu_ctx, item->lo, k);
            item->device_rows = 0u;
            return;
        }
        uint64_t rows_ps = go > g->launch_ps ? go - g->launch_ps : 0u;
        if (!waited) {
            /* It finished in time: try a little more of it next time. */
            uint64_t lower = g->go_row_ps - g->go_row_ps / 16u;
            rows_ps = rows_ps / k < lower ? rows_ps : zc_split_mul(lower, k);
        }
        g->go_row_ps = zc_split_learn(g->go_row_ps, rows_ps / k);
        g->back_row_ps = zc_split_learn(g->back_row_ps, back / k);
    }
    /* What did this way cost, and is it time to measure again? */
    if (count == 1u && start_ns != 0u && w[0].group->known != 0u && w[0].hi > w[0].lo) {
        ZcSplitGroup *g = w[0].group;
        uint64_t n = w[0].hi - w[0].lo;
        uint64_t row = zc_split_ps(start_ns, zc_split_now(s)) / n;
        if (item != NULL) {
            uint64_t *way = item->device_rows == n ? &g->dev_row_ps : &g->duo_row_ps;
            /* On a call where the model spoke, the old time is what it overrode. */
            *way = zc_split_learn(g->turns % 64u == 63u ? 0u : *way, row);
        }
    }
    if (item != NULL && count > 1u) {
        uint64_t took = zc_split_ps(sent_ns, zc_split_now(s));
        uint64_t alone = 0u;
        for (size_t i = 0u; i < count; ++i) {
            const ZcSplitGroup *g = w[i].group;
            uint64_t row = g->alone_row_ps != 0u ? g->alone_row_ps : g->cpu_row_ps;
            alone = zc_split_add(alone, zc_split_mul(w[i].hi - w[i].lo, row));
        }
        if (took <= alone) {
            item->group->losses = 0u;
        } else if (++item->group->losses >= 8u) {
            item->group->losses = 0u;
            zc_split_give_up(item->group);
        }
    }
    for (size_t i = 0u; i < count; ++i) {
        ZcSplitGroup *g = w[i].group;
        if (g->known != 0u && ++g->turns >= 256u) {
            g->known = 0u;
            g->turns = 0u;
        }
    }
}

#endif /* ZC_SPLIT_H */
