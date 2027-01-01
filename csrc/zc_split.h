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
 * Costs are measured while running and corrected at every turn. A group too
 * small to pay for a launch stays on the CPU. Integers only, no allocation.
 *
 * The model is linear and both sides may disturb each other, so the result is
 * checked: a split wave that keeps taking longer than the CPU alone would, at
 * the cost measured with the device idle, sends the group back to the CPU.
 *
 * Only the host clock is used: a real board reported 50 us for runs of
 * milliseconds. A probe is waited for, so both parts are exact. Later, the
 * return is exact every turn, and "go" is exact when the CPU had to wait.
 * Otherwise it is only known to be shorter than the CPU part, so the estimate
 * is lowered a little and the next turn sends more.
 *
 * The device always gets a prefix of the rows (first = 0), so a kernel whose
 * start must be a multiple of its workgroup size is fine.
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
    /* state */
    uint32_t idle_turns;
    uint8_t known;  /* 0 nothing, 1 launch, 2 launch and cost per row */
    uint8_t losses; /* split waves in a row slower than the CPU alone */
} ZcSplitGroup;

typedef struct ZcSplitWork {
    ZcSplitGroup *group;
    uint64_t rows;
    uint64_t device_rows; /* out: rows [0, device_rows) went to the device */
} ZcSplitWork;

typedef struct ZcSplit {
    const ZcDevice *device;  /* NULL = CPU only */
    uint64_t (*now_ns)(void *ctx); /* NULL = the system clock */
    void *clock_ctx;
    uint64_t min_cpu_ns;     /* below this a group never probes the device; 0 = 200 us */
    uint32_t margin_permille; /* required gain to use the device; 0 = 50 */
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
 * Fill device_rows for every group of the wave. The device takes one submission
 * at a time, so at most one group gets rows: a probe if some group still needs
 * measuring, otherwise the group whose finish time improves the most.
 */
static inline void zc_split_plan(const ZcSplit *s, ZcSplitWork *w, size_t count) {
    uint64_t min_ps = zc_split_mul(s->min_cpu_ns != 0u ? s->min_cpu_ns : UINT64_C(200000), 1000u);
    uint32_t margin = s->margin_permille != 0u ? s->margin_permille : 50u;
    uint64_t cpu_total = 0u;
    size_t chosen = count;

    for (size_t i = 0u; i < count; ++i) {
        w[i].device_rows = 0u;
        cpu_total = zc_split_add(cpu_total, zc_split_mul(w[i].rows, w[i].group->cpu_row_ps));
    }
    if (s->device == NULL) {
        return;
    }
    for (size_t i = 0u; i < count && chosen == count; ++i) {
        ZcSplitGroup *g = w[i].group;
        uint64_t n = w[i].rows;
        uint64_t work = zc_split_mul(n, g->cpu_row_ps);
        if (work < min_ps) {
            continue;
        }
        if (g->known == 0u) {
            w[i].device_rows = 1u; /* costs one launch */
            chosen = i;
        } else if (g->known == 1u && g->launch_ps < work) {
            w[i].device_rows = n / 32u != 0u ? n / 32u : 1u;
            chosen = i;
        }
    }
    if (chosen == count) {
        uint64_t best_gain = 0u;
        uint64_t best_rows = 0u;
        for (size_t i = 0u; i < count; ++i) {
            ZcSplitGroup *g = w[i].group;
            uint64_t n = w[i].rows;
            uint64_t mine = zc_split_mul(n, g->cpu_row_ps);
            if (g->known != 2u || mine < min_ps) {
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
    /* A group left on the CPU for long is measured again. */
    for (size_t i = 0u; i < count; ++i) {
        ZcSplitGroup *g = w[i].group;
        if (g->known != 0u && i != chosen && zc_split_mul(w[i].rows, g->cpu_row_ps) >= min_ps &&
            ++g->idle_turns >= 256u) {
            g->known = 0u;
            g->idle_turns = 0u;
        }
    }
}

static inline void zc_split_run_cpu(const ZcSplit *s, ZcSplitWork *item, bool device_busy) {
    ZcSplitGroup *g = item->group;
    uint64_t first = item->device_rows;
    uint64_t count = item->rows - first;
    if (count == 0u) {
        return;
    }
    /* A group known to be tiny is not worth two clock reads every turn. A tiny
     * group never probes, so idle_turns is free to count these turns. */
    uint64_t min_ps = zc_split_mul(s->min_cpu_ns != 0u ? s->min_cpu_ns : UINT64_C(200000), 1000u);
    if (g->cpu_row_ps != 0u && zc_split_mul(item->rows, g->cpu_row_ps) < min_ps / 16u &&
        (++g->idle_turns & 63u) != 0u) {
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

/* A device that cannot take this kernel: stay away until the next probe. */
static inline void zc_split_give_up(ZcSplitGroup *g) {
    g->known = 2u;
    g->go_row_ps = UINT64_MAX / 4u;
    g->back_row_ps = 0u;
    g->idle_turns = 0u;
}

/* Wait for the submission sent at sent_ns, collect it and learn its costs.
 * false = the device failed and the rows are still to be done. */
static inline bool zc_split_finish_device(const ZcSplit *s, ZcSplitWork *item, uint64_t ticket,
                                          uint64_t sent_ns) {
    ZcSplitGroup *g = item->group;
    uint64_t k = item->device_rows;
    uint64_t transfer = 0u;
    uint64_t compute = 0u;
    bool waited = false;
    uint64_t ready_ns = zc_split_now(s);
    /* Polling separates the wait from the copy back. After a second, collect
     * is left to block or to report the failure. */
    while (!s->device->done(s->device->ctx, ticket)) {
        waited = true;
        ready_ns = zc_split_now(s);
        if (ready_ns - sent_ns > UINT64_C(1000000000)) {
            break;
        }
    }
    if (waited) {
        ready_ns = zc_split_now(s);
    }
    g->idle_turns = 0u;
    if (!s->device->collect(s->device->ctx, ticket, &transfer, &compute)) {
        zc_split_give_up(g);
        return false;
    }
    uint64_t back = zc_split_ps(ready_ns, zc_split_now(s));
    uint64_t go = zc_split_ps(sent_ns, ready_ns);
    if (g->known == 0u) {
        g->launch_ps = go;
        g->known = 1u;
        return true;
    }
    uint64_t rows_ps = go > g->launch_ps ? go - g->launch_ps : 0u;
    if (g->known == 1u) {
        g->go_row_ps = rows_ps / k != 0u ? rows_ps / k : 1u;
        g->back_row_ps = back / k;
        g->known = 2u;
        return true;
    }
    if (!waited) {
        /* It finished in time: try a little more of it next turn. */
        uint64_t lower = g->go_row_ps - g->go_row_ps / 16u;
        rows_ps = rows_ps / k < lower ? rows_ps : zc_split_mul(lower, k);
    }
    g->go_row_ps = zc_split_learn(g->go_row_ps, rows_ps / k);
    g->back_row_ps = zc_split_learn(g->back_row_ps, back / k);
    return true;
}

/* Run one wave of independent groups. */
static inline void zc_split_wave(const ZcSplit *s, ZcSplitWork *w, size_t count) {
    ZcSplitWork *item = NULL;
    uint64_t ticket = 0u;
    uint64_t sent_ns = 0u;

    zc_split_plan(s, w, count);
    /* Send first: the device starts while the CPU works. */
    for (size_t i = 0u; i < count; ++i) {
        if (w[i].device_rows != 0u) {
            sent_ns = zc_split_now(s);
            ticket = s->device->submit(s->device->ctx, w[i].group->device_group, 0u, w[i].device_rows);
            if (ticket == 0u) {
                zc_split_give_up(w[i].group);
                w[i].device_rows = 0u;
            } else {
                item = &w[i];
            }
        }
    }
    /* A probe is waited for before the CPU starts, so that it is timed right. */
    if (item != NULL && item->group->known < 2u) {
        if (!zc_split_finish_device(s, item, ticket, sent_ns)) {
            item->device_rows = 0u; /* the CPU loop below does every row */
        }
        item = NULL;
    }
    for (size_t i = 0u; i < count; ++i) {
        zc_split_run_cpu(s, &w[i], item != NULL);
    }
    if (item == NULL) {
        return;
    }
    if (!zc_split_finish_device(s, item, ticket, sent_ns)) {
        item->group->cpu(item->group->cpu_ctx, 0u, item->device_rows);
        item->device_rows = 0u;
        return;
    }
    /* Did it pay? */
    uint64_t took = zc_split_ps(sent_ns, zc_split_now(s));
    uint64_t alone = 0u;
    for (size_t i = 0u; i < count; ++i) {
        const ZcSplitGroup *g = w[i].group;
        uint64_t row = g->alone_row_ps != 0u ? g->alone_row_ps : g->cpu_row_ps;
        alone = zc_split_add(alone, zc_split_mul(w[i].rows, row));
    }
    if (took <= alone) {
        item->group->losses = 0u;
    } else if (++item->group->losses >= 8u) {
        item->group->losses = 0u;
        zc_split_give_up(item->group);
    }
}

#endif /* ZC_SPLIT_H */
