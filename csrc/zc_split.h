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
 * Measuring costs little when the device has try_submit and try_collect: on
 * the first call of a kernel the CPU runs every row, and the device redoes a
 * few of them beside it, into a buffer that is compared and thrown away. When
 * the copy back is cheap, the next calls let it redo the whole call that way, so
 * the verdict rests on a measured time and not on two small ones. For such a
 * whole-call trial the caller waits, until a quarter more than the CPU's own
 * time has passed: a device about as fast as the CPU, which helps a lot when
 * both run, is otherwise lost to a race. No call waits longer, and none waits
 * for a small trial: one still unfinished is given up, and measuring goes on at
 * a later call. A device whose bits differ is never used for that kernel again.
 * Without those two functions the device runs the probe rows for real, the CPU
 * idle. Either way two sizes are sent, each twice, and only the second send
 * counts: the first of a size is often much slower than the next ones.
 *
 * Both sides may disturb each other, which no linear model sees: speeds do not
 * simply add. So for a wave of one group the model only says what is worth
 * trying, and the clock decides. There are three ways (CPU, device, both). A
 * way worth a try gets two real calls; the fastest is kept until another beats
 * it clearly. A way that lost is tried again later, less and less often. When
 * both is the kept way, every 8th call moves the cut a little and keeps the move
 * only if the clock says it is faster. In a wave of several groups the model
 * decides, a split that keeps losing goes back to the CPU, and the costs are
 * measured again every 256 calls.
 *
 * Trials are paid for. What the calls with a trial took beyond the CPU's own
 * time may not pass eight calls plus an eighth of all the CPU time the kernel
 * has been worth so far; past that, no new trial starts until more calls have
 * gone by. Eight, because a device often pays once for its first large copy
 * back, several calls' worth: with one call of margin that single cost stopped
 * the trials of a device that wins. A trial that is faster than the CPU costs
 * nothing.
 *
 * Trials that keep not ending within their call write no cost down: the device
 * is measured again after 8 calls, then 16, up to 1024.
 *
 * Both sides start slowly after sitting idle. The first time the device is
 * tried alone, its first call may take four times the CPU's before the trial is
 * dropped; and after a call the device ran alone, the CPU's next four only
 * count if they are faster than what is known.
 *
 * A group too small to pay for a launch stays on the CPU. Integers only, no
 * allocation, and only the host clock: a real board reported 50 us for runs of
 * milliseconds.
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

/* The second device. One instance serves all groups. One submission at a time. */
typedef struct ZcDevice {
    void *ctx;
    /* Start rows [first, first + count) without waiting. 0 = refused. */
    uint64_t (*submit)(void *ctx, uint32_t group, uint64_t first, uint64_t count);
    /* Non-blocking, for either kind of submission. */
    bool (*done)(void *ctx, uint64_t ticket);
    /* Block, write the results in place. false = failed; the CPU then redoes
     * these rows, so nothing the kernel reads may be left half written. The
     * two times are for the caller's own logs, the split does not use them. */
    bool (*collect)(void *ctx, uint64_t ticket, uint64_t *transfer_ns, uint64_t *compute_ns);
    /* Optional pair. try_submit reads its inputs before returning (the CPU then
     * writes the same rows) and never writes the caller's arrays. try_collect
     * brings the result back aside, at the cost of a real copy back, and says
     * whether it matches what the CPU wrote. try_collect never waits: on an
     * unfinished trial it gives the trial up and returns false, and try_submit
     * may then refuse until the device is free. */
    uint64_t (*try_submit)(void *ctx, uint32_t group, uint64_t first, uint64_t count);
    bool (*try_collect)(void *ctx, uint64_t ticket, bool *same);
    /* Optional: when the device was first seen to have finished, on the clock of
     * ZcSplit.now_ns, or 0 if not known. With it the CPU runs a few large
     * blocks during a trial; without it, many small ones to catch the end. */
    uint64_t (*ready_ns)(void *ctx, uint64_t ticket);
    /* A submission (not a trial) has its results copied back while the device
     * computes, so the two times of a whole call do not add. */
    bool overlaps;
} ZcDevice;

typedef void (*ZcSplitRows)(void *ctx, uint64_t first, uint64_t count);

enum { ZC_SPLIT_CPU = 0, ZC_SPLIT_DEVICE = 1, ZC_SPLIT_BOTH = 2 };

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
    uint64_t way_row_ps[3]; /* whole call done that way, per row; 0 = not timed */
    /* state */
    uint64_t sample_rows;  /* the warm small run, kept while measuring */
    uint64_t sample_go_ps;
    uint64_t sample_back_ps;
    uint64_t warm_rows; /* largest submission so far */
    uint64_t seen_rows;  /* over all calls */
    uint64_t trial_rows; /* over the calls that carried a trial ... */
    uint64_t trial_ps;   /* ... and the time they took */
    uint32_t turns;     /* calls since the costs were measured */
    uint32_t retry_at;  /* turn at which a losing way is tried again */
    uint32_t retry_gap;
    uint32_t hold;      /* calls before the device is measured again */
    uint32_t hold_gap;  /* the last such wait */
    uint32_t share;     /* device rows per 1024 when both run */
    uint8_t known;      /* the device costs above are measured */
    uint8_t way;        /* the way being kept */
    uint8_t trial;      /* the way on trial */
    uint8_t trial_left; /* calls it still gets */
    uint8_t retries;    /* which way to try again next */
    uint8_t losses;     /* split waves in a row slower than the CPU alone */
    uint8_t banned;     /* the device computed different bits */
    uint8_t step;       /* which trial comes next */
    uint8_t attempts;   /* calls that sent a trial */
    uint8_t too_long;   /* whole-call trials that did not end in the call */
    uint8_t probing;    /* this call is one of the trial's */
    uint8_t spared;     /* the trial got back its cold call */
    uint8_t stretch;    /* calls added to a trial that kept getting faster */
    uint8_t waking;     /* CPU calls still slow from sitting idle while the device ran */
} ZcSplitGroup;

typedef struct ZcSplitWork {
    ZcSplitGroup *group;
    uint64_t rows;
    uint64_t device_rows; /* out: rows the device ran for real in the last step */
    uint64_t first;       /* first row */
    uint64_t lo, hi;      /* set by the library: the rows left to place */
} ZcSplitWork;

typedef struct ZcSplit {
    const ZcDevice *device;  /* NULL = CPU only */
    uint64_t (*now_ns)(void *ctx); /* NULL = the system clock */
    void *clock_ctx;
    uint64_t min_cpu_ns;      /* below this a group never probes the device; 0 = 200 us */
    uint32_t margin_permille; /* required gain to change way; 0 = 50 */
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

/* May a call of n rows start one more trial? */
static inline bool zc_split_affords(const ZcSplitGroup *g, uint64_t n) {
    uint64_t row = g->alone_row_ps != 0u ? g->alone_row_ps : g->cpu_row_ps;
    uint64_t rows = zc_split_add(zc_split_add(g->trial_rows, zc_split_mul(n, 8u)), g->seen_rows / 8u);
    return g->trial_ps <= zc_split_mul(row, rows);
}

static inline void zc_split_charge(ZcSplitGroup *g, uint64_t n, uint64_t ps) {
    g->trial_rows = zc_split_add(g->trial_rows, n);
    g->trial_ps = zc_split_add(g->trial_ps, ps);
}

static inline uint64_t zc_split_min_ps(const ZcSplit *s) {
    return zc_split_mul(s->min_cpu_ns != 0u ? s->min_cpu_ns : UINT64_C(200000), 1000u);
}

static inline uint32_t zc_split_margin(const ZcSplit *s) {
    return s->margin_permille != 0u ? s->margin_permille : 50u;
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

/* Best number of device rows by the model; 0 unless it clearly pays. */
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

/* Device times are stale; the CPU's own stays. */
static inline void zc_split_forget(ZcSplitGroup *g) {
    g->way_row_ps[ZC_SPLIT_DEVICE] = 0u;
    g->way_row_ps[ZC_SPLIT_BOTH] = 0u;
    g->share = 0u;
    g->way = ZC_SPLIT_CPU;
    g->trial_left = 0u;
}

/* A device that cannot take this kernel: stay away until it is tried again. */
static inline void zc_split_give_up(ZcSplitGroup *g) {
    g->known = 1u;
    g->launch_ps = 0u;
    g->go_row_ps = UINT64_MAX / 4u;
    g->back_row_ps = 0u;
    g->way_row_ps[ZC_SPLIT_DEVICE] = 0u;
    g->way_row_ps[ZC_SPLIT_BOTH] = 0u;
    g->way = ZC_SPLIT_CPU;
    g->trial_left = 0u;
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

static inline bool zc_split_can_measure(const ZcSplit *s, const ZcSplitGroup *g, uint64_t n) {
    uint64_t align = s->align != 0u ? s->align : 256u;
    return s->device != NULL && g->banned == 0u && n / 64u >= align &&
           (g->cpu_row_ps == 0u || zc_split_mul(n, g->cpu_row_ps) >= zc_split_min_ps(s));
}

/* Launch and per-row costs from the warm run of each size. */
static inline void zc_split_fit(ZcSplitGroup *g, uint64_t a, uint64_t b, uint64_t go_a, uint64_t go_b,
                                uint64_t back_b) {
    uint64_t row = go_b > go_a ? (go_b - go_a) / (b - a) : go_b / b;
    uint64_t of_a = zc_split_mul(a, row);
    g->go_row_ps = row != 0u ? row : 1u;
    g->launch_ps = go_a > of_a ? go_a - of_a : 0u;
    g->back_row_ps = back_b / b;
    g->known = 1u;
}

/* The device wins the whole call by more than twice, by the model. */
static inline bool zc_split_broad(const ZcSplitGroup *g, uint64_t n, uint64_t cpu_row_ps) {
    uint64_t dev = zc_split_add(g->launch_ps, zc_split_mul(n, zc_split_add(g->go_row_ps, g->back_row_ps)));
    return zc_split_mul(dev, 2u) < zc_split_mul(n, cpu_row_ps);
}

/* Measure beside the CPU: it runs every row of the call, and the device redoes
 * some of them on the side, at most a thirty-second of them per call or one
 * larger run: a small run twice, then twice the whole call if
 * copying it back costs under an eighth of computing it, else a sixteenth of it.
 * A whole call that does not end in time twice also falls back to a sixteenth.
 * One large run that already predicts the device twice as fast ends it there.
 * Nothing the device computes is kept, and nothing is waited for. */
static inline void zc_split_measure_beside(const ZcSplit *s, ZcSplitWork *w) {
    ZcSplitGroup *g = w->group;
    uint64_t align = s->align != 0u ? s->align : 256u;
    uint64_t n = w->hi - w->lo;
    uint64_t step = n / 256u / align * align;
    uint64_t a = n / 64u / align * align;
    uint64_t cpu_ps = 0u;
    uint64_t pos = w->lo;
    uint64_t start = 0u; /* first row of the trial in flight */
    uint64_t end = 0u;
    uint64_t ticket = 0u;
    uint64_t sent_ns = 0u;
    uint64_t tried = 0u; /* rows given to the device in this call */
    bool sent = false;
    bool stop = false;
    uint64_t began_ns = zc_split_now(s);

    step = step != 0u ? step : align;
    while (pos < w->hi) {
        uint64_t size = a;
        if (g->step >= 2u) {
            uint64_t per = g->cpu_row_ps != 0u || pos == w->lo ? g->cpu_row_ps : cpu_ps / (pos - w->lo);
            bool cheap = zc_split_mul(g->sample_back_ps / g->sample_rows, 8u) <= per;
            size = (cheap && g->too_long < 2u ? n : n / 16u) / align * align;
        }
        if (ticket == 0u && !stop && g->step < 4u && w->hi - pos >= size &&
            (tried == 0u || tried + size <= n / 32u)) {
            sent_ns = zc_split_now(s);
            ticket = s->device->try_submit(s->device->ctx, g->device_group, pos, size);
            start = pos;
            end = pos + size;
            stop = ticket == 0u; /* busy or unable: try on a later call */
            sent = sent || ticket != 0u;
            tried += ticket != 0u ? size : 0u;
        }
        /* No trial: all the rest at once. With one: its rows first, then blocks
         * that double, or small steps if only polling can time it. */
        uint64_t count = w->hi - pos;
        if (ticket != 0u) {
            uint64_t block = step;
            if (s->device->ready_ns != NULL) {
                block = pos == start ? end - start : pos - start;
            }
            count = block < count ? block : count;
        }
        uint64_t t0 = zc_split_now(s);
        g->cpu(g->cpu_ctx, pos, count);
        cpu_ps = zc_split_add(cpu_ps, zc_split_ps(t0, zc_split_now(s)));
        pos += count;
        if (ticket != 0u && pos >= w->hi && end - start > n / 2u) {
            uint64_t limit = zc_split_add(sent_ns, cpu_ps / 800u); /* 1.25 times the CPU, in ns */
            while (!s->device->done(s->device->ctx, ticket) && zc_split_now(s) < limit) {
            }
        }
        if (ticket == 0u || !s->device->done(s->device->ctx, ticket) || pos < end) {
            continue; /* compare only once the CPU has written the rows */
        }
        uint64_t ready_ns = s->device->ready_ns != NULL ? s->device->ready_ns(s->device->ctx, ticket) : 0u;
        bool same = false;
        uint64_t from_ns = zc_split_now(s);
        bool ok = s->device->try_collect(s->device->ctx, ticket, &same);
        uint64_t back = zc_split_ps(from_ns, zc_split_now(s));
        uint64_t go = zc_split_ps(sent_ns, ready_ns != 0u ? ready_ns : from_ns);
        ticket = 0u;
        if (!ok || !same) {
            if (ok) {
                g->banned = 1u;
            }
            zc_split_give_up(g);
            stop = true;
            continue;
        }
        ++g->step;
        if (g->step == 2u) {
            g->sample_rows = a;
            g->sample_go_ps = go;
            g->sample_back_ps = back;
            if (back / a > zc_split_mul(cpu_ps / (pos - w->lo), 2u)) {
                /* The copy back alone is twice the CPU: spare the larger runs,
                 * whose copies would be paid on this thread. */
                zc_split_forget(g);
                g->go_row_ps = go / a != 0u ? go / a : 1u;
                g->launch_ps = 0u;
                g->back_row_ps = back / a;
                g->known = 1u;
                stop = true;
            }
        } else if (g->step >= 3u) {
            zc_split_forget(g);
            zc_split_fit(g, g->sample_rows, end - start, g->sample_go_ps, go, back);
            uint64_t per = g->cpu_row_ps != 0u ? g->cpu_row_ps : cpu_ps / (pos - w->lo);
            /* A cold run only overstates, so a broad win needs no second one. */
            if (g->step == 3u && !zc_split_broad(g, n, per)) {
                g->known = 0u;
            } else {
                stop = true;
            }
        }
    }
    if (ticket != 0u) { /* unfinished: given up, not a fault of its bits */
        bool same = true;
        if (end - start > n / 2u && g->too_long < 2u) {
            ++g->too_long; /* slower than the CPU alone; a split may still win */
        }
        if (s->device->try_collect(s->device->ctx, ticket, &same) && !same) {
            g->banned = 1u;
            zc_split_give_up(g);
        }
    }
    if (sent && g->known == 0u && ++g->attempts >= 8u) {
        /* Its runs do not end within a call, which a device still waking up
         * does too: nothing is concluded, no cost is written, and it is
         * measured again later, less and less often. */
        g->hold_gap = g->hold_gap == 0u ? 8u : g->hold_gap < 1024u ? g->hold_gap * 2u : 1024u;
        g->hold = g->hold_gap;
        g->attempts = 0u;
        g->step = 0u;
        g->too_long = 0u;
    }
    if (g->known != 0u) {
        g->step = 0u;
        g->attempts = 0u;
    }
    uint64_t row = cpu_ps / n != 0u ? cpu_ps / n : 1u;
    g->cpu_row_ps = zc_split_learn(g->cpu_row_ps, row);
    if (g->alone_row_ps == 0u) {
        g->alone_row_ps = row; /* a guess until a call runs without the device */
    }
    if (sent) {
        zc_split_charge(g, n, zc_split_ps(began_ns, zc_split_now(s)));
    }
    w->lo = w->hi;
}

/* A device run timed on its own, the CPU idle. */
static inline bool zc_split_probe(const ZcSplit *s, ZcSplitGroup *g, uint64_t first, uint64_t count,
                                  uint64_t *go, uint64_t *back) {
    bool waited;
    uint64_t sent_ns = zc_split_now(s);
    uint64_t ticket = s->device->submit(s->device->ctx, g->device_group, first, count);
    if (ticket == 0u) {
        return false; /* busy or unable: measure on a later call */
    }
    return zc_split_trip(s, g, ticket, sent_ns, go, back, &waited);
}

/* Measure on rows the device really does: w->lo and w->hi shrink. */
static inline void zc_split_measure_real(const ZcSplit *s, ZcSplitWork *w) {
    ZcSplitGroup *g = w->group;
    uint64_t align = s->align != 0u ? s->align : 256u;
    uint64_t n = w->hi - w->lo;
    uint64_t a = n / 128u / align * align;
    if (a == 0u) {
        a = align;
    }
    uint64_t t0 = zc_split_now(s);
    g->cpu(g->cpu_ctx, w->hi - a, a);
    uint64_t cpu = zc_split_ps(t0, zc_split_now(s)) / a;
    w->hi -= a;
    g->cpu_row_ps = g->alone_row_ps = cpu != 0u ? cpu : 1u;
    if (zc_split_mul(n, g->cpu_row_ps) < zc_split_min_ps(s)) {
        return;
    }
    uint64_t sizes[4];
    uint64_t go[4];
    uint64_t back[4];
    sizes[0] = sizes[1] = a;
    sizes[2] = sizes[3] = 4u * a;
    for (int i = 0; i < 4; ++i) {
        if (!zc_split_probe(s, g, w->lo, sizes[i], &go[i], &back[i])) {
            return;
        }
        w->lo += sizes[i];
    }
    zc_split_forget(g);
    zc_split_fit(g, a, 4u * a, go[1], go[3], back[3]);
}

static inline void zc_split_measure(const ZcSplit *s, ZcSplitWork *w) {
    ZcSplitGroup *g = w->group;
    uint64_t n = w->hi - w->lo;
    if (g->known != 0u || !zc_split_can_measure(s, g, n) || !zc_split_affords(g, n)) {
        return;
    }
    if (g->hold != 0u) {
        --g->hold;
        return;
    }
    if (s->device->try_submit != NULL && s->device->try_collect != NULL) {
        zc_split_measure_beside(s, w);
    } else {
        zc_split_measure_real(s, w);
    }
}

/* Device rows of every group of a wave of several groups. The device takes one
 * submission at a time, so at most one group gets rows: the one whose finish
 * time improves the most. */
static inline void zc_split_plan(const ZcSplit *s, ZcSplitWork *w, size_t count) {
    uint64_t min_ps = zc_split_min_ps(s);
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
        uint64_t k = zc_split_cut(g, n, others, 0u, zc_split_margin(s));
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

/* One group alone in its wave. Returns the way of this call and sets
 * device_rows. The model says what is worth a try, the clock what is kept. */
static inline int zc_split_choose(const ZcSplit *s, ZcSplitWork *w) {
    ZcSplitGroup *g = w->group;
    uint64_t n = w->hi - w->lo;
    uint32_t margin = zc_split_margin(s);
    w->device_rows = 0u;
    if (g->known == 0u || n == 0u || zc_split_mul(n, g->cpu_row_ps) < zc_split_min_ps(s)) {
        return ZC_SPLIT_CPU;
    }
    uint64_t cut = zc_split_cut(g, n, 0u, 0u, margin);
    uint64_t share = cut != 0u && cut < n ? zc_split_mul(cut, 1024u) / n : 0u;

    /* The best timed way, keeping the current one unless clearly beaten. */
    int best = -1;
    uint64_t best_t = UINT64_MAX;
    if (g->way_row_ps[g->way] != 0u) {
        best = g->way;
        best_t = zc_split_mul(n, g->way_row_ps[best]);
    }
    for (int m = 0; m < 3; ++m) {
        uint64_t t = zc_split_mul(n, g->way_row_ps[m]);
        if (g->way_row_ps[m] != 0u && zc_split_add(t, zc_split_mul(t / 1000u, margin)) < best_t) {
            best = m;
            best_t = t;
        }
    }
    if (best >= 0) {
        g->way = (uint8_t)best;
    }

    /* Is another way worth a try now? */
    if (g->retry_gap == 0u) {
        g->retry_gap = 64u;
        g->retry_at = g->turns + 64u;
    }
    if (g->trial_left == 0u) {
        uint64_t guess[3];
        guess[ZC_SPLIT_CPU] = zc_split_mul(n, g->alone_row_ps);
        /* A trial times the two apart; where they overlap, the shorter one
         * all but hides behind the longer. */
        uint64_t go = g->go_row_ps, back = g->back_row_ps;
        uint64_t both_ways = zc_split_add(go, back);
        if (s->device->overlaps) {
            uint64_t longer = go > back ? go : back;
            both_ways = zc_split_add(longer, (go > back ? back : go) / 16u);
        }
        guess[ZC_SPLIT_DEVICE] = zc_split_add(g->launch_ps, zc_split_mul(n, both_ways));
        guess[ZC_SPLIT_BOTH] = share != 0u ? zc_split_finish(g, n, cut, 0u, 0u) : UINT64_MAX;
        if (best < 0 && zc_split_broad(g, n, g->alone_row_ps)) {
            /* Too clear to time the CPU first: take the time just measured. */
            g->way_row_ps[ZC_SPLIT_CPU] = g->alone_row_ps;
            best = ZC_SPLIT_CPU;
            best_t = guess[ZC_SPLIT_CPU];
        }
        /* Giving up a CPU that works asks for a clear win from both. */
        uint64_t needed = best == ZC_SPLIT_CPU ? best_t - best_t / 5u : best_t - zc_split_mul(best_t / 1000u, margin);
        int trial = -1;
        if (best < 0) {
            trial = ZC_SPLIT_CPU;
        } else if (!zc_split_affords(g, n)) {
            /* the trials so far cost enough for now */
        } else if (best != ZC_SPLIT_DEVICE && g->way_row_ps[ZC_SPLIT_DEVICE] == 0u &&
                   guess[ZC_SPLIT_DEVICE] <= zc_split_add(best_t, g->retry_gap <= 64u ? best_t : best_t / 2u)) {
            /* The guess is on the dark side: trials run beside the CPU, on a
             * device that may have been idle. So a first try allows twice. */
            trial = ZC_SPLIT_DEVICE;
        } else if (best != ZC_SPLIT_BOTH && g->way_row_ps[ZC_SPLIT_BOTH] == 0u && guess[ZC_SPLIT_BOTH] < needed) {
            trial = ZC_SPLIT_BOTH;
        } else if (g->turns >= g->retry_at) {
            /* Try a loser again, less and less often. */
            int m = (best + 1 + (int)(g->retries++ % 2u)) % 3;
            g->retry_gap = g->retry_gap < 1024u ? g->retry_gap * 2u : 1024u;
            g->retry_at = g->turns + g->retry_gap;
            if (best == ZC_SPLIT_CPU && s->device->try_submit != NULL && s->device->try_collect != NULL) {
                if (g->banned == 0u) {
                    g->known = 0u; /* measure again, for free, on the next call */
                }
            } else if (guess[m] <= zc_split_add(best_t, best_t)) {
                trial = m;
            }
        }
        if (trial >= 0) {
            g->trial = (uint8_t)trial;
            g->trial_left = 2u;
            g->spared = 0u;
            g->stretch = 0u;
            g->way_row_ps[trial] = 0u;
        }
    }
    int way = g->way;
    g->probing = g->trial_left != 0u;
    if (g->trial_left != 0u) {
        --g->trial_left;
        way = g->trial;
    }

    if (way == ZC_SPLIT_DEVICE) {
        w->device_rows = n;
    } else if (way == ZC_SPLIT_BOTH) {
        /* Keep the share that was timed; a new one comes from the model. */
        uint64_t use = g->share != 0u && way == g->way ? g->share : share != 0u ? share : g->share;
        if (way == g->way && g->share != 0u && g->turns % 8u == 7u) {
            uint64_t moved = (g->turns / 8u) % 2u == 0u ? use + 32u : use - (use > 32u ? 32u : 0u);
            use = moved < 1024u ? moved : use;
        }
        w->device_rows = zc_split_mul(n, use) / 1024u;
        if (w->device_rows == 0u) {
            return ZC_SPLIT_CPU;
        }
    }
    return way;
}

/* A call on trial: keep its best time. A device left idle starts slowly, so the
 * trial goes on while each call is clearly faster than the one before, and ends
 * at once when the first is hopeless. */
static inline void zc_split_tried(const ZcSplit *s, ZcSplitGroup *g, int way, uint64_t row, uint32_t share) {
    uint64_t prev = g->way_row_ps[way];
    uint64_t kept = way != g->way ? g->way_row_ps[g->way] : 0u;
    if (prev == 0u || row < prev) {
        g->way_row_ps[way] = row;
        g->share = way == ZC_SPLIT_BOTH ? share : g->share;
    }
    if (prev == 0u) {
        /* A card at rest runs its first call at a third of its speed (an i7
         * with an Arc A380: 15 ms instead of 4.7): the first time the device is
         * tried alone, one slow call says little. */
        uint64_t hopeless = way == ZC_SPLIT_DEVICE && g->retries == 0u ? zc_split_mul(kept, 4u)
                                                                        : zc_split_add(kept, kept / 4u * 3u);
        if (kept != 0u && row > hopeless) {
            g->trial_left = 0u;
        }
    } else if (kept != 0u && row >= kept && row < prev - zc_split_mul(prev / 1000u, zc_split_margin(s)) &&
               g->stretch < 3u) {
        ++g->stretch;
        ++g->trial_left;
    }
}

/* Record what a call done `way` took. */
static inline void zc_split_timed(const ZcSplit *s, ZcSplitGroup *g, int way, uint64_t n,
                                  uint64_t rows_to_device, uint64_t ps) {
    uint64_t row = ps / n != 0u ? ps / n : 1u;
    uint64_t *t = &g->way_row_ps[way];
    if (g->probing != 0u) {
        zc_split_tried(s, g, way, row, (uint32_t)((zc_split_mul(rows_to_device, 1024u) + n / 2u) / n));
        return;
    }
    if (way != ZC_SPLIT_BOTH) {
        /* A CPU that has just sat idle starts slowly too (26, 18, 11, 8 ms for
         * calls of 6): then only a faster call counts. */
        if (way != ZC_SPLIT_CPU || g->waking == 0u || *t == 0u || row < *t) {
            *t = zc_split_learn(*t, row);
        }
        return;
    }
    uint32_t share = (uint32_t)((zc_split_mul(rows_to_device, 1024u) + n / 2u) / n);
    if (way == g->way && share != g->share && *t != 0u) {
        /* A moved cut is taken up only with a better time. */
        if (row < *t - *t / 128u) {
            *t = row;
            g->share = share;
        }
        return;
    }
    *t = zc_split_learn(*t, row);
    g->share = share;
}

static inline void zc_split_run_cpu(const ZcSplit *s, ZcSplitWork *item, bool device_busy) {
    ZcSplitGroup *g = item->group;
    uint64_t first = item->lo + item->device_rows;
    uint64_t count = item->hi - first;
    if (first >= item->hi) {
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
    uint64_t sample = zc_split_ps(t0, zc_split_now(s)) / count;
    if (g->waking != 0u && sample > g->cpu_row_ps) {
        return;
    }
    g->cpu_row_ps = zc_split_learn(g->cpu_row_ps, sample);
    if (!device_busy) {
        g->alone_row_ps = zc_split_learn(g->alone_row_ps, sample);
    }
}

/* Run one wave of independent groups. */
static inline void zc_split_wave(const ZcSplit *s, ZcSplitWork *w, size_t count) {
    ZcSplitWork *item = NULL;
    uint64_t ticket = 0u;
    uint64_t sent_ns = 0u;
    bool cold = false;

    for (size_t i = 0u; i < count; ++i) {
        w[i].lo = w[i].first;
        w[i].hi = w[i].first + w[i].rows;
        w[i].device_rows = 0u;
        zc_split_measure(s, &w[i]);
        w[i].group->seen_rows = zc_split_add(w[i].group->seen_rows, w[i].rows);
    }
    bool timed = count == 1u && w[0].group->known != 0u && w[0].hi > w[0].lo;
    uint64_t start_ns = timed ? zc_split_now(s) : 0u;
    int way = ZC_SPLIT_CPU;
    if (s->device != NULL) {
        if (count == 1u) {
            way = zc_split_choose(s, &w[0]);
        } else {
            zc_split_plan(s, w, count);
        }
    }
    /* Send first: the device starts while the CPU works. */
    for (size_t i = 0u; i < count; ++i) {
        if (w[i].device_rows != 0u) {
            ZcSplitGroup *g = w[i].group;
            cold = w[i].device_rows > g->warm_rows + g->warm_rows / 8u;
            sent_ns = zc_split_now(s);
            ticket = s->device->submit(s->device->ctx, g->device_group, w[i].lo, w[i].device_rows);
            if (ticket == 0u) {
                w[i].device_rows = 0u; /* busy or unable this time */
            } else {
                item = &w[i];
                if (cold) {
                    g->warm_rows = w[i].device_rows;
                }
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
        if (!cold) {
            uint64_t rows_ps = go > g->launch_ps ? go - g->launch_ps : 0u;
            if (!waited && count > 1u) {
                /* It finished in time: try a little more of it next time. */
                uint64_t lower = g->go_row_ps - g->go_row_ps / 16u;
                rows_ps = rows_ps / k < lower ? rows_ps : zc_split_mul(lower, k);
            }
            if (waited || count > 1u) {
                g->go_row_ps = zc_split_learn(g->go_row_ps, rows_ps / k);
            }
            g->back_row_ps = zc_split_learn(g->back_row_ps, back / k);
        }
    }
    if (count == 1u) {
        ZcSplitGroup *g = w[0].group;
        if (timed && g->probing != 0u) {
            zc_split_charge(g, w[0].hi - w[0].lo, zc_split_ps(start_ns, zc_split_now(s)));
        }
        /* What did this way cost? The first send of a size does not count, and
         * neither does a call the device refused. */
        if (timed && !cold && (way == ZC_SPLIT_CPU || item != NULL)) {
            zc_split_timed(s, g, way, w[0].hi - w[0].lo, w[0].device_rows,
                           zc_split_ps(start_ns, zc_split_now(s)));
        }
        if (way == ZC_SPLIT_DEVICE && item != NULL) {
            g->waking = 4u;
        } else if (g->waking != 0u) {
            --g->waking;
        }
        if (cold && g->probing != 0u && g->spared == 0u) {
            g->spared = 1u; /* the trial is owed a call that counts */
            ++g->trial_left;
        }
        if (timed && g->known != 0u) {
            ++g->turns;
        }
        return;
    }
    if (item != NULL) {
        uint64_t took = zc_split_ps(sent_ns, zc_split_now(s));
        uint64_t alone = 0u;
        for (size_t i = 0u; i < count; ++i) {
            const ZcSplitGroup *g = w[i].group;
            uint64_t row = g->alone_row_ps != 0u ? g->alone_row_ps : g->cpu_row_ps;
            alone = zc_split_add(alone, zc_split_mul(w[i].hi - w[i].lo, row));
        }
        if (cold || took <= alone) {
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
