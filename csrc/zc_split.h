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
 * That model is used for a wave of several groups only. A group alone in its
 * wave, the common case, is judged by the time its whole calls take: a few
 * small probes did not say what a whole call costs on a device that had rested.
 *
 *   1. Calls on the CPU: two, then as many as the budget asks. Steps 2 and 3
 *      run on calls in a row and start only once what they may lose, two CPU
 *      calls to begin with, is under 3 % of the CPU time the loop has done. A
 *      series that costs twice that stops, and the next one asks for twice as
 *      much. So a loop called some tens of times never tries the device,
 *      unless it has much work per byte (heavy): its first series asks for a
 *      quarter of a call, may lose two, and once checked goes on to the share
 *      of both even past that.
 *   2. Four checks: while the CPU computes a whole call, the device redoes a
 *      quarter of its rows, into a buffer that is compared and thrown away,
 *      another quarter each time. Only when it has run them all are its results
 *      used. A device whose bits differ is never used for that kernel again.
 *      After its own rows the caller waits for a check twice the CPU's time at
 *      most, and not at all for the first of a series, which wakes a device
 *      that has rested. One late check is tried again at the next call; two in
 *      a row put the next ones off, longer each time. If the last quarter is
 *      still running well after the CPU has done every row, the device alone
 *      is not tried.
 *   3. The device runs whole calls alone, then with the CPU (each side's share
 *      from the two times, an eighth if the device alone was half as slow
 *      again). The calls of a trial follow each other, five at
 *      most, and the last one counts: a device left idle starts slowly (an i7's
 *      card: 15.4 ms then 4.7), so does a CPU after it (26, 18, 11, 8, 6 ms).
 *      The trial ends when a call stops being faster, and the device alone when
 *      its second call is still slower than the kept way. A run of the device
 *      alone that takes as long as the CPU is raced by the caller's device, so
 *      it costs one CPU call more at worst, and the CPU's cores do not rest.
 *   4. The fastest way is kept until another beats it clearly. Its time follows
 *      the calls, but one or two slow ones are ignored. When both is the kept
 *      way, every 8th call moves the cut towards the side that ended first and
 *      keeps the move only if the clock says it is faster.
 *
 *   5. A device in use is checked again now and then, on the next quarter of
 *      the rows, in a call where the CPU runs every row: once the calls
 *      since the last check are a hundred times what a check costs, so under
 *      1 % of the time. A difference found then bans the device; what it
 *      returned since the check before is not taken back.
 *
 * So a loop called three times or fewer never leaves the CPU, unless
 * long_cpu_ns is set: then one of the first three calls that is that long on the
 * CPU takes the device in at once, after a check of a 64th of the rows in each
 * quarter, and the two share the rest, the CPU from the front and the device
 * from the back. A way that lost
 * is tried again later, less and less often, and only while what the trials
 * took beyond the kept way is under a twentieth of all the calls.
 *
 * Without try_submit and try_collect, step 2 is skipped. In a wave of several
 * groups the model decides. It measures probe rows (beside the CPU when it can,
 * with limits of eight CPU calls plus an eighth of the work done so far; two
 * sizes, each twice, only the second send counting), a split that keeps losing
 * goes back to the CPU, and the costs are measured again every 256 calls.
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
 *
 * What the checks of a group alone guarantee, and what not: they compare the
 * device with the CPU on the rows they ran, with the inputs of those calls. Rows
 * are counted as shares of a call, so a later, longer call has rows never run.
 * Later inputs are compared only by the later checks, a quarter of the rows at
 * a time: a device that goes wrong on some inputs can go unseen for long, or for
 * good. With long_cpu_ns set, a long call among the first three uses the device
 * after a check of a sixteenth of its rows: a device wrong only elsewhere
 * returns wrong bits there. Waves of several groups check their probe rows only.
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
    /* Optional: how long the next submit may take before the device races it
     * with the CPU; without it the device has its own rule. */
    void (*patience)(void *ctx, uint64_t ns);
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
    uint8_t retries;    /* which way to try again next */
    uint8_t losses;     /* split waves in a row slower than the CPU alone */
    uint8_t banned;     /* the device computed different bits */
    uint8_t step;       /* which trial comes next */
    uint8_t attempts;   /* calls that sent a trial */
    uint8_t too_long;   /* whole-call trials that did not end in the call */
    uint8_t waking;     /* CPU calls still slow from sitting idle while the device ran */
    /* A group alone in its wave, judged by whole calls (way_row_ps above). */
    uint64_t done_ps;  /* what all its calls are worth on the CPU alone */
    int64_t lost_ps;   /* what they took beyond that: trials, checks and a CPU
                        * waking, less what the device saved */
    int64_t open_lost; /* lost_ps when the trials under way started */
    uint32_t need;     /* what such a series may lose, in thousandths of a CPU call; 0 = the first one */
    uint8_t open;      /* a series of checks and trials is under way: 1 = begun, 2 = device woken */
    uint8_t cpu_calls; /* CPU calls timed, up to 2 */
    uint8_t calls;     /* calls looked at for their length, up to 3 */
    uint16_t checked;  /* sixteenths of each quarter of the rows where the device's bits matched */
    uint8_t rechecks;  /* checks since all rows matched, which pick the next rows */
    uint8_t late;      /* checks in a row not done in time, the wakes apart */
    uint8_t dev_last;  /* the last call of both ended on the device */
    uint64_t since_ps; /* calls using the device since the last check */
    uint64_t check_ps; /* what that check took beyond the kept way */
    uint8_t tried;     /* ways that have had their trial, as bits */
    uint8_t in_trial;  /* calls the trial under way has had */
    uint8_t bad;       /* calls in a row clearly slower than the time kept ... */
    uint64_t bad_row;  /* ... and the best of them */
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
    /* A first call this long on the CPU takes the device in at once, after a
     * check of only a sixteenth of its rows: wrong rows elsewhere go unseen.
     * 0 = never. */
    uint64_t long_cpu_ns;
    uint32_t budget_permille; /* what trials may lose of the CPU time done; 0 = 30 */
    /* Many inner-loop turns per byte moved: the first series comes as soon as the
     * budget can pay for a quarter of a call. It does not choose the way. */
    bool heavy;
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

/* A kept time follows the calls, but one or two slow ones say nothing: three
 * in a row clearly slower replace it with the best of them. */
static inline void zc_split_follow(ZcSplitGroup *g, uint64_t *t, uint64_t row) {
    if (*t == 0u || row <= *t + *t / 8u) {
        *t = zc_split_learn(*t, row);
        g->bad = 0u;
        return;
    }
    g->bad_row = g->bad == 0u || row < g->bad_row ? row : g->bad_row;
    if (++g->bad >= 3u) {
        *t = g->bad_row;
        g->bad = 0u;
    }
}

/* Record what a call done `way` took. */
static inline void zc_split_timed(const ZcSplit *s, ZcSplitGroup *g, int way, uint64_t n,
                                  uint64_t rows_to_device, uint64_t ps) {
    uint64_t row = ps / n != 0u ? ps / n : 1u;
    uint64_t *t = &g->way_row_ps[way];
    (void)s;
    if (way != ZC_SPLIT_BOTH) {
        /* A CPU that has just sat idle starts slowly too (26, 18, 11, 8 ms for
         * calls of 6): then only a faster call counts. */
        if (way != ZC_SPLIT_CPU || g->waking == 0u || *t == 0u || row < *t) {
            zc_split_follow(g, t, row);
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
    zc_split_follow(g, t, row);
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

/* Nothing is concluded from a trial that did not end: try again after 8 calls,
 * then 16, up to 1024. */
static inline void zc_split_later(ZcSplitGroup *g) {
    g->hold_gap = g->hold_gap == 0u ? 8u : g->hold_gap < 1024u ? g->hold_gap * 2u : 1024u;
    g->hold = g->hold_gap;
}

/* One call done in `ps` that the CPU alone does in `ref`. */
static inline void zc_split_account(ZcSplitGroup *g, uint64_t ref, uint64_t ps) {
    g->done_ps = zc_split_add(g->done_ps, ref);
    g->lost_ps += (int64_t)ps - (int64_t)ref;
}

/* Trials never lose more than a share of the CPU time done in the loop: can a
 * series expected to lose what the last ones did start? */
/* What the series under way, or the next one, may lose. */
static inline uint32_t zc_split_need(const ZcSplit *s, const ZcSplitGroup *g) {
    return g->need != 0u ? g->need : s->heavy ? 250u : 2000u;
}

static inline bool zc_split_can_pay(const ZcSplit *s, const ZcSplitGroup *g, uint64_t cpu_ps) {
    uint64_t permille = s->budget_permille != 0u ? s->budget_permille : 30u;
    int64_t left = (int64_t)zc_split_mul(g->done_ps / 1000u, permille) - g->lost_ps;
    return left >= (int64_t)zc_split_mul(cpu_ps / 1000u, zc_split_need(s, g));
}

/* The series is over. One that found nothing makes the next one ask for twice
 * the budget, so failed trials come further and further apart. An early one
 * (s->heavy) that found nothing leaves the usual first series to come. */
static inline void zc_split_close(const ZcSplit *s, ZcSplitGroup *g, uint64_t cpu_ps, bool won) {
    uint64_t lost = g->lost_ps > g->open_lost ? (uint64_t)(g->lost_ps - g->open_lost) : 0u;
    uint64_t seen = cpu_ps >= 1000u ? lost / (cpu_ps / 1000u) : 0u;
    bool early = g->need == 0u && s->heavy;
    uint64_t need = g->need != 0u ? g->need : 2000u;
    need = won ? 1000u : early ? 2000u : (seen > need ? seen : need) * 2u;
    g->need = (uint32_t)(need < 64000u ? need : 64000u);
    g->open = 0u;
    g->in_trial = 0u;
}

/* A device more than half as slow again as the CPU adds too little beside it
 * to be worth a try (an i7's bench: 2025 ps a row shared, 1174 on the CPU).
 * Up to four times with much work per byte (s->heavy): rows then cost little
 * to move, and a device just woken is timed slow (an i7's card: 8 to 11 ms a
 * call for 4.7), which its share of both would have shown. */
static inline bool zc_split_shares(const ZcSplit *s, const ZcSplitGroup *g) {
    uint64_t c = g->way_row_ps[ZC_SPLIT_CPU], d = g->way_row_ps[ZC_SPLIT_DEVICE];
    return d != 0u && d < (s->heavy ? zc_split_mul(c, 4u) : zc_split_add(c, c / 2u));
}

/* A whole call on the CPU. Returns its time per row, which `keep` also records
 * (a call on trial is recorded by the trial). */
static inline uint64_t zc_split_cpu_call(const ZcSplit *s, ZcSplitGroup *g, uint64_t first, uint64_t n, bool keep) {
    uint64_t t0 = zc_split_now(s);
    g->cpu(g->cpu_ctx, first, n);
    uint64_t ps = zc_split_ps(t0, zc_split_now(s));
    if (keep) {
        zc_split_timed(s, g, ZC_SPLIT_CPU, n, 0u, ps);
        g->cpu_row_ps = g->alone_row_ps = g->way_row_ps[ZC_SPLIT_CPU];
    }
    uint64_t ref = g->waking != 0u && g->way_row_ps[ZC_SPLIT_CPU] != 0u ? zc_split_mul(n, g->way_row_ps[ZC_SPLIT_CPU]) : ps;
    zc_split_account(g, ref, ps); /* a CPU that has not rested is no loss */
    g->cpu_calls = g->cpu_calls < 2u ? (uint8_t)(g->cpu_calls + 1u) : 2u;
    g->waking = g->waking != 0u ? (uint8_t)(g->waking - 1u) : 0u;
    return ps / n != 0u ? ps / n : 1u;
}

/* The rows of a loop of n are checked by 64ths, whole workgroups of them; the
 * last one takes the rest. */
static inline uint64_t zc_split_mark(const ZcSplit *s, uint64_t n, uint32_t p) {
    uint64_t align = s->align != 0u ? s->align : 256u;
    return p >= 64u ? n : n / 64u * p / align * align;
}

/* The device redoes [first, first + count) beside the CPU, which runs
 * [from, from + rows), a range holding them: the two are compared bit for bit
 * and the device's are dropped. The caller then waits for it no longer than
 * `*wait` ns, which the wait is taken from. 1 = the same, 0 = not done in that
 * time, 2 = refused, -1 = different, and the device is not used again. */
static inline int zc_split_compare(const ZcSplit *s, ZcSplitGroup *g, uint64_t first, uint64_t count, uint64_t from,
                                   uint64_t rows, uint64_t *wait) {
    uint64_t ticket = s->device->try_submit(s->device->ctx, g->device_group, first, count);
    g->cpu(g->cpu_ctx, from, rows);
    if (ticket == 0u) {
        return 2;
    }
    uint64_t since = zc_split_now(s);
    while (!s->device->done(s->device->ctx, ticket) && zc_split_now(s) - since < *wait) {
    }
    uint64_t waited = zc_split_now(s) - since;
    *wait -= waited < *wait ? waited : *wait;
    bool done = s->device->done(s->device->ctx, ticket);
    bool same = true;
    bool ok = s->device->try_collect(s->device->ctx, ticket, &same);
    if (ok && !same) {
        g->banned = 1u;
        return -1;
    }
    return ok && done ? 1 : 0;
}

/* A check of a short call: the CPU runs every row, the device one quarter of
 * them beside it, another quarter each time: after four checks it has matched
 * on all rows, and only then are its results used. The last rows go first. It
 * is one send a call, so that the device works while the CPU does: four sends
 * in turn, each waited for, added 7 ms to a call of 5.5 on an i7's card, and
 * more than the 11 a check may wait when that card had rested. A device that
 * keeps the caller waiting twice what the n rows take the CPU is not waited for
 * further. Its time is not used otherwise: beside the CPU a device can be much
 * slower than alone (an M1: 35 to 41 ms for 23.5). */
static inline void zc_split_verify(const ZcSplit *s, ZcSplitGroup *g, uint64_t first, uint64_t n,
                                   uint64_t cpu_ps, bool wake) {
    uint32_t part = 3u;
    while (part != 0u && ((g->checked >> (4u * part)) & 0xFu) == 0xFu) {
        --part;
    }
    if (g->checked == 0xFFFFu) {
        part = 3u - g->rechecks++ % 4u; /* again, each quarter in turn */
    }
    uint64_t t0 = zc_split_now(s);
    uint64_t allowed = wake ? 0u : zc_split_mul(cpu_ps / 1000u, 2u);
    uint64_t wait = allowed;
    uint64_t lo = zc_split_mark(s, n, 16u * part), hi = zc_split_mark(s, n, 16u * part + 16u);
    int result = zc_split_compare(s, g, first + lo, hi - lo, first, n, &wait);
    if (result == 1) {
        g->checked |= (uint16_t)(0xFu << (4u * part));
        g->late = 0u;
        /* The last quarter still running well after the CPU had done every row:
         * alone, the device cannot win. It is not tried so, and counts as the
         * raced trial would have read it, twice the CPU's time. */
        if (g->checked == 0xFFFFu && allowed - wait > cpu_ps / 8000u && g->way_row_ps[ZC_SPLIT_DEVICE] == 0u) {
            g->way_row_ps[ZC_SPLIT_DEVICE] = zc_split_mul(g->way_row_ps[ZC_SPLIT_CPU], 2u);
            g->tried |= (uint8_t)(1u << ZC_SPLIT_DEVICE);
        }
    } else if (result == 0 && !wake) {
        /* One late run says little: a device that has rested can still be slow
         * on the run after the one that woke it (an i7's card on a loop of
         * 6 ms). Backing off then would only let it go back to sleep. */
        g->late += g->late < 2u ? 1u : 0u;
        if (g->late >= 2u) {
            zc_split_later(g);
        }
    }
    zc_split_account(g, cpu_ps, zc_split_ps(t0, zc_split_now(s)));
}

/* `k` rows rounded down to whole device workgroups, one at least. */
static inline uint64_t zc_split_rows(const ZcSplit *s, uint64_t k) {
    uint64_t align = s->align != 0u ? s->align : 256u;
    return k < align ? align : k / align * align;
}

/* A call long enough to pay for the device by itself: no past call is needed.
 * The device takes a quarter of what is left from the back, again and again,
 * while the CPU works from the front. A run that takes twice what the CPU would
 * is raced by the caller's device and is the last. Returns the rows sent. */
static inline uint64_t zc_split_meet(const ZcSplit *s, ZcSplitGroup *g, uint64_t base, uint64_t front,
                                     uint64_t back, uint64_t row_ps, bool *stop) {
    uint64_t align = s->align != 0u ? s->align : 256u;
    uint64_t ticket = 0u, sent_ns = 0u, allowed_ns = 0u, start = 0u, count = 0u, rows = 0u;
    while (front < back || ticket != 0u) {
        if (ticket == 0u) {
            if (!*stop && back - front >= 8u * align) {
                start = base + (back - (back - front) / 4u - base) / align * align;
                count = back - start;
                allowed_ns = zc_split_mul(zc_split_mul(count, row_ps) / 1000u, 2u);
                if (s->device->patience != NULL) {
                    s->device->patience(s->device->ctx, allowed_ns);
                }
                sent_ns = zc_split_now(s);
                ticket = s->device->submit(s->device->ctx, g->device_group, start, count);
                back = ticket != 0u ? start : back;
            }
            if (ticket == 0u) {
                /* Nothing for the device any more: one run for all the rest. A
                 * run has its own cost, and short ones add up (an M1: 1.3 s
                 * for what takes 0.5 in one). */
                g->cpu(g->cpu_ctx, front, back - front);
                break;
            }
        }
        if (front < back) {
            uint64_t bite = zc_split_rows(s, (back - front) / 32u); /* small: the device is looked at in between */
            bite = bite < back - front ? bite : back - front;
            g->cpu(g->cpu_ctx, front, bite);
            front += bite;
        }
        if (ticket != 0u && (front >= back || s->device->done(s->device->ctx, ticket))) {
            uint64_t go, ret;
            bool waited;
            if (!zc_split_trip(s, g, ticket, sent_ns, &go, &ret, &waited)) {
                g->cpu(g->cpu_ctx, start, count); /* it failed: the CPU does them */
                *stop = true;
            } else {
                rows += count;
                *stop = zc_split_ps(sent_ns, zc_split_now(s)) / 1000u > allowed_ns;
            }
            ticket = 0u;
        }
    }
    return rows;
}

/* One of the first three calls of a kernel, if it is long enough to pay for the
 * device by itself: the CPU starts, and what a sixteenth of the rows took says
 * how long the call is. Then the device joins, but first redoes one 64th in
 * each quarter of the rows beside the CPU (other ones at each such call); the
 * CPU and the device share the rest. Returns false for a call that is left to
 * the rule on whole calls, true for one already done. */
static inline bool zc_split_long(const ZcSplit *s, ZcSplitWork *w) {
    ZcSplitGroup *g = w->group;
    uint64_t first = w->first, n = w->rows;
    if (s->long_cpu_ns == 0u || g->calls >= 3u || s->device->try_submit == NULL || s->device->try_collect == NULL) {
        return false;
    }
    ++g->calls;
    uint64_t row_ps = g->cpu_row_ps, done = 0u;
    uint64_t t0 = zc_split_now(s);
    if (row_ps == 0u) {
        done = zc_split_rows(s, n / 16u);
        g->cpu(g->cpu_ctx, first, done);
        row_ps = zc_split_ps(t0, zc_split_now(s)) / done;
        row_ps = row_ps != 0u ? row_ps : 1u;
    }
    if (zc_split_mul(row_ps, n) / 1000u < s->long_cpu_ns) {
        if (done == 0u) {
            return false;
        }
        g->cpu(g->cpu_ctx, first + done, n - done); /* the first call, timed as one */
        uint64_t ps = zc_split_ps(t0, zc_split_now(s));
        zc_split_timed(s, g, ZC_SPLIT_CPU, n, 0u, ps);
        g->cpu_row_ps = g->alone_row_ps = g->way_row_ps[ZC_SPLIT_CPU];
        zc_split_account(g, ps, ps);
        g->cpu_calls = 1u;
        return true;
    }
    g->cpu_row_ps = row_ps;

    uint32_t at = 15u; /* the 64th of each quarter to check */
    while (at != 0u && ((g->checked >> at) & 1u) != 0u) {
        --at;
    }
    uint64_t lo[4], hi[4];
    uint32_t stripes = 0u; /* checked, and so already run */
    int result = 1;
    for (uint32_t q = 0u; q < 64u && result == 1 && g->checked != 0xFFFFu; q += 16u) {
        uint64_t a = zc_split_mark(s, n, q + at), b = zc_split_mark(s, n, q + at + 1u);
        a = a > done ? a : done;
        if (a < b) {
            uint64_t wait = zc_split_mul(b - a, row_ps) / 1000u * 2u;
            result = zc_split_compare(s, g, first + a, b - a, first + a, b - a, &wait);
            lo[stripes] = a;
            hi[stripes] = b;
            ++stripes;
        }
    }
    if (result == 1 && g->checked != 0xFFFFu) {
        g->checked |= (uint16_t)(1u << at);
    }
    bool stop = result != 1; /* the device does not join: the CPU does the rest */
    uint64_t from = done;
    for (uint32_t i = 0u; i <= stripes; ++i) {
        uint64_t to = i < stripes ? lo[i] : n;
        if (to > from) {
            if (result == 1) {
                w->device_rows += zc_split_meet(s, g, first, first + from, first + to, row_ps, &stop);
            } else {
                g->cpu(g->cpu_ctx, first + from, to - from);
            }
        }
        from = i < stripes ? hi[i] : to;
    }
    return true;
}

/* Which way this call goes; a trial starts here. */
static inline int zc_split_way(const ZcSplit *s, ZcSplitGroup *g, uint32_t margin) {
    const uint64_t *t = g->way_row_ps;
    if (g->in_trial != 0u) {
        return g->trial;
    }
    /* The best timed way, keeping the current one unless clearly beaten. */
    int best = g->way;
    for (int m = 0; m < 3; ++m) {
        if (t[m] != 0u && (t[best] == 0u || zc_split_add(t[m], zc_split_mul(t[m] / 1000u, margin)) < t[best])) {
            best = m;
        }
    }
    g->way = (uint8_t)best;
    if (g->retry_gap == 0u) {
        g->retry_gap = 64u;
        g->retry_at = g->turns + 64u;
    }
    if (g->open == 0u) {
        return best;
    }
    int trial = -1;
    if ((g->tried & (1u << ZC_SPLIT_DEVICE)) == 0u) {
        trial = ZC_SPLIT_DEVICE;
    } else if ((g->tried & (1u << ZC_SPLIT_BOTH)) == 0u && zc_split_shares(s, g)) {
        trial = ZC_SPLIT_BOTH;
    } else if (g->turns >= g->retry_at) {
        /* Try a way not kept again, less and less often: speeds change. A
         * call on the device that far outlasts the CPU is raced, so a try of a
         * way that lost badly stays bounded too. */
        int m = (best + 1 + (int)(g->retries++ % 2u)) % 3;
        g->retry_gap = g->retry_gap < 1024u ? g->retry_gap * 2u : 1024u;
        g->retry_at = g->turns + g->retry_gap;
        trial = m == ZC_SPLIT_BOTH && !zc_split_shares(s, g) ? (best == ZC_SPLIT_DEVICE ? ZC_SPLIT_CPU : ZC_SPLIT_DEVICE) : m;
    }
    if (trial < 0) {
        return best;
    }
    g->trial = (uint8_t)trial;
    return trial;
}

/* A call on trial took `row` per row. The last call of a trial counts, five at
 * most: a device at rest, or a CPU after it, starts slowly. A trial of the
 * device goes on while each call is clearly faster than the one before, and
 * stops at once if the first is over four times the kept way, or a later one
 * over twice. A CPU that has just rested wakes in steps (26, 18, 11, 8, 6 ms),
 * so a trial with rows on the CPU goes on while each call is faster than the
 * one before by an eighth. */
static inline void zc_split_trial_call(ZcSplitGroup *g, int way, uint64_t row, uint32_t margin) {
    uint64_t kept = way != g->way ? g->way_row_ps[g->way] : 0u;
    uint64_t prev = g->in_trial != 0u ? g->way_row_ps[way] : 0u;
    ++g->in_trial;
    g->way_row_ps[way] = row;
    g->bad = 0u;
    bool stop = g->in_trial >= 5u;
    if (g->in_trial == 1u) {
        stop = way != ZC_SPLIT_CPU && kept != 0u && row > zc_split_mul(kept, 4u);
    } else if (way != ZC_SPLIT_DEVICE) {
        stop = stop || row > prev - prev / 8u;
    } else {
        stop = stop || (kept != 0u && row > kept) || row > prev - zc_split_mul(prev / 1000u, margin);
    }
    if (stop) {
        g->in_trial = 0u;
        g->tried |= (uint8_t)(1u << way);
        if (way == ZC_SPLIT_DEVICE && kept != 0u && zc_split_add(row, zc_split_mul(row / 1000u, margin)) < kept) {
            g->tried &= (uint8_t)~(1u << ZC_SPLIT_BOTH); /* the device wins now: the split is worth a new try */
            g->share = 0u;
        }
    }
}

/* One group alone in its wave: the CPU, the device or both, by the time whole
 * calls take. No cost is predicted from a part of a call. */
static inline void zc_split_single(const ZcSplit *s, ZcSplitWork *w) {
    ZcSplitGroup *g = w->group;
    uint64_t n = w->rows;
    uint32_t margin = zc_split_margin(s);
    w->lo = w->hi = w->first + n;
    w->device_rows = 0u;
    g->seen_rows = zc_split_add(g->seen_rows, n);
    if (n == 0u) {
        return;
    }
    if (!zc_split_can_measure(s, g, n)) {
        g->cpu(g->cpu_ctx, w->first, n); /* too small to pay for a launch, or the device is out */
        return;
    }
    if (zc_split_long(s, w)) {
        return;
    }
    if (g->cpu_calls < 2u) {
        zc_split_cpu_call(s, g, w->first, n, true);
        return;
    }
    /* Checks and trials come in a series of calls in a row, which starts once
     * the budget can pay for it and stops if it costs twice what was expected. */
    uint64_t cpu_ps = zc_split_mul(n, g->way_row_ps[ZC_SPLIT_CPU]);
    if (g->checked != 0xFFFFu && (s->device->try_submit == NULL || s->device->try_collect == NULL)) {
        g->checked = 0xFFFFu; /* nothing to check it with */
    }
    bool wants = g->checked != 0xFFFFu
                     ? g->hold == 0u
                     : g->in_trial != 0u || (g->tried & (1u << ZC_SPLIT_DEVICE)) == 0u ||
                           ((g->tried & (1u << ZC_SPLIT_BOTH)) == 0u && zc_split_shares(s, g)) ||
                           (g->retry_gap != 0u && g->turns >= g->retry_at);
    if (g->open != 0u) {
        /* An early series (s->heavy) starts on a quarter of a call but may lose
         * two: a device that has rested takes more than that to get going. */
        uint64_t asked = zc_split_mul(cpu_ps / 1000u, g->need != 0u ? g->need : s->heavy ? 1000u : 2000u);
        if (!wants) {
            uint64_t c = g->way_row_ps[ZC_SPLIT_CPU], d = g->way_row_ps[ZC_SPLIT_DEVICE], b = g->way_row_ps[ZC_SPLIT_BOTH];
            uint64_t better = c - zc_split_mul(c / 1000u, margin);
            zc_split_close(s, g, cpu_ps, (d != 0u && d < better) || (b != 0u && b < better));
        } else if (g->lost_ps - g->open_lost > (int64_t)zc_split_mul(asked, 2u) &&
                   /* heavy, and checked: on to the share of both, which warms a slow device */
                   !(s->heavy && g->checked == 0xFFFFu && (g->tried & (1u << ZC_SPLIT_BOTH)) == 0u &&
                     (g->way_row_ps[ZC_SPLIT_DEVICE] == 0u || zc_split_shares(s, g)))) {
            zc_split_close(s, g, cpu_ps, false);
        }
    } else if (wants && zc_split_can_pay(s, g, cpu_ps)) {
        g->open = 1u;
        g->open_lost = g->lost_ps;
    }
    if (g->checked != 0xFFFFu) {
        if (g->open != 0u && g->hold == 0u) {
            /* A device that has rested starts late: the first check of a
             * series is not waited for, and wakes it. */
            zc_split_verify(s, g, w->first, n, cpu_ps, g->open == 1u);
            g->open = 2u;
            if (g->hold != 0u) {
                zc_split_close(s, g, cpu_ps, false); /* late: not this time */
            }
        } else {
            g->hold -= g->hold != 0u ? 1u : 0u;
            zc_split_cpu_call(s, g, w->first, n, true);
        }
        return;
    }
    int way = zc_split_way(s, g, margin);
    bool trial = g->in_trial != 0u || way != (int)g->way;
    uint64_t k = way == ZC_SPLIT_DEVICE ? n : 0u;
    if (way == ZC_SPLIT_BOTH) {
        uint64_t c = g->way_row_ps[ZC_SPLIT_CPU], d = g->way_row_ps[ZC_SPLIT_DEVICE];
        /* The share that was timed, else the one that ends both sides together:
         * the device's rows also have to be copied back, once it is done. */
        uint64_t b = g->back_row_ps < d ? g->back_row_ps : 0u;
        /* A device alone that took half as long again as the CPU was raced, or is
         * slower still: its time says little, so both starts on an eighth. */
        uint64_t use = g->share != 0u             ? g->share
                       : d >= zc_split_add(c, c / 2u) ? 128u
                       : c + d > b                ? zc_split_mul(c, 1024u) / (c + d - b)
                                                  : 512u;
        if (!trial && g->turns % 8u == 7u) {
            /* Towards the side that ended first, taken up only if faster. Up
             * in quarters every other time: a warming device is far off. */
            uint64_t up = (g->turns / 8u) % 2u == 0u && use / 4u > 32u ? use / 4u : 32u;
            uint64_t moved = g->dev_last == 0u ? use + up : use - (use > 32u ? 32u : 0u);
            use = moved < 1024u ? moved : use;
        }
        use = use < 32u ? 32u : use > 992u ? 992u : use;
        k = zc_split_mul(n, use) / 1024u;
    }
    uint64_t kept_ps = zc_split_mul(n, g->way_row_ps[g->way]);
    /* A device in use is checked again, on the next rows each time, once the
     * calls since the last check are a hundred times what a check costs: later
     * inputs get compared too, for under 1 % of the time. The CPU runs every row
     * of such a call, so its result is right either way. */
    uint64_t cost = g->check_ps != 0u ? g->check_ps : zc_split_add(cpu_ps > kept_ps ? cpu_ps - kept_ps : 0u, kept_ps / 8u);
    if (!trial && k != 0u && s->device->try_submit != NULL && s->device->try_collect != NULL &&
        g->since_ps >= zc_split_mul(cost, 100u)) {
        uint64_t began = zc_split_now(s);
        zc_split_verify(s, g, w->first, n, cpu_ps, false);
        uint64_t took = zc_split_ps(began, zc_split_now(s));
        g->check_ps = took > kept_ps ? took - kept_ps : 1u;
        g->since_ps = 0u;
        ++g->turns;
        return;
    }
    uint64_t t0 = zc_split_now(s);
    uint64_t ticket = 0u;
    bool cold = false;
    if (k != 0u) {
        if (trial && s->device->patience != NULL) {
            /* A device that takes longer than the CPU is no use alone, whatever
             * longer it takes: the CPU races it from then on, which also keeps
             * its cores awake (an i7: 26 ms instead of 6 after waiting). Beside
             * the CPU the device gets as long again. */
            uint64_t allowed = way == ZC_SPLIT_DEVICE ? cpu_ps : zc_split_mul(cpu_ps, 2u);
            s->device->patience(s->device->ctx, allowed / 1000u);
        }
        cold = k > g->warm_rows + g->warm_rows / 8u;
        ticket = s->device->submit(s->device->ctx, g->device_group, w->first, k);
    }
    if (ticket == 0u) {
        /* the CPU's way, or the device is busy */
        uint64_t row = zc_split_cpu_call(s, g, w->first, n, way != ZC_SPLIT_CPU || !trial);
        if (way == ZC_SPLIT_CPU && trial) {
            zc_split_trial_call(g, way, row, margin);
        }
        ++g->turns;
        return;
    }
    g->warm_rows = cold ? k : g->warm_rows;
    if (k < n) {
        g->cpu(g->cpu_ctx, w->first + k, n - k);
    }
    uint64_t go, back;
    bool waited;
    if (!zc_split_trip(s, g, ticket, t0, &go, &back, &waited)) {
        g->cpu(g->cpu_ctx, w->first, k); /* it failed: tried again much later */
        g->in_trial = 0u;
        g->way = ZC_SPLIT_CPU;
        g->tried = (uint8_t)((1u << ZC_SPLIT_DEVICE) | (1u << ZC_SPLIT_BOTH));
        return;
    }
    w->device_rows = k;
    if (way == ZC_SPLIT_BOTH) {
        g->dev_last = waited ? 1u : 0u;
    }
    if (way == ZC_SPLIT_DEVICE) {
        g->back_row_ps = back / n;
    }
    uint64_t ps = zc_split_ps(t0, zc_split_now(s));
    uint64_t row = ps / n != 0u ? ps / n : 1u;
    zc_split_account(g, cpu_ps, ps);
    g->since_ps = zc_split_add(g->since_ps, ps);
    if (way == ZC_SPLIT_BOTH && (trial || g->share == 0u)) {
        g->share = (uint32_t)((zc_split_mul(k, 1024u) + n / 2u) / n);
    }
    if (trial) {
        if (!cold) { /* the first send of a size sets things up */
            zc_split_trial_call(g, way, row, margin);
        } else if (ps > cpu_ps) {
            g->open_lost += (int64_t)(ps - cpu_ps); /* paid once: not what a series costs */
        }
    } else if (!cold) {
        zc_split_timed(s, g, way, n, k, ps);
    }
    g->waking = way == ZC_SPLIT_DEVICE ? 4u : g->waking != 0u ? (uint8_t)(g->waking - 1u) : 0u;
    ++g->turns;
}

/* Run one wave of independent groups. */
static inline void zc_split_wave(const ZcSplit *s, ZcSplitWork *w, size_t count) {
    ZcSplitWork *item = NULL;
    uint64_t ticket = 0u;
    uint64_t sent_ns = 0u;
    bool cold = false;

    if (count == 1u && s->device != NULL) {
        zc_split_single(s, &w[0]);
        return;
    }
    for (size_t i = 0u; i < count; ++i) {
        w[i].lo = w[i].first;
        w[i].hi = w[i].first + w[i].rows;
        w[i].device_rows = 0u;
        zc_split_measure(s, &w[i]);
        w[i].group->seen_rows = zc_split_add(w[i].group->seen_rows, w[i].rows);
    }
    if (s->device != NULL) {
        zc_split_plan(s, w, count);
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
