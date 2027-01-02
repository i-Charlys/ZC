/*
 * zc_split.h against a simulated device on a virtual clock.
 *
 * Both sides compute the real results; only the time is modelled, so the run is
 * exact and repeatable. None of these numbers is a measure of a real GPU.
 * The device reports no times at all, as one with a broken clock.
 */
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "zc_split.h"

enum { KERNELS = 3, CAP = 1 << 17 };

typedef struct Sim Sim;

typedef struct Kernel {
    Sim *sim;
    uint32_t id;
    uint64_t cpu_ps;  /* modelled cost of one row on the CPU */
    uint64_t dev_ps;  /* compute cost of one row on the device */
    uint64_t move_ps; /* cost of sending one row */
    uint64_t back_ps; /* cost of copying one result back, inside collect */
    uint32_t out[CAP];
} Kernel;

struct Sim {
    uint64_t now_ps;
    uint64_t launch_ps;
    bool refuse, fail;
    uint64_t disturb; /* CPU rows are this much slower while the device works */
    uint64_t small;   /* percent: device rows cost this much in runs under 1/8 of the loop */
    uint64_t loop_rows;
    uint64_t cold_ps;   /* extra per row the first time a run is this large */
    uint64_t warm_rows;
    uint64_t cold_back_ps; /* extra, once, the first time a copy back is this large */
    uint64_t back_rows;
    bool trying;        /* the run in flight is a trial */
    bool drag;          /* a trial slows the CPU by 1.3 and the device by 1.4 */
    bool wrong;         /* the device computes other bits ... */
    uint64_t wrong_from, wrong_to; /* ... or only on these rows */
    uint64_t tried;     /* rows of the trials compared, each counted once */
    uint8_t seen[CAP];  /* which rows those were */
    uint64_t real_rows;
    uint64_t dropped; /* trials that outlived their call */
    uint64_t busy_ps; /* a trial given up keeps the device until then */
    uint64_t busy_until; /* end of the last trial sent */
    uint64_t ramp;       /* percent added per step of a device that cooled down */
    uint64_t ramp_left;
    uint64_t last_ps;    /* when the device last finished */
    uint64_t job_ps; /* what each send costs the device before its first row */
    /* a run takes cold_percent of its time, less as the device works, down to 100
     * once it has run cold_for_ps without resting 20 ms */
    uint64_t cold_percent, cold_for_ps, ran_ps;
    /* after 20 ms idle, this many runs each take wake_ps more to finish */
    uint64_t wake_ps;
    uint32_t wake_runs, wake_left;
    bool naps;           /* a CPU left idle by the device starts slowly again */
    uint64_t cpu_rows_done, cpu_rows_at_send;
    uint32_t nap_left;
    /* a card that sleeps: extra us after resting 0, 5, 20, 50, 130 ms or more */
    const uint64_t *sleep_us;
    uint64_t rest_from_ps;
    uint64_t allowed_ps; /* patience for the next run: then the CPU races it */
    bool racing;         /* the run in flight is raced: the CPU is not idle */
    uint64_t raced;      /* runs raced */
    uint64_t run_ps;     /* what each run of CPU rows costs on top of them */
    uint64_t sags_after; /* submissions after which the device is 40 times slower */
    uint64_t grain_rows; /* fewer CPU rows than this run on one thread ... */
    uint64_t alone;      /* ... this many times slower */
    uint64_t jitter_ps;  /* random extra launch time, up to this much */
    uint64_t seed; /* rows the device ran for real */
    uint64_t submits;
    /* the one submission in flight */
    uint64_t ticket, ready_ps, first, count;
    uint32_t group;
    Kernel kernel[KERNELS];
};

static uint32_t value(uint32_t kernel, uint64_t row) {
    uint32_t x = (uint32_t)row * 2654435761u + kernel;
    return x ^ (x >> 13);
}

static uint64_t sim_now(void *ctx) {
    return ((Sim *)ctx)->now_ps / 1000u;
}

static void cpu_rows(void *ctx, uint64_t first, uint64_t count) {
    Kernel *k = ctx;
    for (uint64_t i = first; i < first + count; ++i) {
        k->out[i] += value(k->id, i); /* a row done twice shows */
    }
    Sim *s = k->sim;
    uint64_t ps = count * k->cpu_ps;
    if (count < s->grain_rows) {
        ps *= s->alone;
    }
    if (s->ticket != 0u && !s->trying && s->disturb != 0u) {
        ps *= s->disturb;
    }
    if (s->drag && s->busy_until > s->now_ps) {
        uint64_t beside = s->busy_until - s->now_ps;
        uint64_t slowed = ps * 13u / 10u;
        ps = beside >= slowed ? slowed : beside + (ps - beside * 10u / 13u);
    }
    if (s->nap_left != 0u) {
        ps += ps * s->nap_left; /* 5, 4, 3, 2 times: as measured on an i7 */
        --s->nap_left;
    }
    s->cpu_rows_done += count;
    s->now_ps += ps + s->run_ps;
}

static uint64_t dev_send(Sim *s, uint32_t group, uint64_t first, uint64_t count, bool trying) {
    if (s->refuse || s->ticket != 0u || s->now_ps < s->busy_ps) {
        return 0u;
    }
    assert(first % 256u == 0u && group < KERNELS);
    Kernel *k = &s->kernel[group];
    s->group = group;
    s->first = first;
    s->count = count;
    s->trying = trying;
    uint64_t percent = s->small != 0u && count < s->loop_rows / 8u ? s->small : 100u;
    uint64_t run = count * (k->move_ps + k->dev_ps) * percent / 100u;
    if (s->sleep_us != NULL) {
        static const uint64_t at_ms[5] = {0, 5, 20, 50, 130};
        uint64_t rest = (s->now_ps - s->rest_from_ps) / 1000000u; /* us */
        uint64_t extra = s->sleep_us[4];
        for (int i = 1; i < 5; ++i) {
            if (rest < at_ms[i] * 1000u) {
                uint64_t a = at_ms[i - 1] * 1000u, b = at_ms[i] * 1000u;
                extra = s->sleep_us[i - 1] + (s->sleep_us[i] - s->sleep_us[i - 1]) * (rest - a) / (b - a);
                break;
            }
        }
        run += extra * 1000000u;
    }
    if (trying && s->drag) {
        run = run * 14u / 10u;
    }
    run += s->job_ps;
    if (s->cold_percent != 0u) {
        if (s->now_ps > s->rest_from_ps + UINT64_C(20000000000)) {
            s->ran_ps = 0u;
        }
        if (s->ran_ps < s->cold_for_ps) {
            run = run * (s->cold_percent - (s->cold_percent - 100u) * (s->ran_ps / 1000000u) / (s->cold_for_ps / 1000000u)) /
                  100u;
        }
        s->ran_ps += run;
    }
    if (s->wake_ps != 0u) {
        if (s->now_ps > s->rest_from_ps + UINT64_C(20000000000)) {
            s->wake_left = s->wake_runs;
        }
        run += s->wake_left != 0u ? s->wake_ps : 0u;
        s->wake_left -= s->wake_left != 0u ? 1u : 0u;
    }
    if (s->sags_after != 0u && s->submits >= s->sags_after) {
        run *= 40u;
    }
    s->ready_ps = s->now_ps + s->launch_ps + run;
    if (s->jitter_ps != 0u) {
        s->seed = s->seed * UINT64_C(6364136223846793005) + 1u;
        s->ready_ps += (s->seed >> 33) % s->jitter_ps;
    }
    if (count > s->warm_rows + s->warm_rows / 8u) {
        s->ready_ps += count * s->cold_ps;
        s->warm_rows = count;
    }
    if (s->ramp != 0u) {
        if (s->now_ps > s->last_ps + UINT64_C(20000000000)) {
            s->ramp_left = 3u; /* idle for 20 ms: it starts slowly again */
        }
        s->ready_ps += (s->ready_ps - s->now_ps) * s->ramp * s->ramp_left / 100u;
        s->ramp_left -= s->ramp_left != 0u ? 1u : 0u;
        s->last_ps = s->ready_ps;
    }
    /* a late run is raced: the CPU has its rows that much later */
    uint64_t allowed = s->allowed_ps;
    s->allowed_ps = 0u;
    s->racing = !trying && allowed != 0u && s->ready_ps > s->now_ps + allowed;
    if (!trying && allowed != 0u && s->ready_ps > s->now_ps + allowed + count * k->cpu_ps) {
        s->ready_ps = s->now_ps + allowed + count * k->cpu_ps;
        ++s->raced;
    }
    if (trying) {
        s->busy_until = s->ready_ps;
    }
    s->cpu_rows_at_send = s->cpu_rows_done;
    s->ticket = ++s->submits;
    return s->ticket;
}

static void dev_patience(void *ctx, uint64_t ns) {
    ((Sim *)ctx)->allowed_ps = ns * 1000u;
}

static uint64_t dev_ready_ns(void *ctx, uint64_t ticket) {
    Sim *s = ctx;
    assert(s->ticket == ticket);
    return s->now_ps >= s->ready_ps ? (s->ready_ps + 999u) / 1000u : 0u;
}

static uint64_t dev_submit(void *ctx, uint32_t group, uint64_t first, uint64_t count) {
    return dev_send(ctx, group, first, count, false);
}

static uint64_t dev_try_submit(void *ctx, uint32_t group, uint64_t first, uint64_t count) {
    return dev_send(ctx, group, first, count, true);
}

/* Each poll lets a little time pass, as a busy wait would. */
static bool dev_done(void *ctx, uint64_t ticket) {
    Sim *s = ctx;
    assert(s->ticket == ticket);
    if (s->now_ps >= s->ready_ps) {
        return true;
    }
    uint64_t left = s->ready_ps - s->now_ps;
    s->now_ps += left < 2000000u ? left : 2000000u;
    return false;
}

static void dev_finish(Sim *s, uint64_t ticket) {
    assert(s->ticket == ticket);
    s->ticket = 0u;
    if (s->now_ps < s->ready_ps) {
        s->now_ps = s->ready_ps;
    }
    s->rest_from_ps = s->ready_ps;
    s->now_ps += s->count * s->kernel[s->group].back_ps;
    if (s->cold_back_ps != 0u && s->count > s->back_rows + s->back_rows / 8u) {
        s->now_ps += s->cold_back_ps;
        s->back_rows = s->count;
    }
}

static uint32_t bad(const Sim *s, uint64_t row) {
    return s->wrong || (row >= s->wrong_from && row < s->wrong_to) ? 1u : 0u;
}

static bool dev_collect(void *ctx, uint64_t ticket, uint64_t *transfer_ns, uint64_t *compute_ns) {
    Sim *s = ctx;
    assert(!s->trying);
    dev_finish(s, ticket);
    if (s->fail) {
        return false;
    }
    for (uint64_t i = s->first; i < s->first + s->count; ++i) {
        s->kernel[s->group].out[i] += value(s->group, i) + bad(s, i);
    }
    s->real_rows += s->count;
    if (s->naps && !s->racing && s->cpu_rows_done == s->cpu_rows_at_send) {
        s->nap_left = 4u;
    }
    *transfer_ns = 0u;
    *compute_ns = 0u;
    return true;
}

/* A trial writes nothing: it says whether the CPU's rows match. */
static bool dev_try_collect(void *ctx, uint64_t ticket, bool *same) {
    Sim *s = ctx;
    assert(s->trying && s->ticket == ticket);
    if (s->now_ps < s->ready_ps) { /* given up: the device stays busy */
        s->busy_ps = s->rest_from_ps = s->ready_ps;
        s->ticket = 0u;
        ++s->dropped;
        return false;
    }
    dev_finish(s, ticket);
    if (s->fail) {
        return false;
    }
    *same = true;
    for (uint64_t i = s->first; i < s->first + s->count; ++i) {
        if (s->kernel[s->group].out[i] != value(s->group, i) + bad(s, i)) {
            *same = false;
        }
        s->tried += s->seen[i] == 0u;
        s->seen[i] = 1u;
    }
    return true;
}

/* ---- scenarios ---------------------------------------------------------- */

typedef struct Scenario {
    const char *name;
    int kernels;
    uint64_t rows[KERNELS];
    uint64_t cpu_ps[KERNELS], dev_ps[KERNELS], move_ps[KERNELS], back_ps[KERNELS];
    uint64_t launch_ps;
} Scenario;

static Sim *sim_new(const Scenario *sc) {
    Sim *s = calloc(1, sizeof(*s));
    assert(s != NULL);
    s->launch_ps = sc->launch_ps;
    for (int i = 0; i < sc->kernels; ++i) {
        Kernel *k = &s->kernel[i];
        k->sim = s;
        k->id = (uint32_t)i;
        k->cpu_ps = sc->cpu_ps[i];
        k->dev_ps = sc->dev_ps[i];
        k->move_ps = sc->move_ps[i];
        k->back_ps = sc->back_ps[i];
    }
    return s;
}

/* Time of one wave for a fixed choice of device rows of kernel `g`, computed
 * from the true costs: what an oracle would get. */
static uint64_t model_ps(const Scenario *sc, int g, uint64_t k) {
    uint64_t cpu = 0u;
    for (int i = 0; i < sc->kernels; ++i) {
        cpu += (sc->rows[i] - (i == g ? k : 0u)) * sc->cpu_ps[i];
    }
    uint64_t dev = k != 0u ? sc->launch_ps + k * (sc->dev_ps[g] + sc->move_ps[g]) : 0u;
    return (cpu > dev ? cpu : dev) + k * sc->back_ps[g];
}

static void best_fixed(const Scenario *sc, int *best_g, uint64_t *best_k, uint64_t *best_ps) {
    *best_g = 0;
    *best_k = 0u;
    *best_ps = model_ps(sc, 0, 0u);
    for (int g = 0; g < sc->kernels; ++g) {
        for (uint64_t k = 1u; k <= sc->rows[g]; ++k) {
            uint64_t t = model_ps(sc, g, k);
            if (t < *best_ps) {
                *best_ps = t;
                *best_g = g;
                *best_k = k;
            }
        }
    }
}

typedef struct Run {
    Sim *sim;
    ZcDevice device;
    ZcSplit split;
    ZcSplitGroup group[KERNELS];
    ZcSplitWork work[KERNELS];
    const Scenario *sc;
} Run;

static void run_init(Run *r, const Scenario *sc) {
    memset(r, 0, sizeof(*r));
    r->sc = sc;
    r->sim = sim_new(sc);
    r->device = (ZcDevice){r->sim, dev_submit, dev_done, dev_collect, dev_try_submit, dev_try_collect, dev_ready_ns, false, dev_patience};
    r->split.device = &r->device;
    r->split.now_ns = sim_now;
    r->split.clock_ctx = r->sim;
    /* the choice is tested apart from what it may cost: see the budget below */
    r->split.budget_permille = 1000000u;
    for (int i = 0; i < sc->kernels; ++i) {
        r->group[i].cpu = cpu_rows;
        r->group[i].cpu_ctx = &r->sim->kernel[i];
        r->group[i].device_group = (uint32_t)i;
    }
}

/* One wave; returns its virtual duration and checks every row. */
static uint64_t run_wave(Run *r) {
    for (int i = 0; i < r->sc->kernels; ++i) {
        memset(r->sim->kernel[i].out, 0, sizeof(r->sim->kernel[i].out));
        r->work[i] = (ZcSplitWork){.group = &r->group[i], .rows = r->sc->rows[i]};
    }
    uint64_t t0 = r->sim->now_ps;
    zc_split_wave(&r->split, r->work, (size_t)r->sc->kernels);
    uint64_t spent = r->sim->now_ps - t0;
    for (int i = 0; i < r->sc->kernels; ++i) {
        for (uint64_t row = 0u; row < r->sc->rows[i]; ++row) {
            assert(r->sim->kernel[i].out[row] == value((uint32_t)i, row));
        }
    }
    return spent;
}

static uint64_t settle(Run *r, int turns) {
    uint64_t last = 0u;
    for (int i = 0; i < turns; ++i) {
        last = run_wave(r);
    }
    return last;
}

static const Scenario SCENARIOS[] = {
    /* name, kernels, rows, cpu, device, send, return (ps/row), launch (ps) */
    {"fast device, cheap transfer", 1, {100000}, {20000}, {1000}, {500}, {500}, 100000000},
    {"equal speeds", 1, {100000}, {20000}, {10000}, {5000}, {5000}, 100000000},
    {"slow bus", 1, {100000}, {20000}, {1000}, {100000}, {100000}, 100000000},
    {"ratios measured on an M1", 1, {100000}, {17800}, {1900}, {200}, {2150}, 100000000},
    {"small group", 1, {2000}, {20000}, {1000}, {500}, {500}, 100000000},
    {"send hidden by other work", 2, {100000, 100000}, {100000, 20000}, {100000, 1000}, {0, 30000}, {0, 0},
     100000000},
};

int main(void) {
    printf("simulated device, virtual clock, microseconds per wave\n");
    printf("%-30s %9s %9s %9s %9s\n", "scenario", "all CPU", "all dev", "chosen", "best cut");
    for (size_t i = 0u; i < sizeof(SCENARIOS) / sizeof(SCENARIOS[0]); ++i) {
        const Scenario *sc = &SCENARIOS[i];
        Run r;
        run_init(&r, sc);
        settle(&r, 80); /* past the first retry of the losing ways */
        uint64_t got = 0u; /* the cut moves a little around the balance point */
        for (int t = 0; t < 32; ++t) {
            got += run_wave(&r);
        }
        got /= 32u;
        int g;
        uint64_t k, best;
        best_fixed(sc, &g, &k, &best);
        uint64_t cpu = model_ps(sc, 0, 0u);
        uint64_t dev = 0u; /* every group on the device, one after the other */
        for (int j = 0; j < sc->kernels; ++j) {
            dev += sc->launch_ps + sc->rows[j] * (sc->dev_ps[j] + sc->move_ps[j] + sc->back_ps[j]);
        }
        printf("%-30s %9llu %9llu %9llu %9llu\n", sc->name, (unsigned long long)(cpu / 1000000u),
               (unsigned long long)(dev / 1000000u), (unsigned long long)(got / 1000000u),
               (unsigned long long)(best / 1000000u));
        assert(got <= best + best / 20u); /* within 5% of the best fixed cut */
        assert(got <= cpu);
        if (best == cpu) {
            uint64_t before = r.sim->submits;
            settle(&r, 20);
            assert(r.sim->submits <= before + 1u); /* nothing to gain: a retry at most */
        }
        if (sc->rows[0] == 2000u) {
            assert(r.sim->submits == 0u); /* too small: the device is never called */
        }
        free(r.sim);
    }

    /* The device slows down in the middle of a run, then recovers. */
    {
        Scenario sc = SCENARIOS[0];
        Run r;
        run_init(&r, &sc);
        uint64_t fast = settle(&r, 20);
        r.sim->kernel[0].dev_ps = 100000;
        settle(&r, 300); /* past the next measure of the costs */
        uint64_t slow = 0u;
        for (int t = 0; t < 32; ++t) {
            slow += run_wave(&r);
        }
        slow /= 32u;
        assert(slow <= model_ps(&sc, 0, 0u) + model_ps(&sc, 0, 0u) / 20u);
        r.sim->kernel[0].dev_ps = 1000;
        uint64_t again = settle(&r, 600); /* found again by the periodic probe */
        assert(again <= fast + fast / 20u);
        printf("device drift: fast %llu, after slowdown %llu, after recovery %llu\n",
               (unsigned long long)(fast / 1000000u), (unsigned long long)(slow / 1000000u),
               (unsigned long long)(again / 1000000u));
        free(r.sim);
    }

    /* Each side disturbs the other: the CPU rows get four times slower while
     * the device works, which the per-row costs cannot describe. */
    {
        Scenario sc = SCENARIOS[1];
        sc.dev_ps[0] = 20000;
        Run r;
        run_init(&r, &sc);
        r.sim->disturb = 4u;
        settle(&r, 70);
        uint64_t sum = 0u;
        for (int t = 0; t < 32; ++t) {
            sum += run_wave(&r);
        }
        uint64_t cpu = model_ps(&sc, 0, 0u);
        printf("sides disturbing each other: %llu against %llu on the CPU alone\n",
               (unsigned long long)(sum / 32u / 1000000u), (unsigned long long)(cpu / 1000000u));
        assert(sum / 32u <= cpu + cpu / 20u);
        free(r.sim);
    }

    /* Loop times measured on real machines, in ms for the whole loop: CPU, then
     * device with its copies, then both at once (slower than the model says).
     * Measuring is free, the faster side is reached within a few calls, and the
     * device is not used again where it loses. */
    {
        static const Scenario REAL[] = {
            /* Apple M1: CPU 31, card 24 */
            {"M1, first measures", 1, {100000}, {310000}, {40000}, {100000}, {97000}, 500000000},
            /* i7-12700K and Arc A380: CPU 11, card 22 to 25 */
            {"i7 and Arc A380", 1, {100000}, {110000}, {40000}, {160000}, {30000}, 200000000},
            /* M1 again: CPU 28.8, card 23.8, the small runs look slow */
            {"M1, card looks slow", 1, {100000}, {288000}, {40000}, {100000}, {98000}, 500000000},
            /* M1: the first send of a size takes 40, the next ones 24, CPU 29 */
            {"M1, first send cold", 1, {100000}, {290000}, {40000}, {100000}, {95000}, 500000000},
        };
        for (size_t i = 0u; i < sizeof(REAL) / sizeof(REAL[0]); ++i) {
            const Scenario *sc = &REAL[i];
            uint64_t cpu = model_ps(sc, 0, 0u);
            uint64_t dev = model_ps(sc, 0, sc->rows[0]);
            uint64_t faster = dev < cpu ? dev : cpu;
            Run r;
            run_init(&r, sc);
            r.sim->disturb = 3u;
            r.sim->drag = true;
            r.sim->small = i == 2u ? 160u : 100u;
            r.sim->loop_rows = sc->rows[0];
            r.sim->cold_ps = i == 3u ? 160000u : 0u;
            uint64_t first = run_wave(&r);
            assert(r.sim->real_rows == 0u && first <= cpu + cpu / 3u); /* free: a trial only drags */
            settle(&r, 19); /* two real calls for each way worth timing */
            uint64_t sum = 0u;
            int strays = 0;
            for (int t = 0; t < 40; ++t) { /* no retry in this window */
                sum += run_wave(&r);
                strays += r.work[0].device_rows != (dev < cpu ? sc->rows[0] : 0u);
            }
            assert(strays <= 2); /* at most one late two-call trial of both */
            uint64_t long_run = 0u;
            for (int t = 0; t < 1024; ++t) { /* retries and new measures included */
                long_run += run_wave(&r);
            }
            printf("%-26s CPU %llu, card %llu, first call %llu, then %llu, over 1024 calls %llu\n", sc->name,
                   (unsigned long long)(cpu / 1000000u), (unsigned long long)(dev / 1000000u),
                   (unsigned long long)(first / 1000000u), (unsigned long long)(sum / 40u / 1000000u),
                   (unsigned long long)(long_run / 1024u / 1000000u));
            assert(sum / 40u <= faster + faster / 12u);
            assert(long_run / 1024u <= faster + faster / 25u);
            free(r.sim);
        }
    }

    /* A card forty times slower than the CPU: the check beside the CPU, on a
     * quarter of the rows, is given up after three CPU calls, and paid once in a
     * short loop. */
    {
        static const Scenario SLOW = {"slow card", 1, {100000}, {100000}, {4000000}, {0}, {1000}, 100000000};
        Run r;
        run_init(&r, &SLOW);
        uint64_t cpu = model_ps(&SLOW, 0, 0u);
        uint64_t worst = 0u;
        for (int t = 0; t < 40; ++t) {
            uint64_t x = run_wave(&r);
            worst = x > worst ? x : worst;
        }
        assert(r.sim->real_rows == 0u);
        printf("%-26s CPU %llu, worst of 40 calls %llu\n", SLOW.name, (unsigned long long)(cpu / 1000000u),
               (unsigned long long)(worst / 1000000u));
        assert(worst <= cpu * 3u + cpu / 10u);
        uint64_t long_run = 0u;
        for (int t = 0; t < 1000; ++t) {
            long_run += run_wave(&r);
        }
        assert(long_run <= 1050u * cpu && r.sim->real_rows == 0u);
        assert(r.sim->dropped > 0u); /* some trials outlived their call */
        free(r.sim);
    }

    /* A device that computes other bits is found by the trial and never used. */
    {
        Run r;
        run_init(&r, &SCENARIOS[0]);
        r.sim->wrong = true;
        settle(&r, 300);
        assert(r.sim->real_rows == 0u && r.group[0].banned == 1u && r.sim->submits == 1u);
        free(r.sim);
    }

    /* A device wrong on some rows only, the last ones or a few in the middle:
     * the checks cover every row before any of its results is used. */
    {
        static const uint64_t BAD[3][2] = {{99900, 100000}, {30100, 30200}, {0, 100}};
        for (size_t i = 0u; i < 3u; ++i) {
            Run r;
            run_init(&r, &SCENARIOS[0]);
            r.sim->wrong_from = BAD[i][0];
            r.sim->wrong_to = BAD[i][1];
            settle(&r, 300); /* run_wave checks every row */
            assert(r.sim->real_rows == 0u && r.group[0].banned == 1u);
            free(r.sim);
        }
        Run r;
        run_init(&r, &SCENARIOS[0]);
        while (r.sim->real_rows == 0u) {
            run_wave(&r);
        }
        assert(r.sim->tried == SCENARIOS[0].rows[0]);
        free(r.sim);
    }

    /* Two traces from an M1, heavy kernels called 12 times: the card wins, its
     * sends vary by milliseconds, and small CPU slices run on one thread. Every
     * run must end on the card, and no call may cost much more than the CPU. */
    {
        static const Scenario NOISY[] = {
            {"M1 all pairs", 1, {16384}, {989000}, {232000}, {0}, {1000}, 200000000},
            {"M1 bench", 1, {100000}, {300000}, {234000}, {0}, {2000}, 200000000},
        };
        for (size_t i = 0u; i < 2u; ++i) {
            const Scenario *sc = &NOISY[i];
            uint64_t cpu = model_ps(sc, 0, 0u);
            int on_card = 0;
            uint64_t worst = 0u;
            for (uint64_t seed = 1u; seed <= 10u; ++seed) {
                Run r;
                run_init(&r, sc);
                r.sim->grain_rows = 512u;
                r.sim->alone = 8u;
                r.sim->jitter_ps = 2800000000u; /* up to 2.8 ms */
                r.sim->seed = seed;
                r.sim->drag = true;
                for (int t = 0; t < 12; ++t) {
                    uint64_t before = r.sim->submits;
                    uint64_t x = run_wave(&r);
                    worst = x > worst ? x : worst;
                    /* one run, or the four of a check */
                    assert(r.sim->submits - before <= 4u);
                    if (i == 0u && t >= 6) { /* four times faster: two CPU calls, four checks, the card */
                        assert(r.work[0].device_rows >= sc->rows[0] / 2u);
                    }
                }
                on_card += r.work[0].device_rows >= sc->rows[0] / 2u; /* alone or with help */
                free(r.sim);
            }
            printf("%-26s CPU %llu, on the card in %d runs of 10, worst call %llu\n", sc->name,
                   (unsigned long long)(cpu / 1000000u), on_card, (unsigned long long)(worst / 1000000u));
            assert(on_card == 10);
            assert(worst <= cpu + cpu * 2u / 5u);
        }
    }

    /* A card that starts slowly after sitting idle, and only beats the CPU once
     * it has had a few calls in a row. */
    {
        static const Scenario RAMP = {"M1 bench, card cools", 1, {100000}, {274000}, {234000}, {0}, {2000}, 200000000};
        Run r;
        run_init(&r, &RAMP);
        r.sim->ramp = 20u;
        r.sim->disturb = 2u; /* shared memory: a split gains nothing */
        uint64_t cpu = model_ps(&RAMP, 0, 0u);
        uint64_t last = 0u;
        for (int t = 0; t < 20; ++t) {
            last = run_wave(&r);
        }
        printf("%-26s CPU %llu, call 20 %llu\n", RAMP.name, (unsigned long long)(cpu / 1000000u),
               (unsigned long long)(last / 1000000u));
        assert(r.work[0].device_rows == RAMP.rows[0] && last < cpu - cpu / 10u);
        free(r.sim);
    }

    /* A card barely faster than the CPU, whose first large copy back takes
     * four calls' worth (i7 and Arc A380). It is paid twice here, once for the
     * checks' size and once for the whole loop's, and what follows
     * stays within the margin of the trials. */
    {
        static const Scenario LATE = {"barely faster, slow copy", 1, {16384}, {342000}, {270000}, {20000}, {15000},
                                      100000000};
        Run r;
        run_init(&r, &LATE);
        r.sim->cold_back_ps = UINT64_C(22000000000);
        uint64_t cpu = model_ps(&LATE, 0, 0u);
        uint64_t twelve = 0u;
        for (int t = 0; t < 12; ++t) {
            twelve += run_wave(&r);
        }
        uint64_t later = 0u;
        for (int t = 0; t < 1024; ++t) {
            later += run_wave(&r);
        }
        printf("%-26s CPU %llu, 12 calls %llu, then %llu per call\n", LATE.name,
               (unsigned long long)(cpu / 1000000u), (unsigned long long)(twelve / 1000000u),
               (unsigned long long)(later / 1024u / 1000000u));
        assert(twelve <= 12u * cpu + r.sim->cold_back_ps * 2u + cpu * 2u);
        assert(later / 1024u < cpu); /* and the card is still found */
        free(r.sim);
    }

    /* Cards that lost the race or the margin: one about as fast as the CPU,
     * whose whole-call trial ends just after it (i7 and Arc A380), and one
     * whose first large copy back costs more than a call (M1). Both get to run
     * beside the CPU, every time. */
    {
        static const Scenario CLOSE[] = {
            {"card as fast as the CPU", 1, {16384}, {323000}, {275000}, {0}, {10000}, 700000000},
            {"costly first copy back", 1, {100000}, {275000}, {260000}, {0}, {2000}, 200000000},
        };
        for (size_t i = 0u; i < 2u; ++i) {
            const Scenario *sc = &CLOSE[i];
            uint64_t cpu = model_ps(sc, 0, 0u);
            int on_card = 0;
            for (uint64_t seed = 1u; seed <= 20u; ++seed) {
                Run r;
                run_init(&r, sc);
                r.sim->jitter_ps = 1000000000u;
                r.sim->seed = seed;
                r.sim->drag = true;
                r.sim->cold_back_ps = i == 0u ? UINT64_C(2000000000) : UINT64_C(35000000000);
                settle(&r, 45);
                on_card += r.work[0].device_rows >= sc->rows[0] / 4u;
                free(r.sim);
            }
            printf("%-26s CPU %llu, on the card in %d runs of 20\n", sc->name,
                   (unsigned long long)(cpu / 1000000u), on_card);
            assert(on_card == 20);
        }
    }

    /* A card 1.4 times slower than a CPU that starts slowly after sitting idle:
     * the slow calls that follow a run on the card must not get it kept. */
    {
        static const Scenario NAPS = {"card slower, CPU naps", 1, {16384}, {600000}, {840000}, {0}, {10000},
                                      500000000};
        Run r;
        run_init(&r, &NAPS);
        r.sim->naps = true;
        r.sim->disturb = 4u;
        settle(&r, 100);
        uint64_t sum = 0u;
        for (int t = 0; t < 40; ++t) {
            sum += run_wave(&r);
        }
        uint64_t cpu = model_ps(&NAPS, 0, 0u);
        printf("%-26s CPU %llu, then %llu per call\n", NAPS.name, (unsigned long long)(cpu / 1000000u),
               (unsigned long long)(sum / 40u / 1000000u));
        assert(sum / 40u <= cpu + cpu / 10u);
        free(r.sim);
    }

    /* The whole calls measured on both machines, in ms per loop. An i7 with an
     * Arc A380: all pairs 5.6 on the CPU and 4.7 on the card, 15.4 once the
     * card has rested; bench 9.8 and 22.2, 29.2. The CPU starts slowly again
     * after a call left to the card. An M1: bench 26 and 23.5, 40 after a rest,
     * with a first copy back that costs 50 more. The calls follow each other or
     * come 150 ms apart. Whatever the device, the loop as a whole takes no more
     * than 5 % over the CPU alone, and a faster device is found. */
    {
        static const uint64_t PAIRS[5] = {0, 50, 750, 3400, 10700};
        static const uint64_t BENCH_I7[5] = {0, 0, 2800, 5900, 7000};
        static const uint64_t BENCH_M1[5] = {0, 100, 5500, 16500, 16500};
        static const struct {
            Scenario sc;
            const uint64_t *sleep;
            uint64_t pause_ms, cold_back_ms;
            bool naps, on_card, heavy;
        } REST[] = {
            {{"i7 all pairs", 1, {16384}, {342000}, {287000}, {0}, {0}, 0}, PAIRS, 0, 0, true, true, false},
            {{"i7 all pairs, 150 ms apart", 1, {16384}, {342000}, {287000}, {0}, {0}, 0}, PAIRS, 150, 0, false, false, false},
            {{"i7 bench", 1, {100000}, {98000}, {222000}, {0}, {0}, 0}, BENCH_I7, 0, 0, true, false, false},
            {{"i7 bench, 150 ms apart", 1, {100000}, {98000}, {222000}, {0}, {0}, 0}, BENCH_I7, 150, 0, false, false, false},
            {{"M1 bench", 1, {100000}, {260000}, {235000}, {0}, {0}, 0}, BENCH_M1, 0, 50, false, true, false},
            {{"M1 bench, 150 ms apart", 1, {100000}, {260000}, {235000}, {0}, {0}, 0}, BENCH_M1, 150, 0, false, false, false},
            /* the hint: many turns per byte, whether the card turns out faster or not */
            {{"i7 all pairs, hinted", 1, {16384}, {342000}, {287000}, {0}, {0}, 0}, PAIRS, 0, 0, true, true, true},
            {{"hinted, 150 ms apart", 1, {16384}, {342000}, {287000}, {0}, {0}, 0}, PAIRS, 150, 0, false, false, true},
            {{"hinted, card 5x slower", 1, {16384}, {342000}, {1710000}, {0}, {0}, 0}, PAIRS, 0, 0, true, false, true},
            {{"hinted, card 3x slower", 1, {16384}, {342000}, {1026000}, {0}, {0}, 0}, PAIRS, 0, 0, true, false, true},
            {{"hinted, slow and asleep", 1, {16384}, {342000}, {1710000}, {0}, {0}, 0}, PAIRS, 150, 0, false, false, true},
            {{"M1 bench, hinted", 1, {100000}, {260000}, {235000}, {0}, {0}, 0}, BENCH_M1, 0, 50, false, true, true},
        };
        for (size_t i = 0u; i < sizeof(REST) / sizeof(REST[0]); ++i) {
            const Scenario *sc = &REST[i].sc;
            uint64_t cpu = model_ps(sc, 0, 0u);
            Run r;
            run_init(&r, sc);
            r.split.budget_permille = 0u; /* the default: 3 % of the CPU time done */
            r.split.heavy = REST[i].heavy;
            r.sim->sleep_us = REST[i].sleep;
            r.sim->naps = REST[i].naps;
            r.sim->disturb = REST[i].sleep == BENCH_M1 ? 2u : 0u; /* an M1 shares its memory: a split gains nothing */
            r.sim->drag = true;
            r.sim->cold_back_ps = REST[i].cold_back_ms * UINT64_C(1000000000);
            /* totals after 45, 200 and 1000 calls, against the CPU alone */
            uint64_t sum = 0u, at[3] = {0u, 0u, 0u}, worst = 0u;
            int first_use = -1;
            for (int t = 0; t < 1000; ++t) {
                r.sim->now_ps += REST[i].pause_ms * UINT64_C(1000000000);
                uint64_t call = run_wave(&r);
                if (first_use < 0 && r.work[0].device_rows != 0u) {
                    first_use = t + 1;
                }
                worst = call > worst ? call : worst;
                sum += call;
                at[0] = t == 44 ? sum : at[0];
                at[1] = t == 199 ? sum : at[1];
                at[2] = t == 999 ? sum : at[2];
            }
            printf("%-26s of the CPU alone: 45 calls %llu %%, 200 calls %llu %%, 1000 calls %llu %%; device from call %d, "
                   "worst %llu (CPU %llu)\n",
                   sc->name, (unsigned long long)(at[0] / (cpu / 100u * 45u)),
                   (unsigned long long)(at[1] / (cpu / 100u * 200u)), (unsigned long long)(at[2] / (cpu / 100u * 1000u)),
                   first_use, (unsigned long long)(worst / 1000000u), (unsigned long long)(cpu / 1000000u));
            /* A hint given to a loop whose device is no faster may cost its
             * cold start and its trials by call 45: 7.5 % here. */
            assert(at[0] <= cpu * 45u + cpu * 45u / (REST[i].heavy ? 13u : 20u));
            assert(at[1] <= cpu * 200u + cpu * 200u / 20u);
            assert(at[2] <= cpu * 1000u + cpu * 1000u / 30u);
            if (REST[i].on_card) {
                assert(at[2] < cpu * 1000u - cpu * 50u); /* and the device is found */
            }
            if (i == 6u) { /* hinted and faster: found early, ahead within 45 calls */
                assert(first_use > 0 && first_use <= 25 && at[0] < cpu * 45u);
            }
            free(r.sim);
        }
    }

    /* A card still slow on the run after the one that woke it (an i7's card on a
     * loop of 6 ms: sends of 1024 rows and no measure in 1000 calls). One late
     * check must not send it back to sleep for eight calls. */
    {
        Scenario sc = {"slow to wake twice", 1, {16384}, {342000}, {80000}, {0}, {0}, 100000000};
        uint64_t cpu = model_ps(&sc, 0, 0u);
        Run r;
        run_init(&r, &sc);
        r.split.budget_permille = 0u;
        r.sim->wake_ps = UINT64_C(14000000000); /* 14 ms, over twice the call */
        r.sim->wake_runs = 2u;
        uint64_t sum = 0u;
        int first_use = -1;
        for (int t = 0; t < 1000; ++t) {
            uint64_t call = run_wave(&r);
            if (first_use < 0 && r.work[0].device_rows != 0u) {
                first_use = t + 1;
            }
            sum += call;
        }
        printf("%-26s of the CPU alone: 1000 calls %llu %%; device from call %d\n", sc.name,
               (unsigned long long)(sum / (cpu / 100u * 1000u)), first_use);
        assert(first_use > 0 && first_use <= 100);
        assert(sum < cpu * 1000u - cpu * 100u);
        free(r.sim);
    }

    /* That card slow to raise its clock, as in the launches that ended without
     * it: 4 to 8 times as slow cold, back to full speed only with work. Its time
     * alone is a raced one, near twice the CPU's whatever it would take, so a
     * share of both worked out from it would leave the card the longer side. */
    {
        static const uint64_t COLD[5][2] = {{400, 20}, {400, 200}, {600, 200}, {800, 200}, {400, 666}};
        for (size_t i = 0u; i < 5u; ++i) {
            Scenario sc = {"", 1, {16384}, {342000}, {291000}, {0}, {0}, 100000000};
            uint64_t cpu = model_ps(&sc, 0, 0u);
            Run r;
            run_init(&r, &sc);
            r.split.budget_permille = 0u;
            r.split.heavy = true;
            r.sim->wake_ps = UINT64_C(8000000000);
            r.sim->wake_runs = 1u;
            r.sim->cold_percent = COLD[i][0];
            r.sim->cold_for_ps = COLD[i][1] * UINT64_C(1000000000);
            uint64_t sum = 0u, at[3] = {0u, 0u, 0u};
            for (int t = 0; t < 1000; ++t) {
                sum += run_wave(&r);
                at[0] = t == 44 ? sum : at[0];
                at[1] = t == 199 ? sum : at[1];
                at[2] = t == 999 ? sum : at[2];
            }
            printf("card %llux cold, warm after %3llu ms: of the CPU alone: 45 calls %llu %%, 200 calls %llu %%, "
                   "1000 calls %llu %%\n",
                   (unsigned long long)(COLD[i][0] / 100u), (unsigned long long)COLD[i][1],
                   (unsigned long long)(at[0] / (cpu / 100u * 45u)), (unsigned long long)(at[1] / (cpu / 100u * 200u)),
                   (unsigned long long)(at[2] / (cpu / 100u * 1000u)));
            assert(at[0] < cpu * 45u + cpu * 45u / 20u && at[1] < cpu * 200u && at[2] < cpu * 600u);
            free(r.sim);
        }
    }

    /* The same card as traced on a loop of 16384 x 16384: 2.7 ms to start a send
     * of any size, 4.8 ms for the whole loop, and 8 ms more on each of the two
     * sends after a rest. Hinted as the runtime hints it. */
    for (int heavy = 0; heavy < 2; ++heavy) {
        Scenario sc = {"", 1, {16384}, {342000}, {128000}, {0}, {0}, 100000000};
        uint64_t cpu = model_ps(&sc, 0, 0u);
        Run r;
        run_init(&r, &sc);
        r.split.budget_permille = 0u;
        r.split.heavy = heavy != 0;
        r.sim->job_ps = UINT64_C(2700000000);
        r.sim->wake_ps = UINT64_C(8000000000);
        r.sim->wake_runs = 2u;
        uint64_t sum = 0u, at[3] = {0u, 0u, 0u};
        int first_use = -1;
        for (int t = 0; t < 1000; ++t) {
            uint64_t call = run_wave(&r);
            if (first_use < 0 && r.work[0].device_rows != 0u) {
                first_use = t + 1;
            }
            sum += call;
            at[0] = t == 44 ? sum : at[0];
            at[1] = t == 199 ? sum : at[1];
            at[2] = t == 999 ? sum : at[2];
        }
        printf("%-26s of the CPU alone: 45 calls %llu %%, 200 calls %llu %%, 1000 calls %llu %%; device from call %d\n",
               heavy ? "i7 as traced, hinted" : "i7 as traced",
               (unsigned long long)(at[0] / (cpu / 100u * 45u)), (unsigned long long)(at[1] / (cpu / 100u * 200u)),
               (unsigned long long)(at[2] / (cpu / 100u * 1000u)), first_use);
        assert(first_use > 0 && first_use <= (heavy ? 25 : 100));
        assert(at[0] <= cpu * 45u && at[2] < cpu * 750u);
        free(r.sim);
    }

    /* A bad period on that i7: every send to the card takes far longer for as
     * long as the run lasts, whether from a late start or a low clock. */
    {
        static const uint64_t BAD[5][3] = {/* to start us, percent, card ps a row */
                                           {6700, 100, 287000}, {3000, 100, 287000}, {0, 700, 287000},
                                           {0, 400, 287000},    {0, 200, 287000}};
        for (size_t i = 0u; i < 5u; ++i) {
            Scenario sc = {"", 1, {16384}, {323000}, {BAD[i][2]}, {0}, {0}, 100000000};
            uint64_t cpu = model_ps(&sc, 0, 0u);
            Run r;
            run_init(&r, &sc);
            r.split.budget_permille = 0u;
            r.split.heavy = true;
            r.sim->job_ps = BAD[i][0] * UINT64_C(1000000);
            r.sim->cold_percent = BAD[i][1] > 100u ? BAD[i][1] : 0u;
            r.sim->cold_for_ps = UINT64_C(1000000000000000);
            uint64_t sum = 0u, at[3] = {0u, 0u, 0u};
            int first_use = -1;
            for (int t = 0; t < 1000; ++t) {
                sum += run_wave(&r);
                if (first_use < 0 && r.work[0].device_rows != 0u) {
                    first_use = t + 1;
                }
                at[0] = t == 44 ? sum : at[0];
                at[1] = t == 199 ? sum : at[1];
                at[2] = t == 999 ? sum : at[2];
            }
            printf("bad period, %4llu us to start, %llux slow: of the CPU alone: 45 calls %llu %%, 200 calls %llu %%, 1000 calls "
                   "%llu %%; device from call %d\n",
                   (unsigned long long)BAD[i][0], (unsigned long long)(BAD[i][1] / 100u),
                   (unsigned long long)(at[0] / (cpu / 100u * 45u)), (unsigned long long)(at[1] / (cpu / 100u * 200u)),
                   (unsigned long long)(at[2] / (cpu / 100u * 1000u)), first_use);
            /* a card that cannot help costs its trials, and no more */
            assert(at[0] <= cpu * 45u + cpu * 45u / 13u && at[1] <= cpu * 200u + cpu * 200u / 33u);
            if (BAD[i][1] == 700u) { /* as traced: too slow alone, of use beside the CPU */
                assert(first_use > 0 && first_use <= 25 && at[1] < cpu * 190u);
            }
            free(r.sim);
        }
    }

    /* Where asked (long_cpu_ns), a call long enough to pay for the device by
     * itself (here 500 ms on the CPU) takes it in at once. Called once, a loop
     * with a faster device gains; with a slower or a wrong one it loses little.
     * Only a sixteenth of the rows is checked then, so this is off by default:
     * a device wrong on the other rows alone would go unseen. */
    {
        static const struct {
            const char *name;
            uint64_t dev_ps, allowed_permille; /* of the CPU's time */
            uint64_t wrong_from;               /* 100000 = none */
            bool fail;
        } ONCE[] = {
            {"one long call, card 3x", 1600000, 450, 100000, false},
            {"one long call, card as fast", 5000000, 700, 100000, false},
            {"one long call, card 10x slow", 50000000, 1150, 100000, false},
            {"one long call, card 40x slow", 200000000, 1250, 100000, false},
            {"one long call, wrong bits", 1600000, 1100, 0, false},
            {"one long call, last rows wrong", 1600000, 1100, 99900, false},
            {"one long call, card fails", 1600000, 1200, 100000, true},
        };
        for (size_t i = 0u; i < sizeof(ONCE) / sizeof(ONCE[0]); ++i) {
            Scenario sc = {ONCE[i].name, 1, {100000}, {5000000}, {0}, {0}, {2000}, 100000000};
            sc.dev_ps[0] = ONCE[i].dev_ps;
            uint64_t cpu = model_ps(&sc, 0, 0u);
            Run r;
            run_init(&r, &sc);
            r.split.long_cpu_ns = UINT64_C(200000000);
            r.sim->wrong_from = ONCE[i].wrong_from;
            r.sim->wrong_to = 100000;
            r.sim->fail = ONCE[i].fail;
            uint64_t took = run_wave(&r); /* checks every row */
            printf("%-30s CPU %llu, took %llu, card %llu rows\n", sc.name, (unsigned long long)(cpu / 1000000u),
                   (unsigned long long)(took / 1000000u), (unsigned long long)r.work[0].device_rows);
            assert(took <= cpu / 1000u * ONCE[i].allowed_permille);
            assert(r.group[0].banned == (ONCE[i].wrong_from < 100000u ? 1u : 0u));
            if (ONCE[i].wrong_from < 100000u) {
                assert(r.sim->real_rows == 0u);
            }
            free(r.sim);
        }
    }

    /* The device is dropped in the middle of a long call: what is left goes to
     * the CPU at once. Each run of CPU rows costs 5 ms on top here. */
    {
        Scenario sc = {"dropped mid-call", 1, {100000}, {5000000}, {1600000}, {0}, {2000}, 100000000};
        Run r;
        run_init(&r, &sc);
        r.split.long_cpu_ns = UINT64_C(200000000);
        r.sim->run_ps = UINT64_C(5000000000);
        r.sim->sags_after = 5u; /* the four checks and one run are fine */
        uint64_t took = run_wave(&r);
        uint64_t cpu = model_ps(&sc, 0, 0u);
        printf("%-30s CPU %llu, took %llu\n", sc.name, (unsigned long long)(cpu / 1000000u),
               (unsigned long long)(took / 1000000u));
        assert(r.sim->submits > 4u + 1u && took <= cpu + cpu / 5u);
        free(r.sim);
    }

    /* By default a first long call leaves the device alone, whatever rows it
     * would get wrong. */
    {
        Scenario sc = {"long call, default", 1, {100000}, {5000000}, {1600000}, {0}, {2000}, 100000000};
        Run r;
        run_init(&r, &sc);
        r.sim->wrong_from = 30000;
        r.sim->wrong_to = 30001;
        run_wave(&r); /* checks every row */
        assert(r.sim->submits == 0u);
        free(r.sim);
    }

    /* A device that starts computing other bits once in use, on rows of later
     * inputs: a check now and then finds it, and the checks cost under 1 %. */
    {
        static const uint64_t BAD[3][2] = {{99999, 100000}, {50000, 50001}, {0, 1}};
        Run r;
        run_init(&r, &SCENARIOS[3]);
        settle(&r, 100);
        uint64_t total = 0u;
        uint64_t checks = r.group[0].rechecks;
        for (int t = 0; t < 4000; ++t) {
            total += run_wave(&r);
        }
        checks = (uint8_t)(r.group[0].rechecks - checks);
        printf("rechecks: %llu in 4000 calls, %llu us each, %llu us in all\n", (unsigned long long)checks,
               (unsigned long long)(r.group[0].check_ps / 1000000u), (unsigned long long)(total / 1000000u));
        assert(r.work[0].device_rows != 0u && checks >= 8u);
        assert(checks * r.group[0].check_ps <= total / 90u);
        free(r.sim);
        for (size_t i = 0u; i < 3u; ++i) { /* one row, wherever it is */
            run_init(&r, &SCENARIOS[3]);
            settle(&r, 100);
            r.sim->wrong_from = BAD[i][0];
            r.sim->wrong_to = BAD[i][1];
            int calls = 0;
            while (r.group[0].banned == 0u && calls < 4000) {
                memset(r.sim->kernel[0].out, 0, sizeof(r.sim->kernel[0].out));
                r.work[0] = (ZcSplitWork){.group = &r.group[0], .rows = SCENARIOS[3].rows[0]};
                zc_split_wave(&r.split, r.work, 1u);
                ++calls;
            }
            printf("one row wrong from then on: found after %d calls\n", calls);
            assert(r.group[0].banned == 1u);
            settle(&r, 5); /* and every row is right again */
            free(r.sim);
        }
    }

    /* Three long calls then short ones: the rows not yet checked are, before
     * the rule on whole calls uses the device. */
    {
        Scenario sc = {"long calls", 1, {100000}, {5000000}, {1600000}, {0}, {2000}, 100000000};
        Run r;
        run_init(&r, &sc);
        r.split.long_cpu_ns = UINT64_C(200000000);
        for (int t = 0; t < 3; ++t) {
            assert(run_wave(&r) < model_ps(&sc, 0, 0u) / 2u);
        }
        uint64_t tried = r.sim->tried;
        assert(tried < sc.rows[0] / 4u && r.group[0].checked != 0xFFFFu);
        settle(&r, 20);
        assert(r.group[0].checked == 0xFFFFu && r.sim->tried > tried && r.work[0].device_rows != 0u);
        free(r.sim);
    }

    /* Without trials the probes are real rows, measured with the CPU idle. */
    for (size_t i = 0u; i < 4u; ++i) {
        const Scenario *sc = &SCENARIOS[i];
        Run r;
        run_init(&r, sc);
        r.device.try_submit = NULL;
        r.device.try_collect = NULL;
        settle(&r, 70);
        uint64_t got = 0u;
        for (int t = 0; t < 32; ++t) {
            got += run_wave(&r);
        }
        int g;
        uint64_t k, best;
        best_fixed(sc, &g, &k, &best);
        printf("real probes, %-28s %llu against %llu at best\n", sc->name,
               (unsigned long long)(got / 32u / 1000000u), (unsigned long long)(best / 1000000u));
        assert(got / 32u <= best + best / 12u);
        free(r.sim);
    }

    /* A refusing or failing device changes the time, never the rows. */
    {
        Run r;
        run_init(&r, &SCENARIOS[0]);
        settle(&r, 10);
        r.sim->refuse = true;
        uint64_t t = settle(&r, 3);
        assert(t == model_ps(&SCENARIOS[0], 0, 0u));
        free(r.sim);

        run_init(&r, &SCENARIOS[0]);
        settle(&r, 10);
        r.sim->fail = true;
        uint64_t before = r.sim->submits;
        settle(&r, 5); /* run_wave checks that the CPU redid the rows */
        assert(r.sim->submits == before + 1u && r.work[0].device_rows == 0u);
        free(r.sim);
    }
    printf("ok\n");
    return 0;
}
