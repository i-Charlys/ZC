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
    uint64_t slow = k->sim->ticket != 0u && k->sim->disturb != 0u ? k->sim->disturb : 1u;
    k->sim->now_ps += count * k->cpu_ps * slow;
}

static uint64_t dev_submit(void *ctx, uint32_t group, uint64_t first, uint64_t count) {
    Sim *s = ctx;
    if (s->refuse || s->ticket != 0u) {
        return 0u;
    }
    assert(first % 256u == 0u && group < KERNELS);
    Kernel *k = &s->kernel[group];
    s->group = group;
    s->first = first;
    s->count = count;
    uint64_t percent = s->small != 0u && count < s->loop_rows / 8u ? s->small : 100u;
    s->ready_ps = s->now_ps + s->launch_ps + count * (k->move_ps + k->dev_ps) * percent / 100u;
    s->ticket = ++s->submits;
    return s->ticket;
}

/* Polling is what makes time pass while the host has nothing else to do. */
static bool dev_done(void *ctx, uint64_t ticket) {
    Sim *s = ctx;
    assert(s->ticket == ticket);
    if (s->now_ps >= s->ready_ps) {
        return true;
    }
    s->now_ps = s->ready_ps;
    return false;
}

static bool dev_collect(void *ctx, uint64_t ticket, uint64_t *transfer_ns, uint64_t *compute_ns) {
    Sim *s = ctx;
    assert(s->ticket == ticket);
    s->ticket = 0u;
    if (s->now_ps < s->ready_ps) {
        s->now_ps = s->ready_ps;
    }
    if (s->fail) {
        return false;
    }
    for (uint64_t i = s->first; i < s->first + s->count; ++i) {
        s->kernel[s->group].out[i] += value(s->group, i);
    }
    s->now_ps += s->count * s->kernel[s->group].back_ps;
    *transfer_ns = 0u;
    *compute_ns = 0u;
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
    r->device = (ZcDevice){r->sim, dev_submit, dev_done, dev_collect};
    r->split.device = &r->device;
    r->split.now_ns = sim_now;
    r->split.clock_ctx = r->sim;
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
        settle(&r, 40);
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
            assert(r.sim->submits == before); /* nothing to gain: left alone */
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
        settle(&r, 40);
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

    /* Loop times measured on two real machines (ms for the whole loop: CPU,
     * then device with its copies). The very first call must already end on the
     * faster side, and stay there although splitting goes badly on the first. */
    {
        static const Scenario REAL[] = {
            /* Apple M1: 31 on the CPU, 24 on the card */
            {"M1, first call and after", 1, {100000}, {310000}, {40000}, {100000}, {97000}, 500000000},
            /* i7-12700K and Arc A380: 11 on the CPU, 22 to 25 on the card */
            {"i7 and Arc A380", 1, {100000}, {110000}, {40000}, {160000}, {30000}, 200000000},
        };
        for (size_t i = 0u; i < 2u; ++i) {
            const Scenario *sc = &REAL[i];
            uint64_t cpu = model_ps(sc, 0, 0u);
            uint64_t dev = model_ps(sc, 0, sc->rows[0]);
            Run r;
            run_init(&r, sc);
            r.sim->disturb = 3u; /* both at once does badly, as on the M1 */
            uint64_t first = run_wave(&r);
            uint64_t rest = r.work[0].hi - r.work[0].lo;
            assert(r.work[0].device_rows == (dev < cpu ? rest : 0u));
            uint64_t later = 0u;
            for (int t = 0; t < 256; ++t) {
                later += run_wave(&r);
            }
            later /= 256u;
            printf("%-26s CPU %llu, card %llu, first call %llu, then %llu on average\n", sc->name,
                   (unsigned long long)(cpu / 1000000u), (unsigned long long)(dev / 1000000u),
                   (unsigned long long)(first / 1000000u), (unsigned long long)(later / 1000000u));
            uint64_t faster = dev < cpu ? dev : cpu;
            assert(later <= faster + faster / 20u);
            free(r.sim);
        }
    }

    /* Later measures on the same machines: splitting is worse than the faster
     * side alone, and on the M1 the probes make the card look slower than it is,
     * so that only a whole call on the card shows its worth. */
    {
        static const Scenario REAL[] = {
            /* CPU 28.8, card 23.8, both 28 */
            {"M1, card looks slow", 1, {100000}, {288000}, {40000}, {100000}, {98000}, 500000000},
            /* CPU 11, card 23, both 13.4 */
            {"i7 and Arc, both tempting", 1, {100000}, {110000}, {40000}, {160000}, {30000}, 200000000},
        };
        for (size_t i = 0u; i < 2u; ++i) {
            const Scenario *sc = &REAL[i];
            uint64_t cpu = model_ps(sc, 0, 0u);
            uint64_t dev = model_ps(sc, 0, sc->rows[0]);
            uint64_t faster = dev < cpu ? dev : cpu;
            Run r;
            run_init(&r, sc);
            r.sim->disturb = 3u;
            r.sim->small = i == 0u ? 160u : 100u;
            r.sim->loop_rows = sc->rows[0];
            settle(&r, 4); /* one call for each way worth timing */
            uint64_t sum = 0u;
            unsigned used = 0u;
            for (int t = 0; t < 48; ++t) { /* calls 5 to 52: no retry, no new measure */
                sum += run_wave(&r);
                used += r.work[0].device_rows == r.work[0].hi - r.work[0].lo;
                assert(r.work[0].device_rows == (dev < cpu ? r.work[0].hi - r.work[0].lo : 0u));
            }
            printf("%-26s CPU %llu, card %llu, calls 5 to 52 %llu, whole on the card %u/48\n", sc->name,
                   (unsigned long long)(cpu / 1000000u), (unsigned long long)(dev / 1000000u),
                   (unsigned long long)(sum / 48u / 1000000u), used);
            uint64_t long_run = 0u;
            for (int t = 0; t < 1024; ++t) { /* retries and new measures included */
                long_run += run_wave(&r);
            }
            assert(long_run / 1024u <= faster + faster / 25u);
            free(r.sim);
        }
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
