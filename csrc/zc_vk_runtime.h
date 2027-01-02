/*
 * zc_vk_runtime.h — run one `par(gpu)` loop on the CPU and a Vulkan device together.
 *
 * The rows [lo, mid) run on the CPU threads, the rows [mid, hi) run on Vulkan.
 * The compiler only calls this for loops whose result cannot depend on which
 * side ran a row (`zclang/gpu_vulkan.py`). When anything is missing or unusual
 * (no driver, indices out of bounds, overlapping slices, lost device) every row
 * runs on the CPU, which then behaves exactly like a normal loop.
 *
 * `libvulkan.so.1` is loaded at run time, so nothing is linked. No heap calls.
 *
 * To drive the device yourself (a scheduler that picks the side on its own):
 *   zc_vk_begin  copy the rows in and submit them, without waiting
 *   zc_vk_done   has the device finished?
 *   zc_vk_end    wait, copy the results back, report the measured times
 * One submission is in flight at a time: a second begin is refused, and done and
 * end belong to the thread that called begin.
 * The zc_vk_dev_* functions at the end give the same thing as plain
 * submit / done / collect callbacks.
 *
 * Environment:
 *   ZC_VK_SHARE=auto    (default) zc_split.h times the loop and picks the CPU alone,
 *                       Vulkan alone or both, per kernel and size
 *   ZC_VK_SHARE=both    the CPU takes rows from the front and Vulkan from the back,
 *                       each as fast as it goes, until they meet
 *   ZC_VK_SHARE=0..100  a fixed percent of the rows for Vulkan, or `vary`: another
 *                       way at each loop, so that rows change sides. 100 waits for
 *                       the device from the first loop, to time the card alone
 *   ZC_VK_MIN=rows      smallest run worth sending (default 65536)
 *   ZC_VK_WAIT=1        auto mode waits for the device to be set up (for tests)
 *   ZC_VK_DEVICE=N      physical device number (default: best non-CPU, else first)
 *   ZC_VK_THREADS=N     CPU threads for the rows and the copies (default: all cores)
 *   ZC_VK_TEAM=new|kept CPU threads started at each loop, or kept from one to the
 *                       next (default: each loop times both and goes by the faster)
 *   ZC_VK_BUDGET=turns  longest single send, in inner-loop turns (default 2^28):
 *                       longer work is cut so that the driver does not reset
 *   ZC_VK_CHUNK=rows    results come back in pieces of about this many rows while
 *                       the device computes the next ones (default 262144, 0 off)
 *   ZC_VK_TRACE=1       print on stderr which side ran which rows
 */
#ifndef ZC_VK_RUNTIME_H
#define ZC_VK_RUNTIME_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "zc_par_for.h"
#include "zc_split.h"

#if !defined(_WIN32)
#include <unistd.h>
#if defined(__linux__)
#include <sys/syscall.h>
#endif
#endif

#define ZC_VK_MAX_ARGS 16
#define ZC_VK_MAX_PUSH 32 /* 32-bit words, the minimum every device accepts */
#define ZC_VK_CMDS 256u   /* the most sends one run of rows is cut into */
#define ZC_VK_PIECES 16   /* at most this many pieces per loop */

/* One captured slice, in the order of the shader's bindings. */
typedef struct {
    void *data;
    uint64_t count;  /* elements of 4 bytes */
    int32_t min_off; /* indices used are i + min_off .. i + max_off */
    int32_t max_off;
    uint32_t written;
    uint64_t reach;     /* reads at other indices use elements [0, reach) */
    uint32_t no_window; /* never used at i + a constant */
} ZcVkArg;

/* Measured times of one submission, in nanoseconds. */
typedef struct {
    uint64_t copy_in_ns;
    uint64_t trip_ns;   /* submit to finished, as the host clock sees it */
    uint64_t device_ns; /* the shader alone, by the device clock; 0 if unknown or not believable */
    uint64_t elapsed_ns; /* submit to collect: never less than the shader time */
    uint64_t copy_out_ns;
} ZcVkTimes;

/* A submission in flight. */
typedef struct {
    struct ZcVkKernel_ *kernel;
    const ZcVkArg *args; /* must stay valid until zc_vk_end */
    uint64_t lo;
    uint64_t hi;
    uint64_t sent_ns;
    uint64_t piece_rows; /* rows per piece */
    uint32_t pieces;     /* 1 unless the results come back piece by piece */
    uint64_t back;       /* rows already copied back: [lo, back) */
    uint8_t blank;       /* warm-up: nothing copied in, nothing read back */
    uint8_t trial;       /* results compared with the host's and dropped */
    uint8_t same;        /* trial: every bit matched */
    uint32_t sends;      /* submissions the rows were cut into */
    ZcVkTimes times;
} ZcVkJob;

#if !defined(_WIN32) && defined(__has_include)
#if __has_include(<vulkan/vulkan.h>)
#define ZC_VK_AVAILABLE 1
#endif
#endif

#ifdef ZC_VK_AVAILABLE
#include <dlfcn.h>
#include <pthread.h>
#include <sched.h>
#define VK_NO_PROTOTYPES
#include <vulkan/vulkan.h>

#define ZC_VK_INSTANCE_FNS(X) \
    X(vkEnumeratePhysicalDevices) X(vkGetPhysicalDeviceProperties) \
    X(vkGetPhysicalDeviceMemoryProperties) X(vkGetPhysicalDeviceQueueFamilyProperties) \
    X(vkCreateDevice) X(vkGetDeviceProcAddr)
#define ZC_VK_DEVICE_FNS(X) \
    X(vkGetDeviceQueue) X(vkCreateShaderModule) X(vkCreateDescriptorSetLayout) \
    X(vkCreatePipelineLayout) X(vkCreateComputePipelines) X(vkCreateDescriptorPool) \
    X(vkAllocateDescriptorSets) X(vkUpdateDescriptorSets) X(vkCreateBuffer) \
    X(vkDestroyBuffer) X(vkGetBufferMemoryRequirements) X(vkAllocateMemory) \
    X(vkFreeMemory) X(vkBindBufferMemory) X(vkMapMemory) X(vkCreateCommandPool) \
    X(vkAllocateCommandBuffers) X(vkBeginCommandBuffer) X(vkEndCommandBuffer) \
    X(vkResetCommandBuffer) X(vkCmdBindPipeline) X(vkCmdBindDescriptorSets) \
    X(vkCmdPushConstants) X(vkCmdDispatchBase) X(vkCmdPipelineBarrier) \
    X(vkCreateQueryPool) X(vkCmdResetQueryPool) X(vkCmdWriteTimestamp) X(vkGetQueryPoolResults) \
    X(vkCreateFence) X(vkResetFences) X(vkQueueSubmit) X(vkWaitForFences) X(vkGetFenceStatus) \
    X(vkCreateEvent) X(vkResetEvent) X(vkGetEventStatus) X(vkCmdSetEvent)

#define ZC_VK_DECL(n) static PFN_##n zc_p_##n;
ZC_VK_INSTANCE_FNS(ZC_VK_DECL)
ZC_VK_DEVICE_FNS(ZC_VK_DECL)
#undef ZC_VK_DECL

static struct {
    int state; /* 0 not tried, 1 ready, -1 unusable */
    VkDevice dev;
    VkQueue queue;
    VkCommandBuffer cmd;                /* the first of `cmds` */
    VkCommandBuffer cmds[ZC_VK_CMDS];   /* one per send of a long run */
    VkFence fence;
    VkPhysicalDeviceMemoryProperties mem;
    VkPhysicalDeviceProperties props;
    VkQueryPool stamps; /* null when the queue has no timestamps */
    uint64_t launch_ns; /* last measured send + wake-up cost */
    int clock;          /* device timestamps: 1 believed, 0 not checked, -1 wrong */
    VkEvent piece[ZC_VK_PIECES]; /* set by the device as each piece is finished */
    uint32_t npieces;   /* events created */
    pthread_mutex_t lock; /* held from begin to end */
    int abandoned;        /* a run nobody waits for is still under way */
    int in_flight;        /* a run is submitted and not yet seen finished */
    uint64_t seen_ns;     /* when a CPU thread first saw it finished */
    pthread_mutex_t watch; /* the fence is read and reset under this one */
} zc_vk = {.lock = PTHREAD_MUTEX_INITIALIZER, .watch = PTHREAD_MUTEX_INITIALIZER};
#endif

/* Rows on threads kept from call to call, or on new ones? Which is faster
 * depends on the machine (new won by 11% on an i7-12700K, kept by 6% on an
 * Apple M1), and one run says little: so each loop goes by the median of the
 * last runs of each, and keeps trying the other one now and then. */
#define ZC_VK_TEAM_RUNS 5u
typedef struct {
    int64_t rows;      /* the size timed: the largest seen */
    uint32_t turns;    /* runs of that size */
    uint32_t kept;     /* the kind in use: 0 new threads, 1 kept ones */
    uint32_t count[2]; /* runs timed of each */
    uint64_t ns[2][ZC_VK_TEAM_RUNS];
} ZcVkTeamPick;

/* One shader. The compiler emits one static instance per loop. */
/* The program's own `par for` dispatcher, as a build without --vulkan runs it. */
typedef void (*ZcVkHostRun)(int64_t lo, int64_t hi, ZcParRangeFn fn, void *ctx, uint32_t *chunks);

typedef struct ZcVkKernel_ {
    const uint32_t *words;
    size_t bytes;
    uint32_t local;      /* rows per workgroup */
    uint32_t nargs;
    uint32_t push_words; /* word 0 is the row count */
#ifdef ZC_VK_AVAILABLE
    int state;
    VkPipelineLayout layout;
    VkPipeline pipeline;
    VkDescriptorSet set;
    VkBuffer buf[ZC_VK_MAX_ARGS];
    VkDeviceMemory mem[ZC_VK_MAX_ARGS];
    void *map[ZC_VK_MAX_ARGS];
    uint64_t cap[ZC_VK_MAX_ARGS]; /* bytes */
#endif
    uint64_t cost;          /* inner-loop turns per row, set before each loop; 0 = 1 */
    uint64_t seen_rows;     /* the size and time of the last run waited for */
    uint64_t seen_ns;
    uint64_t cold_ns; /* CPU time of the runs made before the device was ready */
    ZcVkTeamPick team;
    ZcVkHostRun host; /* NULL: the threads below take every run */
    ZcSplitGroup split[48]; /* what auto mode learned, per amount of work (power of two) */
    int warm; /* set up on the side: 0 not asked, 1 under way, 2 ready, -1 not usable */
    uint64_t warm_bytes[ZC_VK_MAX_ARGS]; /* buffer sizes to prepare */
    uint32_t warm_push[ZC_VK_MAX_PUSH];  /* and the values and rows to warm up with */
    int64_t warm_lo;
    int64_t warm_hi;
} ZcVkKernel;

static inline uint64_t zc_vk_cost(const ZcVkKernel *k) {
    const uint64_t c = __atomic_load_n(&k->cost, __ATOMIC_RELAXED);
    return c != 0u ? c : 1u;
}

/* rows * cost, saturating */
static inline uint64_t zc_vk_work(uint64_t rows, uint64_t cost) {
    return rows > UINT64_MAX / cost ? UINT64_MAX : rows * cost;
}

/* `zc_par_for_range` runs on one thread when asked for 0, so the count is explicit. */
static inline uint32_t zc_vk_threads(void) {
    long n = 1;
    const char *e = getenv("ZC_VK_THREADS");
    if (e != NULL) {
        n = strtol(e, NULL, 10);
    } else {
        /* Only the CPUs this process may run on (taskset, cpuset), where Linux says. */
#if defined(__linux__) && defined(SYS_sched_getaffinity) && (defined(_DEFAULT_SOURCE) || defined(_GNU_SOURCE))
        unsigned long mask[4096 / (8 * sizeof(unsigned long))];
        const long bytes = syscall(SYS_sched_getaffinity, 0, sizeof(mask), mask);
        long usable = 0;
        for (long i = 0; i < bytes / (long)sizeof(unsigned long); ++i) {
            usable += __builtin_popcountl(mask[i]);
        }
        if (usable > 0) {
            return usable > (long)ZC_PAR_MAX_THREADS ? ZC_PAR_MAX_THREADS : (uint32_t)usable;
        }
#endif
#ifdef _SC_NPROCESSORS_ONLN
        n = sysconf(_SC_NPROCESSORS_ONLN);
#else
        n = ZC_PAR_MAX_THREADS;
#endif
    }
    return n < 1 ? 1u : n > (long)ZC_PAR_MAX_THREADS ? ZC_PAR_MAX_THREADS : (uint32_t)n;
}

typedef struct {
    uint8_t *dst;
    const uint8_t *src;
} ZcVkCopy;

static inline void zc_vk_copy_part(int64_t lo, int64_t hi, uint32_t worker, void *ctx) {
    (void)worker;
    const ZcVkCopy *c = (const ZcVkCopy *)ctx;
    memcpy(c->dst + lo, c->src + lo, (size_t)(hi - lo));
}

/* Copies are shared between the cores: reading device memory can be very slow
 * per core (about 250 MB/s on an Apple M1). Small ones stay on this thread. A
 * thread takes 64 KB at least: with 256, the copy back of a small trial ran on
 * 2 cores of 8 and looked several times dearer per row than a whole one. */
#define ZC_VK_COPY_GRAIN INT64_C(65536)
static inline void zc_vk_copy(void *dst, const void *src, uint64_t bytes) {
    ZcVkCopy c = {(uint8_t *)dst, (const uint8_t *)src};
    zc_par_for_range(0, (int64_t)bytes, ZC_VK_COPY_GRAIN, zc_vk_threads(), zc_vk_copy_part, &c);
}

typedef struct {
    const uint8_t *device;
    const uint8_t *host;
    uint32_t differs;
} ZcVkCompare;

static inline void zc_vk_compare_part(int64_t lo, int64_t hi, uint32_t worker, void *ctx) {
    (void)worker;
    ZcVkCompare *c = (ZcVkCompare *)ctx;
    uint8_t chunk[4096];
    for (int64_t at = lo; at < hi; at += (int64_t)sizeof(chunk)) {
        const size_t n = hi - at < (int64_t)sizeof(chunk) ? (size_t)(hi - at) : sizeof(chunk);
        memcpy(chunk, c->device + at, n); /* read as the copy back would */
        if (memcmp(chunk, c->host + at, n) != 0) {
            __atomic_store_n(&c->differs, 1u, __ATOMIC_RELAXED);
        }
    }
}

/* 1 when the device's bytes are the host's. Nothing is written. */
static inline int zc_vk_same(const void *device, const void *host, uint64_t bytes) {
    ZcVkCompare c = {(const uint8_t *)device, (const uint8_t *)host, 0u};
    zc_par_for_range(0, (int64_t)bytes, ZC_VK_COPY_GRAIN, zc_vk_threads(), zc_vk_compare_part, &c);
    return c.differs == 0u;
}

static inline long zc_vk_env(const char *name, long otherwise) {
    const char *s = getenv(name);
    long v = s != NULL ? strtol(s, NULL, 10) : otherwise;
    return v < 0 ? 0 : v;
}

/* ZC_VK_TRACE=1 prints as it goes. =late holds the lines until the program
 * ends: a reader at the other end of a pipe takes a core at each line, which
 * changes what is being watched. */
static inline int zc_vk_trace(void) {
    const char *e = getenv("ZC_VK_TRACE");
    if (e != NULL && e[0] == 'l') {
        static char held[1 << 20];
        static int set;
        if (__atomic_exchange_n(&set, 1, __ATOMIC_ACQ_REL) == 0) {
            (void)setvbuf(stderr, held, _IOFBF, sizeof(held));
        }
        return 1;
    }
    return e != NULL && e[0] == '1';
}

#ifdef ZC_VK_AVAILABLE
static inline uint64_t zc_vk_now(void) {
    struct timespec t;
#ifdef CLOCK_MONOTONIC
    clock_gettime(CLOCK_MONOTONIC, &t);
#else
    timespec_get(&t, TIME_UTC); /* strict C11 build without POSIX feature macros */
#endif
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

/* Whether the run under way (or the last one) has finished, noting when that
 * was first seen. Any thread may ask, as often as it likes. */
static inline int zc_vk_look(void) {
    if (__atomic_load_n(&zc_vk.in_flight, __ATOMIC_ACQUIRE) && pthread_mutex_trylock(&zc_vk.watch) == 0) {
        if (zc_vk.in_flight && zc_p_vkGetFenceStatus(zc_vk.dev, zc_vk.fence) != VK_NOT_READY) {
            __atomic_store_n(&zc_vk.seen_ns, zc_vk_now(), __ATOMIC_RELEASE);
            __atomic_store_n(&zc_vk.in_flight, 0, __ATOMIC_RELEASE);
        }
        pthread_mutex_unlock(&zc_vk.watch);
    }
    return __atomic_load_n(&zc_vk.seen_ns, __ATOMIC_ACQUIRE) != 0u;
}

/* Let the run under way end on its own: nothing waits for it and nothing is
 * read back. The lock is given up; the next one to send checks the fence. */
static inline void zc_vk_abandon(void) {
    zc_vk.abandoned = 1;
    pthread_mutex_unlock(&zc_vk.lock);
}

/* Lock held. 0 while an abandoned run is still under way, which `wait` sits out. */
static inline int zc_vk_reclaim_locked(int wait) {
    if (zc_vk.abandoned) {
        VkResult r = zc_p_vkGetFenceStatus(zc_vk.dev, zc_vk.fence);
        if (r == VK_NOT_READY && wait) {
            r = zc_p_vkWaitForFences(zc_vk.dev, 1, &zc_vk.fence, VK_TRUE, UINT64_C(10000000000));
        }
        if (r == VK_NOT_READY) {
            return 0;
        }
        if (r != VK_SUCCESS) {
            zc_vk.state = -1;
        }
        zc_vk.abandoned = 0;
    }
    return 1;
}

/* Rows nobody has taken yet: [front, back). The CPU takes from the front, the
 * device from the back. */
typedef struct {
    pthread_mutex_t lock;
    int64_t front;
    int64_t back;
    int64_t bite;      /* rows a CPU thread takes at a time */
    uint64_t cpu_done; /* rows the CPU threads have finished */
    int race;          /* stop as soon as the device run under way has finished */
    ZcParRangeFn fn;
    void *ctx;
} ZcVkRows;

/* Fewest rows worth a thread of its own: 1024, less when a row is long, and
 * never under the 128 the widest grouped loops take at once. */
static inline int64_t zc_vk_grain(uint64_t cost) {
    const uint64_t rows = (UINT64_C(1) << 20) / cost;
    return rows > 1024u ? 1024 : rows < 128u ? 128 : (int64_t)rows;
}

static inline void zc_vk_rows_open(ZcVkRows *rows, int64_t lo, int64_t hi, ZcParRangeFn fn, void *ctx,
                                   uint64_t cost) {
    memset(rows, 0, sizeof(*rows));
    rows->front = lo;
    rows->back = hi;
    rows->fn = fn;
    rows->ctx = ctx;
    const int64_t least = zc_vk_grain(cost);
    const uint64_t longest = (UINT64_C(1) << 26) / cost; /* keeps the threads balanced */
    const int64_t most = longest > 65536u ? 65536 : longest < (uint64_t)least ? least : (int64_t)longest;
    rows->bite = (hi - lo) / 256;
    rows->bite = rows->bite < least ? least : rows->bite > most ? most : rows->bite;
    rows->bite = (rows->bite + 127) / 128 * 128;
    /* A range too short to give every thread 128 long rows is shared out in runs
     * down to 32, the narrowest the grouped loops take: 256 rows of 16384 steps
     * each ran on 2 threads out of 20. */
    const int64_t even = ((hi - lo) / (int64_t)zc_vk_threads() + 31) / 32 * 32;
    if (even < rows->bite && zc_vk_work((uint64_t)(even > 32 ? even : 32), cost) >= (UINT64_C(1) << 18)) {
        rows->bite = even > 32 ? even : 32;
    }
    pthread_mutex_init(&rows->lock, NULL);
}

/* Take runs of rows until none is left, or until a run on the device that the
 * rows were racing has finished. */
static inline void zc_vk_hand(ZcVkRows *r, uint32_t id) {
    for (;;) {
        pthread_mutex_lock(&r->lock);
        int64_t a = r->front, b = r->back - a > r->bite ? a + r->bite : r->back;
        if (b > a) {
            r->front = b;
        }
        pthread_mutex_unlock(&r->lock);
        if (b <= a) {
            return;
        }
        r->fn(a, b, id, r->ctx);
        __atomic_fetch_add(&r->cpu_done, (uint64_t)(b - a), __ATOMIC_RELAXED);
        if (zc_vk_look() && r->race) {
            pthread_mutex_lock(&r->lock);
            r->back = r->front; /* the device has them all */
            pthread_mutex_unlock(&r->lock);
        }
    }
}

typedef struct {
    ZcVkRows *rows;
    uint32_t id;
} ZcVkHand;

static inline void *zc_vk_cpu_hand(void *arg) {
    const ZcVkHand *h = (const ZcVkHand *)arg;
    zc_vk_hand(h->rows, h->id);
    return NULL;
}

/* No more threads than there are runs of rows to take, one more if the caller
 * has something else to do first. */
static inline uint32_t zc_vk_hands(const ZcVkRows *rows, uint32_t n, int leads) {
    const uint64_t runs = ((uint64_t)(rows->back - rows->front) + (uint64_t)rows->bite - 1u) / (uint64_t)rows->bite;
    const uint64_t most = runs + (leads ? 1u : 0u);
    return most < n ? (uint32_t)(most > 0u ? most : 1u) : n;
}

/* Run the queue on `n` threads, the calling thread among them, which does `lead`
 * first; then close it. The threads are new each time: the scheduler places a
 * new thread on an idle core, and none is left spinning on one afterwards. On an
 * i7-12700K, threads kept from call to call made the CPU alone 11% slower. */
static inline void zc_vk_team(ZcVkRows *rows, uint32_t n, void (*lead)(ZcVkRows *rows, void *arg), void *arg) {
    n = zc_vk_hands(rows, n, lead != NULL);
    pthread_t threads[ZC_PAR_MAX_THREADS];
    ZcVkHand hands[ZC_PAR_MAX_THREADS];
    uint32_t started = 0;
    const uint64_t from = zc_vk_trace() ? zc_vk_now() : 0u;
    while (started + 1 < n && started + 1 < ZC_PAR_MAX_THREADS) {
        hands[started].rows = rows;
        hands[started].id = started + 1;
        if (pthread_create(&threads[started], NULL, zc_vk_cpu_hand, &hands[started]) != 0) {
            break;
        }
        started += 1;
    }
    /* A start this slow holds back the whole run: worth a line. */
    if (from != 0u && zc_vk_now() - from > UINT64_C(2000000)) {
        fprintf(stderr, "zc-vk: starting %u cpu threads took %llu us\n", started,
                (unsigned long long)((zc_vk_now() - from) / 1000u));
    }
    if (lead != NULL) {
        lead(rows, arg);
    }
    zc_vk_hand(rows, 0u);
    for (uint32_t i = 0; i < started; ++i) {
        pthread_join(threads[i], NULL);
    }
    pthread_mutex_destroy(&rows->lock);
}
#endif /* ZC_VK_AVAILABLE */

#ifdef ZC_VK_AVAILABLE
typedef struct {
    ZcVkRows *rows;
    void (*lead)(ZcVkRows *rows, void *arg);
    void *arg;
} ZcVkKept;

static inline void zc_vk_kept_part(int64_t lo, int64_t hi, uint32_t worker, void *ctx) {
    (void)worker;
    const ZcVkKept *t = (const ZcVkKept *)ctx;
    for (int64_t id = lo; id < hi; ++id) {
        if (id == 0 && t->lead != NULL) {
            t->lead(t->rows, t->arg);
        }
        zc_vk_hand(t->rows, (uint32_t)id);
    }
}

/* The queue on the shared pool's threads, which stay from one call to the next;
 * `lead` as for zc_vk_team. */
static inline void zc_vk_team_kept(ZcVkRows *rows, uint32_t n, void (*lead)(ZcVkRows *rows, void *arg), void *arg) {
    n = zc_vk_hands(rows, n, lead != NULL);
    ZcVkKept t = {rows, lead, arg};
    zc_par_for_range(0, (int64_t)n, 1, n, zc_vk_kept_part, &t);
    pthread_mutex_destroy(&rows->lock);
}

/* Which threads the next run of `n` rows takes: 1 the kept ones. Each is tried
 * three times first, in the order that cancels a steady drift; then every eighth
 * run goes to the one not in use. `*timed` asks for the time. */
static inline int zc_vk_pick_team(ZcVkTeamPick *p, int64_t n, int *timed) {
    static const uint8_t order[6] = {0, 1, 1, 0, 0, 1};
    const char *e = getenv("ZC_VK_TEAM");
    *timed = 0;
    if (e != NULL && (e[0] == 'n' || e[0] == 'k')) {
        return e[0] == 'k';
    }
    if (p == NULL) {
        return 0;
    }
    if (n > p->rows) {
        memset(p, 0, sizeof(*p));
        p->rows = n;
    }
    if (n != p->rows) {
        return (int)p->kept;
    }
    *timed = 1;
    const uint32_t turn = p->turns++;
    if (turn < 6u) {
        return order[turn];
    }
    return turn % 8u == 7u ? !p->kept : (int)p->kept;
}

static inline uint64_t zc_vk_median(const uint64_t *ns, uint32_t count) {
    uint64_t sorted[ZC_VK_TEAM_RUNS];
    const uint32_t n = count < ZC_VK_TEAM_RUNS ? count : ZC_VK_TEAM_RUNS;
    for (uint32_t i = 0; i < n; ++i) {
        uint32_t j = i;
        for (; j > 0u && sorted[j - 1u] > ns[i]; --j) {
            sorted[j] = sorted[j - 1u];
        }
        sorted[j] = ns[i];
    }
    return sorted[(n - 1u) / 2u];
}

static inline void zc_vk_team_timed(ZcVkTeamPick *p, int kept, uint64_t ns) {
    p->ns[kept][p->count[kept]++ % ZC_VK_TEAM_RUNS] = ns;
    if (p->count[0] >= 3u && p->count[1] >= 3u) {
        const uint64_t used = zc_vk_median(p->ns[p->kept], p->count[p->kept]);
        const uint64_t other = zc_vk_median(p->ns[!p->kept], p->count[!p->kept]);
        if (other < used - used / 64u) {
            p->kept = !p->kept;
        }
    }
    if (zc_vk_trace()) {
        fprintf(stderr, "zc-vk: cpu threads %s: %llu us for %lld rows, %s in use\n", kept ? "kept" : "new",
                (unsigned long long)(ns / 1000u), (long long)p->rows, p->kept ? "kept" : "new");
    }
}
#endif

/* Whether `host` takes a run of `rows` on the CPU: a loop that does not use the
 * device then costs what it costs without --vulkan. Under 128 rows `par for`
 * runs on one thread, however long a row is. */
static inline int zc_vk_as_host(ZcVkHostRun host, int64_t rows) {
    return host != NULL && rows >= 128 && getenv("ZC_VK_TEAM") == NULL && getenv("ZC_VK_THREADS") == NULL;
}

/* Threads take small runs of rows as they finish, so that slow cores do not
 * hold back the fast ones. */
static inline void zc_vk_cpu_run(int64_t lo, int64_t hi, ZcParRangeFn fn, void *ctx, uint64_t cost,
                                 ZcVkTeamPick *pick, ZcVkHostRun host) {
    if (zc_vk_as_host(host, hi - lo)) {
        host(lo, hi, fn, ctx, NULL);
        return;
    }
    const uint32_t nthreads = zc_vk_threads();
#ifdef ZC_VK_AVAILABLE
    if (nthreads > 1 && hi - lo > zc_vk_grain(cost)) {
        ZcVkRows rows;
        zc_vk_rows_open(&rows, lo, hi, fn, ctx, cost);
        int timed = 0;
        const int kept = zc_vk_pick_team(pick, hi - lo, &timed);
        const uint64_t from = timed ? zc_vk_now() : 0u;
        if (kept) {
            zc_vk_team_kept(&rows, nthreads, NULL, NULL);
        } else {
            zc_vk_team(&rows, nthreads, NULL, NULL);
        }
        if (timed) {
            zc_vk_team_timed(pick, kept, zc_vk_now() - from);
        }
        return;
    }
#else
    (void)pick;
#endif
    zc_par_for_range(lo, hi, zc_vk_grain(cost), nthreads, fn, ctx);
}

static inline void zc_vk_trace_cpu(int64_t lo, int64_t hi, const char *why) {
    if (zc_vk_trace()) {
        fprintf(stderr, "zc-vk: cpu [%lld,%lld) (%s)\n", (long long)lo, (long long)hi, why);
    }
}

/* A loop with no shader. */
static inline void zc_vk_all_cpu(int64_t lo, int64_t hi, ZcParRangeFn fn, void *ctx, const char *why,
                                 ZcVkHostRun host) {
    zc_vk_trace_cpu(lo, hi, why);
    zc_vk_cpu_run(lo, hi, fn, ctx, 1u, NULL, host);
}

static inline void zc_vk_kernel_on_cpu(ZcVkKernel *k, int64_t lo, int64_t hi, ZcParRangeFn fn, void *ctx,
                                       const char *why) {
    zc_vk_trace_cpu(lo, hi, why);
    zc_vk_cpu_run(lo, hi, fn, ctx, zc_vk_cost(k), &k->team, k->host);
}

#ifdef ZC_VK_AVAILABLE
static inline int zc_vk_open_locked(void) {
    void *lib = dlopen("libvulkan.so.1", RTLD_NOW | RTLD_LOCAL);
    if (lib == NULL) {
        lib = dlopen("libvulkan.so", RTLD_NOW | RTLD_LOCAL);
    }
    if (lib == NULL) {
        return -1;
    }
    PFN_vkGetInstanceProcAddr get = NULL;
    void *sym = dlsym(lib, "vkGetInstanceProcAddr");
    if (sym == NULL) {
        return -1;
    }
    memcpy(&get, &sym, sizeof(get));
    PFN_vkCreateInstance create = (PFN_vkCreateInstance)get(VK_NULL_HANDLE, "vkCreateInstance");
    if (create == NULL) {
        return -1;
    }
    VkApplicationInfo app = {.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_1};
    VkInstanceCreateInfo ici = {.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app};
    VkInstance inst = VK_NULL_HANDLE;
    if (create(&ici, NULL, &inst) != VK_SUCCESS) {
        return -1;
    }
#define ZC_VK_LOAD(n) \
    zc_p_##n = (PFN_##n)get(inst, #n); \
    if (zc_p_##n == NULL) return -1;
    ZC_VK_INSTANCE_FNS(ZC_VK_LOAD)
#undef ZC_VK_LOAD

    VkPhysicalDevice pds[8];
    uint32_t n = 8;
    VkResult r = zc_p_vkEnumeratePhysicalDevices(inst, &n, pds);
    if ((r != VK_SUCCESS && r != VK_INCOMPLETE) || n == 0) {
        return -1;
    }
    uint32_t pick = 0;
    const char *want = getenv("ZC_VK_DEVICE");
    if (want != NULL) {
        pick = (uint32_t)strtoul(want, NULL, 10);
        if (pick >= n) {
            return -1;
        }
    } else {
        for (uint32_t i = 0; i < n; ++i) {
            VkPhysicalDeviceProperties p;
            zc_p_vkGetPhysicalDeviceProperties(pds[i], &p);
            if (p.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU) {
                pick = i;
                break;
            }
        }
    }
    VkPhysicalDevice pd = pds[pick];
    zc_p_vkGetPhysicalDeviceProperties(pd, &zc_vk.props);
    zc_p_vkGetPhysicalDeviceMemoryProperties(pd, &zc_vk.mem);
    if (zc_vk.props.apiVersion < VK_API_VERSION_1_1) {
        return -1;
    }
    VkQueueFamilyProperties qf[16];
    uint32_t nq = 16;
    zc_p_vkGetPhysicalDeviceQueueFamilyProperties(pd, &nq, qf);
    uint32_t family = UINT32_MAX;
    for (uint32_t i = 0; i < nq; ++i) {
        if (qf[i].queueFlags & VK_QUEUE_COMPUTE_BIT) {
            family = i;
            break;
        }
    }
    if (family == UINT32_MAX) {
        return -1;
    }
    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = {.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,
                                   .queueFamilyIndex = family,
                                   .queueCount = 1,
                                   .pQueuePriorities = &prio};
    VkDeviceCreateInfo dci = {.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,
                              .queueCreateInfoCount = 1,
                              .pQueueCreateInfos = &qci};
    if (zc_p_vkCreateDevice(pd, &dci, NULL, &zc_vk.dev) != VK_SUCCESS) {
        return -1;
    }
#define ZC_VK_LOAD(n) \
    zc_p_##n = (PFN_##n)zc_p_vkGetDeviceProcAddr(zc_vk.dev, #n); \
    if (zc_p_##n == NULL) return -1;
    ZC_VK_DEVICE_FNS(ZC_VK_LOAD)
#undef ZC_VK_LOAD
    zc_p_vkGetDeviceQueue(zc_vk.dev, family, 0, &zc_vk.queue);

    VkCommandPoolCreateInfo pci = {.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,
                                   .flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,
                                   .queueFamilyIndex = family};
    VkCommandPool pool;
    if (zc_p_vkCreateCommandPool(zc_vk.dev, &pci, NULL, &pool) != VK_SUCCESS) {
        return -1;
    }
    VkCommandBufferAllocateInfo cai = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,
                                       .commandPool = pool,
                                       .level = VK_COMMAND_BUFFER_LEVEL_PRIMARY,
                                       .commandBufferCount = ZC_VK_CMDS};
    if (zc_p_vkAllocateCommandBuffers(zc_vk.dev, &cai, zc_vk.cmds) != VK_SUCCESS) {
        return -1;
    }
    zc_vk.cmd = zc_vk.cmds[0];
    VkFenceCreateInfo fci = {.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};
    if (zc_p_vkCreateFence(zc_vk.dev, &fci, NULL, &zc_vk.fence) != VK_SUCCESS) {
        return -1;
    }
    /* Apple (Honeykrisp in Mesa 25.1) passes a check at open and then reports 40 us
     * for runs of 15 ms, so its timestamps are never used. */
    if (zc_vk.props.vendorID == 0x106Bu || strncmp(zc_vk.props.deviceName, "Apple", 5) == 0) {
        zc_vk.clock = -1;
    }
    VkEventCreateInfo eci = {.sType = VK_STRUCTURE_TYPE_EVENT_CREATE_INFO};
    while (zc_vk.npieces < ZC_VK_PIECES &&
           zc_p_vkCreateEvent(zc_vk.dev, &eci, NULL, &zc_vk.piece[zc_vk.npieces]) == VK_SUCCESS) {
        zc_vk.npieces += 1;
    }
    if (qf[family].timestampValidBits == 64) {
        VkQueryPoolCreateInfo qpci = {.sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO,
                                      .queryType = VK_QUERY_TYPE_TIMESTAMP,
                                      .queryCount = 2};
        if (zc_p_vkCreateQueryPool(zc_vk.dev, &qpci, NULL, &zc_vk.stamps) != VK_SUCCESS) {
            zc_vk.stamps = VK_NULL_HANDLE;
        }
    }
    /* What sending and waking up costs on their own: two empty submissions, the
     * first one warming the driver up. Later collects refine it. */
    VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
    VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &zc_vk.cmd};
    for (int turn = 0; turn < 2; ++turn) {
        if (zc_p_vkBeginCommandBuffer(zc_vk.cmd, &bi) != VK_SUCCESS ||
            zc_p_vkEndCommandBuffer(zc_vk.cmd) != VK_SUCCESS ||
            zc_p_vkResetFences(zc_vk.dev, 1, &zc_vk.fence) != VK_SUCCESS) {
            return -1;
        }
        uint64_t t0 = zc_vk_now();
        if (zc_p_vkQueueSubmit(zc_vk.queue, 1, &si, zc_vk.fence) != VK_SUCCESS ||
            zc_p_vkWaitForFences(zc_vk.dev, 1, &zc_vk.fence, VK_TRUE, UINT64_C(10000000000)) != VK_SUCCESS ||
            zc_p_vkResetCommandBuffer(zc_vk.cmd, 0) != VK_SUCCESS) {
            return -1;
        }
        zc_vk.launch_ns = zc_vk_now() - t0;
    }
    return 0;
}

static inline int zc_vk_build_locked(ZcVkKernel *k) {
    VkShaderModuleCreateInfo smci = {.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,
                                     .codeSize = k->bytes,
                                     .pCode = k->words};
    VkShaderModule mod;
    if (zc_p_vkCreateShaderModule(zc_vk.dev, &smci, NULL, &mod) != VK_SUCCESS) {
        return -1;
    }
    VkDescriptorSetLayoutBinding binds[ZC_VK_MAX_ARGS];
    memset(binds, 0, sizeof(binds));
    for (uint32_t i = 0; i < k->nargs; ++i) {
        binds[i].binding = i;
        binds[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        binds[i].descriptorCount = 1;
        binds[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
    }
    VkDescriptorSetLayoutCreateInfo slci = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,
                                            .bindingCount = k->nargs,
                                            .pBindings = binds};
    VkDescriptorSetLayout sl;
    if (zc_p_vkCreateDescriptorSetLayout(zc_vk.dev, &slci, NULL, &sl) != VK_SUCCESS) {
        return -1;
    }
    VkPushConstantRange range = {VK_SHADER_STAGE_COMPUTE_BIT, 0, k->push_words * 4u};
    VkPipelineLayoutCreateInfo plci = {.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,
                                       .setLayoutCount = 1,
                                       .pSetLayouts = &sl,
                                       .pushConstantRangeCount = 1,
                                       .pPushConstantRanges = &range};
    if (zc_p_vkCreatePipelineLayout(zc_vk.dev, &plci, NULL, &k->layout) != VK_SUCCESS) {
        return -1;
    }
    VkComputePipelineCreateInfo cpci = {
        .sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,
        .flags = VK_PIPELINE_CREATE_DISPATCH_BASE_BIT,
        .stage = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,
                  .stage = VK_SHADER_STAGE_COMPUTE_BIT,
                  .module = mod,
                  .pName = "main"},
        .layout = k->layout};
    if (zc_p_vkCreateComputePipelines(zc_vk.dev, VK_NULL_HANDLE, 1, &cpci, NULL, &k->pipeline) != VK_SUCCESS) {
        return -1;
    }
    VkDescriptorPoolSize size = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, k->nargs};
    VkDescriptorPoolCreateInfo dpci = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,
                                       .maxSets = 1,
                                       .poolSizeCount = 1,
                                       .pPoolSizes = &size};
    VkDescriptorPool dpool;
    if (zc_p_vkCreateDescriptorPool(zc_vk.dev, &dpci, NULL, &dpool) != VK_SUCCESS) {
        return -1;
    }
    VkDescriptorSetAllocateInfo dsai = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,
                                        .descriptorPool = dpool,
                                        .descriptorSetCount = 1,
                                        .pSetLayouts = &sl};
    return zc_p_vkAllocateDescriptorSets(zc_vk.dev, &dsai, &k->set) == VK_SUCCESS ? 0 : -1;
}

/* Grow the device copy of argument `i` to `bytes` and point the shader at it. */
static inline int zc_vk_buffer_locked(ZcVkKernel *k, uint32_t i, uint64_t bytes) {
    if (k->cap[i] < bytes) {
        if (k->buf[i] != VK_NULL_HANDLE) {
            zc_p_vkDestroyBuffer(zc_vk.dev, k->buf[i], NULL);
            zc_p_vkFreeMemory(zc_vk.dev, k->mem[i], NULL);
            k->buf[i] = VK_NULL_HANDLE;
            k->mem[i] = VK_NULL_HANDLE;
            k->cap[i] = 0;
        }
        VkBufferCreateInfo bci = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,
                                  .size = bytes,
                                  .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
                                  .sharingMode = VK_SHARING_MODE_EXCLUSIVE};
        if (zc_p_vkCreateBuffer(zc_vk.dev, &bci, NULL, &k->buf[i]) != VK_SUCCESS) {
            return -1;
        }
        VkMemoryRequirements req;
        zc_p_vkGetBufferMemoryRequirements(zc_vk.dev, k->buf[i], &req);
        const VkMemoryPropertyFlags need =
            VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
        int best = -1, best_score = -1;
        for (uint32_t t = 0; t < zc_vk.mem.memoryTypeCount; ++t) {
            VkMemoryPropertyFlags f = zc_vk.mem.memoryTypes[t].propertyFlags;
            if (!(req.memoryTypeBits & (1u << t)) || (f & need) != need) {
                continue;
            }
            int score = ((f & VK_MEMORY_PROPERTY_HOST_CACHED_BIT) ? 2 : 0) +
                        ((f & VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT) ? 1 : 0);
            if (score > best_score) {
                best = (int)t;
                best_score = score;
            }
        }
        if (best < 0) {
            return -1;
        }
        VkMemoryAllocateInfo mai = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
                                    .allocationSize = req.size,
                                    .memoryTypeIndex = (uint32_t)best};
        if (zc_p_vkAllocateMemory(zc_vk.dev, &mai, NULL, &k->mem[i]) != VK_SUCCESS ||
            zc_p_vkBindBufferMemory(zc_vk.dev, k->buf[i], k->mem[i], 0) != VK_SUCCESS ||
            zc_p_vkMapMemory(zc_vk.dev, k->mem[i], 0, VK_WHOLE_SIZE, 0, &k->map[i]) != VK_SUCCESS) {
            return -1;
        }
        /* Fresh pages are paid for once, here: a timed run must not meet them.
         * One thread, so that the rows being computed meanwhile keep their cores. */
        const uint64_t fresh = zc_vk_now();
        memset(k->map[i], 0, (size_t)bytes);
        if (zc_vk_trace()) {
            fprintf(stderr, "zc-vk: setup: %llu MB of device memory touched in %llu us\n",
                    (unsigned long long)(bytes >> 20), (unsigned long long)((zc_vk_now() - fresh) / 1000u));
        }
        k->cap[i] = bytes;
    }
    VkDescriptorBufferInfo info = {k->buf[i], 0, VK_WHOLE_SIZE};
    VkWriteDescriptorSet w = {.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,
                              .dstSet = k->set,
                              .dstBinding = i,
                              .descriptorCount = 1,
                              .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
                              .pBufferInfo = &info};
    zc_p_vkUpdateDescriptorSets(zc_vk.dev, 1, &w, 0, NULL);
    return 0;
}

/* Copy in, record and submit rows [job->lo, job->hi). */
static inline int zc_vk_submit_locked(ZcVkKernel *k, const ZcVkArg *args, const uint32_t *push, ZcVkJob *job) {
    const uint64_t mid = job->lo, hi = job->hi;
    const uint64_t t0 = zc_vk_now();
    for (uint32_t i = 0; i < k->nargs; ++i) {
        const ZcVkArg *a = &args[i];
        if (zc_vk_buffer_locked(k, i, a->count * 4u) != 0) {
            return -1;
        }
        /* Only the window the shader can touch. Written slices are copied in too,
         * so that rows which store nothing keep their old value. */
        uint64_t from = a->no_window ? 0u : (uint64_t)((int64_t)mid + a->min_off);
        uint64_t to = a->no_window ? 0u : (uint64_t)((int64_t)hi + a->max_off);
        if (a->reach != 0u) { /* read anywhere below `reach`, whatever the rows */
            from = 0u;
            to = to > a->reach ? to : a->reach;
        }
        if (!job->blank) {
            zc_vk_copy((uint8_t *)k->map[i] + from * 4u, (const uint8_t *)a->data + from * 4u, (to - from) * 4u);
        }
    }
    for (uint32_t c = 0; job->pieces > 1 && c < job->pieces; ++c) {
        if (zc_p_vkResetEvent(zc_vk.dev, zc_vk.piece[c]) != VK_SUCCESS) {
            return -1;
        }
    }
    job->sent_ns = zc_vk_now();
    job->times.copy_in_ns = job->sent_ns - t0;
    uint32_t pc[ZC_VK_MAX_PUSH];
    memcpy(pc, push, k->push_words * 4u);
    pc[0] = (uint32_t)hi;
    const uint32_t base = (uint32_t)(mid / k->local);
    const uint32_t groups = (uint32_t)((hi - mid + k->local - 1u) / k->local);
    /* A driver resets a device that runs too long: cut long work into sends. */
    const long budget = zc_vk_env("ZC_VK_BUDGET", 1L << 28);
    const uint64_t turns = zc_vk_work((uint64_t)groups * k->local, zc_vk_cost(k));
    uint64_t sends = turns / (uint64_t)(budget > 0 ? budget : 1) + 1u;
    sends = sends > groups ? groups : sends;
    sends = sends > ZC_VK_CMDS ? ZC_VK_CMDS : sends;
    if (sends > 1u) {
        job->pieces = 1;
        job->piece_rows = (uint64_t)groups * k->local;
    }
    job->sends = (uint32_t)sends;
    const uint32_t each = (uint32_t)((groups + sends - 1u) / sends);
    job->sends = (groups + each - 1u) / each;
    pthread_mutex_lock(&zc_vk.watch);
    const VkResult reset = zc_p_vkResetFences(zc_vk.dev, 1, &zc_vk.fence);
    __atomic_store_n(&zc_vk.in_flight, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&zc_vk.seen_ns, 0u, __ATOMIC_RELEASE);
    pthread_mutex_unlock(&zc_vk.watch);
    if (reset != VK_SUCCESS) {
        return -1;
    }
    for (uint32_t n = 0; n < job->sends; ++n) {
        VkCommandBuffer cmd = zc_vk.cmds[n];
        VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
                                       .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
        if (zc_p_vkResetCommandBuffer(cmd, 0) != VK_SUCCESS || zc_p_vkBeginCommandBuffer(cmd, &bi) != VK_SUCCESS) {
            break;
        }
        zc_p_vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, k->pipeline);
        zc_p_vkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, k->layout, 0, 1, &k->set, 0, NULL);
        zc_p_vkCmdPushConstants(cmd, k->layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, k->push_words * 4u, pc);
        if (zc_vk.stamps != VK_NULL_HANDLE && n == 0) {
            zc_p_vkCmdResetQueryPool(cmd, zc_vk.stamps, 0, 2);
            zc_p_vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, zc_vk.stamps, 0);
        }
        const uint32_t first = n * each, count = groups - first < each ? groups - first : each;
        /* After each part, make its rows visible to the host. */
        VkMemoryBarrier mb = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                              .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                              .dstAccessMask = VK_ACCESS_HOST_READ_BIT};
        if (job->pieces == 1) {
            zc_p_vkCmdDispatchBase(cmd, base + first, 0, 0, count, 1, 1);
        } else {
            const uint32_t step = (uint32_t)(job->piece_rows / k->local);
            for (uint32_t c = 0; c < job->pieces; ++c) {
                const uint32_t from = c * step;
                zc_p_vkCmdDispatchBase(cmd, base + from, 0, 0, groups - from < step ? groups - from : step, 1, 1);
                zc_p_vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0,
                                          1, &mb, 0, NULL, 0, NULL);
                zc_p_vkCmdSetEvent(cmd, zc_vk.piece[c], VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT);
            }
        }
        if (zc_vk.stamps != VK_NULL_HANDLE && n + 1 == job->sends) {
            zc_p_vkCmdWriteTimestamp(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, zc_vk.stamps, 1);
        }
        zc_p_vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb,
                                  0, NULL, 0, NULL);
        VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cmd};
        /* The fence of the last send also covers the ones before it. */
        if (zc_p_vkEndCommandBuffer(cmd) != VK_SUCCESS ||
            zc_p_vkQueueSubmit(zc_vk.queue, 1, &si, n + 1 == job->sends ? zc_vk.fence : VK_NULL_HANDLE) !=
                VK_SUCCESS) {
            break;
        }
        if (n + 1 == job->sends) {
            __atomic_store_n(&zc_vk.in_flight, 1, __ATOMIC_RELEASE);
            return 0;
        }
    }
    zc_vk.state = -1; /* part of the work may be under way: leave the device alone */
    return -1;
}

/* `out[i] = i *% 2654435761`, emitted by zclang. Only used to time the device. */
static const uint32_t zc_vk_cal_words[] = {
    0x07230203u, 0x00010300u, 0x5a430001u, 0x00000021u, 0x00000000u, 0x00020011u, 0x00000001u, 0x0003000eu,
    0x00000000u, 0x00000001u, 0x0006000fu, 0x00000005u, 0x00000014u, 0x6e69616du, 0x00000000u, 0x0000000au,
    0x00060010u, 0x00000014u, 0x00000011u, 0x00000100u, 0x00000001u, 0x00000001u, 0x00080005u, 0x0000000au,
    0x475f6c67u, 0x61626f6cu, 0x766e496cu, 0x7461636fu, 0x496e6f69u, 0x00000044u, 0x00030005u, 0x0000000fu,
    0x0074756fu, 0x00040005u, 0x00000012u, 0x705f637au, 0x00000063u, 0x00040005u, 0x00000014u, 0x6e69616du,
    0x00000000u, 0x00040047u, 0x0000000au, 0x0000000bu, 0x0000001cu, 0x00040047u, 0x0000000bu, 0x00000006u,
    0x00000004u, 0x00030047u, 0x0000000cu, 0x00000002u, 0x00050048u, 0x0000000cu, 0x00000000u, 0x00000023u,
    0x00000000u, 0x00040047u, 0x0000000fu, 0x00000022u, 0x00000000u, 0x00040047u, 0x0000000fu, 0x00000021u,
    0x00000000u, 0x00030047u, 0x00000010u, 0x00000002u, 0x00050048u, 0x00000010u, 0x00000000u, 0x00000023u,
    0x00000000u, 0x00020013u, 0x00000001u, 0x00020014u, 0x00000002u, 0x00040015u, 0x00000003u, 0x00000020u,
    0x00000000u, 0x00040015u, 0x00000004u, 0x00000020u, 0x00000001u, 0x00030016u, 0x00000005u, 0x00000020u,
    0x00040017u, 0x00000006u, 0x00000003u, 0x00000003u, 0x0004002bu, 0x00000003u, 0x00000007u, 0x00000000u,
    0x00040020u, 0x00000008u, 0x00000001u, 0x00000006u, 0x00040020u, 0x00000009u, 0x00000001u, 0x00000003u,
    0x0004003bu, 0x00000008u, 0x0000000au, 0x00000001u, 0x0003001du, 0x0000000bu, 0x00000003u, 0x0003001eu,
    0x0000000cu, 0x0000000bu, 0x00040020u, 0x0000000du, 0x0000000cu, 0x0000000cu, 0x00040020u, 0x0000000eu,
    0x0000000cu, 0x00000003u, 0x0004003bu, 0x0000000du, 0x0000000fu, 0x0000000cu, 0x0003001eu, 0x00000010u,
    0x00000003u, 0x00040020u, 0x00000011u, 0x00000009u, 0x00000010u, 0x0004003bu, 0x00000011u, 0x00000012u,
    0x00000009u, 0x00030021u, 0x00000013u, 0x00000001u, 0x00040020u, 0x0000001au, 0x00000009u, 0x00000003u,
    0x0004002bu, 0x00000003u, 0x0000001fu, 0x9e3779b1u, 0x00050036u, 0x00000001u, 0x00000014u, 0x00000000u,
    0x00000013u, 0x000200f8u, 0x00000015u, 0x00050041u, 0x00000009u, 0x00000018u, 0x0000000au, 0x00000007u,
    0x0004003du, 0x00000003u, 0x00000019u, 0x00000018u, 0x00050041u, 0x0000001au, 0x0000001bu, 0x00000012u,
    0x00000007u, 0x0004003du, 0x00000003u, 0x0000001cu, 0x0000001bu, 0x000500b0u, 0x00000002u, 0x0000001du,
    0x00000019u, 0x0000001cu, 0x000300f7u, 0x00000017u, 0x00000000u, 0x000400fau, 0x0000001du, 0x00000016u,
    0x00000017u, 0x000200f8u, 0x00000016u, 0x00060041u, 0x0000000eu, 0x0000001eu, 0x0000000fu, 0x00000007u,
    0x00000019u, 0x00050084u, 0x00000003u, 0x00000020u, 0x00000019u, 0x0000001fu, 0x0003003eu, 0x0000001eu,
    0x00000020u, 0x000200f9u, 0x00000017u, 0x000200f8u, 0x00000017u, 0x000100fdu, 0x00010038u,
};

/* Some drivers report device times that cannot be true (Honeykrisp in Mesa 25.1:
 * 50 us for a 15 ms run). Check once, on work long enough for the host clock to
 * judge: the shader time must be most of the round trip. */
static inline void zc_vk_calibrate_locked(void) {
    static ZcVkKernel k = {.words = zc_vk_cal_words, .bytes = sizeof(zc_vk_cal_words), .local = 256u,
                           .nargs = 1u, .push_words = 1u};
    const uint32_t rows = 1u << 20;
    if (zc_vk.clock != 0 || zc_vk.stamps == VK_NULL_HANDLE || zc_vk_build_locked(&k) != 0 || zc_vk_buffer_locked(&k, 0, rows * 4u) != 0) {
        return;
    }
    VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
    VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &zc_vk.cmd};
    VkMemoryBarrier mb = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                          .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                          .dstAccessMask = VK_ACCESS_SHADER_WRITE_BIT};
    for (int repeat = 4; repeat <= 64 && zc_vk.clock == 0; repeat *= 4) {
        if (zc_p_vkResetCommandBuffer(zc_vk.cmd, 0) != VK_SUCCESS ||
            zc_p_vkBeginCommandBuffer(zc_vk.cmd, &bi) != VK_SUCCESS) {
            return;
        }
        zc_p_vkCmdBindPipeline(zc_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, k.pipeline);
        zc_p_vkCmdBindDescriptorSets(zc_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, k.layout, 0, 1, &k.set, 0, NULL);
        zc_p_vkCmdPushConstants(zc_vk.cmd, k.layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, 4u, &rows);
        zc_p_vkCmdResetQueryPool(zc_vk.cmd, zc_vk.stamps, 0, 2);
        zc_p_vkCmdWriteTimestamp(zc_vk.cmd, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, zc_vk.stamps, 0);
        for (int r = 0; r < repeat; ++r) {
            zc_p_vkCmdDispatchBase(zc_vk.cmd, 0, 0, 0, rows / k.local, 1, 1);
            zc_p_vkCmdPipelineBarrier(zc_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                      VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, 0, 1, &mb, 0, NULL, 0, NULL);
        }
        zc_p_vkCmdWriteTimestamp(zc_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, zc_vk.stamps, 1);
        if (zc_p_vkEndCommandBuffer(zc_vk.cmd) != VK_SUCCESS ||
            zc_p_vkResetFences(zc_vk.dev, 1, &zc_vk.fence) != VK_SUCCESS) {
            return;
        }
        uint64_t t0 = zc_vk_now(), stamp[2];
        if (zc_p_vkQueueSubmit(zc_vk.queue, 1, &si, zc_vk.fence) != VK_SUCCESS ||
            zc_p_vkWaitForFences(zc_vk.dev, 1, &zc_vk.fence, VK_TRUE, UINT64_C(10000000000)) != VK_SUCCESS) {
            return;
        }
        uint64_t host = zc_vk_now() - t0;
        if (zc_p_vkGetQueryPoolResults(zc_vk.dev, zc_vk.stamps, 0, 2, sizeof(stamp), stamp, sizeof(stamp[0]),
                                       VK_QUERY_RESULT_64_BIT) != VK_SUCCESS) {
            return;
        }
        uint64_t dev = (uint64_t)((double)(stamp[1] - stamp[0]) * (double)zc_vk.props.limits.timestampPeriod);
        if (host > zc_vk.launch_ns + UINT64_C(2000000)) {
            zc_vk.clock = dev >= (host - zc_vk.launch_ns) / 2 && dev <= host + UINT64_C(1000000) ? 1 : -1;
        }
    }
    zc_p_vkDestroyBuffer(zc_vk.dev, k.buf[0], NULL);
    zc_p_vkFreeMemory(zc_vk.dev, k.mem[0], NULL);
    k.buf[0] = VK_NULL_HANDLE;
    k.mem[0] = VK_NULL_HANDLE;
    k.cap[0] = 0;
    (void)zc_p_vkResetCommandBuffer(zc_vk.cmd, 0);
}

/* Why these rows cannot go to Vulkan, or NULL. */
static inline const char *zc_vk_refusal(const ZcVkKernel *k, const ZcVkArg *args, int64_t lo, int64_t hi) {
    if (k->nargs > ZC_VK_MAX_ARGS || k->push_words > ZC_VK_MAX_PUSH) {
        return "too many arguments";
    }
    if (lo < 0 || hi > INT32_MAX) {
        return "range outside 32 bits";
    }
    /* One workgroup cannot be cut, and there are only so many sends. */
    const uint64_t cost = zc_vk_cost(k);
    if (cost > 1u && zc_vk_work(((uint64_t)(hi - lo) / ZC_VK_CMDS + k->local), cost) > (UINT64_C(1) << 32)) {
        return "the rows are too long for the device";
    }
    for (uint32_t i = 0; i < k->nargs; ++i) {
        const ZcVkArg *a = &args[i];
        /* The CPU loop stops the program on a bad index; the shader would not. */
        if (a->count > (UINT64_C(1) << 29) || a->count == 0 || a->reach > a->count ||
            (!a->no_window && (lo + a->min_off < 0 || hi - 1 + a->max_off >= (int64_t)a->count))) {
            return "index out of bounds or slice too large";
        }
        if (!a->written) {
            continue;
        }
        uintptr_t w0 = (uintptr_t)a->data, w1 = w0 + a->count * 4u;
        for (uint32_t j = 0; j < k->nargs; ++j) {
            uintptr_t b0 = (uintptr_t)args[j].data, b1 = b0 + args[j].count * 4u;
            if (j != i && b0 < w1 && w0 < b1) {
                return "a written slice overlaps another slice";
            }
        }
    }
    return NULL;
}
#endif /* ZC_VK_AVAILABLE */

static inline const char *zc_vk_begin_pieces(ZcVkJob *job, ZcVkKernel *k, const ZcVkArg *args,
                                             const uint32_t *push, int64_t lo, int64_t hi, uint64_t piece) {
#ifdef ZC_VK_AVAILABLE
    const char *why = zc_vk_refusal(k, args, lo, hi);
    if (why != NULL) {
        return why;
    }
    if (hi <= lo || lo % k->local != 0) {
        return "rows do not start on a workgroup";
    }
    if (pthread_mutex_trylock(&zc_vk.lock) != 0) {
        return "device busy";
    }
    if (!zc_vk_reclaim_locked(0)) {
        pthread_mutex_unlock(&zc_vk.lock);
        return "device busy";
    }
    if (zc_vk.state == 0) {
        zc_vk.state = zc_vk_open_locked() == 0 ? 1 : -1;
        if (zc_vk.state == 1) {
            zc_vk_calibrate_locked();
            if (zc_vk_trace()) {
                fprintf(stderr, "zc-vk: device clock %s, launch %llu us\n",
                        zc_vk.clock > 0 ? "checked" : zc_vk.clock < 0 ? "rejected" : "not checked",
                        (unsigned long long)(zc_vk.launch_ns / 1000));
            }
        }
    }
    if (zc_vk.state == 1 && k->state == 0 && k->nargs <= zc_vk.props.limits.maxPerStageDescriptorStorageBuffers) {
        k->state = zc_vk_build_locked(k) == 0 ? 1 : -1;
    }
    uint64_t groups = (uint64_t)(hi - lo + k->local - 1) / k->local;
    uint64_t base = (uint64_t)lo / k->local;
    memset(job, 0, sizeof(*job));
    job->kernel = k;
    job->args = args;
    job->lo = (uint64_t)lo;
    job->hi = (uint64_t)hi;
    job->back = (uint64_t)lo;
    job->pieces = 1;
    job->piece_rows = groups * k->local;
    if (piece != 0 && zc_vk.npieces > 1) {
        uint64_t want = (uint64_t)(hi - lo) / piece;
        want = want > zc_vk.npieces ? zc_vk.npieces : want;
        if (want > 1) {
            uint64_t step = (groups + want - 1) / want;
            job->piece_rows = step * k->local;
            job->pieces = (uint32_t)((groups + step - 1) / step);
        }
    }
    const VkPhysicalDeviceLimits *lim = &zc_vk.props.limits;
    int fits = k->nargs <= lim->maxPerStageDescriptorStorageBuffers;
    for (uint32_t i = 0; fits && i < k->nargs; ++i) {
        fits = args[i].count * 4u <= lim->maxStorageBufferRange;
    }
    if (zc_vk.state != 1 || k->state != 1 || !fits ||
        base + groups > zc_vk.props.limits.maxComputeWorkGroupCount[0] ||
        k->local > zc_vk.props.limits.maxComputeWorkGroupSize[0] ||
        k->local > zc_vk.props.limits.maxComputeWorkGroupInvocations ||
        zc_vk_submit_locked(k, args, push, job) != 0) {
        pthread_mutex_unlock(&zc_vk.lock);
        return "no usable Vulkan device";
    }
    return NULL;
#else
    (void)job;
    (void)k;
    (void)args;
    (void)push;
    (void)lo;
    (void)hi;
    (void)piece;
    return "built without Vulkan headers";
#endif
}

/* Send rows [lo, hi) to the device without waiting. `lo` must be a multiple of
 * `k->local`. Returns NULL when the job is in flight, else why it was not sent
 * (the host rows are then untouched). */
static inline const char *zc_vk_begin(ZcVkJob *job, ZcVkKernel *k, const ZcVkArg *args,
                                      const uint32_t *push, int64_t lo, int64_t hi) {
    return zc_vk_begin_pieces(job, k, args, push, lo, hi, 0);
}

/* 1 when zc_vk_end will not block. */
static inline int zc_vk_done(const ZcVkJob *job) {
    (void)job;
#ifdef ZC_VK_AVAILABLE
    return zc_p_vkGetFenceStatus(zc_vk.dev, zc_vk.fence) != VK_NOT_READY;
#else
    return 1;
#endif
}

#ifdef ZC_VK_AVAILABLE
static inline void zc_vk_nap(void) {
#ifdef CLOCK_MONOTONIC
    const struct timespec t = {0, 30000};
    nanosleep(&t, NULL);
#else
    sched_yield();
#endif
}

static inline void zc_vk_bring_back(ZcVkJob *job, uint64_t to) {
    const ZcVkKernel *k = job->kernel;
    for (uint32_t i = 0; i < k->nargs; ++i) {
        if (!job->args[i].written) {
            continue;
        }
        uint8_t *host = (uint8_t *)job->args[i].data + job->back * 4u;
        const uint8_t *device = (const uint8_t *)k->map[i] + job->back * 4u;
        if (!job->trial) {
            zc_vk_copy(host, device, (to - job->back) * 4u);
        } else if (!zc_vk_same(device, host, (to - job->back) * 4u)) {
            job->same = 0;
        }
    }
    job->back = to;
}
#endif

/* Wait and copy the written rows back. Returns 0, or -1 if the device was lost:
 * the rows [lo, job->back) are then done and the rest untouched (`back` stays at
 * `lo` unless the job was sent in pieces). `trip_ns` is 0 when the device had
 * already finished before the call, because the host clock then cannot tell when
 * that was. */
static inline int zc_vk_end(ZcVkJob *job) {
#ifdef ZC_VK_AVAILABLE
    const int waited = zc_p_vkGetFenceStatus(zc_vk.dev, zc_vk.fence) == VK_NOT_READY;
    uint64_t finished = 0; /* when the host first saw the fence */
    for (uint32_t c = 0; job->pieces > 1 && c + 1 < job->pieces; ++c) {
        if (job->lo + (c + 1u) * job->piece_rows <= job->back) {
            continue; /* brought back while the caller polled */
        }
        int ready = 0;
        while (!ready && finished == 0) {
            VkResult ev = zc_p_vkGetEventStatus(zc_vk.dev, zc_vk.piece[c]);
            VkResult fs = zc_p_vkGetFenceStatus(zc_vk.dev, zc_vk.fence);
            ready = ev == VK_EVENT_SET;
            if (fs == VK_SUCCESS) {
                finished = zc_vk_now();
            } else if (fs != VK_NOT_READY || (ev != VK_EVENT_SET && ev != VK_EVENT_RESET) ||
                       zc_vk_now() - job->sent_ns > UINT64_C(10000000000)) {
                break;
            } else if (!ready) {
                zc_vk_nap();
            }
        }
        if (!ready && finished == 0) {
            break;
        }
        zc_vk_bring_back(job, job->lo + (c + 1u) * job->piece_rows);
    }
    const uint64_t patience = UINT64_C(10000000000) * (1u + job->sends / 8u);
    if (zc_p_vkWaitForFences(zc_vk.dev, 1, &zc_vk.fence, VK_TRUE, patience) != VK_SUCCESS) {
        /* The shader only wrote its own copies: rows not brought back are intact. */
        zc_vk.state = -1;
        pthread_mutex_unlock(&zc_vk.lock);
        return -1;
    }
    uint64_t t0 = zc_vk_now();
    if (finished == 0) {
        finished = t0;
    }
    job->times.trip_ns = waited ? finished - job->sent_ns : 0;
    job->times.elapsed_ns = finished - job->sent_ns;
    uint64_t stamp[2];
    if (!job->blank && zc_vk.clock >= 0 && zc_vk.stamps != VK_NULL_HANDLE &&
        zc_p_vkGetQueryPoolResults(zc_vk.dev, zc_vk.stamps, 0, 2, sizeof(stamp), stamp, sizeof(stamp[0]),
                                   VK_QUERY_RESULT_64_BIT) == VK_SUCCESS) {
        uint64_t dev = (uint64_t)((double)(stamp[1] - stamp[0]) * (double)zc_vk.props.limits.timestampPeriod);
        const uint64_t trip = job->times.trip_ns;
        const uint64_t slack = zc_vk.launch_ns * 4u > UINT64_C(1000000) ? zc_vk.launch_ns * 4u : UINT64_C(1000000);
        /* A waited job judges the clock again, against its own trip. */
        if (trip != 0 && (dev > trip + slack || trip > dev + slack)) {
            zc_vk.clock = -1;
        } else if (zc_vk.clock == 1 || trip != 0) {
            job->times.device_ns = dev;
        }
    }
    zc_vk_bring_back(job, job->hi);
    job->times.copy_out_ns = zc_vk_now() - t0;
    pthread_mutex_unlock(&zc_vk.lock);
    return 0;
#else
    (void)job;
    return -1;
#endif
}

/* A percent, or one of these. `race` is for tests: every row goes to the device
 * and the CPU runs them too once `ZC_VK_PATIENCE` nanoseconds have passed. */
enum { ZC_VK_AUTO = -1, ZC_VK_BOTH = -2, ZC_VK_RACE = -3 };

static inline long zc_vk_share(void) {
    static const long turns[] = {0, 100, 50, ZC_VK_BOTH, 25, 75, ZC_VK_AUTO, 100, 0};
    static uint32_t turn;
    const char *s = getenv("ZC_VK_SHARE");
    if (s != NULL && strcmp(s, "race") == 0) {
        return ZC_VK_RACE;
    }
    if (s == NULL || strcmp(s, "auto") == 0) {
        return ZC_VK_AUTO;
    }
    if (strcmp(s, "both") == 0) {
        return ZC_VK_BOTH;
    }
    if (strcmp(s, "vary") == 0) {
        return turns[__atomic_fetch_add(&turn, 1u, __ATOMIC_RELAXED) % (sizeof(turns) / sizeof(turns[0]))];
    }
    long share = strtol(s, NULL, 10);
    return share < 0 ? 0 : share > 100 ? 100 : share;
}

#ifdef ZC_VK_AVAILABLE
/* What the device did during one loop. */
typedef struct {
    uint32_t runs;
    uint32_t pieces;
    ZcVkTimes times;
} ZcVkTally;

static inline void zc_vk_tally(ZcVkTally *t, const ZcVkJob *job) {
    t->runs += 1;
    t->pieces += job->pieces;
    t->times.copy_in_ns += job->times.copy_in_ns;
    t->times.trip_ns += job->times.trip_ns;
    t->times.device_ns += job->times.device_ns;
    t->times.copy_out_ns += job->times.copy_out_ns;
}

/* Wait for a job and account for it. Rows not brought back after a lost device
 * are run here; the ones already back must not run again (`+=` would apply twice). */
static inline int zc_vk_finish(ZcVkJob *job, ZcVkRows *rows, ZcVkTally *tally) {
    if (zc_vk_end(job) != 0) {
        rows->fn((int64_t)job->back, (int64_t)job->hi, ZC_PAR_MAX_THREADS - 1u, rows->ctx);
        return -1;
    }
    zc_vk_tally(tally, job);
    return 0;
}

/* Take `want` rows (at least `least`) from the back for the device, starting on a
 * workgroup boundary. 0 when what is left is not worth a trip. Lock held. */
static inline int zc_vk_claim(ZcVkRows *rows, int64_t want, int64_t local, int64_t least, int64_t *first,
                              int64_t *last) {
    const int64_t left = rows->back - rows->front;
    if (left <= 0 || left < least) {
        return 0;
    }
    want = want < least ? least : want;
    want = want > left ? left : want < 1 ? 1 : want;
    int64_t a = (rows->back - want) / local * local;
    if (a < rows->front) {
        a = (rows->front + local - 1) / local * local;
    }
    if (a >= rows->back) {
        return 0;
    }
    *first = a;
    *last = rows->back;
    rows->back = a;
    return 1;
}

/* Auto mode: send the device runs of rows taken from the back, the next one sized
 * by how fast each side has been going. [first, last) is already claimed. */
static inline void zc_vk_drive(ZcVkKernel *k, const ZcVkArg *args, const uint32_t *push, ZcVkRows *rows,
                               uint64_t piece, int64_t first, int64_t last, ZcVkTally *tally) {
    const int64_t floor_rows = zc_vk_env("ZC_VK_MIN", 65536) / (long)zc_vk_cost(k);
    const int64_t least = floor_rows > (int64_t)k->local ? floor_rows : (int64_t)k->local;
    const uint64_t start_ns = zc_vk_now();
    for (;;) {
        ZcVkJob job;
        const uint64_t t0 = zc_vk_now();
        if (zc_vk_begin_pieces(&job, k, args, push, first, last, piece) != NULL) {
            pthread_mutex_lock(&rows->lock);
            rows->back = last; /* only this thread moves `back` */
            pthread_mutex_unlock(&rows->lock);
            return;
        }
        if (zc_vk_finish(&job, rows, tally) != 0) {
            return;
        }
        /* rows per ns, copies and launch included */
        const double device_rate = (double)(last - first) / (double)(zc_vk_now() - t0 + 1u);
        const double cpu_rate = (double)__atomic_load_n(&rows->cpu_done, __ATOMIC_RELAXED) /
                                (double)(zc_vk_now() - start_ns + 1u);
        pthread_mutex_lock(&rows->lock);
        const int64_t left = rows->back - rows->front;
        /* Not worth a trip when the CPU would be done before it. */
        const int cpu_wins = cpu_rate > 0.0 && (double)left / cpu_rate < 3.0 * (double)zc_vk.launch_ns;
        const int64_t want = (int64_t)((double)left * 0.75 * device_rate / (device_rate + cpu_rate));
        const int more = !cpu_wins && zc_vk_claim(rows, want, (int64_t)k->local, least, &first, &last);
        pthread_mutex_unlock(&rows->lock);
        if (!more) {
            return;
        }
    }
}

/* Open the device and build the shader before the CPU threads start, so that the
 * first loop does not time the driver's set-up. */
static inline int zc_vk_prepare(ZcVkKernel *k) {
    pthread_mutex_lock(&zc_vk.lock);
    const int opening = zc_vk.state == 0, building = k->state == 0;
    const uint64_t t0 = zc_vk_now();
    uint64_t opened = t0;
    if (zc_vk.state == 0) {
        zc_vk.state = zc_vk_open_locked() == 0 ? 1 : -1;
        opened = zc_vk_now();
        if (zc_vk.state == 1) {
            zc_vk_calibrate_locked();
            if (zc_vk_trace()) {
                fprintf(stderr, "zc-vk: device clock %s, launch %llu us\n",
                        zc_vk.clock > 0 ? "checked" : zc_vk.clock < 0 ? "not used" : "not checked",
                        (unsigned long long)(zc_vk.launch_ns / 1000));
            }
        }
    }
    if (zc_vk.state == 1 && k->state == 0 && k->nargs <= zc_vk.props.limits.maxPerStageDescriptorStorageBuffers) {
        k->state = zc_vk_build_locked(k) == 0 ? 1 : -1;
    }
    const int ok = zc_vk.state == 1 && k->state == 1;
    if (zc_vk_trace() && (opening || building)) {
        fprintf(stderr, "zc-vk: setup: device %llu us, clock check and shader %llu us\n",
                (unsigned long long)((opened - t0) / 1000u), (unsigned long long)((zc_vk_now() - opened) / 1000u));
    }
    pthread_mutex_unlock(&zc_vk.lock);
    return ok;
}
#endif /* ZC_VK_AVAILABLE */

#ifdef ZC_VK_AVAILABLE
/* What one loop needs to run, whichever way is chosen. */
typedef struct {
    ZcVkKernel *k;
    const ZcVkArg *args;
    const uint32_t *push;
    ZcParRangeFn fn;
    void *ctx;
    uint64_t piece;
    ZcVkTally tally;
} ZcVkLoop;

/* What the calling thread does for the device while the others take rows. */
typedef struct {
    ZcVkLoop *l;
    ZcVkJob *job;
    int64_t first;
    int64_t last;
} ZcVkFeed;

static inline void zc_vk_feed_one(ZcVkRows *rows, void *arg) {
    const ZcVkFeed *f = (const ZcVkFeed *)arg;
    (void)zc_vk_finish(f->job, rows, &f->l->tally);
}

static inline void zc_vk_feed_all(ZcVkRows *rows, void *arg) {
    const ZcVkFeed *f = (const ZcVkFeed *)arg;
    zc_vk_drive(f->l->k, f->l->args, f->l->push, rows, f->l->piece, f->first, f->last, &f->l->tally);
}

/* Vulkan takes [lo, hi), the CPU `share` percent less of it at the same time.
 * *met is where Vulkan started. Returns NULL, or why nothing ran at all. */
static inline const char *zc_vk_split_run(ZcVkLoop *l, int64_t lo, int64_t hi, long share, int64_t *met) {
    const int64_t local = (int64_t)l->k->local;
    int64_t mid = lo + (hi - lo) * (100 - share) / 100;
    mid = (mid + local - 1) / local * local; /* the device starts on a workgroup boundary */
    if (mid >= hi) {
        return "range smaller than one workgroup";
    }
    ZcVkJob job;
    const char *why = zc_vk_begin_pieces(&job, l->k, l->args, l->push, mid, hi, l->piece);
    if (why != NULL) {
        return why;
    }
    ZcVkRows rows;
    zc_vk_rows_open(&rows, lo, mid, l->fn, l->ctx, zc_vk_cost(l->k));
    ZcVkFeed feed = {l, &job, 0, 0};
    /* A head smaller than a workgroup is not worth the other threads. */
    zc_vk_team(&rows, mid - lo >= local ? zc_vk_threads() : 1u, zc_vk_feed_one, &feed);
    *met = mid;
    return NULL;
}

/* Both sides take rows from their end until they meet. One core is left to the
 * thread that feeds the device and brings its results back. */
static inline void zc_vk_both_run(ZcVkLoop *l, int64_t lo, int64_t hi, int64_t *met) {
    ZcVkRows rows;
    zc_vk_rows_open(&rows, lo, hi, l->fn, l->ctx, zc_vk_cost(l->k));
    /* The device takes its first run before any CPU thread starts. */
    int64_t first = hi, last = hi;
    const int claimed = zc_vk_claim(&rows, (hi - lo) / 8, (int64_t)l->k->local,
                                    zc_vk_env("ZC_VK_MIN", 65536), &first, &last);
    const uint32_t nthreads = zc_vk_threads();
    ZcVkFeed feed = {l, NULL, first, last};
    zc_vk_team(&rows, nthreads > 1 ? nthreads : 2u, claimed ? zc_vk_feed_all : NULL, &feed);
    *met = rows.back;
}

static inline void zc_vk_trace_loop(const ZcVkLoop *l, int64_t lo, int64_t met, int64_t hi, const char *way) {
    if (!zc_vk_trace()) {
        return;
    }
    const ZcVkTally *t = &l->tally;
    fprintf(stderr, "zc-vk: cpu [%lld,%lld) vulkan [%lld,%lld) on %s", (long long)lo, (long long)met,
            (long long)met, (long long)hi, zc_vk.props.deviceName);
    fprintf(stderr, " (%s, %u runs, copy in %llu us, trip %llu us, shader %llu us%s, copy out %llu us, %u threads)\n",
            way, t->runs, (unsigned long long)(t->times.copy_in_ns / 1000),
            (unsigned long long)(t->times.trip_ns / 1000), (unsigned long long)(t->times.device_ns / 1000),
            zc_vk.clock < 0 ? " [device clock not used]" : "",
            (unsigned long long)(t->times.copy_out_ns / 1000), zc_vk_threads());
    if (t->pieces > t->runs) {
        fprintf(stderr, "zc-vk: results came back in %u pieces\n", t->pieces);
    }
}

#endif /* ZC_VK_AVAILABLE */

#ifdef ZC_VK_AVAILABLE
static __attribute__((noinline, unused)) void zc_vk_auto_split(ZcVkLoop *l, int64_t lo, int64_t hi, int64_t whole); /* below */
static inline void zc_vk_race_run(ZcVkLoop *l, int64_t lo, int64_t hi);                                /* below */
#endif

#ifdef ZC_VK_AVAILABLE
/* ---- Setting up on the side ------------------------------------------------
 * Opening the device, building the shader and getting the buffers cost tens of
 * milliseconds. In auto mode a thread of its own does that, and no call waits:
 * rows run on the CPU until the device is ready. */
#define ZC_VK_SETUPS 32u
static pthread_mutex_t zc_vk_setup_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_t zc_vk_setup_threads[ZC_VK_SETUPS];
static uint32_t zc_vk_setup_count;

/* Called at the end of `main` (and at `exit`): a driver must not be torn down
 * under a thread that is still inside it. */
static inline void zc_vk_finish_setup(void) {
    pthread_mutex_lock(&zc_vk_setup_lock);
    for (uint32_t i = 0; i < zc_vk_setup_count; ++i) {
        (void)pthread_join(zc_vk_setup_threads[i], NULL);
    }
    zc_vk_setup_count = 0;
    pthread_mutex_unlock(&zc_vk_setup_lock);
    pthread_mutex_lock(&zc_vk.lock);
    (void)zc_vk_reclaim_locked(1); /* nor under a run nobody waits for */
    pthread_mutex_unlock(&zc_vk.lock);
}

static inline int zc_vk_warm(const ZcVkKernel *k) {
    return __atomic_load_n(&k->warm, __ATOMIC_ACQUIRE);
}

/* One send on zeroed buffers, results left on the device: the driver maps
 * everything and the device leaves its idle clock before anything is timed. No
 * index depends on the data, and the caller's arrays are not touched (they may
 * be gone by now). */
static inline void zc_vk_warm_up(ZcVkKernel *k) {
    ZcVkArg blank[ZC_VK_MAX_ARGS];
    for (uint32_t i = 0; i < k->nargs; ++i) {
        const ZcVkArg none = {NULL, k->warm_bytes[i] / 4u, 0, 0, 0u, 0u, 0u};
        blank[i] = none;
    }
    const int64_t local = (int64_t)k->local;
    const int64_t lo = (k->warm_lo + local - 1) / local * local;
    const int64_t turns = (INT64_C(1) << 24) / (int64_t)zc_vk_cost(k); /* a few ms at most */
    const int64_t most = turns > local ? turns : local;
    const int64_t hi = k->warm_hi - lo > most ? lo + most : k->warm_hi;
    if (hi <= lo) {
        return;
    }
    const uint64_t groups = (uint64_t)(hi - lo + local - 1) / (uint64_t)local;
    pthread_mutex_lock(&zc_vk.lock);
    ZcVkJob job;
    memset(&job, 0, sizeof(job));
    job.kernel = k;
    job.args = blank;
    job.lo = job.back = (uint64_t)lo;
    job.hi = (uint64_t)hi;
    job.pieces = 1;
    job.piece_rows = groups * k->local;
    job.blank = 1;
    const uint64_t t0 = zc_vk_now();
    (void)zc_vk_reclaim_locked(1); /* a thread of its own: it may wait */
    if (zc_vk.state == 1 &&
        (uint64_t)lo / k->local + groups <= zc_vk.props.limits.maxComputeWorkGroupCount[0] &&
        zc_vk_submit_locked(k, blank, k->warm_push, &job) == 0) {
        if (zc_vk_end(&job) == 0 && zc_vk_trace()) { /* unlocks */
            fprintf(stderr, "zc-vk: setup: warm-up %lld rows in %llu us\n", (long long)(hi - lo),
                    (unsigned long long)((zc_vk_now() - t0) / 1000u));
        }
        return;
    }
    pthread_mutex_unlock(&zc_vk.lock);
}

static inline void *zc_vk_setup(void *p) {
    ZcVkKernel *k = (ZcVkKernel *)p;
    const int ok = zc_vk_prepare(k);
    if (ok) {
        pthread_mutex_lock(&zc_vk.lock);
        for (uint32_t i = 0; i < k->nargs; ++i) {
            (void)zc_vk_buffer_locked(k, i, k->warm_bytes[i]); /* a failure shows up at the send */
        }
        int sized = k->nargs <= zc_vk.props.limits.maxPerStageDescriptorStorageBuffers;
        for (uint32_t i = 0; i < k->nargs; ++i) {
            sized = sized && k->cap[i] >= k->warm_bytes[i] &&
                    k->warm_bytes[i] <= zc_vk.props.limits.maxStorageBufferRange;
        }
        pthread_mutex_unlock(&zc_vk.lock);
        if (sized) {
            zc_vk_warm_up(k);
        }
    }
    __atomic_store_n(&k->warm, ok ? 2 : -1, __ATOMIC_RELEASE);
    return NULL;
}

/* Open the device and prepare `k`, on a side thread, or before returning if
 * `wait`: also when another call already started it. */
static inline void zc_vk_start_setup(ZcVkKernel *k, const ZcVkArg *args, const uint32_t *push, int64_t lo,
                                     int64_t hi, int wait) {
    pthread_mutex_lock(&zc_vk_setup_lock);
    if (zc_vk_warm(k) == 0) {
        static int registered;
        for (uint32_t i = 0; i < k->nargs; ++i) {
            k->warm_bytes[i] = args[i].count * 4u;
        }
        memcpy(k->warm_push, push, k->push_words * 4u);
        k->warm_lo = lo;
        k->warm_hi = hi;
        __atomic_store_n(&k->warm, 1, __ATOMIC_RELEASE);
        if (!registered) {
            registered = atexit(zc_vk_finish_setup) == 0;
        }
        if (wait || !registered || zc_vk_setup_count >= ZC_VK_SETUPS ||
            pthread_create(&zc_vk_setup_threads[zc_vk_setup_count], NULL, zc_vk_setup, k) != 0) {
            (void)zc_vk_setup(k); /* here and now */
        } else {
            zc_vk_setup_count += 1;
        }
    } else if (wait && zc_vk_warm(k) == 1) { /* the setup threads do not take this lock */
        for (uint32_t i = 0; i < zc_vk_setup_count; ++i) {
            (void)pthread_join(zc_vk_setup_threads[i], NULL);
        }
        zc_vk_setup_count = 0;
    }
    pthread_mutex_unlock(&zc_vk_setup_lock);
}

/* The device is not ready yet. The CPU threads take the rows; if the device
 * becomes ready while many are left, auto mode gets those. */
typedef struct {
    ZcVkLoop *l;
    int64_t lo, hi;
    int64_t first; /* where the rows handed over start, `hi` if none */
    int hand_over;
} ZcVkColdStart;

static inline void zc_vk_cold_lead(ZcVkRows *rows, void *arg) {
    ZcVkColdStart *c = (ZcVkColdStart *)arg;
    zc_vk_start_setup(c->l->k, c->l->args, c->l->push, c->lo, c->hi, 0);
    for (;;) {
        pthread_mutex_lock(&rows->lock);
        const int64_t a = rows->front, b = rows->back - a > rows->bite ? a + rows->bite : rows->back;
        /* A small remainder is not worth sending, nor timing as a whole call. */
        const int ready = c->hand_over && rows->back - a >= (c->hi - c->lo) / 4 && b > a &&
                          zc_vk_warm(c->l->k) == 2;
        if (ready) {
            c->first = a;
            rows->front = rows->back; /* the CPU threads stop after their current run */
        } else if (b > a) {
            rows->front = b;
        }
        pthread_mutex_unlock(&rows->lock);
        if (ready || b <= a) {
            return;
        }
        rows->fn(a, b, 0u, rows->ctx);
    }
}

static inline void zc_vk_cold_start(ZcVkLoop *l, int64_t lo, int64_t hi, int hand_over) {
    /* Unless the device may join this very call (ZC_VK_LONG), the rows run as
     * without --vulkan. Auto mode asks for the device only once the loop has
     * spent ZC_VK_AFTER ms on the CPU: setting it up beside the first calls
     * slowed them by half (an i7: 13.9 ms instead of 9.1), and a program that
     * stops before then never needed it. */
    if (zc_vk_as_host(l->k->host, hi - lo) && !(hand_over && zc_vk_env("ZC_VK_LONG", 0) != 0)) {
        const uint64_t after = (uint64_t)zc_vk_env("ZC_VK_AFTER", 50) * 1000000u;
        const int ask = !hand_over || getenv("ZC_VK_MIN") != NULL ||
                        __atomic_load_n(&l->k->cold_ns, __ATOMIC_RELAXED) >= after;
        if (ask) {
            zc_vk_start_setup(l->k, l->args, l->push, lo, hi, 0);
        }
        const uint64_t t0 = zc_vk_now();
        l->k->host(lo, hi, l->fn, l->ctx, NULL);
        (void)__atomic_fetch_add(&l->k->cold_ns, zc_vk_now() - t0, __ATOMIC_RELAXED);
        zc_vk_trace_cpu(lo, hi, zc_vk_warm(l->k) == -1  ? "no usable Vulkan device"
                                : zc_vk_warm(l->k) == 0 ? "the device is set up later"
                                                        : "the device is being set up");
        return;
    }
    ZcVkRows rows;
    zc_vk_rows_open(&rows, lo, hi, l->fn, l->ctx, zc_vk_cost(l->k));
    ZcVkColdStart cold = {l, lo, hi, hi, hand_over};
    const uint32_t nthreads = hi - lo > rows.bite ? zc_vk_threads() : 1u;
    /* Kept threads: starting new ones while the driver starts made calls on an
     * i7-12700K take up to 31 ms, against 13. */
    const char *team = getenv("ZC_VK_TEAM");
    if (team != NULL && team[0] == 'n') {
        zc_vk_team(&rows, nthreads, zc_vk_cold_lead, &cold);
    } else {
        zc_vk_team_kept(&rows, nthreads, zc_vk_cold_lead, &cold);
    }
    if (zc_vk_trace()) {
        fprintf(stderr, "zc-vk: cpu [%lld,%lld) (%s)\n", (long long)lo, (long long)cold.first,
                zc_vk_warm(l->k) == -1 ? "no usable Vulkan device" : "the device is being set up");
    }
    if (cold.first < hi) {
        zc_vk_auto_split(l, cold.first, hi, hi - lo);
    }
}
#else
static inline void zc_vk_finish_setup(void) {}
#endif

/* One whole loop, on the CPU threads, on Vulkan, or on both. */
static inline void zc_vk_for(ZcVkKernel *k, const ZcVkArg *args, const uint32_t *push,
                             int64_t lo, int64_t hi, ZcParRangeFn cpu_fn, void *ctx) {
    if (hi <= lo) {
        return;
    }
    const long share = zc_vk_share();
    if (share == 0 || lo < 0 || hi > INT32_MAX) {
        zc_vk_kernel_on_cpu(k, lo, hi, cpu_fn, ctx, share == 0 ? "ZC_VK_SHARE=0" : "range outside 32 bits");
        return;
    }
#ifdef ZC_VK_AVAILABLE
    /* The CPU side stops the program on a bad index, so the whole range is checked first. */
    const char *why = zc_vk_refusal(k, args, lo, hi);
    const int64_t least = zc_vk_env("ZC_VK_MIN", 65536);
    /* In auto mode zc_split.h has its own floor; this one only spares opening the
     * device for a handful of rows. */
    if (why == NULL && share < 0 &&
        zc_vk_work((uint64_t)(hi > lo ? hi - lo : 0), zc_vk_cost(k)) <
            (uint64_t)(share == ZC_VK_AUTO && least > 4096 ? 4096 : least > 0 ? least : 0)) {
        why = "too few rows to be worth a trip";
    }
    ZcVkLoop loop = {k, args, push, cpu_fn, ctx, (uint64_t)zc_vk_env("ZC_VK_CHUNK", 262144), {0}};
    if (why == NULL && zc_vk_warm(k) != 2) {
        if (zc_vk_env("ZC_VK_WAIT", 0) != 0 || share == 100) { /* 100: the card alone */
            zc_vk_start_setup(k, args, push, lo, hi, 1);
            why = zc_vk_warm(k) == 2 ? NULL : "no usable Vulkan device";
        } else if (zc_vk_warm(k) == -1) {
            why = "no usable Vulkan device";
        } else {
            zc_vk_cold_start(&loop, lo, hi, share == ZC_VK_AUTO);
            return;
        }
    }
    if (why == NULL && !zc_vk_prepare(k)) {
        why = "no usable Vulkan device";
    }
    int64_t met = hi;
    if (why == NULL && share >= 0) {
        why = zc_vk_split_run(&loop, lo, hi, share, &met);
        if (why == NULL) {
            zc_vk_trace_loop(&loop, lo, met, hi, "fixed");
        }
    }
    if (why != NULL) {
        zc_vk_kernel_on_cpu(k, lo, hi, cpu_fn, ctx, why);
        return;
    }
    if (share == ZC_VK_RACE) {
        zc_vk_race_run(&loop, lo, hi);
    } else if (share == ZC_VK_BOTH) {
        zc_vk_both_run(&loop, lo, hi, &met);
        zc_vk_trace_loop(&loop, lo, met, hi, "both");
    } else if (share == ZC_VK_AUTO) {
        zc_vk_auto_split(&loop, lo, hi, hi - lo);
    }
#else
    (void)k;
    (void)args;
    (void)push;
    zc_vk_kernel_on_cpu(k, lo, hi, cpu_fn, ctx, "built without Vulkan headers");
#endif
}

/* ---- Plain callbacks, for a scheduler that does not know about Vulkan ---------
 * A "group" is a number naming one kernel with its slices. Rows are sent in
 * multiples of the kernel's workgroup: `first` must be a multiple of `local`.
 */
typedef struct {
    ZcVkKernel *kernel;
    const ZcVkArg *args;
    const uint32_t *push;
} ZcVkGroup;

typedef struct {
    const ZcVkGroup *groups;
    uint32_t ngroups;
    uint64_t tickets; /* last ticket handed out */
    uint64_t open;    /* ticket in flight, 0 if none */
    ZcVkJob job;
    /* The CPU's rows function, to race a run that is late; NULL = never. */
    ZcParRangeFn fn;
    void *ctx;
    uint64_t patience_ns; /* how long a run may take before it is raced */
    uint64_t allowed_ns;  /* the caller's patience for the next run, 0 = ours */
    uint64_t cpu_upto;    /* the CPU raced and did [job.lo, cpu_upto) */
    uint64_t piece;       /* rows of the pieces a run comes back in, 0 = whole */
} ZcVkDevice;

/* Start rows [first, first + count) of a group without waiting. 0 means refused. */
static inline uint64_t zc_vk_dev_send(void *ctx, uint32_t group, uint64_t first, uint64_t count, uint64_t piece) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
    const uint64_t allowed = d->allowed_ns; /* for this send only, sent or not */
    d->allowed_ns = 0;
    if (d->open != 0 || group >= d->ngroups || count == 0 || first > INT32_MAX || count > INT32_MAX) {
        return 0;
    }
    const ZcVkGroup *g = &d->groups[group];
    if (zc_vk_begin_pieces(&d->job, g->kernel, g->args, g->push, (int64_t)first, (int64_t)(first + count), piece) !=
        NULL) {
        return 0;
    }
    d->open = ++d->tickets;
    d->cpu_upto = 0;
    /* Half as long again as the last run of this size; a size never timed is
     * raced at once, the CPU having nothing else to do while it waits. */
    ZcVkKernel *k = g->kernel;
    d->patience_ns = allowed != 0 ? allowed : k->seen_rows == count ? k->seen_ns + k->seen_ns / 2u : 0u;
    return d->open;
}

static inline uint64_t zc_vk_dev_submit(void *ctx, uint32_t group, uint64_t first, uint64_t count) {
    return zc_vk_dev_send(ctx, group, first, count, ((const ZcVkDevice *)ctx)->piece);
}

static inline void zc_vk_dev_patience(void *ctx, uint64_t ns) {
    ((ZcVkDevice *)ctx)->allowed_ns = ns;
}

#ifdef ZC_VK_AVAILABLE
/* Note how long the run under way took, for the patience of the next one. */
static inline void zc_vk_learn_time(const ZcVkJob *job) {
    if (zc_vk_look()) {
        job->kernel->seen_rows = job->hi - job->lo;
        job->kernel->seen_ns = __atomic_load_n(&zc_vk.seen_ns, __ATOMIC_ACQUIRE) - job->sent_ns;
    }
}
#endif

/* Whether the run is over. A late one is raced: the CPU computes the same rows
 * until either side has them all, so that no call takes much longer than the
 * CPU alone would. Both compute the same bits, whoever ends first. */
static inline bool zc_vk_dev_done(void *ctx, uint64_t ticket) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
    if (ticket != d->open) {
        return true;
    }
#ifdef ZC_VK_AVAILABLE
    if (zc_vk_look() || d->cpu_upto != 0u) {
        return true;
    }
    /* A piece that is ready is brought back now, while the rest is computed. */
    ZcVkJob *job = &d->job;
    if (!job->trial && job->pieces > 1) {
        const uint64_t c = (job->back - job->lo) / job->piece_rows;
        if (c + 1u < job->pieces && zc_p_vkGetEventStatus(zc_vk.dev, zc_vk.piece[c]) == VK_EVENT_SET) {
            zc_vk_bring_back(job, job->lo + (c + 1u) * job->piece_rows);
        }
    }
    if (d->fn == NULL || d->job.trial || zc_vk_now() - d->job.sent_ns < d->patience_ns) {
        return false;
    }
    ZcVkRows rows;
    zc_vk_rows_open(&rows, (int64_t)d->job.back, (int64_t)d->job.hi, d->fn, d->ctx, zc_vk_cost(d->job.kernel));
    rows.race = 1;
    zc_vk_team(&rows, zc_vk_threads(), NULL, NULL);
    d->cpu_upto = (uint64_t)rows.front;
    if (zc_vk_trace()) {
        fprintf(stderr, "zc-vk: late run raced: the CPU did [%llu, %llu)%s\n", (unsigned long long)d->job.lo,
                (unsigned long long)d->cpu_upto, d->cpu_upto == d->job.hi ? ", all of it" : "");
    }
    return true;
#else
    return zc_vk_done(&d->job) != 0;
#endif
}

/* The host time (CLOCK_MONOTONIC) the run was first seen finished, 0 if not yet. */
static inline uint64_t zc_vk_dev_ready_ns(void *ctx, uint64_t ticket) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
#ifdef ZC_VK_AVAILABLE
    return ticket == d->open && zc_vk_look() ? __atomic_load_n(&zc_vk.seen_ns, __ATOMIC_ACQUIRE) : 0u;
#else
    (void)d;
    (void)ticket;
    return 0u;
#endif
}

/* Wait, write the results back and give the measured times. On false nothing
 * was written and the rows are still to be run. */
static inline bool zc_vk_dev_collect(void *ctx, uint64_t ticket, uint64_t *transfer_ns, uint64_t *compute_ns) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
    if (ticket == 0 || ticket != d->open) {
        return false;
    }
    d->open = 0;
#ifdef ZC_VK_AVAILABLE
    if (d->cpu_upto == d->job.hi) { /* the CPU won: the device's rows are not wanted */
        if (zc_vk_look()) {
            d->job.back = d->job.hi;
            (void)zc_vk_end(&d->job);
        } else {
            zc_vk_abandon();
        }
        *transfer_ns = 0;
        *compute_ns = 0;
        return true;
    }
    /* Also after a race the device beat: else the CPU would race every run. */
    zc_vk_learn_time(&d->job);
#endif
    if (zc_vk_end(&d->job) != 0) {
        /* Rows the CPU already did, or brought back in pieces, must not be run
         * again by the caller. */
        const uint64_t from = d->cpu_upto > d->job.back ? d->cpu_upto : d->job.back;
        if (from == d->job.lo) {
            return false;
        }
        d->fn((int64_t)from, (int64_t)d->job.hi, 0u, d->ctx);
        *transfer_ns = 0;
        *compute_ns = 0;
        return true;
    }
    const ZcVkTimes *t = &d->job.times;
#ifndef ZC_VK_AVAILABLE
    (void)transfer_ns;
    (void)compute_ns;
    (void)t;
    return false;
#else
    /* Copies plus the cost of sending and waking up, never the time the shader ran:
     * `transfer_ns + compute_ns` counts it once. */
    if (t->device_ns != 0) {
        if (t->trip_ns > t->device_ns) {
            zc_vk.launch_ns = t->trip_ns - t->device_ns;
        }
        *compute_ns = t->device_ns;
    } else {
        /* No device clock: the host clock, which is an upper bound when the
         * device finished before anyone waited. */
        uint64_t seen = t->trip_ns != 0 ? t->trip_ns : t->elapsed_ns;
        *compute_ns = seen > zc_vk.launch_ns ? seen - zc_vk.launch_ns : seen;
    }
    *transfer_ns = t->copy_in_ns + t->copy_out_ns + zc_vk.launch_ns;
    return true;
#endif
}

/* A trial send, for a scheduler to time the device on rows the CPU is also
 * doing. The inputs are copied before this returns; the host arrays are never
 * written. */
static inline uint64_t zc_vk_dev_try_submit(void *ctx, uint32_t group, uint64_t first, uint64_t count) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
    const uint64_t ticket = zc_vk_dev_send(ctx, group, first, count, 0); /* compared once, when all is done */
    if (ticket == 0 && zc_vk_trace()) {
        fprintf(stderr, "zc-vk: trial send refused: the device is still busy, or cannot take these rows\n");
    }
    if (ticket != 0) {
        d->job.trial = 1;
        d->job.same = 1;
        if (zc_vk_trace()) {
            fprintf(stderr, "zc-vk: trial send: vulkan [%llu, %llu)\n", (unsigned long long)first,
                    (unsigned long long)(first + count));
        }
    }
    return ticket;
}

/* Wait, read the results as `collect` would and compare them with what the host
 * holds, then drop them. `*same` is false on any differing bit. */
static inline bool zc_vk_dev_try_collect(void *ctx, uint64_t ticket, bool *same) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
    *same = true;
    if (ticket == 0 || ticket != d->open) {
        return false;
    }
    d->open = 0;
#ifdef ZC_VK_AVAILABLE
    if (!zc_vk_look()) { /* not worth waiting for: let it end on its own */
        if (zc_vk_trace()) {
            fprintf(stderr, "zc-vk: trial left running: not done %llu us after the send\n",
                    (unsigned long long)((zc_vk_now() - d->job.sent_ns) / 1000u));
        }
        zc_vk_abandon();
        return false;
    }
    zc_vk_learn_time(&d->job);
    if (zc_vk_trace()) {
        fprintf(stderr, "zc-vk: trial done %llu us after the send\n",
                (unsigned long long)((__atomic_load_n(&zc_vk.seen_ns, __ATOMIC_ACQUIRE) - d->job.sent_ns) / 1000u));
    }
#endif
    if (zc_vk_end(&d->job) != 0) {
        return false;
    }
    *same = d->job.same != 0;
    if (!*same) {
        fprintf(stderr, "zc-vk: the Vulkan device computed different results on a trial\n");
    }
    return true;
}

#ifdef ZC_VK_AVAILABLE
static inline void zc_vk_race_run(ZcVkLoop *l, int64_t lo, int64_t hi) {
    const int64_t local = (int64_t)l->k->local;
    int64_t first = (lo + local - 1) / local * local;
    first = first < hi ? first : hi;
    if (first > lo) {
        zc_vk_cpu_run(lo, first, l->fn, l->ctx, zc_vk_cost(l->k), &l->k->team, l->k->host);
    }
    if (first >= hi) {
        return;
    }
    const ZcVkGroup group = {l->k, l->args, l->push};
    ZcVkDevice dev = {.groups = &group, .ngroups = 1, .fn = l->fn, .ctx = l->ctx};
    const uint64_t ticket = zc_vk_dev_submit(&dev, 0, (uint64_t)first, (uint64_t)(hi - first));
    uint64_t transfer, compute;
    if (ticket != 0) {
        dev.patience_ns = (uint64_t)zc_vk_env("ZC_VK_PATIENCE", 0);
        while (!zc_vk_dev_done(&dev, ticket)) {
        }
        if (zc_vk_dev_collect(&dev, ticket, &transfer, &compute)) {
            return;
        }
    }
    zc_vk_cpu_run(first, hi, l->fn, l->ctx, zc_vk_cost(l->k), &l->k->team, l->k->host);
}

static inline void zc_vk_split_cpu(void *ctx, uint64_t first, uint64_t count) {
    ZcVkLoop *l = (ZcVkLoop *)ctx;
    zc_vk_cpu_run((int64_t)first, (int64_t)(first + count), l->fn, l->ctx, zc_vk_cost(l->k), &l->k->team,
                  l->k->host);
}

static inline uint64_t zc_vk_split_submit(void *ctx, uint32_t group, uint64_t first, uint64_t count) {
    const uint64_t ticket = zc_vk_dev_submit(ctx, group, first, count);
    if (ticket != 0 && zc_vk_trace()) {
        fprintf(stderr, "zc-vk: auto split: vulkan [%llu, %llu)\n", (unsigned long long)first,
                (unsigned long long)(first + count));
    }
    return ticket;
}

/* Auto mode: zc_split.h measures inside the first call, then compares the CPU,
 * the device and both by the clock. */
static __attribute__((noinline, unused)) void zc_vk_auto_split(ZcVkLoop *l, int64_t lo, int64_t hi, int64_t whole) {
    const int64_t local = (int64_t)l->k->local;
    int64_t first = (lo + local - 1) / local * local;
    first = first < hi ? first : hi;
    if (first > lo) {
        zc_vk_cpu_run(lo, first, l->fn, l->ctx, zc_vk_cost(l->k), &l->k->team, l->k->host);
    }
    if (first >= hi) {
        return;
    }
    /* What was learned belongs to one loop at a time. */
    static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
    if (pthread_mutex_trylock(&lock) != 0) {
        zc_vk_cpu_run(first, hi, l->fn, l->ctx, zc_vk_cost(l->k), &l->k->team, l->k->host); /* the device is taken */
        return;
    }
    /* learned per size of the whole loop, even when setup let the CPU start it */
    const uint64_t work_size = zc_vk_work((uint64_t)whole, zc_vk_cost(l->k));
    const int size = 63 - __builtin_clzll((unsigned long long)work_size);
    const ZcVkGroup group = {l->k, l->args, l->push};
    ZcVkDevice dev = {.groups = &group, .ngroups = 1, .fn = l->fn, .ctx = l->ctx, .piece = l->piece};
    const ZcDevice device = {&dev,
                             zc_vk_split_submit,
                             zc_vk_dev_done,
                             zc_vk_dev_collect,
                             zc_vk_dev_try_submit,
                             zc_vk_dev_try_collect,
                             zc_vk_dev_ready_ns,
                             true,
                             zc_vk_dev_patience};
    uint64_t moved = 1u; /* bytes a call sends or copies back */
    for (uint32_t i = 0; i < l->k->nargs; ++i) {
        moved = zc_split_add(moved, zc_split_mul(l->args[i].count, 4u));
    }
    const ZcSplit split = {.device = &device,
                           .align = l->k->local,
                           /* this much work for each byte moved: try the device early */
                           .heavy = work_size / moved >= 1000u,
                           /* off unless asked: such a call is checked on few of its rows */
                           .long_cpu_ns = (uint64_t)zc_vk_env("ZC_VK_LONG", 0) * 1000000u,
                           /* a lowered floor asks to see the device used, as before */
                           .min_cpu_ns = getenv("ZC_VK_MIN") != NULL ? 1u : 0u};
    ZcSplitWork work = {.group = &l->k->split[size < 47 ? size : 47],
                        .first = (uint64_t)first,
                        .rows = (uint64_t)(hi - first)};
    work.group->cpu = zc_vk_split_cpu;
    work.group->cpu_ctx = l;
    /* The CPU time spent before the device was ready counts for the trials too. */
    work.group->done_ps = zc_split_add(
        work.group->done_ps, zc_split_mul(__atomic_exchange_n(&l->k->cold_ns, 0u, __ATOMIC_RELAXED), 1000u));
    const uint64_t t0 = zc_vk_now();
    zc_split_wave(&split, &work, 1);
    work.group->cpu_ctx = NULL; /* `l` does not outlive this call */
    if (zc_vk_trace()) {
        const ZcSplitGroup *g = work.group;
        fprintf(stderr, "zc-vk: auto split: %lld rows, %llu to the device after measuring, %llu us%s",
                (long long)(hi - first), (unsigned long long)work.device_rows,
                (unsigned long long)((zc_vk_now() - t0) / 1000u), split.heavy ? ", heavy rows" : "");
        /* what it has learned, in picoseconds: why the device is or is not used */
        if (g->checked != 0xFFFFu) { /* the checks before any result is used */
            fprintf(stderr, ", rows checked %04x, waiting %u calls, next tries ask %u/1000 of a call%s", g->checked,
                    g->hold, zc_split_need(&split, g), g->open != 0u ? ", series open" : "");
        }
        fprintf(stderr, " (whole calls per row: cpu %llu, device %llu, both %llu, kept %s%s)\n",
                (unsigned long long)g->way_row_ps[ZC_SPLIT_CPU], (unsigned long long)g->way_row_ps[ZC_SPLIT_DEVICE],
                (unsigned long long)g->way_row_ps[ZC_SPLIT_BOTH],
                g->way == ZC_SPLIT_CPU ? "cpu" : g->way == ZC_SPLIT_DEVICE ? "device" : "both",
                g->in_trial != 0u ? ", on trial" : "");
    }
    pthread_mutex_unlock(&lock);
}
#endif

#endif /* ZC_VK_RUNTIME_H */
