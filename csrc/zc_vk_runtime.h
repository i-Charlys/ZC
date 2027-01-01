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
 *   ZC_VK_SHARE=0..100  percent of the rows given to Vulkan (default 50), or
 *                       `vary`: another part at each loop, so that rows change sides
 *   ZC_VK_DEVICE=N      physical device number (default: best non-CPU, else first)
 *   ZC_VK_THREADS=N     CPU threads for the rows and the copies (default: all cores)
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

#if !defined(_WIN32)
#include <unistd.h>
#endif

#define ZC_VK_MAX_ARGS 16
#define ZC_VK_MAX_PUSH 32 /* 32-bit words, the minimum every device accepts */
#define ZC_VK_PIECES 16   /* at most this many pieces per loop */

/* One captured slice, in the order of the shader's bindings. */
typedef struct {
    void *data;
    uint64_t count;  /* elements of 4 bytes */
    int32_t min_off; /* indices used are i + min_off .. i + max_off */
    int32_t max_off;
    uint32_t written;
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
    VkCommandBuffer cmd;
    VkFence fence;
    VkPhysicalDeviceMemoryProperties mem;
    VkPhysicalDeviceProperties props;
    VkQueryPool stamps; /* null when the queue has no timestamps */
    uint64_t launch_ns; /* last measured send + wake-up cost */
    int clock;          /* device timestamps: 1 believed, 0 not checked, -1 wrong */
    VkEvent piece[ZC_VK_PIECES]; /* set by the device as each piece is finished */
    uint32_t npieces;   /* events created */
    pthread_mutex_t lock; /* held from begin to end */
} zc_vk = {.lock = PTHREAD_MUTEX_INITIALIZER};
#endif

/* One shader. The compiler emits one static instance per loop. */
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
} ZcVkKernel;

/* `zc_par_for_range` runs on one thread when asked for 0, so the count is explicit. */
static inline uint32_t zc_vk_threads(void) {
    long n = 1;
    const char *e = getenv("ZC_VK_THREADS");
    if (e != NULL) {
        n = strtol(e, NULL, 10);
    } else {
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
 * per core (about 250 MB/s on an Apple M1). Small ones stay on this thread. */
static inline void zc_vk_copy(void *dst, const void *src, uint64_t bytes) {
    ZcVkCopy c = {(uint8_t *)dst, (const uint8_t *)src};
    zc_par_for_range(0, (int64_t)bytes, INT64_C(262144), zc_vk_threads(), zc_vk_copy_part, &c);
}

static inline int zc_vk_trace(void) {
    const char *e = getenv("ZC_VK_TRACE");
    return e != NULL && e[0] == '1';
}

static inline void zc_vk_all_cpu(int64_t lo, int64_t hi, ZcParRangeFn fn, void *ctx, const char *why) {
    if (zc_vk_trace()) {
        fprintf(stderr, "zc-vk: cpu [%lld,%lld) (%s)\n", (long long)lo, (long long)hi, why);
    }
    zc_par_for_range(lo, hi, 1024, zc_vk_threads(), fn, ctx);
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
                                       .commandBufferCount = 1};
    if (zc_p_vkAllocateCommandBuffers(zc_vk.dev, &cai, &zc_vk.cmd) != VK_SUCCESS) {
        return -1;
    }
    VkFenceCreateInfo fci = {.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};
    if (zc_p_vkCreateFence(zc_vk.dev, &fci, NULL, &zc_vk.fence) != VK_SUCCESS) {
        return -1;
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
        uint64_t from = (uint64_t)((int64_t)mid + a->min_off);
        uint64_t to = (uint64_t)((int64_t)hi + a->max_off);
        zc_vk_copy((uint8_t *)k->map[i] + from * 4u, (const uint8_t *)a->data + from * 4u, (to - from) * 4u);
    }
    for (uint32_t c = 0; job->pieces > 1 && c < job->pieces; ++c) {
        if (zc_p_vkResetEvent(zc_vk.dev, zc_vk.piece[c]) != VK_SUCCESS) {
            return -1;
        }
    }
    job->sent_ns = zc_vk_now();
    job->times.copy_in_ns = job->sent_ns - t0;
    VkCommandBufferBeginInfo bi = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,
                                   .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
    if (zc_p_vkResetCommandBuffer(zc_vk.cmd, 0) != VK_SUCCESS ||
        zc_p_vkBeginCommandBuffer(zc_vk.cmd, &bi) != VK_SUCCESS) {
        return -1;
    }
    zc_p_vkCmdBindPipeline(zc_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, k->pipeline);
    zc_p_vkCmdBindDescriptorSets(zc_vk.cmd, VK_PIPELINE_BIND_POINT_COMPUTE, k->layout, 0, 1, &k->set, 0, NULL);
    uint32_t pc[ZC_VK_MAX_PUSH];
    memcpy(pc, push, k->push_words * 4u);
    pc[0] = (uint32_t)hi;
    zc_p_vkCmdPushConstants(zc_vk.cmd, k->layout, VK_SHADER_STAGE_COMPUTE_BIT, 0, k->push_words * 4u, pc);
    uint32_t base = (uint32_t)(mid / k->local);
    uint32_t groups = (uint32_t)((hi - mid + k->local - 1u) / k->local);
    if (zc_vk.stamps != VK_NULL_HANDLE) {
        zc_p_vkCmdResetQueryPool(zc_vk.cmd, zc_vk.stamps, 0, 2);
        zc_p_vkCmdWriteTimestamp(zc_vk.cmd, VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, zc_vk.stamps, 0);
    }
    if (job->pieces == 1) {
        zc_p_vkCmdDispatchBase(zc_vk.cmd, base, 0, 0, groups, 1, 1);
    } else {
        /* After each piece, make its rows visible to the host and say so. */
        const uint32_t step = (uint32_t)(job->piece_rows / k->local);
        VkMemoryBarrier pb = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                              .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                              .dstAccessMask = VK_ACCESS_HOST_READ_BIT};
        for (uint32_t c = 0; c < job->pieces; ++c) {
            uint32_t from = c * step;
            zc_p_vkCmdDispatchBase(zc_vk.cmd, base + from, 0, 0, groups - from < step ? groups - from : step, 1, 1);
            zc_p_vkCmdPipelineBarrier(zc_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0,
                                      1, &pb, 0, NULL, 0, NULL);
            zc_p_vkCmdSetEvent(zc_vk.cmd, zc_vk.piece[c], VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT);
        }
    }
    if (zc_vk.stamps != VK_NULL_HANDLE) {
        zc_p_vkCmdWriteTimestamp(zc_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, zc_vk.stamps, 1);
    }
    VkMemoryBarrier mb = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
                          .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
                          .dstAccessMask = VK_ACCESS_HOST_READ_BIT};
    zc_p_vkCmdPipelineBarrier(zc_vk.cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT, 0, 1,
                              &mb, 0, NULL, 0, NULL);
    if (zc_p_vkEndCommandBuffer(zc_vk.cmd) != VK_SUCCESS) {
        return -1;
    }
    VkSubmitInfo si = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &zc_vk.cmd};
    if (zc_p_vkResetFences(zc_vk.dev, 1, &zc_vk.fence) != VK_SUCCESS ||
        zc_p_vkQueueSubmit(zc_vk.queue, 1, &si, zc_vk.fence) != VK_SUCCESS) {
        return -1;
    }
    return 0;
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
    if (zc_vk.stamps == VK_NULL_HANDLE || zc_vk_build_locked(&k) != 0 || zc_vk_buffer_locked(&k, 0, rows * 4u) != 0) {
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
    for (uint32_t i = 0; i < k->nargs; ++i) {
        const ZcVkArg *a = &args[i];
        /* The CPU loop stops the program on a bad index; the shader would not. */
        if (a->count > (UINT64_C(1) << 29) || lo + a->min_off < 0 ||
            hi - 1 + a->max_off >= (int64_t)a->count) {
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
static inline void zc_vk_bring_back(ZcVkJob *job, uint64_t to) {
    const ZcVkKernel *k = job->kernel;
    for (uint32_t i = 0; i < k->nargs; ++i) {
        if (job->args[i].written) {
            zc_vk_copy((uint8_t *)job->args[i].data + job->back * 4u, (const uint8_t *)k->map[i] + job->back * 4u,
                       (to - job->back) * 4u);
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
                sched_yield();
            }
        }
        if (!ready && finished == 0) {
            break;
        }
        zc_vk_bring_back(job, job->lo + (c + 1u) * job->piece_rows);
    }
    if (zc_p_vkWaitForFences(zc_vk.dev, 1, &zc_vk.fence, VK_TRUE, UINT64_C(10000000000)) != VK_SUCCESS) {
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
    if (zc_vk.clock >= 0 && zc_vk.stamps != VK_NULL_HANDLE &&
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

static inline long zc_vk_share(void) {
    static const long turns[] = {0, 100, 50, 25, 75, 100, 0};
    static uint32_t turn;
    const char *s = getenv("ZC_VK_SHARE");
    if (s == NULL) {
        return 50;
    }
    if (strcmp(s, "vary") == 0) {
        return turns[__atomic_fetch_add(&turn, 1u, __ATOMIC_RELAXED) % (sizeof(turns) / sizeof(turns[0]))];
    }
    long share = strtol(s, NULL, 10);
    return share < 0 ? 0 : share > 100 ? 100 : share;
}

/* One whole loop: Vulkan takes the last ZC_VK_SHARE percent, the CPU threads the rest. */
static inline void zc_vk_for(ZcVkKernel *k, const ZcVkArg *args, const uint32_t *push,
                             int64_t lo, int64_t hi, ZcParRangeFn cpu_fn, void *ctx) {
    if (hi <= lo) {
        return;
    }
    long share = zc_vk_share();
    if (share == 0 || lo < 0 || hi > INT32_MAX) {
        zc_vk_all_cpu(lo, hi, cpu_fn, ctx, share == 0 ? "ZC_VK_SHARE=0" : "range outside 32 bits");
        return;
    }
    /* The device starts on a workgroup boundary, the CPU takes what is before. */
    int64_t mid = lo + (hi - lo) * (100 - share) / 100;
    mid = (mid + k->local - 1) / k->local * k->local;
    if (mid >= hi) {
        zc_vk_all_cpu(lo, hi, cpu_fn, ctx, "range smaller than one workgroup");
        return;
    }
#ifdef ZC_VK_AVAILABLE
    /* The CPU part stops the program on a bad index, so the whole range is checked first. */
    const char *why = zc_vk_refusal(k, args, lo, hi);
#else
    const char *why = NULL;
#endif
    ZcVkJob job;
    if (why == NULL) {
        const char *c = getenv("ZC_VK_CHUNK");
        long piece = c != NULL ? strtol(c, NULL, 10) : 262144;
        why = zc_vk_begin_pieces(&job, k, args, push, mid, hi, piece > 0 ? (uint64_t)piece : 0u);
    }
    if (why != NULL) {
        zc_vk_all_cpu(lo, hi, cpu_fn, ctx, why);
        return;
    }
    if (mid > lo) {
        zc_par_for_range(lo, mid, 1024, zc_vk_threads(), cpu_fn, ctx);
    }
    if (zc_vk_end(&job) != 0) {
        /* Rows already brought back are done: running them again could apply
         * `+=` twice. */
        zc_vk_all_cpu((int64_t)job.back, hi, cpu_fn, ctx, "device lost");
        return;
    }
    if (zc_vk_trace()) {
#ifdef ZC_VK_AVAILABLE
        fprintf(stderr, "zc-vk: cpu [%lld,%lld) vulkan [%lld,%lld) on %s", (long long)lo, (long long)mid,
                (long long)mid, (long long)hi, zc_vk.props.deviceName);
        fprintf(stderr, " (copy in %llu us, trip %llu us, shader %llu us%s, copy out %llu us, %u threads)\n",
                (unsigned long long)(job.times.copy_in_ns / 1000), (unsigned long long)(job.times.trip_ns / 1000),
                (unsigned long long)(job.times.device_ns / 1000),
                zc_vk.clock < 0 ? " [device clock rejected]" : "",
                (unsigned long long)(job.times.copy_out_ns / 1000), zc_vk_threads());
        if (job.pieces > 1) {
            fprintf(stderr, "zc-vk: results came back in %u pieces\n", job.pieces);
        }
#endif
    }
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
} ZcVkDevice;

/* Start rows [first, first + count) of a group without waiting. 0 means refused. */
static inline uint64_t zc_vk_dev_submit(void *ctx, uint32_t group, uint64_t first, uint64_t count) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
    if (d->open != 0 || group >= d->ngroups || count == 0 || first > INT32_MAX || count > INT32_MAX) {
        return 0;
    }
    const ZcVkGroup *g = &d->groups[group];
    if (zc_vk_begin(&d->job, g->kernel, g->args, g->push, (int64_t)first, (int64_t)(first + count)) != NULL) {
        return 0;
    }
    d->open = ++d->tickets;
    return d->open;
}

static inline bool zc_vk_dev_done(void *ctx, uint64_t ticket) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
    return ticket != d->open || zc_vk_done(&d->job) != 0;
}

/* Wait, write the results back and give the measured times. On false nothing
 * was written and the rows are still to be run. */
static inline bool zc_vk_dev_collect(void *ctx, uint64_t ticket, uint64_t *transfer_ns, uint64_t *compute_ns) {
    ZcVkDevice *d = (ZcVkDevice *)ctx;
    if (ticket == 0 || ticket != d->open) {
        return false;
    }
    d->open = 0;
    if (zc_vk_end(&d->job) != 0) {
        return false;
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

#endif /* ZC_VK_RUNTIME_H */
