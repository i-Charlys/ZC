/*
 * How fast can the CPU read and write the memory `zc_vk_runtime.h` shares with
 * the device? Decides whether a slice could live there instead of being copied.
 *
 *   gcc -std=c11 -O3 -D_GNU_SOURCE -Icsrc tests/vk_mem_probe.c -o /tmp/vk_mem_probe -lpthread
 *   /tmp/vk_mem_probe
 *
 * The copy lines are what the runtime does with results. On arm64 two other ways of
 * loading are tried, in case wider loads get more out of uncached memory.
 */
#include "zc_vk_runtime.h"

#ifndef ZC_VK_AVAILABLE
int main(void) {
    puts("SKIP: built without the Vulkan headers");
    return 0;
}
#else

#define BYTES (UINT64_C(32) << 20)
#define WORDS (BYTES / 8u)

static uint64_t ordinary[WORDS];
static volatile uint64_t sink;

static void read_part(int64_t lo, int64_t hi, uint32_t worker, void *ctx) {
    (void)worker;
    const uint64_t *p = (const uint64_t *)ctx;
    uint64_t sum = 0;
    for (int64_t i = lo; i < hi; ++i) {
        sum += p[i];
    }
    sink += sum;
}

static void write_part(int64_t lo, int64_t hi, uint32_t worker, void *ctx) {
    (void)worker;
    uint64_t *p = (uint64_t *)ctx;
    for (int64_t i = lo; i < hi; ++i) {
        p[i] = (uint64_t)i;
    }
}

typedef struct {
    uint8_t *dst;
    const uint8_t *src;
} Copy;

static void copy_memcpy(int64_t lo, int64_t hi, uint32_t worker, void *ctx) {
    (void)worker;
    const Copy *c = (const Copy *)ctx;
    memcpy(c->dst + lo * 128, c->src + lo * 128, (size_t)(hi - lo) * 128u);
}

#if defined(__aarch64__)
/* 128 bytes a turn, as two loads of four vector registers. */
static void copy_ld4(int64_t lo, int64_t hi, uint32_t worker, void *ctx) {
    (void)worker;
    const Copy *c = (const Copy *)ctx;
    uint8_t *d = c->dst + lo * 128;
    const uint8_t *s = c->src + lo * 128;
    for (int64_t i = lo; i < hi; ++i) {
        __asm__ volatile("ld1 {v0.2d-v3.2d}, [%0], #64\n\t"
                         "ld1 {v4.2d-v7.2d}, [%0], #64\n\t"
                         "st1 {v0.2d-v3.2d}, [%1], #64\n\t"
                         "st1 {v4.2d-v7.2d}, [%1], #64"
                         : "+r"(s), "+r"(d)
                         :
                         : "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "memory");
    }
}

/* The same with the "do not keep in cache" pair loads. */
static void copy_ldnp(int64_t lo, int64_t hi, uint32_t worker, void *ctx) {
    (void)worker;
    const Copy *c = (const Copy *)ctx;
    uint8_t *d = c->dst + lo * 128;
    const uint8_t *s = c->src + lo * 128;
    for (int64_t i = lo; i < hi; ++i) {
        __asm__ volatile("ldnp q0, q1, [%0]\n\t"
                         "ldnp q2, q3, [%0, #32]\n\t"
                         "ldnp q4, q5, [%0, #64]\n\t"
                         "ldnp q6, q7, [%0, #96]\n\t"
                         "stp q0, q1, [%1]\n\t"
                         "stp q2, q3, [%1, #32]\n\t"
                         "stp q4, q5, [%1, #64]\n\t"
                         "stp q6, q7, [%1, #96]"
                         :
                         : "r"(s), "r"(d)
                         : "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "memory");
        s += 128;
        d += 128;
    }
}
#endif

static void copy_out(const char *name, const uint64_t *from, const char *how, ZcParRangeFn fn) {
    const uint32_t counts[] = {1u, zc_vk_threads()};
    for (int c = 0; c < 2; ++c) {
        Copy copy = {(uint8_t *)ordinary, (const uint8_t *)from};
        uint64_t t0 = zc_vk_now();
        zc_par_for_range(0, (int64_t)(BYTES / 128u), 2048, counts[c], fn, &copy);
        uint64_t t1 = zc_vk_now();
        printf("%-16s %2u thread(s): copy out with %s %8.0f MB/s\n", name, counts[c], how,
               (double)BYTES * 1e3 / (double)(t1 - t0));
    }
}

static void measure(const char *name, uint64_t *p) {
    const uint32_t counts[] = {1u, zc_vk_threads()};
    for (int c = 0; c < 2; ++c) {
        zc_par_for_range(0, (int64_t)WORDS, 4096, counts[c], write_part, p); /* touch the pages */
        uint64_t t0 = zc_vk_now();
        zc_par_for_range(0, (int64_t)WORDS, 4096, counts[c], write_part, p);
        uint64_t t1 = zc_vk_now();
        zc_par_for_range(0, (int64_t)WORDS, 4096, counts[c], read_part, p);
        uint64_t t2 = zc_vk_now();
        printf("%-16s %2u thread(s): write %8.0f MB/s, read %8.0f MB/s\n", name, counts[c],
               (double)BYTES * 1e3 / (double)(t1 - t0), (double)BYTES * 1e3 / (double)(t2 - t1));
    }
}

int main(void) {
    measure("ordinary memory", ordinary);
    if (zc_vk_open_locked() != 0) {
        puts("SKIP: no usable Vulkan device");
        return 0;
    }
    printf("device: %s, driver version %u.%u.%u\n", zc_vk.props.deviceName,
           VK_API_VERSION_MAJOR(zc_vk.props.driverVersion), VK_API_VERSION_MINOR(zc_vk.props.driverVersion),
           VK_API_VERSION_PATCH(zc_vk.props.driverVersion));
    for (uint32_t t = 0; t < zc_vk.mem.memoryTypeCount; ++t) {
        VkMemoryPropertyFlags f = zc_vk.mem.memoryTypes[t].propertyFlags;
        if (!(f & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT) || !(f & VK_MEMORY_PROPERTY_HOST_COHERENT_BIT)) {
            continue;
        }
        VkMemoryAllocateInfo mai = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,
                                    .allocationSize = BYTES,
                                    .memoryTypeIndex = t};
        VkDeviceMemory mem;
        void *map;
        if (zc_p_vkAllocateMemory(zc_vk.dev, &mai, NULL, &mem) != VK_SUCCESS ||
            zc_p_vkMapMemory(zc_vk.dev, mem, 0, VK_WHOLE_SIZE, 0, &map) != VK_SUCCESS) {
            printf("type %u: cannot allocate or map\n", t);
            continue;
        }
        char name[32];
        snprintf(name, sizeof(name), "type %u%s%s", t,
                 (f & VK_MEMORY_PROPERTY_HOST_CACHED_BIT) ? " cached" : "",
                 (f & VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT) ? " local" : "");
        measure(name, (uint64_t *)map);
        copy_out(name, (const uint64_t *)map, "memcpy", copy_memcpy);
#if defined(__aarch64__)
        copy_out(name, (const uint64_t *)map, "ld1 x4", copy_ld4);
        copy_out(name, (const uint64_t *)map, "ldnp  ", copy_ldnp);
#endif
        zc_p_vkFreeMemory(zc_vk.dev, mem, NULL);
    }
    return 0;
}
#endif
