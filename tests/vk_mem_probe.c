/*
 * How fast can the CPU read and write the memory `zc_vk_runtime.h` shares with
 * the device? Decides whether a slice could live there instead of being copied.
 *
 *   gcc -std=c11 -O3 -D_GNU_SOURCE -Icsrc tests/vk_mem_probe.c -o /tmp/vk_mem_probe -lpthread
 *   /tmp/vk_mem_probe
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
    printf("device: %s\n", zc_vk.props.deviceName);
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
        zc_p_vkFreeMemory(zc_vk.dev, mem, NULL);
    }
    return 0;
}
#endif
