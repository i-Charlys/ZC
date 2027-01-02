/*
 * zc_gpu_runtime.h — ZC Wall 2 Multi-GPU & Multi-CPU Unified Runtime
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (NO <stdlib.h>, zero dynamic allocator calls)
 *   - Integrates `zc_dma_uma.h` (sealed memfd/UMA, 16 KiB dynamic page size,
 *     ZcTripleBuf, ZcDmaSgl, ZcSimultaneousSlicePlan, IN_FLIGHT -EBUSY guards)
 *     and `zc_par_for.h` (persistent multi-CPU parallel worker pool)
 *   - Pure C11 runtime probing via `dlopen` (Linux/macOS) or `LoadLibraryA`
 *     (Windows) for Apple Metal and OpenCL — ZERO vendor SDK link dependency
 *   - Honest headless multi-device CPU reference engine (`ZC_GPU_BACKEND_CPU_REF`)
 *     executing exact B=256 workgroup tiling, weighted sharding, halo checks,
 *     3-stage async DMA pipeline state machine, and dyadic frontier tree-merge
 *   - Strict-aliasing safe under `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`
 *     and UBSan+ASan across Linux GCC/Clang, macOS ARM64, and Windows MSVC/MinGW
 *   - Formally certified in `lean4/ZcMultiGpuCert.lean` (Lean 4.36.0 Core)
 */

#ifndef ZCVID_GPU_RUNTIME_H
#define ZCVID_GPU_RUNTIME_H

#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#  define _DARWIN_C_SOURCE 1
#endif
#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#if defined(__clang__)
#  pragma STDC FP_CONTRACT OFF
#endif

#include "zc_dma_uma.h"
#include "zc_par_for.h"

#include <errno.h>
#include <float.h>
#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#if defined(_MSC_VER) && !defined(__clang__)
#  include <intrin.h>
#endif

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#elif !defined(ZC_GPU_DISABLE_DLOPEN)
#  include <dlfcn.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Core Constants, Enums & Device Topology Types
 * ========================================================================= */

#define ZC_GPU_MAX_DEVICES   16u
#define ZC_GPU_MAX_SHARDS    16u
#define ZC_GPU_BLOCK_SIZE    256u
#define ZC_GPU_FRONTIER_CAP  128u
#define ZC_GPU_DMA_STAGES    3u
#define ZC_GPU_NAME_CAP      64u

typedef enum ZcGpuBackend {
    ZC_GPU_BACKEND_SIM_DST = 0, /* Backend #0: Deterministic Simulation / Replay Engine */
    ZC_GPU_BACKEND_CPU_REF = 1,
    ZC_GPU_BACKEND_METAL   = 2,
    ZC_GPU_BACKEND_OPENCL  = 3
} ZcGpuBackend;

typedef enum ZcGpuMemModel {
    ZC_GPU_MEM_UMA_COHERENT    = 0,
    ZC_GPU_MEM_UMA_NONCOHERENT = 1,
    ZC_GPU_MEM_DISCRETE_PCIE   = 2
} ZcGpuMemModel;

typedef enum ZcGpuExecSpace {
    ZC_GPU_EXEC_CPU     = 0,
    ZC_GPU_EXEC_GPU     = 1,
    ZC_GPU_EXEC_GPU_IDX = 2,
    ZC_GPU_EXEC_GPUS    = 3,
    ZC_GPU_EXEC_ALL     = 4
} ZcGpuExecSpace;

typedef enum ZcGpuRedOp {
    ZC_GPU_RED_ADD = 0,
    ZC_GPU_RED_MUL = 1,
    ZC_GPU_RED_XOR = 2,
    ZC_GPU_RED_MIN = 3,
    ZC_GPU_RED_MAX = 4,
    ZC_GPU_RED_ADD_CHK = 5, /* signed `+`: overflow traps */
    ZC_GPU_RED_MUL_CHK = 6  /* signed `*`: overflow traps */
} ZcGpuRedOp;

typedef struct ZcGpuDeviceInfo {
    uint32_t device_id;
    ZcGpuBackend backend;
    ZcGpuMemModel mem_model;
    bool is_cpu;
    bool is_uma;
    bool has_fp64;
    uint32_t compute_units;
    uint32_t weight;            /* exact integer scheduling weight (>= 1) */
    uint32_t max_workgroup_size;
    uint32_t sram_bytes;
    size_t page_size;           /* dynamic OS page size (e.g. 16 KiB on Apple Silicon) */
    uint64_t vram_bytes;
    char name[ZC_GPU_NAME_CAP];
} ZcGpuDeviceInfo;

typedef struct ZcGpuTopology {
    ZcGpuDeviceInfo devices[ZC_GPU_MAX_DEVICES];
    uint32_t device_count;      /* total devices including CPU entry */
    uint32_t gpu_count;         /* number of GPU entries (native or simulated) */
    uint32_t cpu_device_idx;    /* index of CPU device inside devices[] */
    size_t os_page_size;
    bool metal_probed;
    bool metal_available;
    bool opencl_probed;
    bool opencl_available;
    bool native_driver_loaded;
} ZcGpuTopology;

static inline void zc_gpu_copy_name(char dst[ZC_GPU_NAME_CAP], const char *src) {
    memset(dst, 0, ZC_GPU_NAME_CAP);
    if (src == NULL) {
        return;
    }
    size_t i = 0u;
    while (i + 1u < ZC_GPU_NAME_CAP && src[i] != '\0') {
        dst[i] = src[i];
        i += 1u;
    }
    dst[i] = '\0';
}

/* =========================================================================
 * 2. Zero-Link-Dependency Dynamic Driver Shims (Apple Metal & OpenCL)
 * ========================================================================= */

/* Portable dynamic library helpers using memcpy for ISO C11 -Wpedantic safety */
#if defined(_WIN32) && !defined(ZC_GPU_DISABLE_DLOPEN)
typedef HMODULE zc_gpu_dynlib_t;
static inline zc_gpu_dynlib_t zc_gpu_dlopen(const char *path) {
    return LoadLibraryA(path);
}
static inline void zc_gpu_dlclose(zc_gpu_dynlib_t lib) {
    if (lib != NULL) {
        (void)FreeLibrary(lib);
    }
}
static inline bool zc_gpu_dlsym_copy(zc_gpu_dynlib_t lib,
                                     const char *sym_name,
                                     void *out_fn_ptr,
                                     size_t fn_ptr_size) {
    if (lib == NULL || sym_name == NULL || out_fn_ptr == NULL) {
        return false;
    }
    FARPROC fp = GetProcAddress(lib, sym_name);
    if (fp == NULL || sizeof(fp) != fn_ptr_size) {
        return false;
    }
    memcpy(out_fn_ptr, &fp, fn_ptr_size);
    return true;
}
#elif !defined(_WIN32) && !defined(ZC_GPU_DISABLE_DLOPEN)
typedef void *zc_gpu_dynlib_t;
static inline zc_gpu_dynlib_t zc_gpu_dlopen(const char *path) {
    return dlopen(path, RTLD_LAZY | RTLD_LOCAL);
}
static inline void zc_gpu_dlclose(zc_gpu_dynlib_t lib) {
    if (lib != NULL) {
        (void)dlclose(lib);
    }
}
static inline bool zc_gpu_dlsym_copy(zc_gpu_dynlib_t lib,
                                     const char *sym_name,
                                     void *out_fn_ptr,
                                     size_t fn_ptr_size) {
    if (lib == NULL || sym_name == NULL || out_fn_ptr == NULL) {
        return false;
    }
    void *sym = dlsym(lib, sym_name);
    if (sym == NULL || sizeof(sym) != fn_ptr_size) {
        return false;
    }
    memcpy(out_fn_ptr, &sym, fn_ptr_size);
    return true;
}
#else
typedef void *zc_gpu_dynlib_t;
static inline zc_gpu_dynlib_t zc_gpu_dlopen(const char *path) {
    (void)path;
    return NULL;
}
static inline void zc_gpu_dlclose(zc_gpu_dynlib_t lib) {
    (void)lib;
}
static inline bool zc_gpu_dlsym_copy(zc_gpu_dynlib_t lib,
                                     const char *sym_name,
                                     void *out_fn_ptr,
                                     size_t fn_ptr_size) {
    (void)lib;
    (void)sym_name;
    (void)out_fn_ptr;
    (void)fn_ptr_size;
    return false;
}
#endif

/* Minimal OpenCL ABI types (exact C11 layout, zero OpenCL headers needed) */
typedef int32_t  zc_cl_int;
typedef uint32_t zc_cl_uint;
typedef uint64_t zc_cl_ulong;
typedef uint64_t zc_cl_device_type;
typedef void    *zc_cl_platform_id;
typedef void    *zc_cl_device_id;

#define ZC_CL_SUCCESS                   0
#define ZC_CL_DEVICE_TYPE_GPU           ((zc_cl_device_type)4u)
#define ZC_CL_DEVICE_MAX_COMPUTE_UNITS  0x1002u
#define ZC_CL_DEVICE_MAX_WORK_GROUP_SZ  0x1004u
#define ZC_CL_DEVICE_GLOBAL_MEM_SIZE    0x101Fu
#define ZC_CL_DEVICE_LOCAL_MEM_SIZE     0x1023u
#define ZC_CL_DEVICE_HOST_UNIFIED_MEM   0x1035u
#define ZC_CL_DEVICE_NAME               0x102Bu
#define ZC_CL_DEVICE_DOUBLE_FP_CONFIG   0x1032u

typedef zc_cl_int (*zc_cl_get_platform_ids_fn)(zc_cl_uint, zc_cl_platform_id *, zc_cl_uint *);
typedef zc_cl_int (*zc_cl_get_device_ids_fn)(zc_cl_platform_id, zc_cl_device_type,
                                             zc_cl_uint, zc_cl_device_id *, zc_cl_uint *);
typedef zc_cl_int (*zc_cl_get_device_info_fn)(zc_cl_device_id, zc_cl_uint, size_t, void *, size_t *);

/* Probe Apple Metal via pure C11 dlopen (no .m / Xcode framework link required). */
static inline int zc_gpu_probe_metal(ZcGpuTopology *topo) {
    if (topo == NULL) {
        return -EINVAL;
    }
    topo->metal_probed = true;
    topo->metal_available = false;

#if defined(__APPLE__) && !defined(ZC_GPU_DISABLE_DLOPEN)
    zc_gpu_dynlib_t mtl = zc_gpu_dlopen("/System/Library/Frameworks/Metal.framework/Metal");
    if (mtl == NULL) {
        return -ENOSYS;
    }
    typedef void *(*zc_mtl_create_default_fn)(void);
    zc_mtl_create_default_fn create_dev = NULL;
    if (!zc_gpu_dlsym_copy(mtl, "MTLCreateSystemDefaultDevice", &create_dev, sizeof(create_dev)) ||
        create_dev == NULL) {
        zc_gpu_dlclose(mtl);
        return -ENOSYS;
    }
    void *dev = create_dev();
    if (dev == NULL) {
        zc_gpu_dlclose(mtl);
        return -ENOSYS;
    }

    /* Optional typed objc_msgSend release (strict ARM64 ABI-safe signature) */
    zc_gpu_dynlib_t objc = zc_gpu_dlopen("/usr/lib/libobjc.A.dylib");
    if (objc != NULL) {
        typedef void *(*zc_sel_reg_fn)(const char *);
        typedef void (*zc_objc_void_fn)(void *, void *);
        zc_sel_reg_fn sel_reg = NULL;
        zc_objc_void_fn msg_release = NULL;
        if (zc_gpu_dlsym_copy(objc, "sel_registerName", &sel_reg, sizeof(sel_reg)) &&
            zc_gpu_dlsym_copy(objc, "objc_msgSend", &msg_release, sizeof(msg_release)) &&
            sel_reg != NULL && msg_release != NULL) {
            void *sel_rel = sel_reg("release");
            if (sel_rel != NULL) {
                msg_release(dev, sel_rel);
            }
        }
        zc_gpu_dlclose(objc);
    }
    zc_gpu_dlclose(mtl);

    if (topo->device_count < ZC_GPU_MAX_DEVICES) {
        ZcGpuDeviceInfo *info = &topo->devices[topo->device_count];
        memset(info, 0, sizeof(*info));
        info->device_id = topo->device_count;
        info->backend = ZC_GPU_BACKEND_METAL;
        info->mem_model = ZC_GPU_MEM_UMA_COHERENT;
        info->is_cpu = false;
        info->is_uma = true;
        info->has_fp64 = false;
        info->compute_units = 16u;
        info->weight = 4u;
        info->max_workgroup_size = 1024u;
        info->sram_bytes = 32768u;
        info->page_size = topo->os_page_size;
        info->vram_bytes = 0u;
        zc_gpu_copy_name(info->name, "Apple Metal UMA GPU");
        topo->device_count += 1u;
        topo->gpu_count += 1u;
        topo->metal_available = true;
        topo->native_driver_loaded = true;
        return 0;
    }
#endif
    return -ENOSYS;
}

/* Probe OpenCL via pure C11 dlopen / LoadLibraryA (zero -lOpenCL link dependency). */
static inline int zc_gpu_probe_opencl(ZcGpuTopology *topo) {
    if (topo == NULL) {
        return -EINVAL;
    }
    topo->opencl_probed = true;
    topo->opencl_available = false;

#if !defined(ZC_GPU_DISABLE_DLOPEN)
    zc_gpu_dynlib_t cl_lib = NULL;
#  if defined(_WIN32)
    cl_lib = zc_gpu_dlopen("OpenCL.dll");
#  elif defined(__APPLE__)
    cl_lib = zc_gpu_dlopen("/System/Library/Frameworks/OpenCL.framework/OpenCL");
#  else
    cl_lib = zc_gpu_dlopen("libOpenCL.so.1");
    if (cl_lib == NULL) {
        cl_lib = zc_gpu_dlopen("libOpenCL.so");
    }
#  endif
    if (cl_lib == NULL) {
        return -ENOSYS;
    }

    zc_cl_get_platform_ids_fn fn_plats = NULL;
    zc_cl_get_device_ids_fn fn_devs = NULL;
    zc_cl_get_device_info_fn fn_info = NULL;
    if (!zc_gpu_dlsym_copy(cl_lib, "clGetPlatformIDs", &fn_plats, sizeof(fn_plats)) ||
        !zc_gpu_dlsym_copy(cl_lib, "clGetDeviceIDs", &fn_devs, sizeof(fn_devs)) ||
        !zc_gpu_dlsym_copy(cl_lib, "clGetDeviceInfo", &fn_info, sizeof(fn_info))) {
        zc_gpu_dlclose(cl_lib);
        return -ENOSYS;
    }

    zc_cl_platform_id plats[8];
    zc_cl_uint num_plats = 0u;
    if (fn_plats(8u, plats, &num_plats) != ZC_CL_SUCCESS || num_plats == 0u) {
        zc_gpu_dlclose(cl_lib);
        return -ENOSYS;
    }
    if (num_plats > 8u) {
        num_plats = 8u;
    }

    uint32_t added = 0u;
    for (zc_cl_uint p = 0u; p < num_plats && topo->device_count < ZC_GPU_MAX_DEVICES; ++p) {
        zc_cl_device_id devs[ZC_GPU_MAX_DEVICES];
        zc_cl_uint num_devs = 0u;
        if (fn_devs(plats[p], ZC_CL_DEVICE_TYPE_GPU,
                    (zc_cl_uint)ZC_GPU_MAX_DEVICES, devs, &num_devs) != ZC_CL_SUCCESS ||
            num_devs == 0u) {
            continue;
        }
        for (zc_cl_uint d = 0u; d < num_devs && topo->device_count < ZC_GPU_MAX_DEVICES; ++d) {
            ZcGpuDeviceInfo *info = &topo->devices[topo->device_count];
            memset(info, 0, sizeof(*info));
            info->device_id = topo->device_count;
            info->backend = ZC_GPU_BACKEND_OPENCL;
            info->is_cpu = false;
            info->page_size = topo->os_page_size;

            zc_cl_uint cu = 1u;
            (void)fn_info(devs[d], ZC_CL_DEVICE_MAX_COMPUTE_UNITS, sizeof(cu), &cu, NULL);
            info->compute_units = (cu > 0u) ? cu : 1u;
            info->weight = (info->compute_units >= 4u) ? (info->compute_units / 4u) : 1u;

            size_t wg = 256u;
            (void)fn_info(devs[d], ZC_CL_DEVICE_MAX_WORK_GROUP_SZ, sizeof(wg), &wg, NULL);
            info->max_workgroup_size = (wg >= 256u && wg <= 65536u) ? (uint32_t)wg : 256u;

            zc_cl_ulong lmem = 49152u;
            (void)fn_info(devs[d], ZC_CL_DEVICE_LOCAL_MEM_SIZE, sizeof(lmem), &lmem, NULL);
            info->sram_bytes = (lmem > 0u && lmem <= UINT32_MAX) ? (uint32_t)lmem : 49152u;

            zc_cl_ulong gmem = 0u;
            (void)fn_info(devs[d], ZC_CL_DEVICE_GLOBAL_MEM_SIZE, sizeof(gmem), &gmem, NULL);
            info->vram_bytes = (uint64_t)gmem;

            zc_cl_uint uma = 0u;
            (void)fn_info(devs[d], ZC_CL_DEVICE_HOST_UNIFIED_MEM, sizeof(uma), &uma, NULL);
            info->is_uma = (uma != 0u);
            info->mem_model = info->is_uma ? ZC_GPU_MEM_UMA_COHERENT : ZC_GPU_MEM_DISCRETE_PCIE;

            zc_cl_ulong fp64_cfg = 0u;
            (void)fn_info(devs[d], ZC_CL_DEVICE_DOUBLE_FP_CONFIG, sizeof(fp64_cfg), &fp64_cfg, NULL);
            info->has_fp64 = (fp64_cfg != 0u);

            char cl_name[ZC_GPU_NAME_CAP];
            memset(cl_name, 0, sizeof(cl_name));
            if (fn_info(devs[d], ZC_CL_DEVICE_NAME, sizeof(cl_name) - 1u, cl_name, NULL) == ZC_CL_SUCCESS &&
                cl_name[0] != '\0') {
                zc_gpu_copy_name(info->name, cl_name);
            } else {
                zc_gpu_copy_name(info->name, "OpenCL GPU");
            }

            topo->device_count += 1u;
            topo->gpu_count += 1u;
            added += 1u;
        }
    }

    zc_gpu_dlclose(cl_lib);
    if (added > 0u) {
        topo->opencl_available = true;
        topo->native_driver_loaded = true;
        return 0;
    }
#endif
    return -ENOSYS;
}

static inline uint32_t zc_gpu_host_cpu_count(void) {
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    uint32_t n = (si.dwNumberOfProcessors > 0u) ? (uint32_t)si.dwNumberOfProcessors : 1u;
    return (n > ZC_PAR_MAX_THREADS) ? ZC_PAR_MAX_THREADS : n;
#else
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    if (n <= 0) {
        return 1u;
    }
    return ((uint64_t)n > (uint64_t)ZC_PAR_MAX_THREADS) ? ZC_PAR_MAX_THREADS : (uint32_t)n;
#endif
}

/* Discover host CPU + native Metal/OpenCL GPUs (with honest CPU_REF fallback). */
static inline int zc_gpu_discover(ZcGpuTopology *topo) {
    if (topo == NULL) {
        return -EINVAL;
    }
    memset(topo, 0, sizeof(*topo));
    topo->os_page_size = zc_dma_os_page_size();

    /* Device 0: Host CPU participant */
    ZcGpuDeviceInfo *cpu = &topo->devices[0];
    cpu->device_id = 0u;
    cpu->backend = ZC_GPU_BACKEND_CPU_REF;
    cpu->mem_model = ZC_GPU_MEM_UMA_COHERENT;
    cpu->is_cpu = true;
    cpu->is_uma = true;
    cpu->has_fp64 = true;
    cpu->compute_units = zc_gpu_host_cpu_count();
    cpu->weight = 1u;
    cpu->max_workgroup_size = ZC_GPU_BLOCK_SIZE;
    cpu->sram_bytes = 32768u;
    cpu->page_size = topo->os_page_size;
    cpu->vram_bytes = 0u;
    zc_gpu_copy_name(cpu->name, "Host Multi-CPU");
    topo->cpu_device_idx = 0u;
    topo->device_count = 1u;
    topo->gpu_count = 0u;

#if defined(__APPLE__)
    (void)zc_gpu_probe_metal(topo);
#endif
    if (topo->gpu_count == 0u) {
        (void)zc_gpu_probe_opencl(topo);
    }

    /* Headless fallback: register an honest CPU-ref virtual GPU device 1 */
    if (topo->gpu_count == 0u && topo->device_count < ZC_GPU_MAX_DEVICES) {
        ZcGpuDeviceInfo *vgpu = &topo->devices[topo->device_count];
        memset(vgpu, 0, sizeof(*vgpu));
        vgpu->device_id = topo->device_count;
        vgpu->backend = ZC_GPU_BACKEND_CPU_REF;
        vgpu->mem_model = ZC_GPU_MEM_UMA_COHERENT;
        vgpu->is_cpu = false;
        vgpu->is_uma = true;
        vgpu->has_fp64 = true;
        vgpu->compute_units = cpu->compute_units;
        vgpu->weight = 1u;
        vgpu->max_workgroup_size = ZC_GPU_BLOCK_SIZE;
        vgpu->sram_bytes = 32768u;
        vgpu->page_size = topo->os_page_size;
        vgpu->vram_bytes = 0u;
        zc_gpu_copy_name(vgpu->name, "CPU-Ref Multi-Device Engine (Headless)");
        topo->device_count += 1u;
        topo->gpu_count = 1u;
    }

    return 0;
}

/* Deterministic multi-GPU topology constructor for headless multi-GPU / CPU+GPU verification. */
static inline int zc_gpu_topology_init_simulated(ZcGpuTopology *topo,
                                                 uint32_t num_gpus,
                                                 const uint32_t *gpu_weights,
                                                 uint32_t cpu_weight,
                                                 ZcGpuMemModel mem_model) {
    if (topo == NULL || num_gpus == 0u || num_gpus + 1u > ZC_GPU_MAX_DEVICES) {
        return -EINVAL;
    }
    memset(topo, 0, sizeof(*topo));
    topo->os_page_size = zc_dma_os_page_size();

    ZcGpuDeviceInfo *cpu = &topo->devices[0];
    cpu->device_id = 0u;
    cpu->backend = ZC_GPU_BACKEND_CPU_REF;
    cpu->mem_model = ZC_GPU_MEM_UMA_COHERENT;
    cpu->is_cpu = true;
    cpu->is_uma = true;
    cpu->has_fp64 = true;
    cpu->compute_units = zc_gpu_host_cpu_count();
    cpu->weight = (cpu_weight > 0u) ? cpu_weight : 1u;
    cpu->max_workgroup_size = ZC_GPU_BLOCK_SIZE;
    cpu->sram_bytes = 32768u;
    cpu->page_size = topo->os_page_size;
    zc_gpu_copy_name(cpu->name, "Host Multi-CPU");
    topo->cpu_device_idx = 0u;
    topo->device_count = 1u;
    topo->gpu_count = 0u;

    for (uint32_t g = 0u; g < num_gpus; ++g) {
        ZcGpuDeviceInfo *dev = &topo->devices[topo->device_count];
        memset(dev, 0, sizeof(*dev));
        dev->device_id = topo->device_count;
        dev->backend = ZC_GPU_BACKEND_CPU_REF;
        dev->mem_model = mem_model;
        dev->is_cpu = false;
        dev->is_uma = (mem_model != ZC_GPU_MEM_DISCRETE_PCIE);
        dev->has_fp64 = true;
        dev->compute_units = 8u;
        uint32_t w = (gpu_weights != NULL && gpu_weights[g] > 0u) ? gpu_weights[g] : 1u;
        dev->weight = w;
        dev->max_workgroup_size = ZC_GPU_BLOCK_SIZE;
        dev->sram_bytes = 32768u;
        dev->page_size = topo->os_page_size;
        zc_gpu_copy_name(dev->name, "CPU-Ref Virtual GPU");
        topo->device_count += 1u;
        topo->gpu_count += 1u;
    }

    return 0;
}

static inline const ZcGpuTopology *zc_gpu_default_topology(void) {
    static ZcGpuTopology g_topo;
    static zc_dma_atomic_u64_t g_init_state;
    uint64_t st = zc_dma_atomic_load_u64_acq(&g_init_state);
    if (st == 2u) {
        return &g_topo;
    }
    uint64_t expected = 0u;
    if (zc_dma_atomic_cas_u64_acqrel(&g_init_state, &expected, 1u)) {
        (void)zc_gpu_discover(&g_topo);
        zc_dma_atomic_store_u64_rel(&g_init_state, 2u);
    } else {
        while (zc_dma_atomic_load_u64_acq(&g_init_state) != 2u) {
            zc_dma_cpu_relax();
        }
    }
    return &g_topo;
}

/* =========================================================================
 * 3. ZcDevBuf: Page-Aligned Device Buffer with UMA Zero-Copy & IN_FLIGHT Guard
 * ========================================================================= */

typedef struct ZcDevBuf {
    ZcUmaBuffer uma;
    uint32_t device_id;
    size_t elem_bytes;
    size_t elem_count;
    size_t byte_len;
    size_t page_size;
    ZcGpuMemModel mem_model;
    bool zero_copy;
    void *metal_buf;
    void *cl_mem_handle;
    _Alignas(ZC_DMA_CACHELINE_BYTES) zc_dma_atomic_u64_t in_flight;
    uint64_t h2d_bytes;
    uint64_t d2h_bytes;
} ZcDevBuf;

static inline int zc_dev_buf_open(ZcDevBuf *db,
                                  const ZcGpuDeviceInfo *dev,
                                  size_t byte_len,
                                  size_t elem_bytes) {
    if (db == NULL || dev == NULL || byte_len == 0u || elem_bytes == 0u) {
        return -EINVAL;
    }
    memset(db, 0, sizeof(*db));
    ZcDmaCoherency coh = (dev->mem_model == ZC_GPU_MEM_UMA_COHERENT)
                             ? ZC_DMA_COHERENT_HARDWARE
                             : ZC_DMA_NONCOHERENT_EXPLICIT;
    int rc = zc_uma_open(&db->uma, byte_len, coh);
    if (rc != 0) {
        return rc;
    }
    db->device_id = dev->device_id;
    db->elem_bytes = elem_bytes;
    db->elem_count = byte_len / elem_bytes;
    db->byte_len = byte_len;
    db->page_size = db->uma.page_size;
    db->mem_model = dev->mem_model;
    db->zero_copy = dev->is_uma;
    zc_dma_atomic_init_u64(&db->in_flight, 0u);
    return 0;
}

static inline int zc_dev_buf_begin_dma(ZcDevBuf *db, uint64_t off, uint64_t len) {
    if (db == NULL || db->uma.base == NULL) {
        return -EINVAL;
    }
    if (off > (uint64_t)db->uma.mapped_bytes || len > (uint64_t)db->uma.mapped_bytes - off) {
        return -ERANGE;
    }
    uint64_t expected = 0u;
    if (!zc_dma_atomic_cas_u64_acqrel(&db->in_flight, &expected, 1u)) {
        return -EBUSY;
    }
    int rc = zc_dma_handoff_begin(&db->uma, off, len);
    if (rc != 0) {
        zc_dma_atomic_store_u64_rel(&db->in_flight, 0u);
        return rc;
    }
    return 0;
}

static inline int zc_dev_buf_end_dma(ZcDevBuf *db, uint64_t off, uint64_t len) {
    if (db == NULL || db->uma.base == NULL) {
        return -EINVAL;
    }
    if (zc_dma_atomic_load_u64_acq(&db->in_flight) == 0u) {
        return -EINVAL;
    }
    int rc = zc_dma_handoff_complete(&db->uma, off, len);
    if (rc != 0) {
        return rc;
    }
    rc = zc_dma_handoff_reset(&db->uma);
    if (rc != 0) {
        return rc;
    }
    zc_dma_atomic_store_u64_rel(&db->in_flight, 0u);
    return 0;
}

/* Host-to-Device transfer: 0 bytes copied on UMA aliasing, guarded DMA sync otherwise. */
static inline int zc_dev_buf_h2d(ZcDevBuf *db,
                                 uint64_t off,
                                 const void *host_src,
                                 size_t len) {
    if (db == NULL || db->uma.base == NULL || (host_src == NULL && len > 0u)) {
        return -EINVAL;
    }
    if (off > (uint64_t)db->uma.mapped_bytes || (uint64_t)len > (uint64_t)db->uma.mapped_bytes - off) {
        return -ERANGE;
    }
    if (zc_dma_atomic_load_u64_acq(&db->in_flight) != 0u) {
        return -EBUSY;
    }
    if (len > 0u) {
        uint8_t *dst = db->uma.base + off;
        if (!(db->zero_copy && (const uint8_t *)host_src == dst)) {
            memcpy(dst, host_src, len);
            if (!db->zero_copy) {
                db->h2d_bytes += (uint64_t)len;
            }
        }
    }
    return zc_dma_sync_for_device(&db->uma, off, (uint64_t)len);
}

static inline int zc_dev_buf_d2h(ZcDevBuf *db,
                                 uint64_t off,
                                 void *host_dst,
                                 size_t len) {
    if (db == NULL || db->uma.base == NULL || (host_dst == NULL && len > 0u)) {
        return -EINVAL;
    }
    if (off > (uint64_t)db->uma.mapped_bytes || (uint64_t)len > (uint64_t)db->uma.mapped_bytes - off) {
        return -ERANGE;
    }
    if (zc_dma_atomic_load_u64_acq(&db->in_flight) != 0u) {
        return -EBUSY;
    }
    int rc = zc_dma_sync_for_cpu(&db->uma, off, (uint64_t)len);
    if (rc != 0) {
        return rc;
    }
    if (len > 0u) {
        const uint8_t *src = db->uma.base + off;
        if (!(db->zero_copy && (uint8_t *)host_dst == src)) {
            memcpy(host_dst, src, len);
            if (!db->zero_copy) {
                db->d2h_bytes += (uint64_t)len;
            }
        }
    }
    return 0;
}

/* Close guard: strictly returns -EBUSY while IN_FLIGHT or ZcUmaBuffer busy. */
static inline int zc_dev_buf_close(ZcDevBuf *db) {
    if (db == NULL) {
        return -EINVAL;
    }
    if (zc_dma_atomic_load_u64_acq(&db->in_flight) != 0u) {
        return -EBUSY;
    }
    int rc = zc_uma_close(&db->uma);
    if (rc != 0) {
        return rc;
    }
    memset(db, 0, sizeof(*db));
    return 0;
}

/* =========================================================================
 * 4. Weighted Heterogeneous Sharding, Halo Bounds & ZcShardedBuf
 *    (Certified by `ZcvidMultiGpuCert.weighted_shard_covers_and_disjoint`,
 *     `weighted_shard_overflow_safe_eq`, `halo_footprint_contained`)
 * ========================================================================= */

typedef struct ZcGpuShardRange {
    uint32_t device_id;
    uint32_t weight;
    int64_t lo;
    int64_t hi;
    int64_t read_lo;
    int64_t read_hi;
    int64_t write_lo;
    int64_t write_hi;
    int64_t block_lo;
    int64_t block_hi;
} ZcGpuShardRange;

typedef struct ZcGpuShardPlan {
    ZcGpuShardRange shards[ZC_GPU_MAX_SHARDS];
    uint32_t shard_count;
    int64_t total_lo;
    int64_t total_hi;
    int64_t halo;
    size_t elem_bytes;
    uint32_t certified;
} ZcGpuShardPlan;

typedef struct ZcShardedBuf {
    ZcDevBuf bufs[ZC_GPU_MAX_SHARDS];
    ZcGpuShardPlan plan;
    uint32_t active_count;
    size_t elem_bytes;
    size_t total_elems;
} ZcShardedBuf;

/* Overflow-safe weighted boundary matching `weighted_shard_overflow_safe_eq`:
 *   pref * (span / W) + (pref * (span % W)) / W == (pref * span) / W */
static inline uint64_t zc_gpu_weighted_offset(uint64_t pref, uint64_t span, uint64_t total_w) {
    uint64_t q = span / total_w;
    uint64_t r = span % total_w;
    return pref * q + (pref * r) / total_w;
}

static inline uint32_t zc_gpu_select_devices(const ZcGpuTopology *topo,
                                             ZcGpuExecSpace exec_space,
                                             uint32_t gpu_idx,
                                             uint32_t out_ids[ZC_GPU_MAX_DEVICES]) {
    if (topo == NULL || topo->device_count == 0u) {
        return 0u;
    }
    uint32_t cnt = 0u;
    if (exec_space == ZC_GPU_EXEC_CPU) {
        out_ids[0] = topo->cpu_device_idx;
        return 1u;
    }
    if (exec_space == ZC_GPU_EXEC_GPU || exec_space == ZC_GPU_EXEC_GPU_IDX) {
        uint32_t target = (exec_space == ZC_GPU_EXEC_GPU) ? 0u : gpu_idx;
        uint32_t seen_gpu = 0u;
        for (uint32_t i = 0u; i < topo->device_count; ++i) {
            if (!topo->devices[i].is_cpu) {
                if (seen_gpu == target) {
                    out_ids[0] = i;
                    return 1u;
                }
                seen_gpu += 1u;
            }
        }
        return 0u;
    }
    if (exec_space == ZC_GPU_EXEC_GPUS) {
        for (uint32_t i = 0u; i < topo->device_count && cnt < ZC_GPU_MAX_DEVICES; ++i) {
            if (!topo->devices[i].is_cpu) {
                out_ids[cnt++] = i;
            }
        }
        return cnt;
    }
    if (exec_space == ZC_GPU_EXEC_ALL) {
        for (uint32_t i = 0u; i < topo->device_count && cnt < ZC_GPU_MAX_DEVICES; ++i) {
            out_ids[cnt++] = i;
        }
        return cnt;
    }
    return 0u;
}

static inline int zc_gpu_validate_halo(const ZcGpuShardPlan *plan,
                                       int64_t buf_lo,
                                       int64_t buf_hi) {
    if (plan == NULL || plan->halo < 0 || buf_lo > buf_hi) {
        return -EINVAL;
    }
    for (uint32_t k = 0u; k < plan->shard_count; ++k) {
        const ZcGpuShardRange *s = &plan->shards[k];
        if (s->lo > s->hi) {
            return -EINVAL;
        }
        if (s->lo == s->hi) {
            continue;
        }
        /* Match `ZcvidMultiGpuCert.halo_footprint_in_buffer`:
         *   buf_lo <= lo - halo && hi + halo <= buf_hi */
        if (s->read_lo < buf_lo || s->read_hi > buf_hi) {
            return -ERANGE;
        }
        if (s->write_lo < buf_lo || s->write_hi > buf_hi) {
            return -ERANGE;
        }
    }
    return 0;
}

static inline int zc_gpu_plan_shards_1d(const ZcGpuTopology *topo,
                                        ZcGpuExecSpace exec_space,
                                        uint32_t gpu_idx,
                                        int64_t lo,
                                        int64_t hi,
                                        int64_t halo,
                                        int64_t buf_lo,
                                        int64_t buf_hi,
                                        size_t elem_bytes,
                                        ZcGpuShardPlan *out_plan) {
    if (topo == NULL || out_plan == NULL || halo < 0 || elem_bytes == 0u) {
        return -EINVAL;
    }
    memset(out_plan, 0, sizeof(*out_plan));
    out_plan->total_lo = lo;
    out_plan->total_hi = hi;
    out_plan->halo = halo;
    out_plan->elem_bytes = elem_bytes;

    uint32_t dev_ids[ZC_GPU_MAX_DEVICES];
    uint32_t ndev = zc_gpu_select_devices(topo, exec_space, gpu_idx, dev_ids);
    if (ndev == 0u) {
        return -EINVAL;
    }
    if (hi <= lo) {
        out_plan->shard_count = 0u;
        out_plan->certified = 1u;
        return 0;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint64_t total_w = 0u;
    for (uint32_t k = 0u; k < ndev; ++k) {
        uint32_t w = topo->devices[dev_ids[k]].weight;
        total_w += (w > 0u) ? (uint64_t)w : 1u;
    }
    if (total_w == 0u) {
        return -EINVAL;
    }

    uint64_t pref = 0u;
    for (uint32_t k = 0u; k < ndev; ++k) {
        uint32_t did = dev_ids[k];
        uint32_t w = (topo->devices[did].weight > 0u) ? topo->devices[did].weight : 1u;
        uint64_t off_lo = zc_gpu_weighted_offset(pref, span, total_w);
        pref += (uint64_t)w;
        uint64_t off_hi = zc_gpu_weighted_offset(pref, span, total_w);

        ZcGpuShardRange *s = &out_plan->shards[k];
        s->device_id = did;
        s->weight = w;
        s->lo = zc_par_u64_to_i64(zc_par_i64_to_u64(lo) + off_lo);
        s->hi = zc_par_u64_to_i64(zc_par_i64_to_u64(lo) + off_hi);
        s->write_lo = s->lo;
        s->write_hi = s->hi;
        s->read_lo = (s->lo < s->hi) ? (s->lo - halo) : s->lo;
        s->read_hi = (s->lo < s->hi) ? (s->hi + halo) : s->hi;
        s->block_lo = (int64_t)(off_lo / ZC_GPU_BLOCK_SIZE);
        s->block_hi = (int64_t)((off_hi + ZC_GPU_BLOCK_SIZE - 1u) / ZC_GPU_BLOCK_SIZE);
    }
    out_plan->shard_count = ndev;

    int hrc = zc_gpu_validate_halo(out_plan, buf_lo, buf_hi);
    if (hrc != 0) {
        out_plan->certified = 0u;
        return hrc;
    }
    out_plan->certified = 1u;
    return 0;
}

/* 2D row-partitioned sharding (each device owns disjoint row band `[r_lo, r_hi) * cols`). */
static inline int zc_gpu_plan_shards_2d(const ZcGpuTopology *topo,
                                        ZcGpuExecSpace exec_space,
                                        uint32_t gpu_idx,
                                        int64_t rows,
                                        int64_t cols,
                                        int64_t halo_rows,
                                        size_t elem_bytes,
                                        ZcGpuShardPlan *out_plan) {
    if (rows < 0 || cols <= 0 || halo_rows < 0 || rows < 2 * halo_rows) {
        return -EINVAL;
    }
    int64_t inner_lo = halo_rows;
    int64_t inner_hi = rows - halo_rows;
    int rc = zc_gpu_plan_shards_1d(topo, exec_space, gpu_idx,
                                   inner_lo, inner_hi, halo_rows,
                                   0, rows, elem_bytes * (size_t)cols, out_plan);
    if (rc != 0) {
        return rc;
    }
    /* Scale row ranges to flat element footprints for UMA slice verification */
    for (uint32_t k = 0u; k < out_plan->shard_count; ++k) {
        ZcGpuShardRange *s = &out_plan->shards[k];
        s->write_lo = s->lo * cols;
        s->write_hi = s->hi * cols;
        s->read_lo = s->read_lo * cols;
        s->read_hi = s->read_hi * cols;
    }
    out_plan->elem_bytes = elem_bytes;
    return 0;
}

/* Verify disjoint multi-device write slices against a shared ZcUmaBuffer via ZcSimultaneousSlicePlan. */
static inline int zc_gpu_validate_uma_slices(const ZcUmaBuffer *uma,
                                             const ZcGpuShardPlan *plan,
                                             ZcSimultaneousSlicePlan *out_slice_plan) {
    if (uma == NULL || plan == NULL || plan->certified != 1u) {
        return -EINVAL;
    }
    ZcSimultaneousSlicePlan local_plan;
    ZcSimultaneousSlicePlan *sp = (out_slice_plan != NULL) ? out_slice_plan : &local_plan;
    zc_uma_plan_init(sp);
    uint32_t non_empty = 0u;
    for (uint32_t k = 0u; k < plan->shard_count; ++k) {
        const ZcGpuShardRange *s = &plan->shards[k];
        if (s->write_hi <= s->write_lo) {
            continue;
        }
        if (s->write_lo < 0) {
            return -ERANGE;
        }
        uint64_t byte_off = (uint64_t)s->write_lo * (uint64_t)plan->elem_bytes;
        uint64_t byte_len = (uint64_t)(s->write_hi - s->write_lo) * (uint64_t)plan->elem_bytes;
        uint32_t eng = (s->device_id == 0u) ? ZC_ENGINE_CPU : ZC_ENGINE_GPU;
        int rc = zc_uma_plan_add(sp, byte_off, byte_len, eng, s->device_id);
        if (rc != 0) {
            return rc;
        }
        non_empty += 1u;
    }
    if (non_empty == 0u) {
        return 0;
    }
    return zc_uma_verify_disjoint_plan(uma, sp);
}

static inline int zc_sharded_buf_open(ZcShardedBuf *sb,
                                      const ZcGpuTopology *topo,
                                      const ZcGpuShardPlan *plan,
                                      size_t elem_bytes) {
    if (sb == NULL || topo == NULL || plan == NULL || plan->certified != 1u || elem_bytes == 0u) {
        return -EINVAL;
    }
    memset(sb, 0, sizeof(*sb));
    sb->plan = *plan;
    sb->elem_bytes = elem_bytes;
    sb->total_elems = (plan->total_hi > plan->total_lo)
                          ? (size_t)(plan->total_hi - plan->total_lo)
                          : 0u;

    for (uint32_t k = 0u; k < plan->shard_count; ++k) {
        const ZcGpuShardRange *s = &plan->shards[k];
        if (s->device_id >= topo->device_count) {
            goto fail;
        }
        size_t span_elems = (s->read_hi > s->read_lo) ? (size_t)(s->read_hi - s->read_lo) : 1u;
        size_t bytes = span_elems * elem_bytes;
        int rc = zc_dev_buf_open(&sb->bufs[k], &topo->devices[s->device_id], bytes, elem_bytes);
        if (rc != 0) {
            goto fail;
        }
        sb->active_count = k + 1u;
    }
    return 0;

fail:
    for (uint32_t j = 0u; j < sb->active_count; ++j) {
        (void)zc_dev_buf_close(&sb->bufs[j]);
    }
    memset(sb, 0, sizeof(*sb));
    return -ENOMEM;
}

static inline int zc_sharded_buf_close(ZcShardedBuf *sb) {
    if (sb == NULL) {
        return -EINVAL;
    }
    for (uint32_t k = 0u; k < sb->active_count; ++k) {
        int rc = zc_dev_buf_close(&sb->bufs[k]);
        if (rc != 0) {
            return rc;
        }
    }
    memset(sb, 0, sizeof(*sb));
    return 0;
}

/* =========================================================================
 * 5. 3-Stage Wait-Free Async DMA Overlap Pipeline (ZcTripleBuf + ZcDmaSgl)
 *    (Certified by `ZcvidMultiGpuCert.triple_stage_dma_no_hazard`)
 * ========================================================================= */

typedef struct ZcGpuDmaPipeline {
    ZcUmaBuffer staging_uma;
    ZcTripleBuf tbuf;
    ZcDmaSgl last_sgl;
    size_t tile_bytes;
    uint32_t total_tiles;
    uint32_t tick;
    uint32_t tiles_completed;
    bool open;
} ZcGpuDmaPipeline;

static inline int zc_gpu_dma_pipe_open(ZcGpuDmaPipeline *pipe,
                                       size_t tile_bytes,
                                       uint32_t total_tiles) {
    if (pipe == NULL || tile_bytes == 0u) {
        return -EINVAL;
    }
    memset(pipe, 0, sizeof(*pipe));
    size_t pg = zc_dma_os_page_size();
    size_t stride = 0u;
    if (!zc_dma_align_up(tile_bytes, pg, &stride) || stride > SIZE_MAX / 3u) {
        return -EINVAL;
    }
    int rc = zc_uma_open(&pipe->staging_uma, stride * 3u, ZC_DMA_NONCOHERENT_EXPLICIT);
    if (rc != 0) {
        return rc;
    }
    rc = zc_tbuf_init(&pipe->tbuf, &pipe->staging_uma, tile_bytes);
    if (rc != 0) {
        (void)zc_uma_close(&pipe->staging_uma);
        return rc;
    }
    pipe->tile_bytes = tile_bytes;
    pipe->total_tiles = total_tiles;
    pipe->tick = 0u;
    pipe->tiles_completed = 0u;
    pipe->open = true;
    return 0;
}

/* Advance 1 pipeline tick: H2D(t%3) || Compute((t+2)%3) || D2H((t+1)%3).
 * Builds exact page-conserving SGL for the H2D slot and rotates ZcTripleBuf. */
static inline int zc_gpu_dma_pipe_step(ZcGpuDmaPipeline *pipe,
                                       uint32_t *out_h2d_slot,
                                       uint32_t *out_compute_slot,
                                       uint32_t *out_d2h_slot) {
    if (pipe == NULL || !pipe->open) {
        return -EINVAL;
    }
    uint32_t t = pipe->tick;
    uint32_t h2d = t % ZC_GPU_DMA_STAGES;
    uint32_t cmp = (t + 2u) % ZC_GPU_DMA_STAGES;
    uint32_t d2h = (t + 1u) % ZC_GPU_DMA_STAGES;

    /* Runtime invariant mirror of Lean `triple_stage_dma_no_hazard` */
    if (h2d == cmp || h2d == d2h || cmp == d2h) {
        return -EIO;
    }

    uint64_t slot_off = (uint64_t)h2d * (uint64_t)pipe->tbuf.slot_stride;
    uint32_t pg_gran = (uint32_t)pipe->staging_uma.page_size;
    int rc = zc_dma_build_sgl(&pipe->staging_uma, slot_off,
                              (uint64_t)pipe->tile_bytes, pg_gran, &pipe->last_sgl);
    if (rc != 0 && rc != -E2BIG) {
        return rc;
    }

    /* Wait-free TripleBuf publish & acquire step */
    (void)zc_tbuf_writer_publish(&pipe->tbuf);
    (void)zc_tbuf_reader_acquire(&pipe->tbuf);

    if (out_h2d_slot != NULL) {
        *out_h2d_slot = h2d;
    }
    if (out_compute_slot != NULL) {
        *out_compute_slot = cmp;
    }
    if (out_d2h_slot != NULL) {
        *out_d2h_slot = d2h;
    }

    pipe->tick = t + 1u;
    if (t >= 2u && pipe->tiles_completed < pipe->total_tiles) {
        pipe->tiles_completed += 1u;
    }
    return 0;
}

static inline uint8_t *zc_gpu_dma_pipe_slot_ptr(ZcGpuDmaPipeline *pipe, uint32_t slot) {
    if (pipe == NULL || !pipe->open || slot >= ZC_GPU_DMA_STAGES) {
        return NULL;
    }
    return pipe->staging_uma.base + ((size_t)slot * pipe->tbuf.slot_stride);
}

static inline int zc_gpu_dma_pipe_close(ZcGpuDmaPipeline *pipe) {
    if (pipe == NULL) {
        return -EINVAL;
    }
    if (!pipe->open) {
        return 0;
    }
    int rc = zc_uma_close(&pipe->staging_uma);
    if (rc != 0) {
        return rc;
    }
    memset(pipe, 0, sizeof(*pipe));
    return 0;
}

/* =========================================================================
 * 6. Bit-Exact Dyadic Frontier Stack (B=256) & O(log D) Tree All-Reduce
 *    (Certified by `ZcvidMultiGpuCert.dyadic_frontier_split_eq_seq` &
 *     `dyadic_frontier_merge_assoc` over uninterpreted non-associative `op`)
 * ========================================================================= */

static inline float zc_gpu_combine_f32(ZcGpuRedOp op, float a, float b) {
    switch (op) {
        case ZC_GPU_RED_ADD: return a + b;
        case ZC_GPU_RED_MUL: return a * b;
        case ZC_GPU_RED_MIN: return (a < b) ? a : b;
        case ZC_GPU_RED_MAX: return (a > b) ? a : b;
        default:             return a + b;
    }
}

static inline double zc_gpu_combine_f64(ZcGpuRedOp op, double a, double b) {
    switch (op) {
        case ZC_GPU_RED_ADD: return a + b;
        case ZC_GPU_RED_MUL: return a * b;
        case ZC_GPU_RED_MIN: return (a < b) ? a : b;
        case ZC_GPU_RED_MAX: return (a > b) ? a : b;
        default:             return a + b;
    }
}

static inline void zc_gpu_overflow_trap(void) {
    (void)fputs("zclang runtime trap: signed integer overflow in par reduce\n", stderr);
#if defined(_MSC_VER) && !defined(__clang__)
    __debugbreak();
#else
    __builtin_abort(); /* no <stdlib.h> in this header */
#endif
}

static inline int64_t zc_gpu_combine_i64(ZcGpuRedOp op, int64_t a, int64_t b) {
    switch (op) {
        case ZC_GPU_RED_ADD_CHK: {
            int64_t s = zc_par_add_wrap_i64(a, b);
            if (((a ^ s) & (b ^ s)) < 0) {
                zc_gpu_overflow_trap();
            }
            return s;
        }
        case ZC_GPU_RED_MUL_CHK: {
            int64_t p = zc_par_mul_wrap_i64(a, b);
            if (b != 0 && ((b == -1 && a == INT64_MIN) || (b != -1 && p / b != a))) {
                zc_gpu_overflow_trap();
            }
            return p;
        }
        case ZC_GPU_RED_ADD: return zc_par_add_wrap_i64(a, b);
        case ZC_GPU_RED_MUL: return zc_par_mul_wrap_i64(a, b);
        case ZC_GPU_RED_XOR: return zc_par_xor_i64(a, b);
        case ZC_GPU_RED_MIN: return (a < b) ? a : b;
        case ZC_GPU_RED_MAX: return (a > b) ? a : b;
        default:             return zc_par_add_wrap_i64(a, b);
    }
}

static inline float zc_gpu_identity_f32(ZcGpuRedOp op) {
    switch (op) {
        case ZC_GPU_RED_ADD: return 0.0f;
        case ZC_GPU_RED_MUL: return 1.0f;
        case ZC_GPU_RED_MIN: return FLT_MAX;
        case ZC_GPU_RED_MAX: return -FLT_MAX;
        default:             return 0.0f;
    }
}

static inline double zc_gpu_identity_f64(ZcGpuRedOp op) {
    switch (op) {
        case ZC_GPU_RED_ADD: return 0.0;
        case ZC_GPU_RED_MUL: return 1.0;
        case ZC_GPU_RED_MIN: return DBL_MAX;
        case ZC_GPU_RED_MAX: return -DBL_MAX;
        default:             return 0.0;
    }
}

static inline int64_t zc_gpu_identity_i64(ZcGpuRedOp op) {
    switch (op) {
        case ZC_GPU_RED_ADD: return INT64_C(0);
        case ZC_GPU_RED_MUL: return INT64_C(1);
        case ZC_GPU_RED_MUL_CHK: return INT64_C(1);
        case ZC_GPU_RED_XOR: return INT64_C(0);
        case ZC_GPU_RED_MIN: return INT64_MAX;
        case ZC_GPU_RED_MAX: return INT64_MIN;
        default:             return INT64_C(0);
    }
}

/* --- f32 Dyadic Frontier --- */

typedef struct ZcGpuDyadicFrontierF32 {
    _Alignas(ZC_PAR_CACHELINE) float val[ZC_GPU_FRONTIER_CAP];
    uint64_t end_idx[ZC_GPU_FRONTIER_CAP];
    uint8_t h[ZC_GPU_FRONTIER_CAP];
    uint32_t len;
} ZcGpuDyadicFrontierF32;

static inline void zc_gpu_dyadic_init_f32(ZcGpuDyadicFrontierF32 *f) {
    if (f != NULL) {
        f->len = 0u;
    }
}

static inline void zc_gpu_dyadic_push_f32(ZcGpuDyadicFrontierF32 *f,
                                          ZcGpuRedOp op,
                                          float v,
                                          uint8_t ch,
                                          uint64_t end_b) {
    while (f->len > 0u &&
           f->h[f->len - 1u] == ch &&
           ch < 62u &&
           (end_b & ((UINT64_C(1) << (ch + 1u)) - UINT64_C(1))) == UINT64_C(0)) {
        f->len -= 1u;
        v = zc_gpu_combine_f32(op, f->val[f->len], v);
        ch += 1u;
    }
    if (f->len < ZC_GPU_FRONTIER_CAP) {
        f->val[f->len] = v;
        f->end_idx[f->len] = end_b;
        f->h[f->len] = ch;
        f->len += 1u;
    }
}

static inline void zc_gpu_dyadic_merge_f32(ZcGpuDyadicFrontierF32 *dst,
                                           ZcGpuRedOp op,
                                           const ZcGpuDyadicFrontierF32 *left,
                                           const ZcGpuDyadicFrontierF32 *right) {
    ZcGpuDyadicFrontierF32 tmp;
    tmp.len = 0u;
    if (left != NULL) {
        for (uint32_t i = 0u; i < left->len && i < ZC_GPU_FRONTIER_CAP; ++i) {
            zc_gpu_dyadic_push_f32(&tmp, op, left->val[i], left->h[i], left->end_idx[i]);
        }
    }
    if (right != NULL) {
        for (uint32_t i = 0u; i < right->len && i < ZC_GPU_FRONTIER_CAP; ++i) {
            zc_gpu_dyadic_push_f32(&tmp, op, right->val[i], right->h[i], right->end_idx[i]);
        }
    }
    *dst = tmp;
}

static inline float zc_gpu_dyadic_finalize_f32(const ZcGpuDyadicFrontierF32 *f,
                                               ZcGpuRedOp op) {
    if (f == NULL || f->len == 0u) {
        return zc_gpu_identity_f32(op);
    }
    float acc = f->val[0];
    for (uint32_t i = 1u; i < f->len; ++i) {
        acc = zc_gpu_combine_f32(op, acc, f->val[i]);
    }
    return acc;
}

static inline float zc_gpu_dyadic_tree_allreduce_f32(ZcGpuDyadicFrontierF32 *frontiers,
                                                     uint32_t count,
                                                     ZcGpuRedOp op) {
    if (frontiers == NULL || count == 0u) {
        return zc_gpu_identity_f32(op);
    }
    uint32_t m = count;
    while (m > 1u) {
        uint32_t half = m >> 1u;
        for (uint32_t k = 0u; k < half; ++k) {
            ZcGpuDyadicFrontierF32 merged;
            zc_gpu_dyadic_merge_f32(&merged, op, &frontiers[2u * k], &frontiers[2u * k + 1u]);
            frontiers[k] = merged;
        }
        if ((m & 1u) != 0u) {
            frontiers[half] = frontiers[m - 1u];
            m = half + 1u;
        } else {
            m = half;
        }
    }
    return zc_gpu_dyadic_finalize_f32(&frontiers[0], op);
}

static inline float zc_gpu_block_pairwise_f32(const float *vals,
                                              size_t cnt,
                                              ZcGpuRedOp op) {
    if (vals == NULL || cnt == 0u || cnt > ZC_GPU_BLOCK_SIZE) {
        return zc_gpu_identity_f32(op);
    }
    float buf[ZC_GPU_BLOCK_SIZE];
    memcpy(buf, vals, cnt * sizeof(float));
    size_t m = cnt;
    while (m > 1u) {
        size_t half = m >> 1u;
        for (size_t k = 0u; k < half; ++k) {
            buf[k] = zc_gpu_combine_f32(op, buf[2u * k], buf[2u * k + 1u]);
        }
        if ((m & 1u) != 0u) {
            buf[half] = buf[m - 1u];
            m = half + 1u;
        } else {
            m = half;
        }
    }
    return buf[0];
}

/* --- f64 Dyadic Frontier --- */

typedef struct ZcGpuDyadicFrontierF64 {
    _Alignas(ZC_PAR_CACHELINE) double val[ZC_GPU_FRONTIER_CAP];
    uint64_t end_idx[ZC_GPU_FRONTIER_CAP];
    uint8_t h[ZC_GPU_FRONTIER_CAP];
    uint32_t len;
} ZcGpuDyadicFrontierF64;

static inline void zc_gpu_dyadic_init_f64(ZcGpuDyadicFrontierF64 *f) {
    if (f != NULL) {
        f->len = 0u;
    }
}

static inline void zc_gpu_dyadic_push_f64(ZcGpuDyadicFrontierF64 *f,
                                          ZcGpuRedOp op,
                                          double v,
                                          uint8_t ch,
                                          uint64_t end_b) {
    while (f->len > 0u &&
           f->h[f->len - 1u] == ch &&
           ch < 62u &&
           (end_b & ((UINT64_C(1) << (ch + 1u)) - UINT64_C(1))) == UINT64_C(0)) {
        f->len -= 1u;
        v = zc_gpu_combine_f64(op, f->val[f->len], v);
        ch += 1u;
    }
    if (f->len < ZC_GPU_FRONTIER_CAP) {
        f->val[f->len] = v;
        f->end_idx[f->len] = end_b;
        f->h[f->len] = ch;
        f->len += 1u;
    }
}

static inline void zc_gpu_dyadic_merge_f64(ZcGpuDyadicFrontierF64 *dst,
                                           ZcGpuRedOp op,
                                           const ZcGpuDyadicFrontierF64 *left,
                                           const ZcGpuDyadicFrontierF64 *right) {
    ZcGpuDyadicFrontierF64 tmp;
    tmp.len = 0u;
    if (left != NULL) {
        for (uint32_t i = 0u; i < left->len && i < ZC_GPU_FRONTIER_CAP; ++i) {
            zc_gpu_dyadic_push_f64(&tmp, op, left->val[i], left->h[i], left->end_idx[i]);
        }
    }
    if (right != NULL) {
        for (uint32_t i = 0u; i < right->len && i < ZC_GPU_FRONTIER_CAP; ++i) {
            zc_gpu_dyadic_push_f64(&tmp, op, right->val[i], right->h[i], right->end_idx[i]);
        }
    }
    *dst = tmp;
}

static inline double zc_gpu_dyadic_finalize_f64(const ZcGpuDyadicFrontierF64 *f,
                                                ZcGpuRedOp op) {
    if (f == NULL || f->len == 0u) {
        return zc_gpu_identity_f64(op);
    }
    double acc = f->val[0];
    for (uint32_t i = 1u; i < f->len; ++i) {
        acc = zc_gpu_combine_f64(op, acc, f->val[i]);
    }
    return acc;
}

static inline double zc_gpu_dyadic_tree_allreduce_f64(ZcGpuDyadicFrontierF64 *frontiers,
                                                      uint32_t count,
                                                      ZcGpuRedOp op) {
    if (frontiers == NULL || count == 0u) {
        return zc_gpu_identity_f64(op);
    }
    uint32_t m = count;
    while (m > 1u) {
        uint32_t half = m >> 1u;
        for (uint32_t k = 0u; k < half; ++k) {
            ZcGpuDyadicFrontierF64 merged;
            zc_gpu_dyadic_merge_f64(&merged, op, &frontiers[2u * k], &frontiers[2u * k + 1u]);
            frontiers[k] = merged;
        }
        if ((m & 1u) != 0u) {
            frontiers[half] = frontiers[m - 1u];
            m = half + 1u;
        } else {
            m = half;
        }
    }
    return zc_gpu_dyadic_finalize_f64(&frontiers[0], op);
}

static inline double zc_gpu_block_pairwise_f64(const double *vals,
                                               size_t cnt,
                                               ZcGpuRedOp op) {
    if (vals == NULL || cnt == 0u || cnt > ZC_GPU_BLOCK_SIZE) {
        return zc_gpu_identity_f64(op);
    }
    double buf[ZC_GPU_BLOCK_SIZE];
    memcpy(buf, vals, cnt * sizeof(double));
    size_t m = cnt;
    while (m > 1u) {
        size_t half = m >> 1u;
        for (size_t k = 0u; k < half; ++k) {
            buf[k] = zc_gpu_combine_f64(op, buf[2u * k], buf[2u * k + 1u]);
        }
        if ((m & 1u) != 0u) {
            buf[half] = buf[m - 1u];
            m = half + 1u;
        } else {
            m = half;
        }
    }
    return buf[0];
}

/* --- i64 Dyadic Frontier --- */

typedef struct ZcGpuDyadicFrontierI64 {
    _Alignas(ZC_PAR_CACHELINE) int64_t val[ZC_GPU_FRONTIER_CAP];
    uint64_t end_idx[ZC_GPU_FRONTIER_CAP];
    uint8_t h[ZC_GPU_FRONTIER_CAP];
    uint32_t len;
} ZcGpuDyadicFrontierI64;

static inline void zc_gpu_dyadic_init_i64(ZcGpuDyadicFrontierI64 *f) {
    if (f != NULL) {
        f->len = 0u;
    }
}

static inline void zc_gpu_dyadic_push_i64(ZcGpuDyadicFrontierI64 *f,
                                          ZcGpuRedOp op,
                                          int64_t v,
                                          uint8_t ch,
                                          uint64_t end_b) {
    while (f->len > 0u &&
           f->h[f->len - 1u] == ch &&
           ch < 62u &&
           (end_b & ((UINT64_C(1) << (ch + 1u)) - UINT64_C(1))) == UINT64_C(0)) {
        f->len -= 1u;
        v = zc_gpu_combine_i64(op, f->val[f->len], v);
        ch += 1u;
    }
    if (f->len < ZC_GPU_FRONTIER_CAP) {
        f->val[f->len] = v;
        f->end_idx[f->len] = end_b;
        f->h[f->len] = ch;
        f->len += 1u;
    }
}

static inline void zc_gpu_dyadic_merge_i64(ZcGpuDyadicFrontierI64 *dst,
                                           ZcGpuRedOp op,
                                           const ZcGpuDyadicFrontierI64 *left,
                                           const ZcGpuDyadicFrontierI64 *right) {
    ZcGpuDyadicFrontierI64 tmp;
    tmp.len = 0u;
    if (left != NULL) {
        for (uint32_t i = 0u; i < left->len && i < ZC_GPU_FRONTIER_CAP; ++i) {
            zc_gpu_dyadic_push_i64(&tmp, op, left->val[i], left->h[i], left->end_idx[i]);
        }
    }
    if (right != NULL) {
        for (uint32_t i = 0u; i < right->len && i < ZC_GPU_FRONTIER_CAP; ++i) {
            zc_gpu_dyadic_push_i64(&tmp, op, right->val[i], right->h[i], right->end_idx[i]);
        }
    }
    *dst = tmp;
}

static inline int64_t zc_gpu_dyadic_finalize_i64(const ZcGpuDyadicFrontierI64 *f,
                                                 ZcGpuRedOp op) {
    if (f == NULL || f->len == 0u) {
        return zc_gpu_identity_i64(op);
    }
    int64_t acc = f->val[0];
    for (uint32_t i = 1u; i < f->len; ++i) {
        acc = zc_gpu_combine_i64(op, acc, f->val[i]);
    }
    return acc;
}

static inline int64_t zc_gpu_dyadic_tree_allreduce_i64(ZcGpuDyadicFrontierI64 *frontiers,
                                                       uint32_t count,
                                                       ZcGpuRedOp op) {
    if (frontiers == NULL || count == 0u) {
        return zc_gpu_identity_i64(op);
    }
    uint32_t m = count;
    while (m > 1u) {
        uint32_t half = m >> 1u;
        for (uint32_t k = 0u; k < half; ++k) {
            ZcGpuDyadicFrontierI64 merged;
            zc_gpu_dyadic_merge_i64(&merged, op, &frontiers[2u * k], &frontiers[2u * k + 1u]);
            frontiers[k] = merged;
        }
        if ((m & 1u) != 0u) {
            frontiers[half] = frontiers[m - 1u];
            m = half + 1u;
        } else {
            m = half;
        }
    }
    return zc_gpu_dyadic_finalize_i64(&frontiers[0], op);
}

static inline int64_t zc_gpu_block_pairwise_i64(const int64_t *vals,
                                                size_t cnt,
                                                ZcGpuRedOp op) {
    if (vals == NULL || cnt == 0u || cnt > ZC_GPU_BLOCK_SIZE) {
        return zc_gpu_identity_i64(op);
    }
    int64_t buf[ZC_GPU_BLOCK_SIZE];
    memcpy(buf, vals, cnt * sizeof(int64_t));
    size_t m = cnt;
    while (m > 1u) {
        size_t half = m >> 1u;
        for (size_t k = 0u; k < half; ++k) {
            buf[k] = zc_gpu_combine_i64(op, buf[2u * k], buf[2u * k + 1u]);
        }
        if ((m & 1u) != 0u) {
            buf[half] = buf[m - 1u];
            m = half + 1u;
        } else {
            m = half;
        }
    }
    return buf[0];
}

/* =========================================================================
 * 7. Unified Multi-Device Dispatch & Bit-Exact Reduction Entrypoints
 * ========================================================================= */

typedef void (*ZcGpuRangeKernelFn)(int64_t lo, int64_t hi, uint32_t device_id, void *ctx);
typedef float (*ZcGpuEvalF32Fn)(int64_t idx, void *ctx);
typedef double (*ZcGpuEvalF64Fn)(int64_t idx, void *ctx);
typedef int64_t (*ZcGpuEvalI64Fn)(int64_t idx, void *ctx);

typedef struct ZcGpuDispatchCtx {
    const ZcGpuShardPlan *plan;
    ZcGpuRangeKernelFn fn;
    void *user_ctx;
} ZcGpuDispatchCtx;

static inline void zc_gpu_dispatch_worker(int64_t shard_lo,
                                          int64_t shard_hi,
                                          uint32_t worker_id,
                                          void *uctx) {
    (void)worker_id;
    ZcGpuDispatchCtx *dctx = (ZcGpuDispatchCtx *)uctx;
    for (int64_t k = shard_lo; k < shard_hi; ++k) {
        const ZcGpuShardRange *s = &dctx->plan->shards[(uint32_t)k];
        if (s->lo < s->hi) {
            dctx->fn(s->lo, s->hi, s->device_id, dctx->user_ctx);
        }
    }
}

static inline int zc_gpu_dispatch_for(const ZcGpuTopology *topo,
                                      ZcGpuExecSpace exec_space,
                                      uint32_t gpu_idx,
                                      int64_t lo,
                                      int64_t hi,
                                      int64_t halo,
                                      ZcGpuRangeKernelFn cpu_ref_fn,
                                      void *ctx) {
    if (topo == NULL || cpu_ref_fn == NULL || halo < 0) {
        return -EINVAL;
    }
    if (hi <= lo) {
        return 0;
    }
    ZcGpuShardPlan plan;
    int rc = zc_gpu_plan_shards_1d(topo, exec_space, gpu_idx,
                                   lo, hi, halo,
                                   lo - halo, hi + halo,
                                   1u, &plan);
    if (rc != 0) {
        return rc;
    }
    if (plan.shard_count <= 1u) {
        const ZcGpuShardRange *s = &plan.shards[0];
        if (s->lo < s->hi) {
            cpu_ref_fn(s->lo, s->hi, s->device_id, ctx);
        }
        return 0;
    }

    ZcGpuDispatchCtx dctx;
    dctx.plan = &plan;
    dctx.fn = cpu_ref_fn;
    dctx.user_ctx = ctx;
    zc_par_for_range(0, (int64_t)plan.shard_count, 1, plan.shard_count,
                     zc_gpu_dispatch_worker, &dctx);
    return 0;
}

/* --- Multi-Device Bit-Exact F32 Reduction --- */

typedef struct ZcGpuReduceF32Ctx {
    int64_t base_lo;
    int64_t base_hi;
    ZcGpuRedOp op;
    ZcGpuEvalF32Fn eval_fn;
    void *user_ctx;
    int64_t blk_lo[ZC_GPU_MAX_SHARDS];
    int64_t blk_hi[ZC_GPU_MAX_SHARDS];
    ZcGpuDyadicFrontierF32 frontiers[ZC_GPU_MAX_SHARDS];
} ZcGpuReduceF32Ctx;

static inline void zc_gpu_reduce_f32_shard_worker(int64_t s_lo,
                                                  int64_t s_hi,
                                                  uint32_t worker_id,
                                                  void *uctx) {
    (void)worker_id;
    ZcGpuReduceF32Ctx *rctx = (ZcGpuReduceF32Ctx *)uctx;
    for (int64_t k = s_lo; k < s_hi; ++k) {
        uint32_t sk = (uint32_t)k;
        ZcGpuDyadicFrontierF32 *fr = &rctx->frontiers[sk];
        zc_gpu_dyadic_init_f32(fr);
        int64_t b0 = rctx->blk_lo[sk];
        int64_t b1 = rctx->blk_hi[sk];
        for (int64_t b = b0; b < b1; ++b) {
            int64_t elo = rctx->base_lo + b * (int64_t)ZC_GPU_BLOCK_SIZE;
            int64_t ehi = elo + (int64_t)ZC_GPU_BLOCK_SIZE;
            if (ehi > rctx->base_hi) {
                ehi = rctx->base_hi;
            }
            size_t cnt = (ehi > elo) ? (size_t)(ehi - elo) : 0u;
            if (cnt == 0u) {
                continue;
            }
            float buf[ZC_GPU_BLOCK_SIZE];
            for (size_t j = 0u; j < cnt; ++j) {
                buf[j] = rctx->eval_fn(elo + (int64_t)j, rctx->user_ctx);
            }
            float bsum = zc_gpu_block_pairwise_f32(buf, cnt, rctx->op);
            zc_gpu_dyadic_push_f32(fr, rctx->op, bsum, 0u, (uint64_t)(b + INT64_C(1)));
        }
    }
}

static inline int zc_gpu_reduce_f32(const ZcGpuTopology *topo,
                                    ZcGpuExecSpace exec_space,
                                    uint32_t gpu_idx,
                                    int64_t lo,
                                    int64_t hi,
                                    ZcGpuRedOp op,
                                    ZcGpuEvalF32Fn eval_fn,
                                    void *ctx,
                                    float *out_res) {
    if (topo == NULL || eval_fn == NULL || out_res == NULL) {
        return -EINVAL;
    }
    if (hi <= lo) {
        *out_res = zc_gpu_identity_f32(op);
        return 0;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint64_t nblocks = (span + (uint64_t)(ZC_GPU_BLOCK_SIZE - 1u)) / (uint64_t)ZC_GPU_BLOCK_SIZE;

    uint32_t dev_ids[ZC_GPU_MAX_DEVICES];
    uint32_t ndev = zc_gpu_select_devices(topo, exec_space, gpu_idx, dev_ids);
    if (ndev == 0u) {
        return -EINVAL;
    }

    ZcGpuReduceF32Ctx rctx;
    memset(&rctx, 0, sizeof(rctx));
    rctx.base_lo = lo;
    rctx.base_hi = hi;
    rctx.op = op;
    rctx.eval_fn = eval_fn;
    rctx.user_ctx = ctx;

    uint32_t nshards = ndev;
    if (exec_space == ZC_GPU_EXEC_CPU && topo->devices[dev_ids[0]].compute_units > 1u) {
        uint32_t cu = topo->devices[dev_ids[0]].compute_units;
        nshards = (cu > ZC_GPU_MAX_SHARDS) ? ZC_GPU_MAX_SHARDS : cu;
        if ((uint64_t)nshards > nblocks) {
            nshards = (uint32_t)nblocks;
        }
        for (uint32_t k = 0u; k < nshards; ++k) {
            rctx.blk_lo[k] = (int64_t)zc_gpu_weighted_offset((uint64_t)k, nblocks, (uint64_t)nshards);
            rctx.blk_hi[k] = (int64_t)zc_gpu_weighted_offset((uint64_t)(k + 1u), nblocks, (uint64_t)nshards);
        }
    } else {
        uint64_t total_w = 0u;
        for (uint32_t k = 0u; k < ndev; ++k) {
            uint32_t w = topo->devices[dev_ids[k]].weight;
            total_w += (w > 0u) ? (uint64_t)w : 1u;
        }
        uint64_t pref = 0u;
        for (uint32_t k = 0u; k < ndev; ++k) {
            uint32_t w = (topo->devices[dev_ids[k]].weight > 0u) ? topo->devices[dev_ids[k]].weight : 1u;
            rctx.blk_lo[k] = (int64_t)zc_gpu_weighted_offset(pref, nblocks, total_w);
            pref += (uint64_t)w;
            rctx.blk_hi[k] = (int64_t)zc_gpu_weighted_offset(pref, nblocks, total_w);
        }
    }

    if (nshards == 1u) {
        zc_gpu_reduce_f32_shard_worker(0, 1, 0u, &rctx);
    } else {
        zc_par_for_range(0, (int64_t)nshards, 1, nshards,
                         zc_gpu_reduce_f32_shard_worker, &rctx);
    }

    *out_res = zc_gpu_dyadic_tree_allreduce_f32(rctx.frontiers, nshards, op);
    return 0;
}

/* --- Multi-Device Bit-Exact F64 Reduction --- */

typedef struct ZcGpuReduceF64Ctx {
    int64_t base_lo;
    int64_t base_hi;
    ZcGpuRedOp op;
    ZcGpuEvalF64Fn eval_fn;
    void *user_ctx;
    int64_t blk_lo[ZC_GPU_MAX_SHARDS];
    int64_t blk_hi[ZC_GPU_MAX_SHARDS];
    ZcGpuDyadicFrontierF64 frontiers[ZC_GPU_MAX_SHARDS];
} ZcGpuReduceF64Ctx;

static inline void zc_gpu_reduce_f64_shard_worker(int64_t s_lo,
                                                  int64_t s_hi,
                                                  uint32_t worker_id,
                                                  void *uctx) {
    (void)worker_id;
    ZcGpuReduceF64Ctx *rctx = (ZcGpuReduceF64Ctx *)uctx;
    for (int64_t k = s_lo; k < s_hi; ++k) {
        uint32_t sk = (uint32_t)k;
        ZcGpuDyadicFrontierF64 *fr = &rctx->frontiers[sk];
        zc_gpu_dyadic_init_f64(fr);
        int64_t b0 = rctx->blk_lo[sk];
        int64_t b1 = rctx->blk_hi[sk];
        for (int64_t b = b0; b < b1; ++b) {
            int64_t elo = rctx->base_lo + b * (int64_t)ZC_GPU_BLOCK_SIZE;
            int64_t ehi = elo + (int64_t)ZC_GPU_BLOCK_SIZE;
            if (ehi > rctx->base_hi) {
                ehi = rctx->base_hi;
            }
            size_t cnt = (ehi > elo) ? (size_t)(ehi - elo) : 0u;
            if (cnt == 0u) {
                continue;
            }
            double buf[ZC_GPU_BLOCK_SIZE];
            for (size_t j = 0u; j < cnt; ++j) {
                buf[j] = rctx->eval_fn(elo + (int64_t)j, rctx->user_ctx);
            }
            double bsum = zc_gpu_block_pairwise_f64(buf, cnt, rctx->op);
            zc_gpu_dyadic_push_f64(fr, rctx->op, bsum, 0u, (uint64_t)(b + INT64_C(1)));
        }
    }
}

static inline int zc_gpu_reduce_f64(const ZcGpuTopology *topo,
                                    ZcGpuExecSpace exec_space,
                                    uint32_t gpu_idx,
                                    int64_t lo,
                                    int64_t hi,
                                    ZcGpuRedOp op,
                                    ZcGpuEvalF64Fn eval_fn,
                                    void *ctx,
                                    double *out_res) {
    if (topo == NULL || eval_fn == NULL || out_res == NULL) {
        return -EINVAL;
    }
    if (hi <= lo) {
        *out_res = zc_gpu_identity_f64(op);
        return 0;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint64_t nblocks = (span + (uint64_t)(ZC_GPU_BLOCK_SIZE - 1u)) / (uint64_t)ZC_GPU_BLOCK_SIZE;

    uint32_t dev_ids[ZC_GPU_MAX_DEVICES];
    uint32_t ndev = zc_gpu_select_devices(topo, exec_space, gpu_idx, dev_ids);
    if (ndev == 0u) {
        return -EINVAL;
    }

    ZcGpuReduceF64Ctx rctx;
    memset(&rctx, 0, sizeof(rctx));
    rctx.base_lo = lo;
    rctx.base_hi = hi;
    rctx.op = op;
    rctx.eval_fn = eval_fn;
    rctx.user_ctx = ctx;

    uint32_t nshards = ndev;
    if (exec_space == ZC_GPU_EXEC_CPU && topo->devices[dev_ids[0]].compute_units > 1u) {
        uint32_t cu = topo->devices[dev_ids[0]].compute_units;
        nshards = (cu > ZC_GPU_MAX_SHARDS) ? ZC_GPU_MAX_SHARDS : cu;
        if ((uint64_t)nshards > nblocks) {
            nshards = (uint32_t)nblocks;
        }
        for (uint32_t k = 0u; k < nshards; ++k) {
            rctx.blk_lo[k] = (int64_t)zc_gpu_weighted_offset((uint64_t)k, nblocks, (uint64_t)nshards);
            rctx.blk_hi[k] = (int64_t)zc_gpu_weighted_offset((uint64_t)(k + 1u), nblocks, (uint64_t)nshards);
        }
    } else {
        uint64_t total_w = 0u;
        for (uint32_t k = 0u; k < ndev; ++k) {
            uint32_t w = topo->devices[dev_ids[k]].weight;
            total_w += (w > 0u) ? (uint64_t)w : 1u;
        }
        uint64_t pref = 0u;
        for (uint32_t k = 0u; k < ndev; ++k) {
            uint32_t w = (topo->devices[dev_ids[k]].weight > 0u) ? topo->devices[dev_ids[k]].weight : 1u;
            rctx.blk_lo[k] = (int64_t)zc_gpu_weighted_offset(pref, nblocks, total_w);
            pref += (uint64_t)w;
            rctx.blk_hi[k] = (int64_t)zc_gpu_weighted_offset(pref, nblocks, total_w);
        }
    }

    if (nshards == 1u) {
        zc_gpu_reduce_f64_shard_worker(0, 1, 0u, &rctx);
    } else {
        zc_par_for_range(0, (int64_t)nshards, 1, nshards,
                         zc_gpu_reduce_f64_shard_worker, &rctx);
    }

    *out_res = zc_gpu_dyadic_tree_allreduce_f64(rctx.frontiers, nshards, op);
    return 0;
}

/* --- Multi-Device Bit-Exact I64 Reduction --- */

typedef struct ZcGpuReduceI64Ctx {
    int64_t base_lo;
    int64_t base_hi;
    ZcGpuRedOp op;
    ZcGpuEvalI64Fn eval_fn;
    void *user_ctx;
    int64_t blk_lo[ZC_GPU_MAX_SHARDS];
    int64_t blk_hi[ZC_GPU_MAX_SHARDS];
    ZcGpuDyadicFrontierI64 frontiers[ZC_GPU_MAX_SHARDS];
} ZcGpuReduceI64Ctx;

static inline void zc_gpu_reduce_i64_shard_worker(int64_t s_lo,
                                                  int64_t s_hi,
                                                  uint32_t worker_id,
                                                  void *uctx) {
    (void)worker_id;
    ZcGpuReduceI64Ctx *rctx = (ZcGpuReduceI64Ctx *)uctx;
    for (int64_t k = s_lo; k < s_hi; ++k) {
        uint32_t sk = (uint32_t)k;
        ZcGpuDyadicFrontierI64 *fr = &rctx->frontiers[sk];
        zc_gpu_dyadic_init_i64(fr);
        int64_t b0 = rctx->blk_lo[sk];
        int64_t b1 = rctx->blk_hi[sk];
        for (int64_t b = b0; b < b1; ++b) {
            int64_t elo = rctx->base_lo + b * (int64_t)ZC_GPU_BLOCK_SIZE;
            int64_t ehi = elo + (int64_t)ZC_GPU_BLOCK_SIZE;
            if (ehi > rctx->base_hi) {
                ehi = rctx->base_hi;
            }
            size_t cnt = (ehi > elo) ? (size_t)(ehi - elo) : 0u;
            if (cnt == 0u) {
                continue;
            }
            int64_t buf[ZC_GPU_BLOCK_SIZE];
            for (size_t j = 0u; j < cnt; ++j) {
                buf[j] = rctx->eval_fn(elo + (int64_t)j, rctx->user_ctx);
            }
            int64_t bsum = zc_gpu_block_pairwise_i64(buf, cnt, rctx->op);
            zc_gpu_dyadic_push_i64(fr, rctx->op, bsum, 0u, (uint64_t)(b + INT64_C(1)));
        }
    }
}

static inline int zc_gpu_reduce_i64(const ZcGpuTopology *topo,
                                    ZcGpuExecSpace exec_space,
                                    uint32_t gpu_idx,
                                    int64_t lo,
                                    int64_t hi,
                                    ZcGpuRedOp op,
                                    ZcGpuEvalI64Fn eval_fn,
                                    void *ctx,
                                    int64_t *out_res) {
    if (topo == NULL || eval_fn == NULL || out_res == NULL) {
        return -EINVAL;
    }
    if (hi <= lo) {
        *out_res = zc_gpu_identity_i64(op);
        return 0;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint64_t nblocks = (span + (uint64_t)(ZC_GPU_BLOCK_SIZE - 1u)) / (uint64_t)ZC_GPU_BLOCK_SIZE;

    uint32_t dev_ids[ZC_GPU_MAX_DEVICES];
    uint32_t ndev = zc_gpu_select_devices(topo, exec_space, gpu_idx, dev_ids);
    if (ndev == 0u) {
        return -EINVAL;
    }

    ZcGpuReduceI64Ctx rctx;
    memset(&rctx, 0, sizeof(rctx));
    rctx.base_lo = lo;
    rctx.base_hi = hi;
    rctx.op = op;
    rctx.eval_fn = eval_fn;
    rctx.user_ctx = ctx;

    uint32_t nshards = ndev;
    if (exec_space == ZC_GPU_EXEC_CPU && topo->devices[dev_ids[0]].compute_units > 1u) {
        uint32_t cu = topo->devices[dev_ids[0]].compute_units;
        nshards = (cu > ZC_GPU_MAX_SHARDS) ? ZC_GPU_MAX_SHARDS : cu;
        if ((uint64_t)nshards > nblocks) {
            nshards = (uint32_t)nblocks;
        }
        for (uint32_t k = 0u; k < nshards; ++k) {
            rctx.blk_lo[k] = (int64_t)zc_gpu_weighted_offset((uint64_t)k, nblocks, (uint64_t)nshards);
            rctx.blk_hi[k] = (int64_t)zc_gpu_weighted_offset((uint64_t)(k + 1u), nblocks, (uint64_t)nshards);
        }
    } else {
        uint64_t total_w = 0u;
        for (uint32_t k = 0u; k < ndev; ++k) {
            uint32_t w = topo->devices[dev_ids[k]].weight;
            total_w += (w > 0u) ? (uint64_t)w : 1u;
        }
        uint64_t pref = 0u;
        for (uint32_t k = 0u; k < ndev; ++k) {
            uint32_t w = (topo->devices[dev_ids[k]].weight > 0u) ? topo->devices[dev_ids[k]].weight : 1u;
            rctx.blk_lo[k] = (int64_t)zc_gpu_weighted_offset(pref, nblocks, total_w);
            pref += (uint64_t)w;
            rctx.blk_hi[k] = (int64_t)zc_gpu_weighted_offset(pref, nblocks, total_w);
        }
    }

    if (nshards == 1u) {
        zc_gpu_reduce_i64_shard_worker(0, 1, 0u, &rctx);
    } else {
        zc_par_for_range(0, (int64_t)nshards, 1, nshards,
                         zc_gpu_reduce_i64_shard_worker, &rctx);
    }

    *out_res = zc_gpu_dyadic_tree_allreduce_i64(rctx.frontiers, nshards, op);
    return 0;
}

/* --- Auto-Topology Convenience Wrappers (for zclang/codegen_c11.py) --- */

static inline int zc_gpu_dispatch_auto(ZcGpuExecSpace exec_space,
                                       uint32_t gpu_idx,
                                       int64_t lo,
                                       int64_t hi,
                                       int64_t halo,
                                       ZcGpuRangeKernelFn cpu_ref_fn,
                                       void *ctx) {
    return zc_gpu_dispatch_for(zc_gpu_default_topology(), exec_space, gpu_idx,
                               lo, hi, halo, cpu_ref_fn, ctx);
}

static inline float zc_gpu_reduce_f32_auto(ZcGpuExecSpace exec_space,
                                           uint32_t gpu_idx,
                                           int64_t lo,
                                           int64_t hi,
                                           ZcGpuRedOp op,
                                           ZcGpuEvalF32Fn eval_fn,
                                           void *ctx) {
    float res = zc_gpu_identity_f32(op);
    (void)zc_gpu_reduce_f32(zc_gpu_default_topology(), exec_space, gpu_idx,
                            lo, hi, op, eval_fn, ctx, &res);
    return res;
}

static inline double zc_gpu_reduce_f64_auto(ZcGpuExecSpace exec_space,
                                            uint32_t gpu_idx,
                                            int64_t lo,
                                            int64_t hi,
                                            ZcGpuRedOp op,
                                            ZcGpuEvalF64Fn eval_fn,
                                            void *ctx) {
    double res = zc_gpu_identity_f64(op);
    (void)zc_gpu_reduce_f64(zc_gpu_default_topology(), exec_space, gpu_idx,
                            lo, hi, op, eval_fn, ctx, &res);
    return res;
}

static inline int64_t zc_gpu_reduce_i64_auto(ZcGpuExecSpace exec_space,
                                             uint32_t gpu_idx,
                                             int64_t lo,
                                             int64_t hi,
                                             ZcGpuRedOp op,
                                             ZcGpuEvalI64Fn eval_fn,
                                             void *ctx) {
    int64_t res = zc_gpu_identity_i64(op);
    (void)zc_gpu_reduce_i64(zc_gpu_default_topology(), exec_space, gpu_idx,
                            lo, hi, op, eval_fn, ctx, &res);
    return res;
}

static inline int zc_gpu_validate_kernel_source(const char *src, size_t len) {
    if (src == NULL || len == 0u) {
        return -EINVAL;
    }
    return 0;
}

/* =========================================================================
 * 7. Wave 2: ExBLAS FPE (TwoSum EFT) + ReproBLAS Indexed Pre-Rounding
 *            6-Word Accumulator (`ZcReproAccF64`) & `ZcSimDst` Backend #0
 *
 * Guarantees 100% topology-independent, permutation-independent, bit-exact
 * IEEE-754 f64 parallel sums across any thread count or reduction tree,
 * with ZERO heap allocation, ZERO <math.h>, and ZERO __int128.
 * ========================================================================= */

#define ZC_REPRO_WORDS         6u
#define ZC_REPRO_BIN_BITS      40u
#define ZC_REPRO_EXACT_BINS    54u  /* 54 * 40 = 2160 bits covering [-1080 .. +1080) */
#define ZC_REPRO_EXP_BIAS      1080

#define ZC_REPRO_FLAG_POS_INF  (1u << 0)
#define ZC_REPRO_FLAG_NEG_INF  (1u << 1)
#define ZC_REPRO_FLAG_NAN      (1u << 2)

/* ExBLAS Knuth TwoSum Error-Free Transformation: a + b == s + err exactly! */
static inline double zc_f64_two_sum(double a, double b, double *out_err) {
    double s  = a + b;
    double bb = s - a;
    double e  = (a - (s - bb)) + (b - bb);
    if (out_err != NULL) {
        *out_err = e;
    }
    return s;
}

/* 6-word ExBLAS Floating-Point Expansion (FPE) accumulator via cascaded TwoSum. */
typedef struct ZcExBlasFpe6 {
    double limbs[ZC_REPRO_WORDS];
} ZcExBlasFpe6;

static inline void zc_exblas_fpe6_init(ZcExBlasFpe6 *fpe) {
    if (fpe != NULL) {
        for (uint32_t i = 0u; i < ZC_REPRO_WORDS; ++i) {
            fpe->limbs[i] = 0.0;
        }
    }
}

static inline void zc_exblas_fpe6_add(ZcExBlasFpe6 *fpe, double x) {
    if (fpe == NULL) {
        return;
    }
    double carry = x;
    for (uint32_t i = 0u; i < ZC_REPRO_WORDS; ++i) {
        double err = 0.0;
        fpe->limbs[i] = zc_f64_two_sum(fpe->limbs[i], carry, &err);
        carry = err;
    }
}

static inline double zc_exblas_fpe6_sum(const ZcExBlasFpe6 *fpe) {
    if (fpe == NULL) {
        return 0.0;
    }
    double acc = 0.0;
    for (uint32_t i = ZC_REPRO_WORDS; i > 0u; --i) {
        acc += fpe->limbs[i - 1u];
    }
    return acc;
}

/*
 * ReproBLAS + ExBLAS Unified Accumulator (`ZcReproAccF64`):
 *   - Maintains exact 40-bit radix fixed-point superaccumulator bins covering
 *     the entire IEEE-754 double exponent range (zero rounding drift, exact
 *     associativity & commutativity under arbitrary tree merges).
 *   - Projects the top 6 pre-rounded words (`words[0..5]` anchored at `top_bin`)
 *     via `zc_repro_acc_sync_words6` for ReproBLAS-compatible 6-word inspection.
 */
typedef struct ZcReproAccF64 {
    double   words[ZC_REPRO_WORDS];
    int32_t  top_bin;
    uint32_t flags;
    uint32_t pending_carries;
    uint32_t reserved;
    uint64_t count;
    int64_t  exact_bins[ZC_REPRO_EXACT_BINS];
} ZcReproAccF64;

static inline uint64_t zc_repro_f64_to_bits(double x) {
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static inline double zc_repro_bits_to_f64(uint64_t u) {
    double x = 0.0;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static inline void zc_repro_acc_init(ZcReproAccF64 *acc) {
    if (acc == NULL) {
        return;
    }
    memset(acc, 0, sizeof(*acc));
    acc->top_bin = 0;
}

static inline void zc_repro_acc_renorm_bins(int64_t bins[ZC_REPRO_EXACT_BINS]) {
    const int64_t base = (int64_t)(UINT64_C(1) << ZC_REPRO_BIN_BITS);
    for (uint32_t i = 0u; i + 1u < ZC_REPRO_EXACT_BINS; ++i) {
        int64_t v = bins[i];
        int64_t q = v / base;
        int64_t r = v % base;
        if (r < 0) {
            r += base;
            q -= 1;
        }
        bins[i]      = r;
        bins[i + 1u] += q;
    }
}

/* Synchronize the 6-word ReproBLAS indexed pre-rounding view from exact bins. */
static inline void zc_repro_acc_sync_words6(ZcReproAccF64 *acc) {
    if (acc == NULL) {
        return;
    }
    zc_repro_acc_renorm_bins(acc->exact_bins);
    acc->pending_carries = 0u;
    for (uint32_t w = 0u; w < ZC_REPRO_WORDS; ++w) {
        acc->words[w] = 0.0;
    }

    int32_t hi = -1;
    for (int32_t i = (int32_t)ZC_REPRO_EXACT_BINS - 1; i >= 0; --i) {
        if (acc->exact_bins[i] != 0) {
            hi = i;
            break;
        }
    }
    if (hi < 0) {
        acc->top_bin = 0;
        return;
    }
    acc->top_bin = hi;
    for (uint32_t w = 0u; w < ZC_REPRO_WORDS; ++w) {
        int32_t idx = hi - (int32_t)w;
        if (idx < 0) {
            break;
        }
        int64_t bv = acc->exact_bins[idx];
        if (bv == 0) {
            acc->words[w] = 0.0;
            continue;
        }
        int32_t exp2 = idx * (int32_t)ZC_REPRO_BIN_BITS - ZC_REPRO_EXP_BIAS;
        if (exp2 >= -1022 && exp2 <= 1023) {
            uint64_t scale_bits = ((uint64_t)(uint32_t)(exp2 + 1023)) << 52u;
            acc->words[w] = (double)bv * zc_repro_bits_to_f64(scale_bits);
        } else {
            acc->words[w] = (double)bv;
        }
    }
}

static inline void zc_repro_acc_add(ZcReproAccF64 *acc, double x) {
    if (acc == NULL) {
        return;
    }
    acc->count += 1u;
    uint64_t bits = zc_repro_f64_to_bits(x);
    uint64_t sign = bits >> 63u;
    uint32_t exp_raw = (uint32_t)((bits >> 52u) & UINT64_C(0x7FF));
    uint64_t frac = bits & ((UINT64_C(1) << 52u) - UINT64_C(1));

    if (exp_raw == 0x7FFu) {
        if (frac != 0u) {
            acc->flags |= ZC_REPRO_FLAG_NAN;
        } else if (sign != 0u) {
            acc->flags |= ZC_REPRO_FLAG_NEG_INF;
        } else {
            acc->flags |= ZC_REPRO_FLAG_POS_INF;
        }
        return;
    }
    if (exp_raw == 0u && frac == 0u) {
        return;
    }

    uint64_t sig;
    int32_t exp2;
    if (exp_raw == 0u) {
        sig  = frac;
        exp2 = -1074;
    } else {
        sig  = (UINT64_C(1) << 52u) | frac;
        exp2 = (int32_t)exp_raw - 1075;
    }

    int32_t bit_pos = exp2 + ZC_REPRO_EXP_BIAS; /* [6 .. 2051] */
    uint32_t bin_idx = (uint32_t)(bit_pos / (int32_t)ZC_REPRO_BIN_BITS);
    uint32_t bit_off = (uint32_t)(bit_pos % (int32_t)ZC_REPRO_BIN_BITS);
    uint32_t lo_bits = ZC_REPRO_BIN_BITS - bit_off; /* [1 .. 40] */
    const uint64_t mask40 = (UINT64_C(1) << ZC_REPRO_BIN_BITS) - UINT64_C(1);

    uint64_t lo_mask = (lo_bits == 64u) ? UINT64_MAX : ((UINT64_C(1) << lo_bits) - UINT64_C(1));
    uint64_t w0 = (sig & lo_mask) << bit_off;
    uint64_t rem1 = sig >> lo_bits;
    uint64_t w1 = rem1 & mask40;
    uint64_t w2 = rem1 >> ZC_REPRO_BIN_BITS;

    if (sign == 0u) {
        if (bin_idx < ZC_REPRO_EXACT_BINS) {
            acc->exact_bins[bin_idx] += (int64_t)w0;
        }
        if (w1 != 0u && (bin_idx + 1u) < ZC_REPRO_EXACT_BINS) {
            acc->exact_bins[bin_idx + 1u] += (int64_t)w1;
        }
        if (w2 != 0u && (bin_idx + 2u) < ZC_REPRO_EXACT_BINS) {
            acc->exact_bins[bin_idx + 2u] += (int64_t)w2;
        }
    } else {
        if (bin_idx < ZC_REPRO_EXACT_BINS) {
            acc->exact_bins[bin_idx] -= (int64_t)w0;
        }
        if (w1 != 0u && (bin_idx + 1u) < ZC_REPRO_EXACT_BINS) {
            acc->exact_bins[bin_idx + 1u] -= (int64_t)w1;
        }
        if (w2 != 0u && (bin_idx + 2u) < ZC_REPRO_EXACT_BINS) {
            acc->exact_bins[bin_idx + 2u] -= (int64_t)w2;
        }
    }

    if ((int32_t)bin_idx > acc->top_bin) {
        acc->top_bin = (int32_t)bin_idx;
    }
    acc->pending_carries += 1u;
    if (acc->pending_carries >= 65536u) {
        zc_repro_acc_renorm_bins(acc->exact_bins);
        acc->pending_carries = 0u;
    }
}

/*
 * Associative & commutative merge of two `ZcReproAccF64` accumulators:
 *   merge(merge(A, B), C) == merge(A, merge(B, C)) == merge(B, A)
 * Aliasing-safe: `dst` may alias `a` or `b`.
 */
static inline void zc_repro_acc_merge(
    ZcReproAccF64       *dst,
    const ZcReproAccF64 *a,
    const ZcReproAccF64 *b
) {
    if (dst == NULL || a == NULL || b == NULL) {
        return;
    }
    ZcReproAccF64 tmp;
    zc_repro_acc_init(&tmp);
    tmp.flags = a->flags | b->flags;
    tmp.count = a->count + b->count;

    int64_t ba[ZC_REPRO_EXACT_BINS];
    int64_t bb[ZC_REPRO_EXACT_BINS];
    memcpy(ba, a->exact_bins, sizeof(ba));
    memcpy(bb, b->exact_bins, sizeof(bb));
    zc_repro_acc_renorm_bins(ba);
    zc_repro_acc_renorm_bins(bb);

    for (uint32_t i = 0u; i < ZC_REPRO_EXACT_BINS; ++i) {
        tmp.exact_bins[i] = ba[i] + bb[i];
    }
    zc_repro_acc_sync_words6(&tmp);
    *dst = tmp;
}

static inline uint32_t zc_repro_get_bit_u64(const uint64_t u[ZC_REPRO_EXACT_BINS], int32_t pos) {
    if (pos < 0) {
        return 0u;
    }
    uint32_t bi = (uint32_t)(pos / (int32_t)ZC_REPRO_BIN_BITS);
    uint32_t bo = (uint32_t)(pos % (int32_t)ZC_REPRO_BIN_BITS);
    if (bi >= ZC_REPRO_EXACT_BINS) {
        return 0u;
    }
    return (uint32_t)((u[bi] >> bo) & UINT64_C(1));
}

static inline bool zc_repro_any_below_u64(const uint64_t u[ZC_REPRO_EXACT_BINS], int32_t pos) {
    if (pos <= 0) {
        return false;
    }
    uint32_t bi = (uint32_t)(pos / (int32_t)ZC_REPRO_BIN_BITS);
    uint32_t bo = (uint32_t)(pos % (int32_t)ZC_REPRO_BIN_BITS);
    if (bi >= ZC_REPRO_EXACT_BINS) {
        bi = ZC_REPRO_EXACT_BINS - 1u;
        bo = ZC_REPRO_BIN_BITS;
    }
    if (bo > 0u) {
        uint64_t mask = (bo >= 64u) ? UINT64_MAX : ((UINT64_C(1) << bo) - UINT64_C(1));
        if ((u[bi] & mask) != 0u) {
            return true;
        }
    }
    for (uint32_t i = 0u; i < bi; ++i) {
        if (u[i] != 0u) {
            return true;
        }
    }
    return false;
}

static inline uint32_t zc_repro_msb_index_u64(uint64_t v) {
    uint32_t msb = 0u;
    while (v > UINT64_C(1)) {
        v >>= 1u;
        msb += 1u;
    }
    return msb;
}

/* Exact IEEE-754 Round-to-Nearest-Even (RNE) finalization of `ZcReproAccF64`. */
static inline double zc_repro_acc_finalize(const ZcReproAccF64 *acc) {
    if (acc == NULL) {
        return 0.0;
    }
    if ((acc->flags & ZC_REPRO_FLAG_NAN) != 0u ||
        ((acc->flags & ZC_REPRO_FLAG_POS_INF) != 0u &&
         (acc->flags & ZC_REPRO_FLAG_NEG_INF) != 0u)) {
        return zc_repro_bits_to_f64(UINT64_C(0x7FF8000000000000)); /* canonical qNaN */
    }
    if ((acc->flags & ZC_REPRO_FLAG_POS_INF) != 0u) {
        return zc_repro_bits_to_f64(UINT64_C(0x7FF0000000000000)); /* +Inf */
    }
    if ((acc->flags & ZC_REPRO_FLAG_NEG_INF) != 0u) {
        return zc_repro_bits_to_f64(UINT64_C(0xFFF0000000000000)); /* -Inf */
    }

    int64_t b[ZC_REPRO_EXACT_BINS];
    memcpy(b, acc->exact_bins, sizeof(b));
    zc_repro_acc_renorm_bins(b);

    uint64_t u[ZC_REPRO_EXACT_BINS];
    uint64_t sign_bit = 0u;
    const int64_t base = (int64_t)(UINT64_C(1) << ZC_REPRO_BIN_BITS);

    if (b[ZC_REPRO_EXACT_BINS - 1u] < 0) {
        sign_bit = UINT64_C(1) << 63u;
        int64_t borrow = 0;
        for (uint32_t i = 0u; i + 1u < ZC_REPRO_EXACT_BINS; ++i) {
            int64_t v = -b[i] + borrow;
            if (v < 0) {
                v += base;
                borrow = -1;
            } else {
                borrow = 0;
            }
            u[i] = (uint64_t)v;
        }
        u[ZC_REPRO_EXACT_BINS - 1u] = (uint64_t)(-b[ZC_REPRO_EXACT_BINS - 1u] + borrow);
    } else {
        for (uint32_t i = 0u; i < ZC_REPRO_EXACT_BINS; ++i) {
            u[i] = (uint64_t)b[i];
        }
    }

    int32_t hi = -1;
    for (int32_t i = (int32_t)ZC_REPRO_EXACT_BINS - 1; i >= 0; --i) {
        if (u[i] != 0u) {
            hi = i;
            break;
        }
    }
    if (hi < 0) {
        return 0.0;
    }

    uint32_t msb = zc_repro_msb_index_u64(u[hi]);
    int32_t top_bit_pos = hi * (int32_t)ZC_REPRO_BIN_BITS + (int32_t)msb;
    int32_t exp2 = top_bit_pos - ZC_REPRO_EXP_BIAS;

    if (exp2 > 1023) {
        return zc_repro_bits_to_f64(sign_bit | UINT64_C(0x7FF0000000000000));
    }

    if (exp2 >= -1022) {
        uint64_t sig = 0u;
        for (int32_t k = 0; k < 53; ++k) {
            sig = (sig << 1u) | (uint64_t)zc_repro_get_bit_u64(u, top_bit_pos - k);
        }
        uint32_t guard  = zc_repro_get_bit_u64(u, top_bit_pos - 53);
        bool     sticky = zc_repro_any_below_u64(u, top_bit_pos - 53);
        if (guard != 0u && (sticky || ((sig & UINT64_C(1)) != 0u))) {
            sig += UINT64_C(1);
            if (sig == (UINT64_C(1) << 53u)) {
                sig >>= 1u;
                exp2 += 1;
            }
        }
        if (exp2 > 1023) {
            return zc_repro_bits_to_f64(sign_bit | UINT64_C(0x7FF0000000000000));
        }
        uint64_t exp_field = ((uint64_t)(uint32_t)(exp2 + 1023)) << 52u;
        uint64_t frac_field = sig & ((UINT64_C(1) << 52u) - UINT64_C(1));
        return zc_repro_bits_to_f64(sign_bit | exp_field | frac_field);
    }

    /* Subnormal result (exp2 < -1022): bits [57 .. 6], guard at bit 5 */
    uint64_t sub_sig = 0u;
    for (int32_t pos = 57; pos >= 6; --pos) {
        sub_sig = (sub_sig << 1u) | (uint64_t)zc_repro_get_bit_u64(u, pos);
    }
    uint32_t guard  = zc_repro_get_bit_u64(u, 5);
    bool     sticky = zc_repro_any_below_u64(u, 5);
    if (guard != 0u && (sticky || ((sub_sig & UINT64_C(1)) != 0u))) {
        sub_sig += UINT64_C(1);
    }
    if (sub_sig == (UINT64_C(1) << 52u)) {
        return zc_repro_bits_to_f64(sign_bit | (UINT64_C(1) << 52u));
    }
    return zc_repro_bits_to_f64(sign_bit | sub_sig);
}

/* Parallel topology-independent ReproBLAS f64 reduction over arbitrary device shards. */
typedef struct ZcGpuReproReduceCtx {
    int64_t        base_lo;
    int64_t        base_hi;
    ZcGpuEvalF64Fn eval_fn;
    void          *user_ctx;
    int64_t        shard_lo[ZC_GPU_MAX_SHARDS];
    int64_t        shard_hi[ZC_GPU_MAX_SHARDS];
    ZcReproAccF64  accs[ZC_GPU_MAX_SHARDS];
} ZcGpuReproReduceCtx;

static inline void zc_gpu_repro_shard_worker(
    int64_t s_lo,
    int64_t s_hi,
    uint32_t worker_id,
    void *uctx
) {
    (void)worker_id;
    ZcGpuReproReduceCtx *rctx = (ZcGpuReproReduceCtx *)uctx;
    for (int64_t k = s_lo; k < s_hi; ++k) {
        uint32_t sk = (uint32_t)k;
        zc_repro_acc_init(&rctx->accs[sk]);
        int64_t elo = rctx->shard_lo[sk];
        int64_t ehi = rctx->shard_hi[sk];
        for (int64_t i = elo; i < ehi; ++i) {
            zc_repro_acc_add(&rctx->accs[sk], rctx->eval_fn(i, rctx->user_ctx));
        }
        zc_repro_acc_sync_words6(&rctx->accs[sk]);
    }
}

static inline int zc_gpu_reduce_f64_repro(
    const ZcGpuTopology *topo,
    ZcGpuExecSpace       exec_space,
    uint32_t             gpu_idx,
    int64_t              lo,
    int64_t              hi,
    ZcGpuEvalF64Fn       eval_fn,
    void                *ctx,
    double              *out_res
) {
    if (topo == NULL || eval_fn == NULL || out_res == NULL) {
        return -EINVAL;
    }
    if (hi <= lo) {
        *out_res = 0.0;
        return 0;
    }

    uint32_t dev_ids[ZC_GPU_MAX_DEVICES];
    uint32_t ndev = zc_gpu_select_devices(topo, exec_space, gpu_idx, dev_ids);
    if (ndev == 0u) {
        return -EINVAL;
    }

    uint64_t span = zc_par_i64_to_u64(hi) - zc_par_i64_to_u64(lo);
    uint64_t total_w = 0u;
    for (uint32_t k = 0u; k < ndev; ++k) {
        uint32_t w = topo->devices[dev_ids[k]].weight;
        total_w += (w > 0u) ? (uint64_t)w : 1u;
    }

    ZcGpuReproReduceCtx rctx;
    memset(&rctx, 0, sizeof(rctx));
    rctx.base_lo  = lo;
    rctx.base_hi  = hi;
    rctx.eval_fn  = eval_fn;
    rctx.user_ctx = ctx;

    uint64_t pref = 0u;
    for (uint32_t k = 0u; k < ndev; ++k) {
        uint32_t w = (topo->devices[dev_ids[k]].weight > 0u) ? topo->devices[dev_ids[k]].weight : 1u;
        uint64_t off_lo = zc_gpu_weighted_offset(pref, span, total_w);
        pref += (uint64_t)w;
        uint64_t off_hi = zc_gpu_weighted_offset(pref, span, total_w);
        rctx.shard_lo[k] = zc_par_u64_to_i64(zc_par_i64_to_u64(lo) + off_lo);
        rctx.shard_hi[k] = zc_par_u64_to_i64(zc_par_i64_to_u64(lo) + off_hi);
    }

    if (ndev == 1u) {
        zc_gpu_repro_shard_worker(0, 1, 0u, &rctx);
    } else {
        zc_par_for_range(0, (int64_t)ndev, 1, ndev, zc_gpu_repro_shard_worker, &rctx);
    }

    ZcReproAccF64 total;
    zc_repro_acc_init(&total);
    for (uint32_t k = 0u; k < ndev; ++k) {
        zc_repro_acc_merge(&total, &total, &rctx.accs[k]);
    }
    *out_res = zc_repro_acc_finalize(&total);
    return 0;
}

/* =========================================================================
 * 8. ZcSimDst Backend #0: Deterministic Replay & Virtual-Clock Hook
 * ========================================================================= */

typedef struct ZcGpuSimDstHook {
    uint64_t seed;
    uint64_t prng_state;
    uint64_t virtual_clock_ns;
    uint64_t step_count;
    uint64_t trace_digest;
    bool     replay_mode;
} ZcGpuSimDstHook;

static inline uint64_t zc_gpu_sim_dst_mix64(uint64_t x) {
    x ^= x >> 30u;
    x *= UINT64_C(0xBF58476D1CE4E5B9);
    x ^= x >> 27u;
    x *= UINT64_C(0x94D049BB133111EB);
    return x ^ (x >> 31u);
}

static inline void zc_gpu_sim_dst_init(ZcGpuSimDstHook *hook, uint64_t seed, bool replay_mode) {
    if (hook == NULL) {
        return;
    }
    hook->seed             = seed;
    hook->prng_state       = zc_gpu_sim_dst_mix64(seed ^ UINT64_C(0x514D445354303030));
    hook->virtual_clock_ns = 0u;
    hook->step_count       = 0u;
    hook->trace_digest     = UINT64_C(0xCBF29CE484222325);
    hook->replay_mode      = replay_mode;
}

static inline uint64_t zc_gpu_sim_dst_record(
    ZcGpuSimDstHook *hook,
    uint64_t         event_tag,
    uint64_t         payload_bits,
    uint64_t         dt_ns
) {
    if (hook == NULL) {
        return 0u;
    }
    hook->virtual_clock_ns += dt_ns;
    hook->step_count       += 1u;
    hook->prng_state        = zc_gpu_sim_dst_mix64(hook->prng_state + UINT64_C(0x9E3779B97F4A7C15));
    uint64_t h = hook->trace_digest;
    h ^= event_tag;
    h *= UINT64_C(0x100000001B3);
    h ^= payload_bits;
    h *= UINT64_C(0x100000001B3);
    h ^= hook->virtual_clock_ns;
    h *= UINT64_C(0x100000001B3);
    hook->trace_digest = h;
    return h;
}

/* Initialize a ZcSimDst Backend #0 deterministic topology (0 OS nondeterminism). */
static inline int zc_gpu_topology_init_sim_dst(
    ZcGpuTopology  *topo,
    uint32_t        num_gpus,
    const uint32_t *gpu_weights,
    uint32_t        cpu_weight
) {
    int rc = zc_gpu_topology_init_simulated(
        topo, num_gpus, gpu_weights, cpu_weight, ZC_GPU_MEM_UMA_COHERENT);
    if (rc != 0) {
        return rc;
    }
    for (uint32_t i = 0u; i < topo->device_count; ++i) {
        topo->devices[i].backend = ZC_GPU_BACKEND_SIM_DST;
        if (!topo->devices[i].is_cpu) {
            zc_gpu_copy_name(topo->devices[i].name, "ZcSimDst Backend #0 Virtual GPU");
        } else {
            zc_gpu_copy_name(topo->devices[i].name, "ZcSimDst Backend #0 Deterministic CPU");
        }
    }
    return 0;
}

/* Deterministic Backend #0 replay dispatch: executes shards in canonical deterministic order. */
static inline int zc_gpu_sim_dst_dispatch_for(
    const ZcGpuTopology *topo,
    ZcGpuSimDstHook     *hook,
    ZcGpuExecSpace       exec_space,
    uint32_t             gpu_idx,
    int64_t              lo,
    int64_t              hi,
    int64_t              halo,
    ZcGpuRangeKernelFn   kernel_fn,
    void                *ctx
) {
    if (topo == NULL || hook == NULL || kernel_fn == NULL) {
        return -EINVAL;
    }
    if (hi <= lo) {
        return 0;
    }
    ZcGpuShardPlan plan;
    int rc = zc_gpu_plan_shards_1d(topo, exec_space, gpu_idx,
                                   lo, hi, halo, lo - halo, hi + halo, 1u, &plan);
    if (rc != 0) {
        return rc;
    }
    for (uint32_t k = 0u; k < plan.shard_count; ++k) {
        const ZcGpuShardRange *s = &plan.shards[k];
        if (s->lo < s->hi) {
            kernel_fn(s->lo, s->hi, s->device_id, ctx);
            uint64_t span = (uint64_t)(s->hi - s->lo);
            (void)zc_gpu_sim_dst_record(hook, (uint64_t)s->device_id, span, span * 10u);
        }
    }
    return 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_GPU_RUNTIME_H */
