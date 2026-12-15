# M1a Iteration 1 — Explorer 2 Handoff: `csrc/zclang_std_shim.c` (`F27`, `F28` csrc half, `F23`)

**Author:** Explorer 2 (`m1a_iter1_exp2_shim_selective_abi`)  
**Scope:** Forensic analysis & Worker-ready C11 implementation blueprint for **F27** (`zc_std_print_i64` stack decimal formatter + `fwrite`), **F28 csrc half** (`-DZC_STD_SELECTIVE` / `-DZC_STD_NEED_*` modular subsystem gating), and **F23** (27 new everyday stdlib C11 shim primitives across IO, ENV, FS, TIME, NET) in `csrc/zclang_std_shim.c` + minimal coordination guards in `csrc/zclang_std_shim_inline.h` + unit tests in `csrc/test_zclang_rt.c`.

---

## 1. Files, Symbols & Exact Evidence Examined

| File | Exact Lines / Facts Verified |
|---|---|
| `csrc/zclang_std_shim.c` | 4,245 lines, 136,999 bytes. Exports **114** `zc_std_*` functions (`nm --defined-only`). Current compiled object (`cc -std=c11 -O3 -I csrc -c`): `.text = 107,549 B`, `.data = 0 B`, **`.bss = 8,287,148 B` (~7.90 MiB / 8.29 MB)**. |
| `csrc/zclang_std_shim_inline.h` | 679 lines. Audited by `tests/test_runtime_engines.py:80-95` for **zero `<stdlib.h>`** and zero banned allocators. Currently unconditionally includes `"zc_vmem.h"` (L52) and `"zc_dma_uma.h"` (L53). Section 1 (L77–390) defines `zc_spinlock_t` and `zc_slot_state_t` (`#elif defined(__STDC_NO_ATOMICS__)` at L232 does NOT yet check `defined(ZC_DMA_FORCE_NO_ATOMICS)`). |
| `stdlib/std/io.zc` | 27 lines. Declares `zc_std_print_i64(label: cstr, val: i64)` and `zc_std_stdout_write(data: *u8, len: i64) -> i64`. (M2 F03 will update `data` to `const *u8`.) |
| `stdlib/std/env.zc` | 20 lines. Declares `zc_std_env_args_count() -> i32`, `zc_std_env_arg_copy(idx: i32, dst: *u8, dst_cap: i64) -> i64`. `zclang/codegen_c11.py:3998-4005` auto-emits `extern void zc_std_env_init(int argc, char **argv);` in `main()`. |
| `stdlib/std/fs.zc` | 77 lines. Currently pure-ZC wrapper over `std/mmap` (cannot write 0-byte files because `mmap_open_rw` rejects `size_bytes == 0`; `fs_file_exists` fails on 0-byte files and directories). |
| `stdlib/std/time.zc` | 27 lines. Declares `zc_std_now_ns() -> u64`. |
| `stdlib/std/net.zc` | 103 lines. Declares 9 loopback `zc_std_udp_*` externs using opaque `UdpSocket` (`void *`). (M2 F03 will update `data`/`flat_buf` to `const *u8`.) |
| All 31 `stdlib/std/*.zc` | Audited every file: 11 modules declare `zc_std_*` externs (`arena`, `cpu`, `dataplane`, `env`, `io`, `io_uring`, `mmap`, `net`, `nvme`, `time`, `uma`, `vmem` — 12 total including `cpu.zc`); 12 modules (`ai_infer`, `bridge`, `codec`, `dbsp`, `gpu`, `interconnect`, `quorum`, `ring_algebra`, `sim`, `ultra_mem`, `zcrudp`) are pure `cimport` header-only wrappers with **0 `zc_std_*` symbols**; remaining 7 (`delta_state`, `fmt`, `fs`, `json`, `sort`, `stream`, `string`, `succinct`) are pure ZC. **Notable finding:** `stdlib/std/cpu.zc:30-39` declares 10 `zc_std_cpu_*` externs not currently implemented in `csrc/zclang_std_shim.c` (only `--check-only` tested). |
| `csrc/test_zclang_rt.c` | 2,056 lines. Linked with `csrc/zclang_ffi_helpers.c` + `csrc/zclang_std_shim.c` in `CMakeLists.txt:154-170` (with `Threads::Threads`, `ws2_32` on WIN32, `-UNDEBUG` / `/UNDEBUG` on all platforms). Ideal host for new F27 + F23 C11 tests (avoids adding new CMake targets that could conflict with `--check-docs-truth` MSVC target count). |
| `scripts/zc_ci_verify.py` | `--zero-malloc-audit` (L180–214) scans `csrc/*.h`, `csrc/zclang_std_shim.c`, `csrc/zclang_ffi_helpers.c`, `native_zc/zc_native.c` for `\b(malloc|calloc|realloc|free)\s*\(` (comments/strings stripped). `--wrap-malloc-test` (L264–342) links 20 core tests with `-Wl,--wrap=malloc,...`. |
| `tests/test_runtime_engines.py` | Suite 3 (L779–975) compiles `csrc/zclang_std_shim.c` + 2 separate TUs with `-std=c11 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` across O3, UBSan, and fallback `-DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 -DZC_DMA_FORCE_NO_ATOMICS=1`, asserting **empty stderr**. |
| `zclang/driver.py` | L2350–2360 detects `uses_std_shim = any(name.startswith("zc_std_") for name in tc.extern_fns)` and compiles/caches `csrc/zclang_std_shim.c` (L1748). M3 will pass `-DZC_STD_SELECTIVE` + `-DZC_STD_NEED_*` based on the prefix table M1 documents here and at the top of `csrc/zclang_std_shim.c`. |

---

## 2. F27 Blueprint — Zero-`printf` `zc_std_print_i64` (`csrc/zclang_std_shim.c:250-252`)

### 2.1 Root-Cause & Empirical Verification
- `grep` confirms `csrc/zclang_std_shim.c:251` (`printf("%s: %" PRId64 "\n", ...)`) is the **only** `printf`/`fprintf`/`snprintf`/`sprintf`/`puts`/`fputs`/`putchar` call in `zclang_std_shim.c` and `zclang_std_shim_inline.h`.
- Controlled `wait4` (`ru_maxrss`, 5 runs each on this Linux host, stdout redirected to `/dev/null`):
  - `printf("%s: %" PRId64 "\n", "ans", 42)`: **512 KiB** (5/5 runs)
  - Stack decimal formatter + `fwrite(..., stdout)`: **384 KiB** (5/5 runs) — **exact `-128 KiB` reduction** (identical to raw `write(1, ...)` at 384 KiB, while preserving 100% ISO C11 portability and `stdout` stream ordering).
- Once line 251 is replaced, `#include <inttypes.h>` (line 52) is unused across the entire file and should be removed.

### 2.2 Exact C11 Implementation (UB-free, 0 `malloc`, 0 `.bss`, `< 400 B` stack)
```c
void zc_std_print_i64(const char *label, int64_t val) {
    const char *s = (label != NULL) ? label : "(null)";
    size_t slen = strlen(s);

    /* Worst-case suffix: ": -9223372036854775808\n" = 23 bytes. */
    char suffix[32];
    size_t pos = sizeof(suffix);
    suffix[--pos] = '\n';

    /* Avoid signed negation UB on INT64_MIN (-(INT64_MIN) is UB in C11 & UBSan). */
    uint64_t mag = (val < 0)
                       ? ((uint64_t)(-(val + INT64_C(1))) + UINT64_C(1))
                       : (uint64_t)val;
    do {
        suffix[--pos] = (char)('0' + (char)(mag % UINT64_C(10)));
        mag /= UINT64_C(10);
    } while (mag != UINT64_C(0));
    if (val < 0) {
        suffix[--pos] = '-';
    }
    suffix[--pos] = ' ';
    suffix[--pos] = ':';

    size_t suffix_len = sizeof(suffix) - pos;
    if (slen <= 256u) {
        char line[288];
        if (slen > 0u) {
            memcpy(line, s, slen);
        }
        memcpy(line + slen, suffix + pos, suffix_len);
        (void)fwrite(line, 1u, slen + suffix_len, stdout);
    } else {
        size_t off = 0u;
        while (off < slen) {
            size_t rem = slen - off;
            size_t chunk = (rem > 4096u) ? 4096u : rem;
            size_t w = fwrite(s + off, 1u, chunk, stdout);
            if (w == 0u) {
                return;
            }
            off += w;
        }
        (void)fwrite(suffix + pos, 1u, suffix_len, stdout);
    }
}
```
**Key safety checks:**
- `label == NULL` -> `"(null): <val>\n"`.
- `label == ""` -> `": <val>\n"` (`slen == 0` skips `memcpy` cleanly; no `memcpy(dst, NULL, 0)` UB).
- `val == INT64_MIN` -> `val + 1 == -INT64_MAX`, `-(val + 1) == INT64_MAX`, `+ 1u == 9223372036854775808ULL` (zero signed overflow AND zero unsigned wrap).
- `slen <= 256` -> single atomic `fwrite` call (no torn lines across threads); `slen > 256` -> 4 KiB chunked `fwrite` loop terminating on `w == 0` (no infinite loop on `EPIPE`/closed stdout).
- **Const-correctness alignment with M2 F03** (verified 0 warnings/errors under both GCC 13.3 & Clang 18.1 `-std=c11 -O3 -flto -Wall -Wextra -Werror` even when a separate TU declares `uint8_t *`):
  - Update `zc_std_stdout_write(const uint8_t *data, int64_t len)` (L93, L254)
  - Update `zc_std_udp_send_loopback(void *sock, uint16_t port, const uint8_t *data, int64_t len)` (L101, L677)
  - Update `zc_std_udp_send_batch_loopback(void *sock, uint16_t port, const uint8_t *flat_buf, ...)` (L103, L838)
- Note on `zc_std_print_str` mentioned in `PROJECT.md:95`: not in `Interface Contracts #2` or any `.zc` file today; reserve prefix `zc_std_print_*` -> `ZC_STD_NEED_IO` in the mapping table without inventing an unspecified newline convention.

---

## 3. F28 Blueprint (csrc half) — Complete Inventory, Dependency Graph & Selective Gating

### 3.1 Exact Inventory of `csrc/zclang_std_shim.c` (Lines 1–4245) & Measured `.bss`

| Line Range | Subsystem / Item | Measured `.bss` (x86-64 GCC) | Exported Symbols | Static Helpers / Pools |
|---|---|---:|---:|---|
| 9–24 | Feature-test macros (`_GNU_SOURCE` / `_DARWIN_C_SOURCE` / `_POSIX_C_SOURCE`) | 0 B | 0 | Always active before all `#include`s |
| 26–50 | C11 engine headers (`zc_syscall_batch.h`, `zc_boot_arena.h`, `zc_vmem.h`, `zc_nvme_ring.h`, `zc_dma_uma.h`, `zc_io_uring.h`, `zc_dataplane.h`) | 0 B | 0 | **Must be gated per subsystem!** |
| 52–83 | Std C + POSIX / Win32 headers + `zc_os_sock_t` | 0 B | 0 | Gate OS/socket headers per subsystem |
| 85–86 | `#define ZC_SHIM_IMPL_TU 1` + `#include "zclang_std_shim_inline.h"` | 0 B | 0 | Gate internal sections of `zclang_std_shim_inline.h` when `ZC_SHIM_IMPL_TU` is set |
| 91–222 | Forward prototypes (114 functions) | 0 B | — | Gate each block with its `ZC_SHIM_WANT_*` macro |
| 224–236 | `static zc_std_copy_cpath` | 0 B | 0 | Generalize to `zc_std_copy_cstr` (see §3.3 Dep #4) |
| 238–244 | **TIME**: `zc_std_now_ns` (+ F23 `sleep_ns`, `wall_clock_ns`) | **0 B** (12 B Win32) | 1 (+2) | Calls `zc_std_now_ns_inline()` |
| 246–274 | **IO**: `zc_std_print_i64`, `zc_std_stdout_write` (+ F23 `stderr_write`, `stdin_read`, `stdin_read_line`) | **0 B** | 2 (+3) | None |
| 275–312 | **ENV**: `zc_std_env_init`, `args_count`, `arg_copy` (+ F23 `env_get`, `cwd`, `exit`) | **16 B** | 3 (+3) | `g_zc_env_argc` (4 B), `g_zc_env_argv` (8 B + 4 B pad) |
| (new) | **FS**: F23 `fs_{write_file_bytes,append_file_bytes,remove,rename,mkdir,exists}`, `file_{open,read,write,close}` | **~1,540 B** | 0 (+10) | `g_zc_file_pool[64]` + `g_zc_file_lock` |
| 314–1065 | **NET**: 9 loopback `zc_std_udp_*` (+ F23 3 `udp_*_ipv4` + 6 `tcp_*`) | **818,724 B** (+~3 KiB F23) | 9 (+9) | `g_zc_udp_pool[256]` (6,144 B), `g_zc_udp_lock` (4 B), `g_zc_io_ring_pool[8]` (**812,544 B**), `g_zc_io_ring_locks[8]` (32 B), `g_zc_wsa_ready` (Win32), + F23 `g_zc_sock_pool[128]` (~3 KiB) & `g_zc_sock_lock` (4 B) |
| 1067–1293 | **ARENA**: 9 `zc_std_arena_*` | **3,588 B** | 9 | `g_zc_arena_pool[64]` (3,584 B), `g_zc_arena_lock` (4 B) |
| 1295–1817 | **URING**: 8 `zc_std_uring_*` | **7,299,076 B** | 8 | `g_zc_uring_pool[64]` (**7,299,072 B** = 6.96 MiB), `g_zc_uring_pool_lock` (4 B) |
| 1819–2062, 2337–2369 | **DATAPLANE**: 8 `zc_std_umem_*`, `zc_std_af_xdp_probe_errno`, `zc_std_pin_core` | **16,388 B** | 10 | `g_zc_umem_pool[64]` (16,384 B), `g_zc_umem_pool_lock` (4 B) (0 B if `HAVE_DATAPLANE_HEADER == 0`) |
| 2064–2335, 2370–2393 | **MMAP**: 8 `zc_std_mmap_*` | **3,076 B** | 8 | `g_zc_mmap_pool[64]` (3,072 B), `g_zc_mmap_pool_lock` (4 B) (0 B if `HAVE_DATAPLANE_HEADER == 0`) |
| 2395–3197 | **VMEM**: 9 `vvec`, 9 `tape`, 7 `smap`, 5 `csr` | **36,880 B** | 30 | `g_zc_vvec_pool[64]` (5,632 B, **extern**), `g_zc_tape_pool[64]` (15,360 B), `g_zc_smap_pool[64]` (12,288 B), `g_zc_csr_pool[64]` (15,872 B), 4 spinlocks (16 B) *(note: F29 will shrink `ZcSwissMap` & may export `g_zc_smap_pool`)* |
| 3199–3697 | **NVME**: 11 `zc_std_nvme_*` | **55,812 B** | 11 | `g_zc_nvme_pool[32]` (55,808 B), `g_zc_nvme_pool_lock` (4 B) |
| 3699–4245 | **UMA**: 13 `uma`, 5 `tbuf`, 5 `seqlock` | **40,972 B** | 23 | `g_zc_uma_pool[32]` (10,240 B), `g_zc_tbuf_pool[32]` (18,432 B, **extern**), `g_zc_seqlock_pool[32]` (12,288 B, **extern**), 3 spinlocks (12 B) |
| **TOTAL** | Default (no `ZC_STD_SELECTIVE`) | **~8.29 MB** | **114 existing + 27 F23 = 141** | **With `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO`: `0 B` `.bss`, `0 B` `.data`!** |

### 3.2 Canonical Composite Gate Macros (`ZC_SHIM_WANT_*`)
Place immediately after the OS feature-test macros (line 25 of `csrc/zclang_std_shim.c`), BEFORE any `#include`:
```c
#if !defined(ZC_STD_SELECTIVE)
#  define ZC_SHIM_WANT_IO        1
#  define ZC_SHIM_WANT_ENV       1
#  define ZC_SHIM_WANT_FS        1
#  define ZC_SHIM_WANT_TIME      1
#  define ZC_SHIM_WANT_NET       1
#  define ZC_SHIM_WANT_MMAP      1
#  define ZC_SHIM_WANT_ARENA     1
#  define ZC_SHIM_WANT_VMEM      1
#  define ZC_SHIM_WANT_URING     1
#  define ZC_SHIM_WANT_NVME      1
#  define ZC_SHIM_WANT_UMA       1
#  define ZC_SHIM_WANT_DATAPLANE 1
#else
#  if defined(ZC_STD_NEED_IO)
#    define ZC_SHIM_WANT_IO 1
#  else
#    define ZC_SHIM_WANT_IO 0
#  endif
#  if defined(ZC_STD_NEED_ENV)
#    define ZC_SHIM_WANT_ENV 1
#  else
#    define ZC_SHIM_WANT_ENV 0
#  endif
#  if defined(ZC_STD_NEED_FS)
#    define ZC_SHIM_WANT_FS 1
#  else
#    define ZC_SHIM_WANT_FS 0
#  endif
#  if defined(ZC_STD_NEED_TIME)
#    define ZC_SHIM_WANT_TIME 1
#  else
#    define ZC_SHIM_WANT_TIME 0
#  endif
#  if defined(ZC_STD_NEED_URING)
#    define ZC_SHIM_WANT_URING 1
#  else
#    define ZC_SHIM_WANT_URING 0
#  endif
   /* Cross-dependency #1: URING calls zc_udp_acquire_fd/release_fd & zc_last_net_err */
#  if defined(ZC_STD_NEED_NET) || ZC_SHIM_WANT_URING
#    define ZC_SHIM_WANT_NET 1
#  else
#    define ZC_SHIM_WANT_NET 0
#  endif
#  if defined(ZC_STD_NEED_MMAP)
#    define ZC_SHIM_WANT_MMAP 1
#  else
#    define ZC_SHIM_WANT_MMAP 0
#  endif
#  if defined(ZC_STD_NEED_ARENA)
#    define ZC_SHIM_WANT_ARENA 1
#  else
#    define ZC_SHIM_WANT_ARENA 0
#  endif
#  if defined(ZC_STD_NEED_VMEM)
#    define ZC_SHIM_WANT_VMEM 1
#  else
#    define ZC_SHIM_WANT_VMEM 0
#  endif
#  if defined(ZC_STD_NEED_NVME)
#    define ZC_SHIM_WANT_NVME 1
#  else
#    define ZC_SHIM_WANT_NVME 0
#  endif
#  if defined(ZC_STD_NEED_UMA)
#    define ZC_SHIM_WANT_UMA 1
#  else
#    define ZC_SHIM_WANT_UMA 0
#  endif
#  if defined(ZC_STD_NEED_DATAPLANE)
#    define ZC_SHIM_WANT_DATAPLANE 1
#  else
#    define ZC_SHIM_WANT_DATAPLANE 0
#  endif
#endif

/* Derived helper-level gates (prevents ALL -Wunused-function / -Wunused-variable errors) */
#define ZC_SHIM_WANT_CORE_PRIMS \
    (ZC_SHIM_WANT_FS || ZC_SHIM_WANT_NET || ZC_SHIM_WANT_ARENA || ZC_SHIM_WANT_URING || \
     ZC_SHIM_WANT_VMEM || ZC_SHIM_WANT_NVME || ZC_SHIM_WANT_UMA || \
     (ZC_SHIM_WANT_DATAPLANE && ZC_SHIM_HAVE_DATAPLANE_HEADER) || \
     (ZC_SHIM_WANT_MMAP && ZC_SHIM_HAVE_DATAPLANE_HEADER))

#define ZC_SHIM_WANT_CSTR_HELPER \
    (ZC_SHIM_WANT_ENV || ZC_SHIM_WANT_FS || ZC_SHIM_WANT_NVME || \
     (ZC_SHIM_WANT_MMAP && ZC_SHIM_HAVE_DATAPLANE_HEADER))
```
*(Important: compute `ZC_SHIM_HAVE_URING_HEADER` and `ZC_SHIM_HAVE_DATAPLANE_HEADER` BEFORE `ZC_SHIM_WANT_CORE_PRIMS` and `ZC_SHIM_WANT_CSTR_HELPER`!)*

### 3.3 All 8 Cross-Subsystem Dependencies & Pitfalls Identified

1. **`URING` → `NET` (L1532, L1686, L1596, L1731)**: `zc_std_uring_send_batch_loopback` and `zc_std_uring_recv_batch` call `zc_udp_acquire_fd()`, `zc_udp_release_fd()`, and `zc_last_net_err()`. Also when `ZC_SHIM_HAVE_URING_HEADER == 0`, `ZcStdUringSlot` embeds `ZcIoBatchRing` from `zc_syscall_batch.h`. **Fix:** `ZC_STD_NEED_URING` automatically sets `ZC_SHIM_WANT_NET = 1`.
2. **`NET` → monotonic clock (L766, L779 + new `zc_std_tcp_accept` timeout)**: Currently `zc_std_udp_recv` calls `zc_std_now_ns()`, which would fail to compile if `ZC_STD_NEED_NET` is set without `ZC_STD_NEED_TIME`! **Fix:** Call `zc_std_now_ns_inline()` instead of `zc_std_now_ns()` inside `zc_std_udp_recv` and `zc_std_tcp_accept`, and enable `zc_std_now_ns_inline()` in `zclang_std_shim_inline.h` whenever `!defined(ZC_SHIM_IMPL_TU) || ZC_SHIM_WANT_TIME || ZC_SHIM_WANT_NET`.
3. **`MMAP` vs `DATAPLANE` header split (L1827–2393)**: Currently both `umem`/`af_xdp`/`pin_core` AND `mmap` live inside one `#if ZC_SHIM_HAVE_DATAPLANE_HEADER ... #else ... #endif` block because `ZcMappedFile` is defined in `zc_dataplane.h`. **Fix:** Include `"zc_dataplane.h"` when `ZC_SHIM_HAVE_DATAPLANE_HEADER && (ZC_SHIM_WANT_DATAPLANE || ZC_SHIM_WANT_MMAP)`, and split lines 1827–2393 into two independent blocks: `#if ZC_SHIM_WANT_DATAPLANE` (with its own `#if ZC_SHIM_HAVE_DATAPLANE_HEADER ... #else ... #endif`) and `#if ZC_SHIM_WANT_MMAP` (with its own `#if ZC_SHIM_HAVE_DATAPLANE_HEADER ... #else ... #endif`).
   - **Windows trap**: When `ZC_SHIM_WANT_DATAPLANE && !ZC_SHIM_HAVE_DATAPLANE_HEADER` on `_WIN32`, `zc_std_pin_core` (L2361–2365) uses `DWORD_PTR` and `SetThreadAffinityMask` -> must include `<windows.h>` on `_WIN32`!
4. **`zc_std_copy_cpath` / `zc_std_copy_cstr` under `ZC_SHIM_HAVE_DATAPLANE_HEADER == 0`**: If compiled with `-DZC_STD_SELECTIVE -DZC_STD_NEED_MMAP -DZC_SHIM_HAVE_DATAPLANE_HEADER=0`, the `mmap` stubs do NOT call `zc_std_copy_cstr`! Guarding it with `ZC_SHIM_WANT_CSTR_HELPER` (which checks `ZC_SHIM_WANT_MMAP && ZC_SHIM_HAVE_DATAPLANE_HEADER`) guarantees **0 `-Werror=unused-function` warnings**.
5. **ISO C11 §6.9 empty translation unit trap (`-Wpedantic -Werror`)**: When compiled with `-DZC_STD_SELECTIVE` alone OR with only a header-only/reserved flag (e.g. `-DZC_STD_NEED_GPU`, `-DZC_STD_NEED_BRIDGE`, `-DZC_STD_NEED_CORE`), an empty `.c` file fails `-Wpedantic -Werror`. **Fix:** Emit `typedef int zc_std_shim_iso_c_nonempty_tu_t;` at the bottom of `csrc/zclang_std_shim.c` (0 B `.text`/`.data`/`.bss`, 0 exported symbols).
6. **Windows `_WIN32` `<winsock2.h>` include-order trap**: On MSVC/MinGW, `<winsock2.h>` MUST be included before `<windows.h>` (or `WIN32_LEAN_AND_MEAN` must precede `<windows.h>`). **Fix:** On `_WIN32`, define `WIN32_LEAN_AND_MEAN` unconditionally at top of file, and if `ZC_SHIM_WANT_NET`, include `<winsock2.h>` and `<ws2tcpip.h>` BEFORE all `zc_*.h` headers and `<windows.h>`.
7. **`zclang_std_shim_inline.h` selective header gating + Win32 QPF decoupling + `ZC_DMA_FORCE_NO_ATOMICS`**:
   - When `!defined(ZC_SHIM_IMPL_TU)` (all external callers including `tests/test_runtime_engines.py`): keep 100% unchanged behavior (includes `zc_vmem.h`, `zc_dma_uma.h`, exports all `extern` pools & `*_inline` functions, strictly zero `<stdlib.h>`).
   - When `defined(ZC_SHIM_IMPL_TU)` (inside `csrc/zclang_std_shim.c`):
     - Include `"zc_vmem.h"` & `ZcStdVvecSlot` / `g_zc_vvec_pool` / `zc_std_vvec_*_inline` (and F29's `ZcStdSmapSlot` / `g_zc_smap_pool` / `zc_std_smap_*_inline`) ONLY when `ZC_SHIM_WANT_VMEM`.
     - Include `"zc_dma_uma.h"` & `ZcStdTbufSlot` / `ZcStdSeqLockSlot` / `g_zc_tbuf_pool` / `g_zc_seqlock_pool` / `zc_std_{tbuf,seqlock}_*_inline` ONLY when `ZC_SHIM_WANT_UMA`.
     - Include `zc_std_now_ns_inline()` ONLY when `ZC_SHIM_WANT_TIME || ZC_SHIM_WANT_NET`. On `_WIN32`, replace `zc_dma_atomic_u64_t` in `zc_std_now_ns_inline()` with native Win32 3-state `static volatile LONG hz_state = 0L; static uint64_t cached_hz = 0u;` using `InterlockedCompareExchange` / `InterlockedExchange` (works on 32/64-bit MSVC & MinGW without needing `zc_dma_uma.h`!).
     - Only include `zclang_std_shim_inline.h` from `zclang_std_shim.c` when `ZC_SHIM_WANT_CORE_PRIMS || ZC_SHIM_WANT_TIME || ZC_SHIM_WANT_VMEM || ZC_SHIM_WANT_UMA`. Thus `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` parses **zero** `zc_*.h` runtime headers!
     - At `csrc/zclang_std_shim_inline.h:232`, change `#elif defined(__STDC_NO_ATOMICS__)` to `#elif defined(__STDC_NO_ATOMICS__) || defined(ZC_DMA_FORCE_NO_ATOMICS)` so fallback dry-compile tests genuinely exercise the non-`<stdatomic.h>` `zc_spinlock_t`/`zc_slot_state_t` branch too.
8. **Coordination note with Explorer 3 (F29 — `ZcSwissMap` single-region merge)**:
   - Look at `csrc/zclang_std_shim.c:2830-2832`: `zc_std_smap_is_valid` currently checks `map.ctrl.base != NULL && map.slots.base != NULL`.
   - When F29 merges `ZcSwissMap`'s `ctrl` + `slots` into a single `ZcVmemRegion` and moves `ZcStdSmapSlot` / `g_zc_smap_pool` to `extern` linkage in `zclang_std_shim_inline.h`, keep both inside the `ZC_SHIM_WANT_VMEM` guard in both files and update `zc_std_smap_is_valid` to match F29's new `ZcSwissMap` field!

### 3.4 Per-Subsystem `#include` Matrix in `csrc/zclang_std_shim.c`
- **Always (minimal ISO C11):** `<limits.h>`, `<stdbool.h>`, `<stddef.h>`, `<stdint.h>`, `<string.h>`
- **`ZC_SHIM_WANT_NET`:** (Win32: `<winsock2.h>`, `<ws2tcpip.h>`, `<windows.h>` BEFORE `zc_*.h`) + `"zc_syscall_batch.h"` + (POSIX: `<arpa/inet.h>`, `<errno.h>`, `<fcntl.h>`, `<netinet/in.h>`, `<poll.h>`, `<sched.h>`, `<sys/socket.h>`, `<sys/time.h>`, `<sys/types.h>`, `<time.h>`, `<unistd.h>`)
- **`ZC_SHIM_WANT_ARENA`:** `"zc_boot_arena.h"`
- **`ZC_SHIM_WANT_VMEM`:** `"zc_vmem.h"`
- **`ZC_SHIM_WANT_NVME`:** `"zc_nvme_ring.h"`
- **`ZC_SHIM_WANT_UMA`:** `"zc_dma_uma.h"`
- **`ZC_SHIM_WANT_URING && ZC_SHIM_HAVE_URING_HEADER`:** `"zc_io_uring.h"`
- **`(ZC_SHIM_WANT_DATAPLANE || ZC_SHIM_WANT_MMAP) && ZC_SHIM_HAVE_DATAPLANE_HEADER`:** `"zc_dataplane.h"`
- **`ZC_SHIM_WANT_DATAPLANE && !ZC_SHIM_HAVE_DATAPLANE_HEADER` (Win32):** `<windows.h>`
- **`ZC_SHIM_WANT_IO`:** `<stdio.h>` + (Win32: `<errno.h>`, `<io.h>` | POSIX: `<errno.h>`, `<unistd.h>`)
- **`ZC_SHIM_WANT_ENV`:** `<stdio.h>`, `<stdlib.h>` + (Win32: `<windows.h>` | POSIX: `<errno.h>`, `<unistd.h>`)
- **`ZC_SHIM_WANT_FS`:** `<errno.h>`, `<stdio.h>` + (Win32: `<direct.h>`, `<fcntl.h>`, `<io.h>`, `<sys/stat.h>`, `<windows.h>` | POSIX: `<fcntl.h>`, `<sys/stat.h>`, `<sys/types.h>`, `<unistd.h>`)
- **`ZC_SHIM_WANT_TIME`:** (Win32: `<windows.h>` | POSIX: `<errno.h>`, `<time.h>`)

### 3.5 Canonical Top-of-File Mapping Table for M3 (`zclang/driver.py`)
Place this exact documentation table in the header comment of `csrc/zclang_std_shim.c`:

```text
/* =========================================================================
 * Selective Compilation Contract (`-DZC_STD_SELECTIVE` + `-DZC_STD_NEED_*`)
 *
 * Default (no `-DZC_STD_SELECTIVE`): compiles ALL subsystems identically.
 * Selective (`-DZC_STD_SELECTIVE`):  compiles ONLY requested subsystems.
 *
 * Exact `zc_std_<prefix>*` -> `ZC_STD_NEED_<SUBSYS>` mapping for `driver.py`:
 *   zc_std_print_*, zc_std_stdout_*,
 *   zc_std_stderr_*, zc_std_stdin_*       -> ZC_STD_NEED_IO        (0 B .bss)
 *   zc_std_env_*, zc_std_cwd, zc_std_exit -> ZC_STD_NEED_ENV       (16 B .bss)
 *   zc_std_fs_*, zc_std_file_*            -> ZC_STD_NEED_FS        (~1.5 KiB .bss)
 *   zc_std_now_*, zc_std_sleep_*,
 *   zc_std_wall_clock_*, zc_std_time_*    -> ZC_STD_NEED_TIME      (0 B POSIX .bss)
 *   zc_std_udp_*, zc_std_tcp_*,
 *   zc_std_net_*                          -> ZC_STD_NEED_NET       (~822 KiB .bss)
 *   zc_std_mmap_*                         -> ZC_STD_NEED_MMAP      (3 KiB .bss)
 *   zc_std_arena_*                        -> ZC_STD_NEED_ARENA     (3.5 KiB .bss)
 *   zc_std_vvec_*, zc_std_tape_*,
 *   zc_std_smap_*, zc_std_csr_*           -> ZC_STD_NEED_VMEM      (~37 KiB .bss)
 *   zc_std_uring_*                        -> ZC_STD_NEED_URING     (~7.8 MiB .bss; implies NET)
 *   zc_std_nvme_*                         -> ZC_STD_NEED_NVME      (54.5 KiB .bss)
 *   zc_std_uma_*, zc_std_tbuf_*,
 *   zc_std_seqlock_*                      -> ZC_STD_NEED_UMA       (40 KiB .bss)
 *   zc_std_umem_*, zc_std_af_xdp_*,
 *   zc_std_pin_core                       -> ZC_STD_NEED_DATAPLANE (16 KiB .bss)
 *
 * Header-only / reserved macros accepted cleanly as 0-byte no-ops under
 * `-DZC_STD_SELECTIVE` (backed by `cimport` headers in `stdlib/std/*.zc`):
 *   ZC_STD_NEED_GPU, ZC_STD_NEED_BRIDGE, ZC_STD_NEED_DBSP, ZC_STD_NEED_CLDMS,
 *   ZC_STD_NEED_AI, ZC_STD_NEED_ULTRA, ZC_STD_NEED_SIM, ZC_STD_NEED_ZCRUDP,
 *   ZC_STD_NEED_QUORUM, ZC_STD_NEED_INTERCONNECT, ZC_STD_NEED_CPU,
 *   ZC_STD_NEED_CODEC, ZC_STD_NEED_CORE.
 * ========================================================================= */
```
*(Honest note on `ZC_STD_NEED_CPU`: `stdlib/std/cpu.zc` declares 10 `zc_std_cpu_*` symbols, none of which exist in `csrc/zclang_std_shim.c` today; they are outside F23's 28-function contract and `zc_numa_pool.h` is not yet wired into `test_zclang_rt` on Windows. `ZC_STD_NEED_CPU` is cleanly accepted as a reserved no-op.)*

---

## 4. F23 Blueprint — All 27 New Everyday Stdlib C11 Shim Primitives (plus F27 = 28)

All functions obey: **zero `malloc`**, **fixed-width C11 ABI types**, **`const`-correct read pointers**, **strict-aliasing safe**, **`< 64 KiB` stack frames**, **negative POSIX-like error codes**, **0 warnings under GCC/Clang `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` + MSVC `/W4 /UNDEBUG` + UBSan**, and **compatible with `-DZC_DMA_FORCE_NO_ATOMICS=1`**.

### 4.1 Shared Cross-Platform Helper Conventions
- **Max single OS read/write chunk:** `#define ZC_STD_IO_MAX_CHUNK ((size_t)0x7ffff000u)` (avoids macOS/XNU `EINVAL` when `read`/`write` count exceeds `INT_MAX` AND fits Win32 `_read`/`_write` `unsigned int` and `send`/`recv` `int`!).
- **Path / env-name copy helper (`ZC_STD_PATH_MAX = 4096u`):**
  ```c
  static int32_t zc_std_copy_cstr(const uint8_t *src, int64_t len, char *out_buf, size_t out_cap) {
      if (src == NULL || out_buf == NULL || len <= 0 || out_cap < 2u ||
          (uint64_t)len >= (uint64_t)out_cap) {
          return -22; /* -EINVAL */
      }
      for (int64_t i = 0; i < len; ++i) {
          if (src[i] == 0u) {
              return -22; /* -EINVAL: reject embedded NUL */
          }
          out_buf[i] = (char)src[i];
      }
      out_buf[len] = '\0';
      return 0;
  }
  ```
- **Generational `int64_t` handle encoding (used by BOTH `FS` file table and `NET` IPv4 socket table):**
  - `handle = (int64_t)(((uint64_t)gen << 16u) | (uint64_t)slot_idx);` with `gen` cycling in `1u .. 0x7FFFFFFFu` (never 0, always `handle >= 0`, upper 16 bits always 0).
  - Decode rejects `handle < 0`, `(u >> 48u) != 0u`, `gen == 0u`, `idx >= MAX_SLOTS`, `!slot->in_use`, `slot->closing`, or `slot->gen != gen` with `-9` (`-EBADF`).
  - Eliminates **all** ABA / stale-handle reuse bugs across close + reopen!
  - Protected by `zc_spinlock_t` (from `zclang_std_shim_inline.h` Section 1) + per-slot `refcnt` + `closing` flag so concurrent close never closes an OS fd while another thread is mid-syscall.

### 4.2 I/O (`ZC_STD_NEED_IO` — 0 B `.bss`)

| Signature | Exact Behavior & Edge Cases |
|---|---|
| `void zc_std_print_i64(const char *label, int64_t val)` | See §2.2 (F27). |
| `int64_t zc_std_stdout_write(const uint8_t *data, int64_t len)` | Existing behavior with `const uint8_t *data` + `(uint64_t)len > (uint64_t)SIZE_MAX` check. `len == 0` -> `0` (even if `data == NULL`). |
| `int64_t zc_std_stderr_write(const uint8_t *buf, int64_t len)` | Exact mirror of `zc_std_stdout_write` writing to `stderr` + `fflush(stderr)`. `len < 0` or `len > SIZE_MAX` or `(len > 0 && buf == NULL)` -> `-22`; `len == 0` -> `0`; short write or flush fail -> `-5` (`-EIO`); success -> `len`. |
| `int64_t zc_std_stdin_read(uint8_t *buf, int64_t cap)` | **Direct unbuffered fd 0** (`read(STDIN_FILENO, ...)` on POSIX with `EINTR` retry; `_read(0, ...)` on `_WIN32`), clamped to `ZC_STD_IO_MAX_CHUNK`. Why direct fd 0 instead of `fread(stdin)`? (1) `fread` blocks until full `cap` bytes or EOF on pipes/TTYs instead of returning a single chunk; (2) glibc `fread`/`fgetc` calls `malloc(4096)` for `stdin`'s buffer! Validation: `cap < 0` or `(cap > 0 && buf == NULL)` -> `-22`; `cap == 0` -> `0`. Returns `0` on EOF, `> 0` bytes read, `< 0` (`-errno` or `-5`) on error. |
| `int64_t zc_std_stdin_read_line(uint8_t *buf, int64_t cap)` | **Direct unbuffered byte-by-byte fd 0 read (`read(STDIN_FILENO, &ch, 1)` / `_read(0, &ch, 1)`)**: **0 `malloc`**, **0 `.bss`**, **0 over-read** (safe to interleave with `zc_std_stdin_read`!). **Documented newline contract (PRESERVE `\n`)**: preserves `'\n'` (and preceding `'\r'` if present) so an empty line `"\n"` returns `1` (`> 0`) and is NEVER ambiguous with immediate EOF (`0`)! Loop while `n < cap`: read 1 byte (`EINTR` retry). On EOF (`r == 0`): return `n` (`0` on immediate EOF, `> 0` for trailing line without `\n`). On error (`r < 0`): return `(e > 0 && e != 2) ? -e : -5` (never collides with `-2` buffer-full). Append `buf[n++] = ch`; if `ch == '\n'` return `n`. If loop finishes with `n == cap` without seeing `'\n'`, return **`-2`** (buffer full; `buf[0..cap]` holds the prefix read). Validation: `cap <= 0 || buf == NULL` -> `-22` (`-EINVAL`). |

### 4.3 Env (`ZC_STD_NEED_ENV` — 16 B `.bss`)

| Signature | Exact Behavior & Edge Cases |
|---|---|
| `void zc_std_env_init(int argc, char **argv)` | Unchanged (L282–290). |
| `int32_t zc_std_env_args_count(void)` | Unchanged (L292–294). |
| `int64_t zc_std_env_arg_copy(int32_t idx, uint8_t *dst, int64_t dst_cap)` | Unchanged (L296–312). |
| `int64_t zc_std_env_get(const uint8_t *name, int64_t name_len, uint8_t *out, int64_t out_cap)` | Copy `name` via `zc_std_copy_cstr(name, name_len, name_buf, 1024u)` -> reject `name_len <= 0`, `>= 1024`, embedded NUL, **and `'='`** (`-22`). Also reject `out_cap < 0 || (out_cap > 0 && out == NULL)` (`-22`). **POSIX:** `const char *v = getenv(name_buf);` `v == NULL` -> `-1`; `n = strlen(v)`; `n > (uint64_t)out_cap` -> `-2`; `if (n > 0) memcpy(out, v, n);` return `(int64_t)n`. **Win32 (avoids MSVC C4996 on `getenv` & handles exact-fit ZC slice with no NUL room!):** `SetLastError(0); DWORD need = GetEnvironmentVariableA(name_buf, NULL, 0u);` if `need == 0`: `GetLastError() == ERROR_ENVVAR_NOT_FOUND ? -1 : (GetLastError() == 0 ? 0 : -5)`. Else `vlen = need - 1u`; if `vlen > (uint64_t)out_cap` return `-2`; if `vlen == 0` return `0`; if `(uint64_t)out_cap >= need` call `GetEnvironmentVariableA(name_buf, (LPSTR)out, need)`; else (`out_cap == vlen`) read into stack `char tmp[32768]` (in a `noinline`/separate helper so normal path uses tiny stack; covers full Win32 32,767-char limit & `< 64 KiB` stack budget) and `memcpy(out, tmp, vlen)`. |
| `int64_t zc_std_cwd(uint8_t *out, int64_t out_cap)` | Reject `out_cap < 0 || (out_cap > 0 && out == NULL)` (`-22`). Read into stack `char tmp[ZC_STD_PATH_MAX]` (4 KiB, **never** `getcwd(NULL, 0)` which calls `malloc`!). **POSIX:** `getcwd(tmp, sizeof(tmp))` (`NULL` -> `-errno`). **Win32:** `GetCurrentDirectoryA((DWORD)sizeof(tmp), tmp)` (`0` -> `-5`, `>= sizeof(tmp)` -> `-34`). Copy `n` bytes to `out` (exact-fit `out_cap == n` succeeds without needing a NUL byte; `n > out_cap` -> `-34` `-ERANGE`). Return `(int64_t)n`. |
| `void zc_std_exit(int32_t code)` | `(void)fflush(stdout); (void)fflush(stderr); exit((int)code);` (ISO C11 `<stdlib.h>`, 0 `malloc`, flushes buffered output cleanly on all OSes). |

### 4.4 Filesystem (`ZC_STD_NEED_FS` — ~1.5 KiB `.bss`)

Static table (`ZC_STD_MAX_OPEN_FILES = 64u`):
```c
#ifndef ZC_STD_MAX_OPEN_FILES
#define ZC_STD_MAX_OPEN_FILES 64u
#endif
typedef struct {
    uint8_t  in_use;
    uint8_t  closing;
    uint32_t gen;
    uint32_t refcnt;
    int      fd;
} ZcStdFileSlot;
static ZcStdFileSlot g_zc_file_pool[ZC_STD_MAX_OPEN_FILES];
static zc_spinlock_t g_zc_file_lock = ZC_SPINLOCK_INIT;
```
Shared static helpers (inside `#if ZC_SHIM_WANT_FS`):
- `zc_last_fs_err(void)`: `(errno > 0) ? -errno : -5`.
- `zc_fs_open_raw(const char *path_buf, int mode)`:
  - `mode == 0`: POSIX `O_RDONLY | ZC_O_CLOEXEC` / Win32 `_O_RDONLY | _O_BINARY`
  - `mode == 1`: POSIX `O_WRONLY | O_CREAT | O_TRUNC | ZC_O_CLOEXEC` (`0644`) / Win32 `_O_WRONLY | _O_CREAT | _O_TRUNC | _O_BINARY` (`_S_IREAD | _S_IWRITE`)
  - `mode == 2`: POSIX `O_WRONLY | O_CREAT | O_APPEND | ZC_O_CLOEXEC` (`0644`) / Win32 `_O_WRONLY | _O_CREAT | _O_APPEND | _O_BINARY` (`_S_IREAD | _S_IWRITE`)
  - `mode == 3`: POSIX `O_RDWR | O_CREAT | ZC_O_CLOEXEC` (`0644`) / Win32 `_O_RDWR | _O_CREAT | _O_BINARY` (`_S_IREAD | _S_IWRITE`)
  - Retry POSIX `open()` on `EINTR`.
- `zc_fs_write_all_fd(int fd, const uint8_t *data, int64_t len)`: loop writing chunks up to `ZC_STD_IO_MAX_CHUNK` (`write` with `EINTR` retry on POSIX / `_write` on Win32); return `len` on full write, `-5` (`-EIO`) if `w == 0`, or `-errno` on `< 0`.
- `zc_fs_close_raw(int fd)`: POSIX `close(fd)` (note: on Linux do NOT retry `close` on `EINTR` as fd is already released) / Win32 `_close(fd)`.

| Signature | Exact Behavior & Edge Cases |
|---|---|
| `int64_t zc_std_fs_write_file_bytes(const uint8_t *path, int64_t path_len, const uint8_t *data, int64_t data_len)` | Validate path via `zc_std_copy_cstr(..., ZC_STD_PATH_MAX)`. Reject `data_len < 0 || (data_len > 0 && data == NULL)` (`-22`). **Supports `data_len == 0` (even when `data == NULL`)**: opens with `mode = 1` (creates/truncates to 0 bytes), writes if `data_len > 0`, closes fd, returns `data_len` (`0` for empty file) or `< 0`. |
| `int64_t zc_std_fs_append_file_bytes(const uint8_t *path, int64_t path_len, const uint8_t *data, int64_t data_len)` | Same as above with `mode = 2` (`O_APPEND`). `data_len == 0` creates if absent, preserves existing contents, returns `0`. |
| `int32_t zc_std_fs_remove(const uint8_t *path, int64_t path_len)` | Validate path. POSIX: `remove(path_buf)`. Win32: `remove(path_buf)`; if fails with `EACCES`, fallback `_rmdir(path_buf)` so empty dirs also work identically to POSIX `remove()`! Returns `0` or `-errno`. |
| `int32_t zc_std_fs_rename(const uint8_t *old_p, int64_t old_len, const uint8_t *new_p, int64_t new_len)` | Validate both paths (`old_buf[4096]`, `new_buf[4096]` = 8 KiB stack < 64 KiB). POSIX: `rename(old_buf, new_buf)`. Win32: `MoveFileExA(old_buf, new_buf, MOVEFILE_REPLACE_EXISTING)` (matches POSIX overwrite semantics; maps `GetLastError()` -> `-2`/`-13`/`-17`/`-5`). Returns `0` or `< 0`. |
| `int32_t zc_std_fs_mkdir(const uint8_t *path, int64_t path_len)` | Validate path. POSIX: `mkdir(path_buf, 0755)`. Win32: `_mkdir(path_buf)`. Returns `0` or `-errno` (`-17` `-EEXIST` if exists). |
| `int32_t zc_std_fs_exists(const uint8_t *path, int64_t path_len)` | Validate path (`-22` if invalid/empty/embedded NUL). POSIX: `stat(path_buf, &st) == 0 ? 1 : ((errno == ENOENT || errno == ENOTDIR) ? 0 : zc_last_fs_err())`. Win32: `GetFileAttributesA(path_buf) != INVALID_FILE_ATTRIBUTES ? 1 : ((err == ERROR_FILE_NOT_FOUND || err == ERROR_PATH_NOT_FOUND || err == ERROR_INVALID_NAME) ? 0 : -5)`. Works on 0-byte files and directories! |
| `int64_t zc_std_file_open(const uint8_t *path, int64_t path_len, int32_t mode)` | Reject `mode < 0 || mode > 3` (`-22`). Validate path. Open OS fd via `zc_fs_open_raw`. Allocate slot under `g_zc_file_lock` (increment `slot->gen = (slot->gen >= 0x7FFFFFFFu) ? 1u : (slot->gen + 1u)`). If full: close OS fd, return `-24` (`-EMFILE`). Return generational handle `>= 0`. |
| `int64_t zc_std_file_read(int64_t handle, uint8_t *buf, int64_t cap)` | Reject `cap < 0 || (cap > 0 && buf == NULL)` (`-22`). Acquire slot + refcnt (`-9` `-EBADF` if invalid/stale). If `cap == 0`, release & return `0`. Single `EINTR`-safe `read`/`_read` clamped to `ZC_STD_IO_MAX_CHUNK`. Release slot (deferred close if `closing && refcnt == 0`). Return bytes read (`0` on EOF) or `< 0`. |
| `int64_t zc_std_file_write(int64_t handle, const uint8_t *buf, int64_t len)` | Reject `len < 0 || (len > 0 && buf == NULL)` (`-22`). Acquire slot + refcnt (`-9` if invalid/stale). If `len == 0`, release & return `0`. Write all via `zc_fs_write_all_fd`. Release slot. Return `len` or `< 0`. |
| `int32_t zc_std_file_close(int64_t handle)` | Validate generational handle under `g_zc_file_lock` (`-9` if invalid/already closed). Set `closing = 1`. If `refcnt == 0`, extract `fd`, clear `in_use = 0; closing = 0; fd = -1;` (keep `gen`!), unlock, close OS `fd`, return `0` (or `-errno`). If `refcnt > 0`, unlock & return `0` (deferred close when last in-flight op releases). |

### 4.5 Time (`ZC_STD_NEED_TIME` — 0 B POSIX `.bss`)

| Signature | Exact Behavior & Edge Cases |
|---|---|
| `uint64_t zc_std_now_ns(void)` | Unchanged (delegates to `zc_std_now_ns_inline()`). |
| `int32_t zc_std_sleep_ns(int64_t ns)` | `ns < 0` -> `-22`; `ns == 0` -> `0`. **POSIX:** `nanosleep(&req, &rem)` loop updating `req = rem` on `EINTR` (guard `sizeof(time_t) < 8` overflow). **Win32:** ceiling-convert `ms = ((uint64_t)ns + 999999u) / 1000000u` so `1..999999 ns` sleeps 1 ms (never 0 ms busy-spin!), chunked in `<= 0x7FFFFFFFu` ms chunks to `Sleep()` (never truncates to `INFINITE`). Returns `0` or `< 0`. |
| `int64_t zc_std_wall_clock_ns(void)` | **POSIX:** `clock_gettime(CLOCK_REALTIME, &ts)` (fails -> `-1`; negative `tv_sec` -> `0`; unsigned math clamped to `INT64_MAX`). **Win32:** `GetSystemTimeAsFileTime(&ft)` -> subtract `UINT64_C(116444736000000000)` (1601->1970 epoch diff in 100-ns ticks), clamp to `INT64_MAX / 100`, multiply by `100u`. Returns Unix epoch nanoseconds `>= 0`. |

### 4.6 Networking (`ZC_STD_NEED_NET`)

**Critical architectural insight:** `PROJECT.md § Interface Contracts #2` returns `int64_t` handles from `zc_std_udp_bind_ipv4`, `zc_std_tcp_listen_ipv4`, `zc_std_tcp_accept`, and `zc_std_tcp_connect_ipv4`, and specifies **one** `int64_t` close function: `int32_t zc_std_tcp_close(int64_t handle)`.
Therefore, place ALL 9 new functions on a **unified generational `int64_t` socket pool** (`g_zc_sock_pool[ZC_STD_MAX_NET_SOCKETS]`, default `128u` slots ≈ 3 KiB `.bss`) with a `kind` tag (`UDP_IPV4 = 1`, `TCP_LISTENER = 2`, `TCP_STREAM = 3`):
- UDP operations enforce `kind == ZC_SOCK_KIND_UDP_IPV4` (else `-9` `-EBADF`).
- `tcp_accept` enforces `kind == ZC_SOCK_KIND_TCP_LISTENER` (else `-9`).
- `tcp_read` / `tcp_write` enforce `kind == ZC_SOCK_KIND_TCP_STREAM` (else `-9`).
- `zc_std_tcp_close(int64_t handle)` cleanly closes **any** valid `int64_t` socket handle (`UDP_IPV4`, `TCP_LISTENER`, or `TCP_STREAM`) — preventing any handle/fd leak for `zc_std_udp_bind_ipv4`! (Document this clearly in the header comment for M4 `std/net.zc`.)

**Portability & safety invariants across all 9 NET functions:**
- **Winsock2 init (`_WIN32`)**: Call `zc_wsa_ensure_init()` under `zc_udp_lock()` before every `socket()` call.
- **`SIGPIPE` prevention**:
  - Linux: pass `MSG_NOSIGNAL` (`ZC_SEND_FLAGS`) to `send()` / `sendto()`.
  - macOS/BSD (`#ifdef SO_NOSIGPIPE`): set `SO_NOSIGPIPE = 1` via `setsockopt()` on every created AND accepted TCP socket (`tcp_listen_ipv4`, `tcp_accept`, `tcp_connect_ipv4`).
- **`FD_CLOEXEC` (POSIX)**: helper `zc_set_cloexec(int fd)` sets `FD_CLOEXEC` (without `O_NONBLOCK`!) on every created/accepted socket.
- **`SO_REUSEADDR = 1`**: set on `tcp_listen_ipv4` before `bind()`.
- **Byte order**: `ipv4_host_order` -> `htonl(ipv4_host_order)`, `port` -> `htons(port)`; reverse via `ntohl`/`ntohs` for `*out_ipv4` / `*out_port`.
- **Concurrent close safety**: `zc_std_tcp_close` holds a temporary ref and calls `shutdown(fd, SHUT_RDWR / SD_BOTH)` when `refcnt > 0` before releasing, unblocking any concurrent `tcp_read` / `tcp_accept` without fd-reuse races.

| Signature | Exact Behavior & Edge Cases |
|---|---|
| `int64_t zc_std_udp_bind_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port)` | Init `*out_port = 0` if non-NULL. WSA init (Win32) -> `socket(AF_INET, SOCK_DGRAM, 0)` -> `FD_CLOEXEC` -> `bind(htonl(ipv4), htons(port))` -> `getsockname` (`*out_port = ntohs(sin_port)`) -> allocate `ZC_SOCK_KIND_UDP_IPV4` slot (`-24` if full) -> return handle `>= 0`. |
| `int64_t zc_std_udp_send_to_ipv4(int64_t sock, uint32_t ipv4_host_order, uint16_t port, const uint8_t *buf, int64_t len)` | Reject `port == 0 || len < 0 || len > 65507 || (len > 0 && buf == NULL)` (`-22`). Acquire `UDP_IPV4` slot (`-9`). Safe 0-byte dummy ptr when `len == 0`. `sendto` (`EINTR` retry + `ZC_SEND_FLAGS` on POSIX). Release slot. Return bytes sent or `zc_last_net_err()`. |
| `int64_t zc_std_udp_recv_from_ipv4(int64_t sock, uint8_t *buf, int64_t cap, uint32_t *out_ipv4, uint16_t *out_port)` | Zero `*out_ipv4`, `*out_port` if non-NULL. Reject `cap <= 0 || buf == NULL` (`-22`). Clamp `eff_cap = min(cap, 65535)`. Acquire `UDP_IPV4` slot (`-9`). `recvfrom` (`EINTR` retry on POSIX). On success: write `ntohl(src.sin_addr.s_addr)` and `ntohs(src.sin_port)`. Release slot. Return bytes received or `< 0`. |
| `int64_t zc_std_tcp_listen_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port)` | Zero `*out_port` if non-NULL. WSA init (Win32) -> `socket(AF_INET, SOCK_STREAM, 0)` -> `SO_REUSEADDR = 1`, `SO_NOSIGPIPE = 1`, `FD_CLOEXEC` -> `bind` -> `listen(fd, 128)` -> `getsockname` -> allocate `TCP_LISTENER` slot (`-24` if full) -> return handle `>= 0`. |
| `int64_t zc_std_tcp_accept(int64_t listener_handle, int32_t timeout_ms)` | Acquire `TCP_LISTENER` slot (`-9`). If `timeout_ms >= 0`: wait via `poll(&pfd, 1, rem_ms)` with monotonic `zc_std_now_ns_inline()` deadline loop on POSIX (`EINTR`-safe) or `select(0, &rfds, NULL, NULL, &tv)` on Win32; timeout (`prc == 0`) -> release & return `-11` (`-EAGAIN`). Call `accept(fd, NULL, NULL)` (retry on `EINTR`/`ECONNABORTED`; on `EAGAIN`/`EWOULDBLOCK` return `-11`). On accepted `cfd`: set `FD_CLOEXEC` + `SO_NOSIGPIPE = 1`. Allocate `TCP_STREAM` slot (`-24` if full, closing `cfd`). Release listener slot. Return handle `>= 0`. |
| `int64_t zc_std_tcp_connect_ipv4(uint32_t ipv4_host_order, uint16_t port)` | Reject `port == 0` (`-22`). WSA init (Win32) -> `socket(AF_INET, SOCK_STREAM, 0)` -> `FD_CLOEXEC` + `SO_NOSIGPIPE = 1` -> `connect()`. **POSIX `EINTR` safety:** if `connect()` returns `-1` with `errno == EINTR`, wait for `POLLOUT` via `poll()` (retrying `poll` on `EINTR`) then read `getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &slen)` (if `so_err != 0`, fail with `-so_err`). Allocate `TCP_STREAM` slot (`-24` if full). Return handle `>= 0`. |
| `int64_t zc_std_tcp_read(int64_t stream_handle, uint8_t *buf, int64_t cap)` | Reject `cap < 0 || (cap > 0 && buf == NULL)` (`-22`). Acquire `TCP_STREAM` slot (`-9`). If `cap == 0`, release & return `0`. Single `EINTR`-safe `recv` clamped to `ZC_STD_IO_MAX_CHUNK`. Release slot. Returns `0` on peer EOF, `> 0` bytes read, `< 0` error. |
| `int64_t zc_std_tcp_write(int64_t stream_handle, const uint8_t *buf, int64_t len)` | Reject `len < 0 || (len > 0 && buf == NULL)` (`-22`). Acquire `TCP_STREAM` slot (`-9`). If `len == 0`, release & return `0`. Loop `send(..., ZC_SEND_FLAGS)` (`EINTR`-safe, chunks `<= ZC_STD_IO_MAX_CHUNK`) until all `len` bytes sent or error (`w == 0` -> `-32` `-EPIPE`; `w < 0` -> `zc_last_net_err()`). Release slot. Return `len` or `< 0`. |
| `int32_t zc_std_tcp_close(int64_t handle)` | Validate generational handle (any `kind != NONE`) under `g_zc_sock_lock` (`-9` if invalid/closed). Mark `closing = 1`. If `refcnt == 0`: clear slot (keep `gen`), close `fd`, return `0`. If `refcnt > 0`: bump temporary ref, `shutdown(fd, SHUT_RDWR / SD_BOTH)`, release ref, return `0`. |

---

## 5. Worker Execution & Verification Checklist

1. **Edit `csrc/zclang_std_shim_inline.h`** (coordinate with Explorer 3's F29 edits):
   - Add `#if !defined(ZC_SHIM_IMPL_TU) || ...` guards around `zc_vmem.h` (`VMEM`), `zc_dma_uma.h` (`UMA`), `zc_std_now_ns_inline` (`TIME || NET`), and Section 1 core primitives (`CORE_PRIMS`).
   - Decouple `zc_std_now_ns_inline()` on `_WIN32` from `zc_dma_atomic_u64_t` using native `InterlockedCompareExchange` / `InterlockedExchange`.
   - Update L232 `#elif defined(__STDC_NO_ATOMICS__) || defined(ZC_DMA_FORCE_NO_ATOMICS)`.
   - Keep **zero `<stdlib.h>`** and all Wave 2 symbols intact (`tests/test_runtime_engines.py` Suite 1 & 3).
2. **Edit `csrc/zclang_std_shim.c`**:
   - Add top-of-file selective mapping comment table (§3.5) and `ZC_SHIM_WANT_*` macros (§3.2).
   - Gate all `#include`s (§3.4), prototypes, static helpers, and subsystem implementations cleanly; split `DATAPLANE` and `MMAP` blocks; update `zc_std_udp_recv` to call `zc_std_now_ns_inline()`; append `typedef int zc_std_shim_iso_c_nonempty_tu_t;`.
   - Implement F27 (`zc_std_print_i64` stack decimal + `fwrite`, remove `<inttypes.h>`, make `stdout_write`/`udp_send*` `const uint8_t *`).
   - Implement all 27 new F23 functions (§4.2–4.6).
3. **Add comprehensive unit tests in `csrc/test_zclang_rt.c`** (runs in existing `ctest` target on Linux/macOS/Windows MSVC & MinGW):
   - `test_std_io_shim()`: stdout pipe capture of `zc_std_print_i64` (`NULL`, `""`, `0`, `-1`, `INT64_MIN`, `INT64_MAX`, 600-byte long label), `zc_std_stderr_write` (`len==0`, normal, invalid), `zc_std_stdin_read` & `zc_std_stdin_read_line` (`"hello\n"`, blank line `"\n"` -> `1`, `"eof"` -> `3`, immediate EOF -> `0`, buffer full -> `-2`, interleaved `read_line` + `read` proving 0 over-read!).
   - `test_std_env_shim()`: `zc_std_env_get` (found, exact-fit buffer, too-small `-2`, missing `-1`, empty `""` -> `0`, embedded NUL / `'='` -> `-22`), `zc_std_cwd` (exact-fit, too-small `-34`, non-empty match), `zc_std_exit` (POSIX `fork()` + `waitpid()` verifying exit status `42` + flushed stdout).
   - `test_std_fs_shim()`: `fs_write_file_bytes` (**including `data_len == 0, data == NULL`**), `fs_exists` (0-byte file = `1`, dir = `1`, absent = `0`, embedded NUL = `-22`), `fs_append_file_bytes`, `fs_rename` (including overwriting existing target), `fs_mkdir`, `fs_remove` (file & empty dir), `file_open` (modes 0/1/2/3 + invalid mode 4), `file_read`/`file_write`/`file_close`, double-close `-9`, **ABA generational handle rejection `-9`**, and 64-slot pool exhaustion `-24` + reclamation.
   - `test_std_time_shim()`: `sleep_ns(-1) == -22`, `sleep_ns(0) == 0`, `sleep_ns(5_000_000) == 0` with monotonic elapsed check, `wall_clock_ns() > 1700000000000000000LL`.
   - `test_std_net_ipv4_tcp_shim()`: `udp_bind_ipv4(0x7F000001u, 0, &port)` roundtrip + `out_ipv4`/`out_port` + 0-byte datagram + wrong-kind rejection + `tcp_close` + ABA check; `tcp_listen_ipv4` + `tcp_accept(0)` `-11` + `tcp_accept(15)` `-11` + `tcp_connect_ipv4` + bidirectional `tcp_write`/`tcp_read` + peer close EOF `0` + post-close `tcp_write` `< 0` without `SIGPIPE` crash + double-close `-9`.
4. **Mandatory Verification Matrix (all must pass with 0 warnings / 0 errors):**
   - **Selective Matrix (GCC 13.3 + Clang 18.1):** compile `csrc/zclang_std_shim.c` with `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` (plus `-Wstack-usage=65536` on GCC) for:
     1. Default (no `ZC_STD_SELECTIVE`)
     2. `-DZC_STD_SELECTIVE` alone (0 B `.bss`, 0 warnings)
     3. `-DZC_STD_SELECTIVE -DZC_STD_NEED_<X>` for **every single one of the 25 macros** individually — verify `size` reports **`.bss == 0`** for `ZC_STD_NEED_IO`!
     4. Fallback mode: `-DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 -DZC_DMA_FORCE_NO_ATOMICS=1` (both default AND selective `MMAP`, `DATAPLANE`, `URING`, `IO`, `FS`, `NET`, `ENV`, `TIME`, `VMEM`, `UMA`, `NVME`, `ARENA`).
   - **UBSan:** `test_zclang_rt` compiled with `-std=c11 -O1 -g -fsanitize=undefined -fno-sanitize-recover=all -Wall -Wextra -Werror -Wpedantic -UNDEBUG`.
   - **CI Gates:** `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth --wrap-malloc-test --cc gcc`, `python3 -B tests/test_runtime_engines.py`, and full GCC + Clang `ctest -E test_zclang_e2e`.
