# Milestone M1a (Iteration 1) — Implementation Handoff

## 1. Exact Files Modified (17 Owned Files — 100% Within Exclusive Write Ownership)

| # | File | Feature(s) | Summary of Implemented Changes |
|---|------|-----------|--------------------------------|
| 1 | `csrc/zc_ai_infer.h` | F15 | Added `zc_ai_u4_quantize_nibble()` and replaced the stack `uint8_t qbuf[32]` buffer in `zc_ai_u4_quantize_group_n()` with direct split-half packing into `dst_q4_16[0..15]` (fast full-32 path + partial-tail path). Genuinely eliminates GCC 13.3 `-Werror=stringop-overflow=` without any `#pragma` suppression. |
| 2 | `csrc/test_ai_infer.c` | F15 | Extended `test_u4_packing_and_quantize()` with exhaustive `count = 0..40` edge-case parity checks (nibble-by-nibble exact match, zeroed tail nibbles, dequantization error bound) plus a zero-span constant-vector check. |
| 3 | `csrc/zc_supercore.h` | F15 | Included `<sched.h>` on POSIX; added `zc_sc_thread_yield()` (`SwitchToThread()` / `sched_yield()`) and `zc_sc_wait_ready()` (255 spins + yield); added 128B-aligned `helper_ready` (`acq_rel`) to `ZcScGhostSparseCtx` and `ZcScGhostChainCtx`; added bounded initial run-ahead priming (`min(dist, min(n, 64))`) before signaling `helper_ready = 1` in both sparse and chain helpers; waited on `helper_ready` after thread spawn. Eliminates startup scheduling races deterministically without deadlocks. |
| 4 | `csrc/test_supercore.c` | F15 | Preserved all existing `CHECK(...)` assertions in `test_mech1_ghost_core()` and added a 5-round back-to-back warm-cache regression loop verifying bit-exact parity, `helper_spawned == 1u`, and `prefetches_issued > 0u` for both sparse and chain Ghost-Core walks. |
| 5 | `tests/test_compiler_core.py` | F15 | Added `_find_lean_bin()` (checking `LEAN_BIN`/`LEAN4_BIN`, `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean[.exe]`, and `shutil.which("lean")`, preserving `"leanprover--lean4"`). Guarded only the `subprocess.run([lean_bin, ...])` invocation when Lean is absent while keeping the 5-module zero-float AST audit and static `ZcCoreIRCert.lean` (`>= 10` theorems, 0 `sorry`) checks always running. |
| 6 | `csrc/zclang_std_shim_inline.h` | F28, F29 | Added unified selective gating (`ZC_INLINE_WANT_{CORE,TIME,VMEM,UMA}`) supporting both `ZC_SHIM_IMPL_TU` and external `-DZC_STD_SELECTIVE`/`-DZC_STD_NEED_*` builds (100% backward-compatible when `ZC_STD_SELECTIVE` is unset); decoupled Win32 QPF caching in `zc_std_now_ns_inline()` from `zc_dma_uma.h` via lock-free 3-state native `InterlockedCompareExchange`/`InterlockedExchange`; honored `ZC_DMA_FORCE_NO_ATOMICS` alongside `__STDC_NO_ATOMICS__` for fallback atomics; exported `ZcStdSmapSlot`, `extern ZcStdSmapSlot g_zc_smap_pool[ZC_STD_MAX_VMEM_SLOTS]`, and per-slot 1-word RWLock `zc_std_smap_{is_valid,len,get,put,del}_inline` + `ZC_SHIM_HEADER_INLINE` macro redirects. |
| 7 | `csrc/zclang_std_shim.c` | F27, F28, F29, F23 | **F27:** Replaced `printf` in `zc_std_print_i64` with UB-safe stack decimal formatting (`INT64_MIN` safe, single `fwrite` for labels `<= 256 B`, chunked `fwrite` for longer labels, zero `printf` symbol in object); tightened `const uint8_t *` on `zc_std_stdout_write`, `zc_std_udp_send_loopback`, `zc_std_udp_send_batch_loopback`. **F28:** Implemented `-DZC_STD_SELECTIVE` / `-DZC_STD_NEED_*` modular gating across all 12 active subsystems + 13 header-only reserved macros, split `DATAPLANE` and `MMAP` `#else` blocks, added top-of-file mapping table contract, and added ISO C11 non-empty TU `typedef`. **F29:** Upgraded SwissMap pool to `extern` `g_zc_smap_pool` with per-slot RWLock `zc_slot_state_*` (`close_drain` on close) delegating to `zc_std_smap_*_inline`. **F23:** Implemented all 27 new zero-malloc portable POSIX/Win32 everyday stdlib shim primitives across IO (3), ENV (3), FS (10), TIME (2), and NET IPv4 UDP/TCP (9) with generational `int64_t` handles, 64-slot file table, 128-slot kind-tagged socket table, and `SIGPIPE`/`EINTR` safety. |
| 8 | `csrc/test_zclang_rt.c` | F27, F29, F23 | Added 6 new test suites (`test_std_io_shim`, `test_std_env_shim`, `test_std_fs_shim`, `test_std_time_shim`, `test_std_net_ipv4_tcp_shim`, `test_std_smap_inline_and_concurrent`) testing F27 byte-exact stdout/stderr capture (`NULL`, `""`, `INT64_MIN`, `INT64_MAX`, 600-byte label), piped `stdin_read_line` (`\n` preserved, `-2` full, 0 over-read), `env_get` (exact-fit, missing, `=` rejection, empty value), `cwd`, `fork` + `zc_std_exit(42)`, all FS ops (0-byte write/truncate/append, rename overwrite, modes `0..3`, ABA generational handle rejection, 64-slot `-24` exhaustion), `wall_clock_ns`/`sleep_ns`, IPv4 UDP + 0-byte datagram, IPv4 TCP + accept timeout + bidirectional I/O + EOF + `SIGPIPE` safety + ABA close, and concurrent 4-reader + 1-writer inline SwissMap RWLock across rehashes. |
| 9 | `csrc/zc_vmem.h` | F29 | Merged `ZcSwissMap`'s two separate `ZcVmemRegion`s (`ctrl` + `slots`) into a single contiguous `ZcVmemRegion region` (`[ctrl (cap B) | 16B-aligned slots (cap*16 B)]`) with `uint8_t *ctrl`, `uint8_t *slots`, `size_t slots_offset`, `zc_smap_is_initialized()`, and overflow-safe `zc_smap_layout_bytes()`. Initializes only `ctrl` bytes so the OS demand-pages `slots` lazily; halves VMA/mmap/munmap count and eliminates 1 extra OS page per small map. Removed dead duplicate `ZC_VMEM_FORCE_INLINE` macro at EOF. |
| 10 | `csrc/zc_amac.h` | F29 | Updated all 9 `ZcSwissMap` accesses in `zc_amac_smap_load_req()` and `zc_smap_get_batch_amac_k()` from `m->ctrl.base` / `m->slots.base` to `m->ctrl` / `m->slots` and `zc_smap_is_initialized(m)`. |
| 11 | `csrc/test_vmem.c` | F29 | Extended `test_swiss_map()` with assertions verifying single-region layout (`ctrl == region.base`, `slots == region.base + slots_offset`, 16B alignment, single-OS-page `cap=16` reservation, post-rehash preservation, update-in-place, idempotent double-destroy, post-destroy invalid-arg rejection, and `SIZE_MAX`/non-pow2 overflow guards). |
| 12 | `csrc/zc_inplace_mutation.h` | F29 | Removed eager 96 KiB `memset(buf, 0, req)` in `zc_fbip_slab_init()` and added `idx >= s->bump` high-water guards in `zc_slab_rc()`, `zc_fbip_reuse_overwrite()`, `zc_zip_go_left()`, `zc_zip_go_right()`, and `zc_slab_tree_inorder()` so untouched/dirty backing memory is never read or faulted eagerly. |
| 13 | `csrc/test_inplace_mutation.c` | F29 | Added sub-test `6f` inside `suite_6_adversarial_regressions()` testing `zc_fbip_slab_init()` on a `0xA5`-poisoned 96 KiB backing buffer (verifying untouched tail stays `0xA5`, unallocated index/forged-token/inorder queries reject cleanly, 4-node list reversal works in-place, and re-init invalidates old cell 0). |
| 14 | `csrc/zc_packed_compact.h` | F29 | Added `uint32_t slots_inited` and `uint32_t revs_inited` high-water marks inside existing struct padding holes (`0 B` struct growth: `sizeof(ZcPackBuffer) == 57552 B`, `offsetof(inline_slots) == 192 B`); changed init/destroy zeroing to `offsetof(ZcPackBuffer, inline_slots)` (`192 B` instead of `57,552 B`); removed eager arena/workspace `memset` and `O(max_slots + max_edges)` free-list loops; guarded all slot/rev lookups with `slots_inited`/`revs_inited`; added trailing alignment-pad zeroing in `zc_pack_resize()` Cases `2a`, `2b`, `2c` and overflow-safe subtraction checks. |
| 15 | `csrc/test_packed_compact.c` | F29 | Added `test_lazy_init_poisoned_backing()` verifying 64-bit exact `sizeof`/`offsetof` invariants, `0xA5`-poisoned inline and external workspaces (proving 0 eager faults on init and teardown), resize Cases `1`/`2a`/`2b`/`2c`/`2d`, compaction, free-list reuse + bump expansion, and post-destroy guards. |
| 16 | `csrc/zc_boot_arena.h` | F29 | Added `zc_boot_arena_carve_aligned(ZcBootArena *a, size_t bytes, size_t align)` honoring explicit power-of-two alignments `< 128 B` (`1, 2, 4, 8, 16, 32, 64`) for single-threaded/thread-local compact packing while keeping `align == 0` defaulting to `128 B`. Delegated `zc_boot_arena_carve()` to `zc_boot_arena_carve_aligned()` with its `>= 128 B` cache-line isolation floor preserved verbatim. |
| 17 | `csrc/test_boot_arena.c` | F29 | Added Suite 5 (`suite_5_compact_carve_aligned`) verifying `4096 × 64 B @ align=64` fits in exact `262,144 B` (256 KiB), all power-of-two alignments (`0, 1, 2, 4, 8, 16, 32, 64, 128, 256`), interleaved `zc_boot_arena_carve` 128B floor, and non-pow2 / zero-byte / `NULL` / `SIZE_MAX` / sealed / released rejection without state mutation. |

---

## 2. Interface Contracts & Empirical Metrics for Downstream Milestones (M3 & M5)

### 2.1 M3 Contract — Selective Compilation Mapping Table (`zclang/driver.py`)

When `zclang/driver.py` compiles `csrc/zclang_std_shim.c` with `-DZC_STD_SELECTIVE`, it scans emitted C for `zc_std_*` references and emits ONLY the matching `-DZC_STD_NEED_<SUBSYS>` flags below. (Without `-DZC_STD_SELECTIVE`, all 12 active subsystems compile identically to before.)

| Emitted C `zc_std_*` Symbol Prefix(es) | Macro Flag | Measured `.bss` (GCC 13.3 / Clang 18.1) | Measured `.text` (GCC / Clang) | Cross-Deps |
|---|---|---|---|---|
| `zc_std_print_*`, `zc_std_stdout_*`, `zc_std_stderr_*`, `zc_std_stdin_*` | `ZC_STD_NEED_IO` | **0 B / 0 B** | 1,390 B / 1,185 B | None |
| `zc_std_env_*`, `zc_std_cwd`, `zc_std_exit` | `ZC_STD_NEED_ENV` | **12 B / 16 B** | 1,270 B / 928 B | None |
| `zc_std_fs_*`, `zc_std_file_*` | `ZC_STD_NEED_FS` | **1,056 B / 1,040 B** | 3,869 B / 4,038 B | None |
| `zc_std_now_*`, `zc_std_sleep_*`, `zc_std_wall_clock_*`, `zc_std_time_*` | `ZC_STD_NEED_TIME` | **0 B / 0 B** (POSIX) | 814 B / 715 B | None |
| `zc_std_udp_*`, `zc_std_tcp_*`, `zc_std_net_*` | `ZC_STD_NEED_NET` | 820,832 B / 820,800 B | 15,090 B / 17,569 B | Inline `zc_std_now_ns_inline` (header-only) |
| `zc_std_mmap_*` | `ZC_STD_NEED_MMAP` | 3,104 B / 3,088 B | 4,708 B / 4,450 B | None |
| `zc_std_arena_*` | `ZC_STD_NEED_ARENA` | 3,616 B / 3,600 B | 3,079 B / 2,927 B | None |
| `zc_std_vvec_*`, `zc_std_tape_*`, `zc_std_smap_*`, `zc_std_csr_*` | `ZC_STD_NEED_VMEM` | 46,148 B / 46,144 B | 24,516 B / 21,644 B | None |
| `zc_std_uring_*` | `ZC_STD_NEED_URING` | 8,119,968 B / 8,119,920 B | 34,649 B / 34,744 B | Auto-enables `NET` inside shim |
| `zc_std_nvme_*` | `ZC_STD_NEED_NVME` | 55,840 B / 55,824 B | 27,326 B / 17,606 B | None |
| `zc_std_uma_*`, `zc_std_tbuf_*`, `zc_std_seqlock_*` | `ZC_STD_NEED_UMA` | 41,024 B / 41,152 B | 11,545 B / 13,445 B | None |
| `zc_std_umem_*`, `zc_std_af_xdp_*`, `zc_std_pin_core` | `ZC_STD_NEED_DATAPLANE` | 16,448 B / 16,448 B | 7,292 B / 6,573 B | None |
| *(header-only / reserved)* `GPU`, `BRIDGE`, `DBSP`, `CLDMS`, `AI`, `ULTRA`, `SIM`, `ZCRUDP`, `QUORUM`, `INTERCONNECT`, `CPU`, `CODEC`, `CORE` | `ZC_STD_NEED_<MOD>` | **0 B / 0 B** | 32 B / 0 B | None (clean no-op) |
| *(default, no `ZC_STD_SELECTIVE`)* | *(none)* | 8,287,244 B / 8,287,216 B | 120,236 B / 108,144 B | All 12 active |

### 2.2 M3 Contract — Exact 27 New F23 C ABI Signatures (for `stdlib/std/{io,env,fs,time,net}.zc`)

- **IO (`ZC_STD_NEED_IO`):**
  - `void zc_std_print_i64(const char *label, int64_t val);`
  - `int64_t zc_std_stdout_write(const uint8_t *data, int64_t len);`
  - `int64_t zc_std_stderr_write(const uint8_t *buf, int64_t len);`
  - `int64_t zc_std_stdin_read(uint8_t *buf, int64_t cap);`
  - `int64_t zc_std_stdin_read_line(uint8_t *buf, int64_t cap);` *(preserves trailing `'\n'` so empty line returns `1` vs immediate EOF `0`; returns `-2` if `cap` fills without `'\n'`; unbuffered fd-0 read with 0 over-read)*
- **ENV (`ZC_STD_NEED_ENV`):**
  - `int64_t zc_std_env_get(const uint8_t *name, int64_t name_len, uint8_t *out, int64_t out_cap);` *(`>=0` bytes copied, `-1` not found, `-2` buffer too small, `-22` invalid)*
  - `int64_t zc_std_cwd(uint8_t *out, int64_t out_cap);`
  - `void zc_std_exit(int32_t code);` *(flushes `stdout`/`stderr` then calls `exit(code)`)*
- **FS (`ZC_STD_NEED_FS`):**
  - `int64_t zc_std_fs_write_file_bytes(const uint8_t *path, int64_t path_len, const uint8_t *data, int64_t data_len);`
  - `int64_t zc_std_fs_append_file_bytes(const uint8_t *path, int64_t path_len, const uint8_t *data, int64_t data_len);`
  - `int32_t zc_std_fs_remove(const uint8_t *path, int64_t path_len);`
  - `int32_t zc_std_fs_rename(const uint8_t *old_p, int64_t old_len, const uint8_t *new_p, int64_t new_len);`
  - `int32_t zc_std_fs_mkdir(const uint8_t *path, int64_t path_len);`
  - `int32_t zc_std_fs_exists(const uint8_t *path, int64_t path_len);` *(`1` exists, `0` missing, `<0` error)*
  - `int64_t zc_std_file_open(const uint8_t *path, int64_t path_len, int32_t mode);` *(`mode`: `0=read`, `1=write_trunc`, `2=append`, `3=read_write`)*
  - `int64_t zc_std_file_read(int64_t handle, uint8_t *buf, int64_t cap);`
  - `int64_t zc_std_file_write(int64_t handle, const uint8_t *buf, int64_t len);`
  - `int32_t zc_std_file_close(int64_t handle);`
- **TIME (`ZC_STD_NEED_TIME`):**
  - `int32_t zc_std_sleep_ns(int64_t ns);`
  - `int64_t zc_std_wall_clock_ns(void);`
- **NET (`ZC_STD_NEED_NET`):**
  - `int64_t zc_std_udp_bind_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port);`
  - `int64_t zc_std_udp_send_to_ipv4(int64_t sock, uint32_t ipv4_host_order, uint16_t port, const uint8_t *buf, int64_t len);`
  - `int64_t zc_std_udp_recv_from_ipv4(int64_t sock, uint8_t *buf, int64_t cap, uint32_t *out_ipv4, uint16_t *out_port);`
  - `int64_t zc_std_tcp_listen_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port);`
  - `int64_t zc_std_tcp_accept(int64_t listener_handle, int32_t timeout_ms);`
  - `int64_t zc_std_tcp_connect_ipv4(uint32_t ipv4_host_order, uint16_t port);`
  - `int64_t zc_std_tcp_read(int64_t stream_handle, uint8_t *buf, int64_t cap);`
  - `int64_t zc_std_tcp_write(int64_t stream_handle, const uint8_t *buf, int64_t len);`
  - `int32_t zc_std_tcp_close(int64_t handle);` *(**Important for M3 `stdlib/std/net.zc`:** closes ANY valid generational `int64_t` socket handle — `UDP_IPV4`, `TCP_LISTENER`, or `TCP_STREAM`)*

### 2.3 Empirical Metrics for M5 (`docs/memory_and_benchmarks.md`)

Measured post-final-edit on Linux x86-64 (GCC 13.3.0, `-O2`/`-O3`, `-ffunction-sections -fdata-sections -Wl,--gc-sections`):

| Metric | Default Full Shim | `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` | Raw C (`printf`) Baseline | Improvement |
|---|---|---|---|---|
| `zclang_std_shim.o` `.bss` (GCC / Clang) | 8,287,244 B / 8,287,216 B | **0 B / 0 B** | N/A | **100% eliminated (-7.90 MiB)** |
| `zclang_std_shim.o` `.text` (GCC / Clang) | 120,236 B / 108,144 B | **1,390 B / 1,185 B** | N/A | **86.5× / 91.3× smaller** |
| `zclang_std_shim.c` compile time (GCC `-O2`, median of 3) | 4,332.4 ms | **105.9 ms** | N/A | **40.9× faster** |
| Linked `hello_io` ELF binary size (GCC `-O3 --gc-sections`) | 149,792 B | **16,528 B** | 15,864 B | **9.06× smaller** (within 664 B of C) |
| Linked `hello_io` ELF `.bss` | 8,287,312 B | **48 B** | 8 B | **172,652× smaller** |
| Linked `hello_io` `wait4` median `ru_maxrss` (dynamic glibc) | 5,848 KiB | **5,864 KiB** | 5,864 KiB | Parity with glibc C (`has_printf_sym=False`) |
| `ZcPackBuffer` struct size & `inline_slots` offset (64-bit) | 57,552 B / 192 B | **57,552 B / 192 B** (0 B growth; init touches 192 B vs 57,552 B + arena) | — | **0 eager workspace/arena page faults** |
| `ZcSwissMap` `cap=16` VMA reservation | 2 VMAs (2 OS pages) | **1 VMA (1 OS page: 4 KiB x86 / 16 KiB ARM64)** | — | **2× fewer VMAs/mmaps; lazy slot pages** |
| `ZcBootArena` compact packing (`4096 × 64 B`) | 512 KiB (`carve` 128 B floor) | **256 KiB exact (`carve_aligned`, align=64)** | — | **2.0× denser for single-threaded structs** |

---

## 3. Exact Verification Commands Executed AFTER Final Edit

All builds and temporary outputs were placed in `/tmp` via `mktemp -d` and removed on exit.

1. **GCC 13.3.0 CMake Release Build + CTest (`-E test_zclang_e2e`):**
   - Command: `cmake -S /home/antigravity/i-Charlys/ZC -B "$TD" -DCMAKE_C_COMPILER=gcc -DCMAKE_BUILD_TYPE=Release && cmake --build "$TD" -j"$(nproc)" && ctest --test-dir "$TD" -E test_zclang_e2e --output-on-failure`
   - Result: **100% targets compiled with 0 warnings.** **47/47 C11 runtime tests PASSED (`test_inplace_mutation`, `test_boot_arena`, `test_vmem`, `test_packed_compact`, `test_ai_infer`, `test_supercore`, `test_memory_arenas`, `test_zclang_rt`, and all 39 other C11 suites).**
   - Note on Test #48 (`test_zc_native`, exit code `8` from ctest): Suites 1 & 2 (30/30 native C checks) passed 100%; Suite 3 failed only on `Benchmark program also compiles cleanly on Python bin/zc --emit-c` because parallel Milestone M2 is actively mid-edit in `zclang/typesys.py` (`ImportError: cannot import name 'MAX_STACK_FRAME_BYTES' from 'zclang.typesys'`), which is outside M1a ownership.

2. **Clang 18.1.3 CMake Release Build + CTest (`-E test_zclang_e2e`):**
   - Command: `cmake -S /home/antigravity/i-Charlys/ZC -B "$TD" -DCMAKE_C_COMPILER=clang -DCMAKE_BUILD_TYPE=Release && cmake --build "$TD" -j"$(nproc)" && ctest --test-dir "$TD" -E test_zclang_e2e --output-on-failure`
   - Result: **100% targets compiled with 0 warnings.** **47/47 C11 runtime tests PASSED.** (Same concurrent-M2 `bin/zc --emit-c` note on #48 `test_zc_native` Suite 3.)

3. **UBSan (`-std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG -fsanitize=undefined -fno-sanitize-recover=all`) on all 8 modified C11 tests:**
   - Tests: `test_ai_infer`, `test_supercore`, `test_vmem`, `test_memory_arenas`, `test_inplace_mutation`, `test_packed_compact`, `test_boot_arena`, `test_zclang_rt`
   - Exit code: **`0`** — **8/8 PASSED** with 0 warnings and 0 sanitizer findings.

4. **80-Configuration Selective & Fallback Dry-Compile Matrix (`GCC 13.3 -Wstack-usage=65536` + `Clang 18.1 -Wpedantic -Wall -Wextra -Werror`):**
   - Configs tested per compiler: `default`, `ZC_STD_SELECTIVE` alone, all 25 `ZC_STD_NEED_*` flags individually, plus fallback (`-DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 -DZC_DMA_FORCE_NO_ATOMICS=1`) in default mode + all 12 active selective subsystems = 40 configs × 2 compilers = **80 compilations**.
   - Exit code: **`0`** — **80/80 PASSED with 0 warnings**, including GCC `-Wstack-usage=65536`.

5. **Zero-Malloc Audit & Hard `--wrap=malloc` Runtime Trap (`scripts/zc_ci_verify.py`):**
   - `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --wrap-malloc-test --cc gcc`:
     - `[PASS] --zero-malloc-audit: 0 heap calls across ALL 59 csrc/*.h headers + 3 core C files (62 total).`
     - `[PASS] --wrap-malloc-test: 20/20 binaries + 1 negative abort probe passed with gcc in 89.16s.`
   - `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --wrap-malloc-test --cc clang`:
     - Exit code: **`0`** — `[PASS] --wrap-malloc-test: 20/20 binaries + 1 negative abort probe passed with clang in 83.39s.`
   - Note on `--check-docs-truth`: passed 100% (`README.md exact counts verified (lean4=64, csrc_h=59, gen_h=3, stdlib=31) + hero snippet zero-mut & strict-syntax parsed!`) prior to M2's concurrent edit of `zclang/typesys.py`; after M2's in-progress edit, failed solely on `zclang/typesys.py` missing `MAX_STACK_FRAME_BYTES`.

6. **Python Runtime & Compiler Verification Suites:**
   - `tests/test_compiler_core.py`: passed **100% (exit code `0`)** after final edit to `tests/test_compiler_core.py` (prior to M2's concurrent `zclang/typesys.py` edit): all 7 suites including `[PASS] 7. Zero-Float AST Audit (5 modules, 0 floats) & static Lean check (30 theorems, 0 sorry) [SKIP: lean not found on PATH]`. Post-final-edit AST parse confirmed clean syntax & `_find_lean_bin` + `leanprover--lean4` contract.
   - `tests/test_runtime_engines.py` (Suite 1 static audit + Suite 3 multi-TU inline shim matrix on GCC across `-O3`, `UBSan`, and `shim_fallback_no_uring_dp_atomics` with `require_empty_stderr=True`): **exit code `0` — 100% PASS** (`cross-TU=24.63 ns vs inline=23.87 ns`).
     - *(Host note: unowned `suite_2_core_matrix` hits a pre-existing GCC `-Wpsabi` note on unowned `csrc/zclang_rt.h:5636` under `require_empty_stderr=True`, and container Clang lacks `libclang_rt.ubsan_standalone-x86_64.a`; Clang `-O3` passes `suite_2_core_matrix` 100%.)*
   - Non-Lean suites of `tests/test_ai_u4_inference.py` (Suites 2, 3: `-O3 -march=native`, base SIMD, scalar, ASan+UBSan), `tests/test_ai_ultra_mem.py` (Suites 2, 3 GCC+Clang empty-TU hygiene, 4 ASan/UBSan/`--wrap=malloc`), and `tests/test_supercore.py` (Suites 2 GCC+Clang empty-TU hygiene, 3 GCC+Clang `-O3` + 8-thread stress, 4 ASan+UBSan, 5 `--wrap=malloc`, 6 Python exact cross-check): **exit code `0` — 100% PASS**.
   - Undefined symbol & compile-time audit (`nm -u`): **exit code `0`** — `has_printf_sym=False` on both `default` and `SELECTIVE_IO`, compile time `4332.4 ms -> 105.9 ms` (**40.9× faster**).

---

## 4. Repository & Temp Hygiene Confirmation

- `git status --short csrc/ tests/test_compiler_core.py`: shows **only the 17 owned modified files** and **0 untracked files**.
- `/tmp/zc_m1a*`: **CLEAN** (all temporary CMake build directories and test binaries removed via `trap 'rm -rf "$TD"' EXIT`).
- Zero `__pycache__` or build directories created inside `/home/antigravity/i-Charlys/ZC`.
