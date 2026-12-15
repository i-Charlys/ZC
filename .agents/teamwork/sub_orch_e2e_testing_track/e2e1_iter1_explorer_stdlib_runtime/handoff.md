# Explorer 2 Handoff — Standard Library, C11 Runtime/Shim Surface & OS Memory Probes

**Agent**: `e2e1_iter1_explorer_stdlib_runtime`  
**Track**: E2E Testing Track — Sub-milestone E2E-1 (Test Infrastructure + Tier 1 & Tier 2 Suites)  
**Scope**: Read-only audit of `stdlib/std/*.zc`, `csrc/zclang_std_shim.c`, `csrc/zclang_std_shim_inline.h`, `csrc/zc_vmem.h`, `csrc/zc_boot_arena.h`, `csrc/zc_inplace_mutation.h`, `csrc/zc_packed_compact.h`, `benchmarks/zc_vs_c_vs_rust.py`, `scripts/zc_ci_verify.py`, `zclang/driver.py`, and live Linux host baseline measurements.  
**Working-tree hygiene**: Verified `git status --short` completely untouched; all live compile/run probes executed inside `tempfile.TemporaryDirectory` under `/tmp` and cleaned up immediately.

---

## 1. Executive Summary & Critical Findings

1. **CRITICAL OS Measurement Pitfall Discovered (Python `fork()` + Linux `ru_maxrss` Floor)**:
   - On this Linux 6.18.65 host, `/usr/bin/time` is **not installed**.
   - Measuring child processes via Python `subprocess.Popen` + `os.wait4(pid, 0)` (or `resource.getrusage(resource.RUSAGE_CHILDREN)`) is **completely unusable for small ZC binaries**: Python 3.12's `fork()` causes the child to inherit Python's own `hiwater_rss` (**11,520 KiB**), masking every small binary (`c_noop`, `zc_noio`, `zc_print_i64`, `zc_smap_1k`, `zc_big_2x256k`) behind an **11.5 MiB floor**!
   - **Verified Solution**: Compile a tiny 25-line C `posix_spawn` + `wait4` measurement launcher once per test session in the harness temp directory (`gcc -O2`). Because `posix_spawn` uses `vfork()` from a tiny C binary (~384 KiB), it reports **exact, zero-variance per-child `ru_maxrss`** (verified 3/3 identical runs on every target!).
2. **Exact Verified Pre-Optimization Baselines (Live Measurements on Host)**:
   - `c_noop` / `c_write` / `c_fwrite` / `zc_noio` / `zc_stdout_wr`: **`384 KiB`** `[384, 384, 384]`
   - `c_printf` / `zc_print_i64` (currently calls `printf` at `csrc/zclang_std_shim.c:250-252`): **`512 KiB`** `[512, 512, 512]` — **exact `+128 KiB` penalty** matching F27!
   - `--emit-lib` `.a` and `.so` importing `std/io`: **`8,286,816 B` (`7.90 MiB` / `8.29 MB`) `.bss`** (`.a`) and **`8,287,344 B` `.bss`** (`.so`), dominated by `g_zc_uring_pool` (`0x6f6000` = `7,299,072 B`) + `g_zc_io_ring_pool` (`0x0c6600` = `812,544 B`) inside `zclang_std_shim_*.o`! Pure `--emit-lib` without `std/*` shim has **`0 B` `.bss`**.
   - Sequential `2x 256 KiB` non-`main` local arrays (`zc_big_2x256k`): **`524,416 B` (`512.1 KiB`) `.bss`** and **`896 KiB` `ru_maxrss`** (`384 + 512 KiB`), establishing the exact baseline for F31.
   - `std/vmem` `SwissMap` (`1,000` u64 entries): **`512 KiB` `ru_maxrss`**, **`12,320 B` `.bss`**, backed by **2 separate `ZcVmemRegion` mmaps** (`ctrl` + `slots` in `csrc/zc_vmem.h:864-914`) behind a global spinlock `g_zc_smap_lock` (`csrc/zclang_std_shim.c:2774`).
3. **Opaque-Box E2E Boundary Between Frozen Contracts vs. Upcoming M4 ZC Wrappers**:
   - **31 stdlib modules** already exist under `stdlib/std/*.zc` (exact inventory & signatures in §2).
   - **Interface Contract §2** (`PROJECT.md:97-132`) freezes the exact C11 ABI signatures of all **27 new/updated `zc_std_*` runtime shim functions** (F23) in `csrc/zclang_std_shim.c`.
   - **F24** (`PROJECT.md:64`) upgrades 8 existing modules (`io`, `env`, `fs`, `fmt`, `string`, `time`, `net`, `json`) and adds 7 new pure-ZC modules (`math`, `mem`, `collections`, `path`, `rand`, `hash`, `testing`), but does **not** freeze every ZC wrapper identifier name in `PROJECT.md`.
   - **Recommendation**: Write Tier 1 & Tier 2 A5 (Stdlib) tests so they assert:
     1. Exact frozen existing stdlib APIs + fixed behaviors (`fs_write_file` 0-byte support, `json_parse_tape` `\uXXXX` hex validation, `const *u8` F03 cleanliness);
     2. Exact frozen **Interface Contract §2** C11 shim symbols invoked directly from ZC via `extern "C"` (proving zero-malloc F23 runtime semantics + ZC FFI + selective shim gating without guessing unstandardized wrapper names);
     3. Existence, `--strict-syntax`, `zc fmt --check`, zero-`malloc`, and `import "std/<mod>"` / `import "std/<mod>" as <alias>` compilation of all 7 new M4 modules (`math`, `mem`, `collections`, `path`, `rand`, `hash`, `testing`) plus capability assertions.

---

## 2. Complete Standard Library Inventory (`stdlib/std/*.zc`)

Import path convention across `examples/` and `tests/`:
- Canonical form: `import "std/<module>"` (also accepts `import "std/<module>.zc"`).
- Qualified form (new in F17 / M2): `import "std/<module>" as <alias>` -> `<alias>.<symbol>`.
- Canonical slice syntax (enforced by `--strict-syntax` / `E4002`):
  - Read-only byte slice: `data: const u8[]` (note: older `net.zc`, `mmap.zc`, `vmem.zc`, `stream.zc` still have `const data: u8[]` in parameter position — new E2E tests should use `data: const u8[]` in user code!).
  - Mutable slice: `dst: u8[]` (NEVER `mut u8[]` — `mut` is banned by `E4002`!).
  - Mutable struct reference: `buf: &FmtBuf` (passed as `&fb` at call sites, and forwarded as `&buf` inside nested calls).
  - Result / Optional types: `T ! E` (`Ok(v)` / `Err(e)`) and `?T` (`Some(v)` / `None`).
  - String / byte literals: `b"hello"` produces `const u8[]`; `c"label"` (or `"label"` where `cstr` expected) produces `cstr`.

### 2.1 Existing Everyday Stdlib Modules (8 Modules Upgraded in F24)

#### `stdlib/std/io.zc` (`import "std/io"`, 27 lines, `extern "C"`)
- **Current `extern "C"`**:
  - `fn zc_std_print_i64(label: cstr, val: i64)`
  - `fn zc_std_stdout_write(data: *u8, len: i64) -> i64` *(M2 F03 will change `data: *u8` -> `data: const *u8`)*
- **Current `pub` API**:
  - `pub fn print_i64(label: cstr, val: i64)` (lines 8–10) — prints `<label>: <val>\n` to stdout.
  - `pub fn stdout_write(data: const u8[]) -> u32 ! i32` (lines 12–19)
  - `pub fn stdout_writeln(data: const u8[]) -> u32 ! i32` (lines 21–26)
- **Naming pattern**: unprefixed `print_*`, `stdout_*` (expected M4 additions: `stderr_write`, `stderr_writeln`, `stdin_read`, `stdin_read_line` wrapping Contract §2 `zc_std_stderr_write`, `zc_std_stdin_read`, `zc_std_stdin_read_line`).

#### `stdlib/std/env.zc` (`import "std/env"`, 20 lines, `extern "C"`)
- **Current `extern "C"`**:
  - `fn zc_std_env_args_count() -> i32`
  - `fn zc_std_env_arg_copy(idx: i32, dst: *u8, dst_cap: i64) -> i64`
  - *(Note: `zclang/codegen_c11.py:3997-4005` automatically emits `zc_std_env_init(argc, argv);` in C `main` whenever `zc_std_env_args_count` or `zc_std_env_arg_copy` is in `tc.extern_fns`.)*
- **Current `pub` API**:
  - `pub fn args_count() -> i32` (lines 8–10)
  - `pub fn arg_copy(idx: i32, dst: u8[]) -> u32 ! i32` (lines 12–19) — returns `-2` (`-ENOENT`) on OOB index, `-34` (`-ERANGE`) on too-small buffer.
- **Naming pattern**: unprefixed `args_count`, `arg_copy` (expected M4 additions wrapping Contract §2 `zc_std_env_get`, `zc_std_cwd`, `zc_std_exit`).

#### `stdlib/std/fs.zc` (`import "std/fs"`, 77 lines, pure ZC wrapping `import "std/mmap"`)
- **Current `pub` constants**:
  - `pub const FS_ERR_INVAL: i32 := -22i32`
  - `pub const FS_ERR_RANGE: i32 := -34i32`
- **Current `pub` API**:
  - `pub fn fs_file_exists(path: const u8[]) -> bool` (lines 15–23)
  - `pub fn fs_file_size(path: const u8[]) -> u64 ! i32` (lines 25–33)
  - `pub fn fs_read_file_into(path: const u8[], dst: u8[]) -> i64 ! i32` (lines 35–56) — returns `Err(FS_ERR_RANGE)` if `flen > dst.len`.
  - `pub fn fs_write_file(path: const u8[], data: const u8[]) -> i64 ! i32` (lines 58–76) — **CURRENT BUG**: lines 59–61 reject empty slices (`if data.len <= 0 { return Err(FS_ERR_INVAL) }`)! F23/F24 fix this via `zc_std_fs_write_file_bytes` so 0-byte file creation/truncation succeeds (`Ok(0)`).
- **Naming pattern**: `fs_*` prefix (expected M4 additions wrapping Contract §2 `zc_std_fs_append_file_bytes`, `zc_std_fs_remove`, `zc_std_fs_rename`, `zc_std_fs_mkdir`, `zc_std_fs_exists`, and `File` handle via `zc_std_file_{open,read,write,close}`).

#### `stdlib/std/fmt.zc` (`import "std/fmt"`, 152 lines, pure ZC)
- **Current `pub` types & constants**:
  - `pub const FMT_BUF_CAP: i64 := 4096`
  - `pub struct FmtBuf { pub data: u8[4096], pub len: i64, pub overflow: bool }`
- **Current `pub` API**:
  - `pub fn fmt_new() -> FmtBuf` (line 16)
  - `pub fn fmt_reset(buf: &FmtBuf)` (line 24)
  - `pub fn fmt_len(buf: &FmtBuf) -> i64` (line 29)
  - `pub fn fmt_is_overflow(buf: &FmtBuf) -> bool` (line 33)
  - `pub fn fmt_push_byte(buf: &FmtBuf, b: u8) -> bool` (line 37)
  - `pub fn fmt_push_bytes(buf: &FmtBuf, s: const u8[]) -> bool` (line 47)
  - `pub fn fmt_push_u64(buf: &FmtBuf, val: u64) -> bool` (line 61)
  - `pub fn fmt_push_i64(buf: &FmtBuf, val: i64) -> bool` (line 89) — handles `i64::MIN` safely via `0u64 -% u64(val)`.
  - `pub fn fmt_push_hex(buf: &FmtBuf, val: u64, min_digits: i64) -> bool` (line 108)
  - `pub fn fmt_push_bool(buf: &FmtBuf, v: bool) -> bool` (line 146)
- **Naming pattern**: `fmt_*` prefix; F24 adds float formatting (e.g., `fmt_push_f64` / `fmt_push_f32`).

#### `stdlib/std/string.zc` (`import "std/string"`, 198 lines, pure ZC)
- **Current `pub` types & constants**:
  - `pub const STR_FNV_OFFSET: u64 := 14695981039346656037u64`
  - `pub const STR_FNV_PRIME: u64 := 1099511628211u64`
  - `pub const STR_ERR_EMPTY: i32 := -1i32`, `STR_ERR_INVALID: i32 := -2i32`, `STR_ERR_OVERFLOW: i32 := -3i32`
  - `pub const STR_SWAR_ONES/LOW7/HIGHS: u64`
  - `pub struct StrSpan { pub start: i64, pub len: i64 }`
- **Current `pub` API**:
  - `pub fn str_is_space(c: u8) -> bool` (line 21)
  - `pub fn str_eq(a: const u8[], b: const u8[]) -> bool` (line 25)
  - `pub fn str_starts_with(s: const u8[], prefix: const u8[]) -> bool` (line 37)
  - `pub fn str_ends_with(s: const u8[], suffix: const u8[]) -> bool` (line 49)
  - `pub fn str_find_byte(s: const u8[], needle: u8) -> i64` (line 66) — returns `-1` if absent.
  - `pub fn str_count_byte(buf: const u8[], needle: u8) -> i64` (line 93) — 128B block + SWAR.
  - `pub fn str_trim_spaces(s: const u8[]) -> StrSpan` (line 128)
  - `pub fn str_hash_fnv1a(s: const u8[]) -> u64` (line 149)
  - `pub fn str_parse_i64(s: const u8[]) -> i64 ! i32` (line 157) — trims spaces, handles `i64::MIN`, rejects overflow/invalid/empty.
- **Naming pattern**: `str_*` prefix.

#### `stdlib/std/time.zc` (`import "std/time"`, 27 lines, `extern "C"`)
- **Current `extern "C"`**: `fn zc_std_now_ns() -> u64`
- **Current `pub` API**:
  - `pub fn now_ns() -> u64` (line 7)
  - `pub fn elapsed_ns(start_ns: u64) -> u64` (line 11)
  - `pub fn elapsed_us(start_ns: u64) -> u64` (line 20)
  - `pub fn elapsed_ms(start_ns: u64) -> u64` (line 24)
- **Naming pattern**: unprefixed `now_ns`, `elapsed_*` (expected M4 additions wrapping Contract §2 `zc_std_sleep_ns` and `zc_std_wall_clock_ns`).

#### `stdlib/std/net.zc` (`import "std/net"`, 103 lines, `extern "C"`)
- **Current `pub` opaque type**: `pub opaque UdpSocket`
- **Current `extern "C"`**: `zc_std_udp_{bind_loopback,is_valid,local_port,set_recv_timeout_ms,send_loopback,recv,send_batch_loopback,recv_batch,close}` *(Note: lines 10 & 12 use `data: *u8` / `flat_buf: *u8`, fixed to `const *u8` by M2 F03)*.
- **Current `pub` API**:
  - `pub fn udp_bind_loopback(port: u16) -> UdpSocket ! i32` (line 17)
  - `pub fn udp_local_port(sock: UdpSocket) -> u16` (line 27)
  - `pub fn udp_set_recv_timeout_ms(sock: UdpSocket, timeout_ms: u32) -> i32 ! i32` (line 31)
  - `pub fn udp_send_loopback(sock: UdpSocket, port: u16, const data: u8[]) -> u32 ! i32` (line 40)
  - `pub fn udp_recv(sock: UdpSocket, buf: u8[]) -> u32 ! i32` (line 49)
  - `pub fn udp_send_batch_loopback(sock: UdpSocket, port: u16, const flat_buf: u8[], pkt_len: u32, count: u32) -> u32 ! i32` (line 58)
  - `pub fn udp_recv_batch(sock: UdpSocket, flat_buf: u8[], pkt_stride: u32, max_count: u32) -> u32 ! i32` (line 80)
  - `pub fn udp_close(sock: UdpSocket)` (line 100)
- **Naming pattern**: `udp_*` prefix (expected M4 additions: `udp_*_ipv4` and `tcp_*` wrapping Contract §2 `zc_std_udp_{bind,send_to,recv_from}_ipv4` and `zc_std_tcp_{listen_ipv4,accept,connect_ipv4,read,write,close}`).

#### `stdlib/std/json.zc` (`import "std/json"`, 553 lines, pure ZC)
- **Current `pub` types & constants**:
  - `pub const JSON_MAX_TOKENS: i64 := 512`, `JSON_MAX_DEPTH: i64 := 32`
  - `pub const JSON_ERR_SYNTAX: i32 := -1i32`, `JSON_ERR_OVERFLOW: i32 := -2i32`, `JSON_ERR_DEPTH: i32 := -3i32`, `JSON_ERR_TRAILING: i32 := -4i32`
  - `pub enum JsonKind: u8 { ObjStart=1, ObjEnd=2, ArrStart=3, ArrEnd=4, Str=5, Num=6, BoolTrue=7, BoolFalse=8, Null=9 }`
  - `pub struct JsonToken { pub kind: JsonKind, pub start: u32, pub len: u32, pub jump: i32 }`
  - `pub struct JsonTape { pub tokens: JsonToken[512], pub count: i64, pub err_pos: i64 }`
- **Current `pub` API**:
  - `pub fn json_tape_new() -> JsonTape` (line 42)
  - `pub fn json_parse_tape(src: const u8[], tape: &JsonTape) -> i64 ! i32` (line 229) — **CURRENT BUG**: lines 114–118 accept ANY 4 bytes after `\u` without checking hex digits `[0-9a-fA-F]`! F24 fixes `\uXXXX` validation (so `"\u123G"` / `"\uZZZZ"` must return `Err(JSON_ERR_SYNTAX)`).
  - `pub fn json_skip_value(tape: &JsonTape, idx: i64) -> i64` (line 502)
  - `pub fn json_count_tokens(tape: &JsonTape) -> i64` (line 513)
  - `pub fn json_object_find_key(src: const u8[], tape: &JsonTape, obj_idx: i64, key: const u8[]) -> i64` (line 531)

### 2.2 Existing Memory, Arena, VMem & Collections-Adjacent Stdlib Modules

#### `stdlib/std/vmem.zc` (`import "std/vmem"`, 258 lines, `extern "C"`)
- **Opaque types**: `VmemVec`, `FlatTape`, `SwissMap`, `CsrGraph`
- **Constants**: `TAPE_OBJECT_OPEN := 1u8`, `TAPE_ARRAY_OPEN := 3u8`, `CSR_INF := 2305843009213693951u64`
- **`VmemVec` API**: `vvec_open(reserve_bytes: u64, commit_gran: u64) -> VmemVec ! i32`, `vvec_push_u64(v, val) -> i32 ! i32`, `vvec_get_u64(v, idx) -> u64 ! i32`, `vvec_len_u64(v) -> u64`, `vvec_base_addr(v) -> u64`, `vvec_committed(v) -> u64`, `vvec_decommit(v, keep_bytes) -> i32 ! i32`, `vvec_close(v)`
- **`FlatTape` API**: `tape_open(max_nodes, str_reserve) -> FlatTape ! i32`, `tape_begin_container(t, kind) -> u64 ! i32`, `tape_push_i64(t, val) -> u64 ! i32`, `tape_end_container(t, open_idx) -> i32 ! i32`, `tape_skip_subtree(t, idx) -> u64`, `tape_count_containers_prefix(t, idx) -> u64`, `tape_len(t) -> u64`, `tape_close(t)`
- **`SwissMap` API**:
  - `pub fn smap_open(initial_cap: u64) -> SwissMap ! i32` (line 171)
  - `pub fn smap_put(m: SwissMap, key: u64, val: u64) -> i32 ! i32` (line 181)
  - `pub fn smap_get(m: SwissMap, key: u64) -> ?u64` (line 190)
  - `pub fn smap_del(m: SwissMap, key: u64) -> bool` (line 200)
  - `pub fn smap_len(m: SwissMap) -> u64` (line 204)
  - `pub fn smap_close(m: SwissMap)` (line 208)
- **`CsrGraph` API**: `csr_open(max_vertices, max_edges) -> CsrGraph ! i32`, `csr_build(g, num_v, const row_off: u32[], const col_tgt: u32[], const weights: u64[]) -> i32 ! i32`, `csr_tropical_sssp(g, src, out_dist: u64[]) -> i32 ! i32`, `csr_close(g)`

#### `stdlib/std/arena.zc` (`import "std/arena"`, 71 lines, `extern "C"`)
- **Opaque type**: `pub opaque BootArena`
- **API**: `arena_reserve(bytes: u64) -> BootArena ! i32`, `arena_carve_offset(a, bytes, align) -> u64 ! i32`, `arena_carve_ptr(a, bytes, align) -> *u8 ! i32`, `arena_used(a) -> u64`, `arena_remaining(a) -> u64`, `arena_is_sealed(a) -> bool`, `arena_seal(a) -> i32 ! i32`, `arena_release(a)`

#### `stdlib/std/mmap.zc` (`import "std/mmap"`, 75 lines, `extern "C"`)
- **Opaque type**: `pub opaque MappedFile`
- **API**: `mmap_open_ro(const path: u8[]) -> MappedFile ! i32`, `mmap_open_rw(const path: u8[], size_bytes: u64) -> MappedFile ! i32`, `mmap_len(mf) -> u64`, `mmap_read(mf, offset: u64, dst: u8[]) -> u64 ! i32`, `mmap_write(mf, offset: u64, const src: u8[]) -> u64 ! i32`, `mmap_sync(mf) -> i32 ! i32`, `mmap_close(mf)`

#### Other Pure-ZC & Specialized Existing Modules (20 Additional Modules = 31 Total)
| Module | Backing | Key Public Exports |
|---|---|---|
| `std/sort` | Pure ZC | `sort_i64(a: i64[])`, `sort_u64(a: u64[])` (PDQSort/ipnsort) |
| `std/stream` | Pure ZC | `StreamCursor`, `cursor_new`, `remaining`, `is_eof`, `skip`, `read_u8`, `read_u{16,32,64}_{be,le}_cur`, `read_slice` |
| `std/succinct` | Pure ZC | `BitVec`, `LoudsTree`, `popcount64`, `bitvec_*`, `rank1`/`rank0`, `select1`/`select0`, `louds_*` |
| `std/delta_state` | Pure ZC | `DeltaEntry`, `DeltaTable`, `delta_{new,clear,consolidate,insert,retract,get_weight,distinct,add,negate,equal}` |
| `std/cpu` | `extern "C"` + Pure ZC | `CpuTopology`, `topology`, `numa_nodes`, `p_cores`, `effective_cpus`, `cacheline_bytes`, `page_size_bytes`, `pin_thread`, `first_touch_numa`, `morton2d_*`, `choose_l1_tile` |
| `std/uma` | `extern "C"` | `UmaBuffer`, `TripleBuf`, `SeqLock`, `uma_*`, `tbuf_*`, `seqlock_*` |
| `std/dataplane` | `extern "C"` | `UmemChannel`, `umem_*`, `af_xdp_probe`, `pin_core` |
| `std/io_uring` | `extern "C"` | `IoUring`, `uring_*` |
| `std/nvme` | `extern "C"` | `NvmeRing`, `nvme_*` |
| `std/ultra_mem` | `cimport "zc_ultra_mem.h"` | `umem_*`, `cat_*`, `louds_*`, `for64_*`, `bitbuf_*`, `q8_4_*`, `q12_4_*`, `entity5_*`, `bipolar_*`, `schorr_waite_tree_sum` |
| `std/ai_infer` | `cimport "zc_ai_infer.h"` | `ai_u4_*`, `ai_moe_top2_route`, `ai_kv_*`, `ai_rmsnorm`, `ai_rope_apply`, `ai_gqa_attention_step`, `ai_argmax` |
| `std/bridge` | `cimport "zc_bridge_shm.h"` | `bridge_*`, `bridge_duplex_*` |
| `std/codec` | `cimport "zc_subbit_codec.h"` | `subbit_*`, `bitnet158_*`, `fp4_*`, `vq05_*`, `littlebit_*`, `linear_op_*` |
| `std/dbsp` | `cimport "zc_dbsp.h", "zc_table_state.h"` | `zset_*`, `dbsp_*`, `group_sum_*`, `reach_*`, `minmax_*`, `table_*` |
| `std/gpu` | `cimport "zc_gpu_runtime.h"` | `gpu_sram_*`, `gpu_discover`, `gpu_plan_shards_*`, `gpu_dyadic_*` |
| `std/interconnect` | `cimport "zc_quorum_spectral.h", "zc_ai_fabric.h"` | `bitnet_trop_*`, `hybrid_moe_*`, `kv_fp4_*`, `quorum_dbsp_*`, `fabric_quorum11_*` |
| `std/quorum` | `cimport "zc_quorum_spectral.h"` | `quorum11_*`, `codebook_u8_*`, `spectral_*` |
| `std/ring_algebra` | `cimport "zc_cldms.h"` | `trop_dbsp_*`, `odd_inv_*`, `coprime_stride_*`, `mont32_*`, `xor_swizzle`, `ntt_*`, `wht_i64`, `polymac_*`, `bilinear_fold_verify` |
| `std/sim` | `cimport "zc_sim_dst.h"` | `sim_*` |
| `std/zcrudp` | `cimport "zcrudp_fec_ge.h", "zcrudp_pacer_hull.h"` | `ZcrudpWireHdr`, `zcrudp_*` |

### 2.3 Planned New Modules & Frozen ABI Contract (M1 F23 + M4 F24)

- **7 New Pure-ZC Modules (M4 / F24)**: `stdlib/std/math.zc`, `stdlib/std/mem.zc`, `stdlib/std/collections.zc`, `stdlib/std/path.zc`, `stdlib/std/rand.zc`, `stdlib/std/hash.zc`, `stdlib/std/testing.zc`. (Currently **0 of 7 exist**; total `stdlib/std/*.zc` will grow from `31` -> `38`.)
- **27 Frozen C11 Shim Primitives (M1 / F23 / Interface Contract §2, `PROJECT.md:97-132`)**:
  - `ZC_STD_NEED_IO`: `zc_std_print_i64`, `zc_std_stderr_write`, `zc_std_stdin_read`, `zc_std_stdin_read_line` (+ existing `zc_std_stdout_write`)
  - `ZC_STD_NEED_ENV`: `zc_std_env_get`, `zc_std_cwd`, `zc_std_exit` (+ existing `zc_std_env_init`, `zc_std_env_args_count`, `zc_std_env_arg_copy`)
  - `ZC_STD_NEED_FS`: `zc_std_fs_write_file_bytes` (must allow `data_len == 0`!), `zc_std_fs_append_file_bytes`, `zc_std_fs_remove`, `zc_std_fs_rename`, `zc_std_fs_mkdir`, `zc_std_fs_exists`, `zc_std_file_open` (`mode`: `0=read, 1=write_trunc, 2=append, 3=read_write`), `zc_std_file_read`, `zc_std_file_write`, `zc_std_file_close`
  - `ZC_STD_NEED_TIME`: `zc_std_sleep_ns`, `zc_std_wall_clock_ns` (+ existing `zc_std_now_ns`)
  - `ZC_STD_NEED_NET`: `zc_std_udp_bind_ipv4`, `zc_std_udp_send_to_ipv4`, `zc_std_udp_recv_from_ipv4`, `zc_std_tcp_listen_ipv4`, `zc_std_tcp_accept`, `zc_std_tcp_connect_ipv4`, `zc_std_tcp_read`, `zc_std_tcp_write`, `zc_std_tcp_close`

---

## 3. C11 Runtime, Shim Architecture & Peak-RAM Forensics (F15, F27–F31)

### 3.1 `zc_std_print_i64` (`csrc/zclang_std_shim.c:250-252`, F27)
- **Current code**:
  ```c
  void zc_std_print_i64(const char *label, int64_t val) {
      printf("%s: %" PRId64 "\n", (label != NULL) ? label : "(null)", val);
  }
  ```
- **Forensic cause of `+128 KiB` RSS**: On glibc/Linux, `printf` invokes internal buffered stdio / locale machinery (`__libc_malloc` inside `libc.so.6`, which notably bypasses ELF `--wrap=malloc` PLT interposition!), bumping `ru_maxrss` from **`384 KiB` -> `512 KiB`** (`+128 KiB`). In contrast, `fwrite` (confirmed by both `c_fwrite` and `zc_stdout_wr`) stays at **`384 KiB`** (`+0 KiB`).
- **F27 contract**: Stack-formatted decimal + `fwrite` gives `ru_maxrss(zc_print_i64) == ru_maxrss(zc_noio)` (within `<= +16 KiB` cross-host tolerance) and `0` heap allocations.

### 3.2 Monolithic `zclang_std_shim.c` `.bss` Leak & Selective Gating (F28)
- **Current linkage (`zclang/driver.py:2350-2360`)**: Any `.zc` program with ANY `zc_std_*` extern symbol compiles and links the entire `csrc/zclang_std_shim.c` (`4,245` lines).
- **Executable vs `--emit-lib`**:
  - Executables pass `-Wl,--gc-sections` (`zclang/driver.py:1727-1731`), so unused shim `.bss.*` sections are dead-stripped (`io_exe` has `8 B` `.bss`).
  - **`--emit-lib` (`.a` / `.so`)** does **NOT** dead-strip shim pools (`plan_emit_lib_commands`, `zclang/driver.py:1966-2119`):
    - `size -B libt3.a` = **`8,286,816 B` (`7.90 MiB` / `8.29 MB`) `.bss`**!
    - `size -B libt3.so` = **`8,287,344 B` (`7.90 MiB` / `8.29 MB`) `.bss`**!
    - Verified breakdown via `readelf -SW libio.a`:
      - `.bss.g_zc_uring_pool`: `0x6f6000` (`7,299,072 B`)
      - `.bss.g_zc_io_ring_pool`: `0x0c6600` (`812,544 B`)
      - `.bss.g_zc_nvme_pool`: `0x00da00` (`55,808 B`)
      - Remaining 12 static pools (`tbuf`, `umem`, `csr`, `tape`, `seqlock`, `smap`, `uma`, `udp`, `vvec`, `arena`, `mmap`, `env` + locks): `~119 KiB`.
- **Also verified via `--print-cc-cmd`**: Currently omits `-DZC_STD_SELECTIVE` / `-DZC_STD_NEED_*`, omits `-ffunction-sections -fdata-sections` on the generated user `.c` TU, and omits `-Wl,--as-needed` before `-lpthread -lm`.
- **F28 contract**:
  - Compiling `csrc/zclang_std_shim.c` WITHOUT `-DZC_STD_SELECTIVE` stays 100% backward-compatible.
  - Compiling a `std/io`-only library via `./bin/zc --emit-lib -o libfoo.a` (and `.so`) emits **`total .bss < 65,536 B`** (actual expected `<= 4,096 B`, vs `8,286,816 B` baseline — a `>125x` reduction!).
  - `--print-cc-cmd` on a `std/io`-only program includes `-Wl,--as-needed` (on ELF) and selective shim flags (`-DZC_STD_SELECTIVE` + `-DZC_STD_NEED_IO`, without `ZC_STD_NEED_URING`/`ZC_STD_NEED_NVME`).

### 3.3 Runtime Data-Structure Peak-RAM Optimizations (F29)
- **`ZcSwissMap` (`csrc/zc_vmem.h:864-933`, `csrc/zclang_std_shim.c:2768-2908`, `csrc/zclang_std_shim_inline.h`)**:
  - Currently allocates **2 separate `ZcVmemRegion`s** (`m->ctrl` + `m->slots`), wasting an extra OS page per map (`+4 KiB` x86-64 / `+16 KiB` ARM64) and an extra VMA, plus takes `g_zc_smap_lock` on every `zc_std_smap_get/put`.
  - F29 merges `ctrl` + `slots` into **1 `ZcVmemRegion`** and adds an inline lockless fast path in `csrc/zclang_std_shim_inline.h`.
  - Measurable opaque-box properties: (a) `std/vmem` `smap_*` functional + stress correctness (insert/update/delete/tombstone reuse/rehash across 16 -> 65,536 entries) with 0 heap allocations (`--wrap=malloc`) and low RSS; (b) `csrc/test_vmem.c` passes `-O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` + UBSan.
- **`zc_fbip_slab_init` (`csrc/zc_inplace_mutation.h:797-818`)**:
  - Currently executes eager `memset(buf, 0, req)` (line 811), faulting all `96 KiB` of `zc_fbip_buf[4096 * 24]` emitted in `zclang/codegen_c11.py:4089-4092`.
- **`ZcPackBuffer` (`csrc/zc_packed_compact.h:303-391`)**:
  - Currently executes eager `memset(external_aligned_buf, 0, cfg.capacity_bytes)` (line 358), faulting all `256 KiB` of `zc_pack_arena[262144]` (`zclang/codegen_c11.py:4104-4105`).
- **`ZcBootArena` (`csrc/zc_boot_arena.h:216-250`)**:
  - Currently forces minimum `128 B` alignment on every `zc_boot_arena_carve` (doubling RAM for 64 B objects!). F29 adds `zc_boot_arena_carve_aligned` for compact single-threaded alignment.

### 3.4 Large Non-`main` `.bss`-Promoted Buffers (F31)
- Currently `zclang/codegen_c11.py:263` (`_STATIC_BUF_THRESHOLD = 4096`) promotes local arrays `>= 4 KiB` into `static _Alignas(128)` `.bss` buffers that remain resident across disjoint sequential function calls.
- Live measurement of 2 sequential functions each touching a `256 KiB` local array (`zc_big_2x256k`): `.bss = 524,416 B`, `ru_maxrss = 896 KiB` (`384 + 512 KiB`).
- With F31 (`madvise(MADV_DONTNEED)` on function exit or disjoint-scope buffer overlay for `>= 64 KiB` non-`main` `.bss`-promoted arrays), running 4 sequential non-`main` functions each touching a `256 KiB` array (`1,024 KiB` cumulative) must keep `ru_maxrss` near `baseline + 256 KiB` (strictly `< baseline + 640 KiB`, vs `baseline + 1,024 KiB` unoptimized!).

### 3.5 Benchmarks & Zero-Malloc Verification (`benchmarks/zc_vs_c_vs_rust.py`, `scripts/zc_ci_verify.py`, F15, F30)
- **Host tool availability**:
  - `gcc`: `/usr/bin/gcc` (`13.3.0`)
  - `clang`: `/usr/bin/clang` (`18.1.3`)
  - `rustc`: `/opt/cargo/bin/rustc` (present!)
  - `size`: `/usr/bin/size` (GNU Binutils `2.42`)
  - `readelf`: `/usr/bin/readelf` (GNU Binutils `2.42`)
  - `nm`: `/usr/bin/nm`
  - `objdump`: `/usr/bin/objdump`
  - `cmake`: `/usr/bin/cmake`, `ctest`: `/usr/bin/ctest`
  - `python3`: `/opt/pyenv/shims/python3` (`3.12.16`, stdlib only)
  - `/usr/bin/time`: **ABSENT**
  - `/proc/self/status`: **PRESENT** (exposes `VmSize`, `VmHWM`, `VmRSS`, `RssAnon`, `RssFile`)
- **`benchmarks/zc_vs_c_vs_rust.py` invocation**: `python3 -B benchmarks/zc_vs_c_vs_rust.py` (currently takes no CLI filter flags; runs Groups A–E in ~60–120s). Note `C1` (`benchmarks/zc_vs_c_vs_rust.py:1501-1502`) currently reserves and `memset`-prefaults `2 MiB` even though each batch of `4096 x 64 B` needs only `256–512 KiB` (F30 fixes this and adds `(Median ms, Peak ru_maxrss, VmHWM, USS, MiB·s)` + geometric mean + dynamic `SwissMap` vs C vs Rust `HashMap`).
- **`scripts/zc_ci_verify.py` gates**:
  - `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit` (static regex check across all `csrc/*.h` + `zclang_std_shim.c` + `zclang_ffi_helpers.c` + `native_zc/zc_native.c`)
  - `python3 -B scripts/zc_ci_verify.py --wrap-malloc-test` (compiles `WRAP_TRAP_C` with `setvbuf(..., _IONBF, 0)` + `__wrap_{malloc,calloc,realloc,free} -> abort()`, runs negative self-check, then runs all 20 `WRAP_MALLOC_TARGETS` C11 tests)
  - `python3 -B scripts/zc_ci_verify.py --check-docs-truth`
- **F15 baseline defects confirmed at exact lines**:
  - `csrc/zc_ai_infer.h:314` (`-Werror=stringop-overflow=` under GCC 13.3 on `qbuf[j + ZC_AI_U4_BYTES_PER_GROUP]`)
  - `csrc/test_supercore.c:231` (`st_sparse.prefetches_issued > 0u` flaky under `--wrap-malloc-test`)
  - `tests/test_compiler_core.py:735` (unconditional `lean` invocation fails when `lean` is absent)

---

## 4. Recommended OS Memory & ELF Inspection Utilities for `tests/e2e_suite/harness.py`

All utilities are 100% Python stdlib-only (no third-party packages) and leave the repo working tree completely clean:

### 4.1 Per-Child Peak-RAM Probe (`measure_peak_rss_kib`)
**DO NOT** use `subprocess.Popen` + `os.wait4` or `resource.getrusage(RUSAGE_CHILDREN)` directly from Python on Linux — Python's `11.5 MiB` RSS pollutes child `ru_maxrss` via `fork()`.

Instead, lazily compile a tiny C helper (`_zc_wait4_probe`) **once per test runner session** inside a session-scoped `tempfile.TemporaryDirectory`:
```c
#define _GNU_SOURCE
#include <spawn.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
extern char **environ;
int main(int argc, char **argv) {
    if (argc < 2) return 2;
    pid_t pid = 0;
    if (posix_spawn(&pid, argv[1], NULL, NULL, &argv[1], environ) != 0) return 127;
    int status = 0;
    struct rusage ru;
    if (wait4(pid, &status, 0, &ru) < 0) return 126;
    int ec = WIFEXITED(status) ? WEXITSTATUS(status)
                               : (WIFSIGNALED(status) ? 128 + WTERMSIG(status) : 1);
    fprintf(stderr, "\n__ZC_WAIT4_RC=%d\n__ZC_WAIT4_MAXRSS_KIB=%ld\n", ec, ru.ru_maxrss);
    return 0;
}
```
- **Why this is ideal**:
  - `ru_maxrss` on Linux is in **KiB** (`ru.ru_maxrss` exact integer, `0 KiB` variance across repeated runs in our verification!).
  - Captures child's real stdout untouched while returning `(returncode, maxrss_kib, stdout, child_stderr)` cleanly (strip the two `__ZC_WAIT4_*` trailer lines from stderr).
  - Supports **relative delta assertions** (`rss(target) <= rss(baseline) + margin_kib`), which remain rock-solid across different Linux kernels, glibc versions, and x86-64/ARM64 page sizes!
  - Optional: can also probe `/proc/<pid>/status` (`VmHWM`) for longer-running children, though for sub-millisecond binaries `wait4()`'s kernel-reaped `ru_maxrss` is strictly more reliable because `/proc/<pid>` disappears on exit.

### 4.2 ELF `.bss` & Section Inspector (`measure_elf_bss_bytes`)
- **Primary method (`size -B <path>`)**: Works identically across executables, `.o`, `.so`, AND `.a` archives (automatically sums all `.bss` and `.bss.*` `NOBITS` sections across every archive member!).
  ```python
  # Parse `size -B`: skip header line ("text data bss dec hex filename"), sum col[2]
  ```
- **Secondary / cross-check method (`readelf -SW <path>`)**:
  - **CRITICAL GOTCHA**: Because `-fdata-sections` names sections `.bss.<symbol>` (e.g., `.bss.g_zc_uring_pool`), NEVER match only `name == ".bss"`! Match `type == "NOBITS"` AND `(name == ".bss" or name.startswith(".bss."))` and parse the hex `Size` column.
- **Dynamic library check (`readelf -d <exe>`)**: Parse `(NEEDED)` lines to verify `-Wl,--as-needed` does not pull unused shared libraries into minimal executables.

### 4.3 Zero-Malloc Linker Trap Helper (`compile_zc_with_wrap_malloc`)
- Reuse the exact proven Linux ELF pattern from `scripts/zc_ci_verify.py:221-253` & `tests/test_perf_kernels.py:137-161`:
  - Pass a temporary `wrap_trap.c` containing `__wrap_malloc`, `__wrap_calloc`, `__wrap_realloc`, `__wrap_free` -> `abort()` (plus optional `setvbuf(stdout/stderr, NULL, _IONBF, 0)` constructor) alongside the `.zc` source and `--cflag=-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free`.
  - Include a negative self-check in Tier 2 proving a C file that calls `malloc(16)` actually aborts with non-zero exit code!

### 4.4 Verified Baseline Numbers Summary Table (This Host)

| Artifact / Workload | Pre-Opt Baseline (Measured Today) | Target After M1–M3 | Recommended E2E Assertion |
|---|---|---|---|
| `zc_noio` (`fn main() -> i32 { 0i32 }`) | `384 KiB` RSS, `8 B` `.bss`, `15.6 KiB` unstripped | `~384 KiB` RSS | Baseline reference `B_RSS` |
| `zc_print_i64` (`import "std/io"`, `print_i64`) | **`512 KiB` RSS (`+128 KiB`)** | **`384 KiB` RSS (`+0 KiB`)** (F27) | `rss(zc_print_i64) <= rss(zc_noio) + 32 KiB` (fails today by `+128 KiB`, passes after F27!) |
| `zc_stdout_wr` (`import "std/io"`, `stdout_writeln`) | `384 KiB` RSS (`+0 KiB`) | `384 KiB` RSS | `rss(zc_stdout_wr) <= rss(zc_noio) + 32 KiB` |
| `--emit-lib` `libio.a` (`import "std/io"`) | **`8,286,816 B` (`7.90 MiB`) `.bss`** | **`< 64 KiB` `.bss`** (F28) | `measure_elf_bss_bytes(lib_a) < 65_536` (fails today at 8.29 MB, passes after F28!) |
| `--emit-lib` `libio.so` (`import "std/io"`) | **`8,287,344 B` (`7.90 MiB`) `.bss`** | **`< 64 KiB` `.bss`** (F28) | `measure_elf_bss_bytes(lib_so) < 65_536` |
| `--emit-lib` `libpure.a` (no stdlib shim) | `0 B` `.bss` | `0 B` `.bss` | `measure_elf_bss_bytes(lib_pure) <= 1024` |
| `zc_big_4x256k` (4 sequential 256 KiB non-`main` arrays) | `~1,408 KiB` RSS (`B_RSS + 1,024 KiB`) | `~640 KiB` RSS (`B_RSS + 256 KiB`) (F31) | `rss(zc_big_4x256k) <= rss(zc_noio) + 640 KiB` (proves non-cumulative physical pages!) |
| `zc_smap_1k` (`std/vmem` `SwissMap`, 1,000 keys) | `512 KiB` RSS, `12,320 B` `.bss` | `<= 512 KiB` RSS, 1 VMA/map (F29) | `rss <= rss(zc_noio) + 256 KiB` + `--wrap=malloc` 0-heap pass |

---

## 5. Concrete Tier 1 & Tier 2 Test Designs for A5 (Stdlib) & A6 (Peak-RAM / Runtime)

### 5.1 Tier 1 — Feature Coverage (Happy Paths)

#### Area A5: Everyday Zero-Malloc Standard Library (`tier1_cli_stdlib_docs.py` — 8+ tests)
1. **`t1_a5_io_stdout_stderr_stdin`**:
   - Compile & run a ZC program using `import "std/io"` (`print_i64`, `stdout_write`, `stdout_writeln`) PLUS Contract §2 `extern "C"` `zc_std_stderr_write`, `zc_std_stdin_read`, `zc_std_stdin_read_line`.
   - Pipe `"hello world\nsecond line\n"` to stdin; verify exact stdout (`ans: 42`, echoed stdin lines), exact stderr, exit `0`, and `--wrap=malloc` 0-heap!
2. **`t1_a5_env_args_envvar_cwd_exit`**:
   - Compile & run ZC program using `import "std/env"` (`args_count`, `arg_copy`) + Contract §2 `zc_std_env_get`, `zc_std_cwd`, `zc_std_exit`.
   - Pass CLI args `["--mode", "fast"]` and env `ZC_E2E_KEY=hello_zc`, run in `tmp_dir`; assert arg decoding, env value match, `cwd == str(tmp_dir)`, and explicit exit code `42` via `zc_std_exit(42)`.
3. **`t1_a5_fs_lifecycle_and_file_handle`**:
   - Use `import "std/fs"` (`fs_write_file`, `fs_read_file_into`, `fs_file_exists`, `fs_file_size`) + Contract §2 `zc_std_fs_{write_file_bytes,append_file_bytes,mkdir,rename,remove,exists}` + `zc_std_file_{open,write,read,close}`.
   - Test mkdir -> create empty 0-byte file (`fs_write_file(p, empty)` -> `Ok(0)`) -> write -> append -> rename -> open/read via `zc_std_file_*` -> close -> remove -> `!exists`.
4. **`t1_a5_string_fmt_json_pipeline`**:
   - Use `import "std/string"`, `import "std/fmt"`, `import "std/json"`, `import "std/sort"`.
   - Format JSON payload with `FmtBuf` (`fmt_push_bytes/i64/u64/hex/bool`), parse into `JsonTape` (`json_parse_tape`), verify `json_object_find_key`, `json_skip_value`, `str_parse_i64`, `str_hash_fnv1a` reference vectors (`""` -> `0xCBF29CE484222325`, `"foobar"` -> `0x85944171F73967E8`), `str_count_byte`, and `sort_i64`/`sort_u64`.
5. **`t1_a5_time_monotonic_sleep_wallclock`**:
   - Use `import "std/time"` (`now_ns`, `elapsed_ns`, `elapsed_ms`) + Contract §2 `zc_std_sleep_ns` (sleep 10 ms = `10_000_000 ns`) + `zc_std_wall_clock_ns` (assert `> 1_700_000_000_000_000_000` Unix epoch ns, i.e., post-2023) and monotonic `elapsed_ns >= 5_000_000`.
6. **`t1_a5_net_udp_and_tcp_loopback_ipv4`**:
   - Exercise existing `import "std/net"` (`udp_bind_loopback(0)`, `udp_local_port`, `udp_send_loopback`, `udp_recv`, `udp_close`) AND Contract §2 IPv4 UDP (`zc_std_udp_{bind,send_to,recv_from}_ipv4` with `0x7F000001u32`, port `0` ephemeral) + TCP loopback (`zc_std_tcp_{listen_ipv4,connect_ipv4,accept,write,read,close}`) in one process (non-blocking connect->accept->echo or 2-process loopback!). *Note: Single-process loopback TCP works cleanly on Linux because `listen` + `connect` completes in kernel backlog before `accept`!*
7. **`t1_a5_vmem_swissmap_and_arena`**:
   - Exercise `import "std/vmem"` (`vvec_*` address stability + decommit, `smap_*` put/get/update/del/rehash over 2,000 entries, `tape_*`, `csr_*`) + `import "std/arena"` (`arena_reserve`, `arena_carve_offset`, `arena_seal`, `arena_release`).
8. **`t1_a5_new_m4_pure_zc_modules_audit`**:
   - Assert all 7 new M4 modules (`stdlib/std/{math,mem,collections,path,rand,hash,testing}.zc`) exist, pass `--strict-syntax`, pass `./bin/zc fmt --check`, contain 0 `malloc`/`calloc`/`realloc`/`free`, and can each be imported cleanly (`import "std/<m>"` + `import "std/<m>" as mod`) in a compiled ZC program!

#### Area A6: Peak-RAM Footprint, Static `.bss` & Runtime Efficiency (`tier1_cli_stdlib_docs.py` — 6+ tests)
1. **`t1_a6_print_i64_no_printf_rss_bloat`** (F27):
   - Compile `zc_noio` and `zc_print_i64` (`--opt O3 --strict-syntax`). Measure both via C `wait4` probe (median of 3 runs).
   - Assert exact stdout `"ans: 42\n"` AND `rss(zc_print_i64) <= rss(zc_noio) + 32 KiB` (eliminates the `+128 KiB` `printf` RSS bloat!) AND passes `--wrap=malloc`!
2. **`t1_a6_emit_lib_selective_shim_bss_bound`** (F28):
   - Compile `std/io`-only library with `--emit-lib -o libfoo.a` AND `--emit-lib -o libfoo.so`.
   - Assert `measure_elf_bss_bytes(libfoo.a) < 65_536` AND `measure_elf_bss_bytes(libfoo.so) < 65_536` (down from `8,286,816 B` = `7.90 MiB`!).
   - Also check `--print-cc-cmd` on a `std/io`-only binary contains `-DZC_STD_SELECTIVE` and `-DZC_STD_NEED_IO` (and does NOT define `ZC_STD_NEED_URING`) and includes `-Wl,--as-needed`.
3. **`t1_a6_zero_malloc_audit_and_wrap_trap`** (F15, F27, F28):
   - Run `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit` -> exit `0`.
   - Compile and run a multi-module ZC program (`std/io`, `std/fmt`, `std/string`, `std/json`, `std/vmem`, `std/sort`) linked with `--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free` trap -> exit `0`!
4. **`t1_a6_swissmap_single_region_and_rss`** (F29):
   - Run a ZC `std/vmem` `SwissMap` workload (`4,096` keys insert/get/del/re-insert) under the C `wait4` probe + `--wrap=malloc`.
   - Also compile & run `csrc/test_vmem.c` + `csrc/test_boot_arena.c` + `csrc/test_packed_compact.c` + `csrc/test_inplace_mutation.c` with `gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` (verifying single-region `ZcSwissMap`, lazy slab/pack init, and `zc_boot_arena_carve_aligned` compile and pass cleanly!).
5. **`t1_a6_gcc13_baseline_and_supercore_determinism`** (F15):
   - Compile `csrc/test_ai_infer.c` (includes `csrc/zc_ai_infer.h:314`) and `csrc/test_supercore.c` under GCC 13.3 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -pthread -lm` and run `test_supercore` under `--wrap=malloc` 3 consecutive times -> 3/3 pass with 0 flakes!
6. **`t1_a6_large_bss_scope_hygiene`** (F31):
   - Compile a ZC program with 4 sequential non-`main` functions, each declaring and touching a `256 KiB` local array (`u8[262144]`), returning checksums so nothing is DCE'd.
   - Measure `ru_maxrss` via C `wait4` probe: assert `rss <= rss(zc_noio) + 640 KiB` (proving physical pages are released via `MADV_DONTNEED` or overlaid instead of accumulating all `1,024 KiB`!).
7. **`t1_a6_benchmark_suite_memory_metrics_check`** (F30):
   - Check that `benchmarks/zc_vs_c_vs_rust.py` compiles cleanly (`py_compile`), no longer contains the C1 `memset(a.base, 0, 2ULL * 1024ULL * 1024ULL)` 2 MiB over-prefault bug, and exposes memory metrics (`ru_maxrss` / `VmHWM` / `USS` / `MiB` / `SwissMap`). *(Avoid running the full 2-minute benchmark suite inside Tier 1 fast runs; reserve live targeted execution for Tier 4!)*

### 5.2 Tier 2 — Boundary, Error & Adversarial Cases

#### Area A5 Boundaries (`tier2_parser_cli_stdlib_docs.py` — 7+ tests)
1. **`t2_a5_fs_zero_byte_and_error_paths`**:
   - Write 0-byte file (`fs_write_file` / `zc_std_fs_write_file_bytes` with `len=0`) -> `Ok(0)`, `fs_file_size == 0`, `fs_read_file_into` -> `Ok(0)`.
   - Attempt read into undersized buffer -> `Err(FS_ERR_RANGE)` (`-34`).
   - Attempt open/remove nonexistent path -> negative error `< 0`.
   - Embedded NUL byte in path (`b"/tmp/bad\x00path"`) -> rejected with `-22` (`-EINVAL`), never silently truncated!
2. **`t2_a5_json_unicode_escape_and_limits`**:
   - Valid escapes (`"\"\\\/\b\f\n\r\t\u0041\u1aBc"`) -> `Ok(...)`.
   - **Invalid `\uXXXX` escapes** (`"\u123G"`, `"\uZZZZ"`, `"\u123"`, `"\u"`) -> MUST return `Err(JSON_ERR_SYNTAX)` (fails today because `stdlib/std/json.zc:114-118` skips hex validation!).
   - Nesting depth `33` (`JSON_MAX_DEPTH = 32`) -> `Err(JSON_ERR_DEPTH)` (`-3`).
   - Trailing garbage (`123 456`) -> `Err(JSON_ERR_TRAILING)` (`-4`).
   - Unescaped control char `< 0x20` inside string -> `Err(JSON_ERR_SYNTAX)`.
3. **`t2_a5_string_fmt_overflow_and_i64_extremes`**:
   - `str_parse_i64`: `""`, `"   "`, `"+"`, `"-"`, `"9223372036854775807"` (`i64::MAX`), `"-9223372036854775808"` (`i64::MIN`), `"9223372036854775808"` (`Err(STR_ERR_OVERFLOW)`), `"-9223372036854775809"` (`Err(STR_ERR_OVERFLOW)`).
   - `FmtBuf`: fill exactly `4096` bytes (`!overflow`), push 1 more byte -> `false` and `fmt_is_overflow(&fb) == true` (sticky), then `fmt_reset(&fb)` clears overflow.
4. **`t2_a5_env_missing_and_small_buffer`**:
   - `arg_copy(-1, ...)`, `arg_copy(999, ...)` -> `Err(-2)` (`-ENOENT`); undersized `dst` -> `Err(-34)` (`-ERANGE`).
   - `zc_std_env_get` on nonexistent env var -> `-1`; on existing env var with `out_cap < value_len` -> `-2`.
   - `zc_std_cwd` with `out_cap == 1` -> `< 0` error (no buffer overrun!).
5. **`t2_a5_io_stdin_eof_and_line_truncation`**:
   - Empty stdin (`""`) -> `zc_std_stdin_read` returns `0`, `zc_std_stdin_read_line` returns `0`.
   - Overlong line exceeding `cap` (e.g., 64 bytes into 8-byte buffer) -> `zc_std_stdin_read_line` returns `-2` without writing out of bounds (verify under `--sanitize=ubasan`!).
6. **`t2_a5_net_timeout_and_bad_handles`**:
   - `udp_set_recv_timeout_ms(s, 20)` + `udp_recv` with no sender -> returns `Err(<0)` cleanly within bounded wall time (no hang).
   - `zc_std_tcp_accept` with `timeout_ms=20` on idle listener -> returns `< 0` cleanly (no hang).
   - `zc_std_tcp_read(-1, ...)` / `zc_std_file_read(-1, ...)` / `zc_std_file_close(99999)` -> negative error, no crash!
7. **`t2_a5_arena_seal_and_vmem_bounds`**:
   - `arena_seal(a)` -> subsequent `arena_carve_offset` / `arena_carve_ptr` MUST return `Err(...)` (TigerBeetle sealed invariant!).
   - `vvec_get_u64` out of bounds -> `Err(-34)`.
   - `smap_del` nonexistent key -> `false`; repeated `smap_put` + `smap_del` cycles (tombstone stress) preserves exact `smap_len` and lookups.

#### Area A6 Boundaries (`tier2_soundness_safety.py` — 5+ tests)
1. **`t2_a6_wrap_malloc_negative_selfcheck`**:
   - Prove the harness's `--wrap=malloc` trap ACTUALLY aborts (exit != 0) when a tiny C test intentionally calls `malloc(16)` — guaranteeing zero-malloc E2E tests are never vacuous!
2. **`t2_a6_shim_backward_compat_without_selective_macro`**:
   - Compile `csrc/zclang_std_shim.c` directly WITHOUT `-DZC_STD_SELECTIVE` under `gcc -std=c11 -O3 -Wall -Wextra -Werror -c` -> exit `0` (verifies Interface Contract §1 backward compatibility!).
3. **`t2_a6_shim_selective_io_only_zero_pool_bss`**:
   - Compile `csrc/zclang_std_shim.c` WITH `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` under `gcc -std=c11 -O3 -Wall -Wextra -Werror -c` -> exit `0`, AND `size -B` on the resulting `.o` has `.bss <= 256 B` (0 bytes of static pools!).
4. **`t2_a6_huge_static_bss_rejected_at_compile_time`** (F14):
   - Compile `[0u8; 9999999999999]` (10 TB static array) via `./bin/zc --check-only --strict-syntax` -> non-zero exit with clean frontend RAM/AARA error (not OOM crash or broken C output!).
5. **`t2_a6_swissmap_rehash_and_tombstone_no_leak`**:
   - Insert 16,384 keys, delete 15,000 keys, re-insert 15,000 new keys in `std/vmem` `SwissMap`, close, repeat 5x in a loop -> `ru_maxrss` remains bounded (no leaked `mmap` regions across `smap_close` / rehash!).

---

## 6. Key Gotchas for Test Writers

1. **NEVER use `mut T[]` or `let` or `match` or `::` in test `.zc` code**: Always pass `--strict-syntax` on every positive ZC test! Mutable slice = `T[]`, read-only slice = `const T[]`, binding = `:=`, variant access = `JsonKind.ObjStart`.
2. **Use `ZC_RT_CACHE_DIR=<session_tmp>/rt_cache`** in the test harness so shim `.o` compilation is cached inside the test temp directory (fast test runs AND zero `.zc-cache/` pollution in the repo root!).
3. **Never write to repo directories**: Always pass `-o <tmp>/...` and run `zc build`/`zc test` inside `tmp` subdirectories so `git status` remains 100% clean after every run.
4. **Prevent GCC `-O3` DCE in Peak-RAM tests**: Always compute and check/print a data-dependent checksum over touched buffers (e.g., `if acc == expected { 0i32 } else { 1i32 }`) so GCC `-O3` never optimizes away buffer allocation/writes!
5. **Single-process TCP loopback safety**: Always set `timeout_ms` on `accept` and `udp_recv` in tests, bind port `0` (ephemeral OS-assigned port, never hardcode ports like `8080`!), and wrap cleanup with `defer` (in M2+ tests) or explicit `close` so parallel/repeated runs never suffer `EADDRINUSE` or hangs.
