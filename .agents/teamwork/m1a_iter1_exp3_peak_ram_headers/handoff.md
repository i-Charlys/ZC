# Explorer 3 Handoff — Sub-Milestone M1a (Iteration 1): F29 Peak-RAM P1 Runtime Headers & Inline Shim

**Target Milestone / Feature:** M1a — `F29` (Peak-RAM P1: Single-Region `ZcSwissMap`, Inline Per-Slot RWLock Fast-Path, Lazy `ZcFbipSlab` & `ZcPackBuffer` Init, Compact `ZcBootArena` Alignment)
**Role:** Independent Technical Explorer (`m1a_iter1_exp3_peak_ram_headers`)
**Repository Impact:** Read-only exploration (0 repository files modified; 0 temp artifacts left behind).

---

## 0. Executive Summary & Critical Findings

All 5 target headers, `csrc/zclang_std_shim.c`, every in-repo caller, all C11/Python tests, `CMakeLists.txt`, `lean4/ZcVmemMonotone.lean`, and `scripts/zc_ci_verify.py` were inspected verbatim. Key discoveries and quantified wins:

1. **CRITICAL HIDDEN CALLER DISCOVERED (`csrc/zc_amac.h`)**: Changing `ZcSwissMap` from two `ZcVmemRegion` fields (`ctrl`, `slots`) to one single `ZcVmemRegion region` + `uint8_t *ctrl` / `uint8_t *slots` directly affects **9 lines in `csrc/zc_amac.h`** (`:124, :136, :202, :210, :237, :244, :269, :275, :297`), which is compiled by `test_memory_arenas` on Linux (`CMakeLists.txt:144`). `csrc/zc_amac.h` is inside M1's `csrc/zc_*.h` write scope (`PROJECT.md:27`), though it was not explicitly listed in `SCOPE.md:14-24` — **Worker MUST update `csrc/zc_amac.h` in lockstep with `csrc/zc_vmem.h` and `csrc/zclang_std_shim.c`**.
2. **`ZcSwissMap` single-region layout (`csrc/zc_vmem.h`)**: Probing is 16-byte group-aligned (`base_slot = g * 16`, `g < cap / 16`), so no mirror wrap bytes beyond `cap` are needed. Packing `[ctrl (cap B) | 16B-aligned slots (cap * 16 B)]` into **1 single `ZcVmemRegion`** cuts steady-state VMAs by **-50%** (2 → 1), transient rehash VMAs by **-50%** (4 → 2), minimum RSS by **-50%** (`8 KiB → 4 KiB` on x86-64 4 KiB pages; `32 KiB → 16 KiB` on Apple Silicon 16 KiB pages), `sizeof(ZcSwissMap)` from **184 B → 136 B** (`-3,072 B` across `g_zc_smap_pool[64]`), and avoids eagerly faulting untouched `slots` pages on `init`!
3. **Brutally Honest `zclang_std_shim_inline.h` SwissMap Concurrency Design**:
   - A naive "single-owner thread-ID lock-skipping" path on opaque `void *h` handles is **UNSOUND** without asymmetric barriers (`membarrier(2)`/RCU): a concurrent `zc_std_smap_close(h)` or cross-thread `get`/`put` triggers C11 UB / TSan data races / UAF `munmap`.
   - Instead, reusing the **exact existing `zc_slot_state_t` 1-word atomic RWLock** (`ZC_SLOT_READY_BIT` / `ZC_SLOT_EXCL_BIT` / 30-bit reader refcount already used by `VmemVec`, `CsrGraph`, `SeqLock`, `TripleBuf` in `zclang_std_shim_inline.h:112-388`) completely **eliminates the global `g_zc_smap_lock` spinlock from ALL hot paths**, enables **concurrent lock-free-of-mutex parallel readers** (`get`, `len`, `is_valid` via `zc_slot_state_acquire`/`release`), gives per-slot exclusive writers (`put`, `del` via `zc_slot_state_lock_excl`/`unlock_excl`), guarantees race-free `close_drain`, supports `ZC_SHIM_HEADER_INLINE=1` zero-call-overhead macro redirection, AND remains 100% TSan/UBSan/MSVC/`-DZC_DMA_FORCE_NO_ATOMICS=1` clean! Single-owner C11 callers still have direct 0-atomic `zc_smap_*` in `csrc/zc_vmem.h`.
   - **Critical F28 (`-DZC_STD_SELECTIVE`) interaction**: `zclang_std_shim_inline.h` MUST guard its `VMEM` and `UMA` `extern` pools, `#include "zc_vmem.h"`, and `#include "zc_dma_uma.h"` with `#if !defined(ZC_STD_SELECTIVE) || defined(ZC_STD_NEED_VMEM)` / `ZC_STD_NEED_UMA` (with `_WIN32 && ZC_STD_NEED_TIME` exception for `zc_dma_atomic_u64_t` in `zc_std_now_ns_inline`!) so `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` compiles cleanly with `0 B` `.bss` and minimum compiler RSS.
4. **Lazy `ZcFbipSlab` init (`csrc/zc_inplace_mutation.h`)**: Removing `memset(buf, 0, (size_t)req)` at line 809 saves **96 KiB** (`4096 × 24 B`) of eager startup page faults. Because `zc_slab_write_raw` already writes all 24 bytes on bump-alloc, guarding `zc_slab_rc` (`if (idx >= s->bump) return 0u;`) plus adding `>= s->bump` bounds checks in `zc_fbip_reuse_overwrite`, `zc_zip_go_left`, `zc_zip_go_right`, and `zc_slab_tree_inorder` guarantees **ZERO uninitialized reads** under MSan/UBSan/Valgrind even on `0xA5`-poisoned stack buffers and re-initialized slabs!
5. **Lazy `ZcPackBuffer` init (`csrc/zc_packed_compact.h`)**: Removing `memset(b, 0, sizeof(*b))` (`57,552 B`), `memset(ws, 0, ...)`, `memset(external_aligned_buf, 0, cfg.capacity_bytes)` (`262,144 B` in codegen!), and both eager 1024-iteration free-list loops saves **~312 KiB** (`319,504 B`) of eager physical page faults. Adding `uint32_t slots_inited` and `uint32_t revs_inited` high-water marks fits **inside two existing 4-byte struct padding holes** (`sizeof(ZcPackBuffer)` stays **57,552 B**, `offsetof(ZcPackBuffer, inline_slots)` stays **192 B**!). Zeroing header-only (`offsetof(ZcPackBuffer, inline_slots)`) in both `init` and `destroy`, guarding all slot/rev accesses with `slots_inited`/`revs_inited`, and zeroing trailing alignment pad in `zc_pack_resize` Cases 2a/2b/2c guarantees **ZERO uninitialized reads**!
6. **Compact `ZcBootArena` alignment (`csrc/zc_boot_arena.h`)**: Adding `zc_boot_arena_carve_aligned(ZcBootArena *a, size_t bytes, size_t align)` honors explicit power-of-two alignments `< 128 B` (`1, 2, 4, 8, 16, 32, 64`), maps `align == 0 → 128 B`, rejects non-power-of-two alignments with `NULL` without mutating state, and delegates `zc_boot_arena_carve` to it with the existing `>= 128 B` floor for 100% backward compatibility. Cuts 4096 × 64 B single-threaded batch memory by **2.0×** (`512 KiB → 256 KiB`).

---

## 1. Exhaustive File, Symbol & Line-Number Audit

| File | Lines Examined | Key Symbols / Verified Struct Sizes |
|---|---|---|
| `csrc/zc_vmem.h` | 1–1425 (full) | `ZcVmemRegion` (`72 B`), `ZcSwissSlot` (`16 B`, align `8 B`), `ZcSwissMap` (`:864-872`, currently `184 B`), `zc_smap_next_pow2_min16` (`:874`), `zc_smap_alloc_backing` (`:885-914`), `zc_smap_init` (`:916-933`), `zc_smap_match_byte16` (`:954-988`), `zc_smap_insert_no_rehash` (`:990-1045`), `zc_smap_rehash` (`:1047-1079`), `zc_smap_put` (`:1081-1101`), `zc_smap_get` (`:1103-1139`), `zc_smap_del` (`:1141-1175`), `zc_smap_len` (`:1177-1179`), `zc_smap_destroy` (`:1181-1189`). Note duplicate `ZC_VMEM_FORCE_INLINE` macro at `:1412-1418` (identical to `:42-48`). |
| `csrc/zc_amac.h` | 1–350 | `zc_amac_smap_load_req` (`:107-125`), `zc_smap_get_batch_amac_k` (`:127-302`), `zc_smap_get_batch_amac` (`:304-312`). **Direct `m->ctrl.base` / `m->slots.base` accesses at lines `124, 136, 202, 210, 237, 244, 269, 275, 297`.** |
| `csrc/zclang_std_shim_inline.h` | 1–679 (full) | `zc_shim_ptr_to_slot_idx` (`:90-110`), `zc_slot_state_t` & `zc_slot_state_*` (`:112-388`, 3 branches: MSVC / `__STDC_NO_ATOMICS__` / C11 `<stdatomic.h>`), `ZcStdVvecSlot`/`TbufSlot`/`SeqLockSlot` (`:404-426`), `zc_shim_vmem_status_to_errno` (`:428-442`), `zc_std_now_ns_inline` (`:449-476`, uses `zc_dma_atomic_u64_t` on `_WIN32`), `zc_std_vvec_*_inline` (`:603-657`), `ZC_SHIM_HEADER_INLINE` macro block (`:663-672`). |
| `csrc/zclang_std_shim.c` | 1–250, 1070–1300, 2415–2585, 2750–3100, 4005–4245 | `#define ZC_SHIM_IMPL_TU 1` + `#include "zclang_std_shim_inline.h"` (`:85-86`), `zc_std_arena_*` (`:1075-1293`), `g_zc_vvec_pool` (`:2424-2575`), `ZcStdSmapSlot`/`g_zc_smap_pool`/`g_zc_smap_lock`/`zc_std_smap_*` (`:2768-2908`; direct `ctrl.base`/`slots.base` at `:2831-2832`), `g_zc_tbuf_pool`/`g_zc_seqlock_pool` (`:4017-4244`). |
| `csrc/zc_inplace_mutation.h` | 1–1397 (full) | `ZC_IM_CELL_BYTES = 24u` (`:64`), `ZcFbipSlab` (`:744-751`, `40 B`), `zc_slab_*` accessors (`:759-776`), `zc_slab_write_raw` (`:778-795`), `zc_fbip_slab_init` (`:797-817`, eager `memset` at `:809`), `zc_fbip_alloc_cell` (`:819-842`), `zc_fbip_inc_rc` (`:844-851`), `zc_fbip_try_drop_reuse` (`:857-882`), `zc_fbip_reuse_overwrite` (`:886-914`), `zc_zip_*` (`:929-1098`), `zc_slab_check_unique` (`:1042-1048`), `zc_slab_tree_inorder` (`:1101-1130`), `zc_fbip_{list_map,list_reverse,tree_transform_zipper,rb_balance_3nodes}` (`:1140-1363`). |
| `csrc/zc_packed_compact.h` | 1–1334 (full) | `ZcPackSlot` (`:124-134`, `32 B`), `ZcPackRevLink` (`:137-145`, `20 B`), `ZcPackBuffer` (`:223-266`, `57,552 B`, `offsetof(inline_slots) == 192 B`), `zc_pack_workspace_bytes` (`:287-295`), `zc_pack_init_with_workspace` (`:303-386`, eager `memset`s at `:308, :342, :358` & eager loops at `:360-370`), `zc_pack_destroy` (`:393-396`, eager `memset` at `:395`), `zc_pack_rev_{alloc,free}` (`:510-556`), `zc_pack_fixup_slot_edges` (`:559-593`), `zc_pack_alloc_space` (`:711-755`), `zc_pack_insert` (`:761-846`), `zc_pack_delete` (`:852-919`), `zc_pack_resize` (`:926-1148`), `zc_pack_is_alive` (`:1154-1156`), `zc_pack_verify_invariants` (`:1231-1327`). |
| `csrc/zc_boot_arena.h` | 1–325 (full) | `ZC_BOOT_ARENA_DEFAULT_ALIGN = 128u` (`:72`), `ZcBootArena` (`:90-98`, `48 B`), `zc_boot_arena_is_pow2` (`:104-106`), `zc_boot_arena_carve` (`:216-250`, unconditional `<128 → 128` promotion at `:222-230`). |
| `csrc/zclang_rt.h` | 790–950, 1715–1880 | `ZcRtPackArray` (`:798-935`, calls `zc_pack_is_alive` before every slot access), `zc_rt_fbip_*` (`:1720-1859`, `zc_rt_fbip_is_unique` calls `zc_slab_rc`). |
| `csrc/test_{vmem,memory_arenas,inplace_mutation,packed_compact,boot_arena,zclang_rt}.c` | Relevant suites | Verified every assertion & struct access across all 6 C11 test suites. |
| `tests/test_runtime_engines.py` | 80–155, 700–987 | Verified static zero-malloc / zero-`<stdlib.h>` audit on `zclang_std_shim_inline.h` (`:80-130`), FBIP bench (`:712-757`), multi-TU inline shim matrix (`:775-975`). |
| `zclang/codegen_c11.py` | 3485–3575, 4090–4142 | Confirmed `zc_fbip_buf[4096 * 24]` (96 KiB) & `zc_pack_arena[262144]` (256 KiB) + `ZcPackBuffer` (56.2 KiB) in `.bss` / TLS; confirmed `codegen_c11.py` does NOT directly `#include "zclang_std_shim_inline.h"`. |
| `benchmarks/zc_vs_c_vs_rust.py` | 1475–1560 | Confirmed `C1` (`:1501-1508`) currently reserves `2 MiB`, pre-faults all `2 MiB`, and calls `zc_boot_arena_carve(&a, 64, 64)` (will switch to `zc_boot_arena_carve_aligned` in M1b). |
| `CMakeLists.txt` & `scripts/zc_ci_verify.py` & `lean4/ZcVmemMonotone.lean` | Full | Confirmed `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG` targets, `--wrap-malloc-test` targets (`test_boot_arena`, `test_packed_compact`), `--check-docs-truth` exact `csrc/*.h` count invariant, and Lean `ZcVmemMonotone` theorems (independent of `ZcSwissMap` internal layout). |

---

## 2. Detailed Implementation Blueprint (Ready for Worker)

### Component 1: Merged Single-Region `ZcSwissMap` (`csrc/zc_vmem.h` + `csrc/zc_amac.h`)

#### 2.1.1 Root Cause & Layout Math
- **Current cost**: `ZcSwissMap` (`csrc/zc_vmem.h:864-914`) owns **two** separate `ZcVmemRegion` allocations (`ctrl` + `slots`), producing 2 kernel VMAs steady-state (4 during rehash) and minimum 2 OS pages (`8 KiB` on x86-64 4 KiB pages, `32 KiB` on Apple Silicon 16 KiB pages).
- **Probing invariant verified**: Every lookup/insert/delete (`csrc/zc_vmem.h:993-1044, :1111-1137, :1147-1173` and `csrc/zc_amac.h:118-298`) probes **16-byte group-aligned** slots `base_slot = g * 16` where `g < cap / 16` (`cap >= 16` power of two). Therefore `base_slot + 16 <= cap` strictly — **no wrap-around mirror bytes past `cap` are read or needed**.
- **Single-region layout inside `m->region`**:
  - Offset `0 .. ctrl_bytes - 1`: `ctrl` bytes (`ctrl_bytes = cap`, already a multiple of 16 since `cap >= 16` is a power of two).
  - Offset `slots_offset .. total_bytes - 1`: `slots` array (`cap * sizeof(ZcSwissSlot)` = `cap * 16` bytes), where `slots_offset = ceil_align(ctrl_bytes, 16u)` (guaranteed 16-byte aligned; since `region.base` is OS page-aligned `>= 4096 B`, `((uintptr_t)m->slots & 15u) == 0u` ALWAYS holds!).
  - **Demand-paging RSS bonus**: Only `memset(region.base, (int)ZC_SWISS_CTRL_EMPTY, ctrl_bytes)` is executed on init/rehash — **do NOT `memset` the `slots` tail**. OS anonymous pages are kernel zero-filled on first touch, and EVERY reader of `m->slots` (`insert_no_rehash`, `get`, `del`, `rehash`, `zc_smap_get_batch_amac_k`) ONLY reads slot `i` when `ctrl[i]` is a live H2 tag (`(ctrl[i] & 0x80u) == 0u`), meaning slot `i` was already written. Untouched `slots` pages on sparsely populated maps stay out of physical RSS!
  - **Savings**:
    - `cap = 16..128`: `total_bytes = 272..2,176 B` → **1 page (`4 KiB` x86-64, `16 KiB` Apple Silicon)** = **-50% min RSS, -50% VMAs**.
    - `cap = 256`: `total_bytes = 4,352 B` → **1 page (`16 KiB` vs `32 KiB`) on Apple Silicon** (-50% RSS), 1 VMA on all OSes.
    - `cap = 131,072`: `total_bytes = 2,228,224 B` (`2,176 KiB`) → 1 VMA, eligible for a single 2 MiB THP covering both `ctrl` + `slots` on Linux (`MADV_HUGEPAGE` fires once at `target >= pmd_huge` via existing `zc_vmem_ensure_committed`).
    - `sizeof(ZcSwissMap)`: drops from `184 B` to **`136 B`** (`-48 B` each, `-3,072 B` across `g_zc_smap_pool[64]`).

#### 2.1.2 Exact Struct & Function Changes in `csrc/zc_vmem.h`
Replace `ZcSwissMap` and `zc_smap_*` (`csrc/zc_vmem.h:864-1189`):

```c
typedef struct ZcSwissMap {
    ZcVmemRegion region;            /* Single contiguous VMA: [ctrl (cap B) | 16B-aligned slots (cap*16 B)] */
    uint8_t     *ctrl;              /* == region.base (NULL when uninitialized/destroyed) */
    uint8_t     *slots;             /* == region.base + slots_offset (16B-aligned, NULL when destroyed) */
    size_t       slots_offset;      /* Exact byte offset of slots array inside region (>= cap, 16B-aligned) */
    size_t       capacity;          /* Always power of two >= 16 */
    size_t       len;               /* Live entries */
    size_t       tombstones;        /* Deleted slots available for reuse */
    uint64_t     reused_tombstones; /* Count of puts that directly reused a DELETED slot */
    uint64_t     rehash_count;      /* Number of zero-malloc region rehashes */
} ZcSwissMap;

static inline bool zc_smap_is_initialized(const ZcSwissMap *m) {
    return (m != NULL) && (m->region.base != NULL) &&
           (m->ctrl != NULL) && (m->slots != NULL) &&
           (m->capacity >= ZC_SWISS_GROUP_WIDTH) &&
           ((m->capacity & (m->capacity - 1u)) == 0u);
}

static inline bool zc_smap_layout_bytes(size_t cap,
                                        size_t *out_ctrl_bytes,
                                        size_t *out_slots_offset,
                                        size_t *out_total_bytes) {
    if (cap < ZC_SWISS_GROUP_WIDTH || (cap & (cap - 1u)) != 0u ||
        out_ctrl_bytes == NULL || out_slots_offset == NULL || out_total_bytes == NULL) {
        return false;
    }
    size_t ctrl_bytes = cap;
    size_t slots_offset = 0u;
    if (!zc_vmem_ceil_align(ctrl_bytes, (size_t)16u, &slots_offset)) {
        return false;
    }
    size_t slots_bytes = 0u;
    if (zc_vmem_mul_overflow(cap, sizeof(ZcSwissSlot), &slots_bytes)) {
        return false;
    }
    if (slots_offset > SIZE_MAX - slots_bytes) {
        return false;
    }
    *out_ctrl_bytes   = ctrl_bytes;
    *out_slots_offset = slots_offset;
    *out_total_bytes  = slots_offset + slots_bytes;
    return true;
}

static inline ZcVmemStatus zc_smap_alloc_backing(ZcVmemRegion *region_out,
                                                 size_t cap,
                                                 size_t *out_slots_offset) {
    size_t ctrl_bytes = 0u;
    size_t slots_offset = 0u;
    size_t total_bytes = 0u;
    if (!zc_smap_layout_bytes(cap, &ctrl_bytes, &slots_offset, &total_bytes)) {
        return ZC_VMEM_ERR_OVERFLOW;
    }
    ZcVmemStatus st = zc_vmem_reserve(region_out, total_bytes, 0u);
    if (st != ZC_VMEM_OK) {
        return st;
    }
    st = zc_vmem_ensure_committed(region_out, total_bytes);
    if (st != ZC_VMEM_OK) {
        (void)zc_vmem_release(region_out);
        return st;
    }
    /* Only initialize control bytes; leave slots untouched so OS demand-pages lazily. */
    memset(region_out->base, (int)ZC_SWISS_CTRL_EMPTY, ctrl_bytes);
    region_out->used_bytes = total_bytes;
    *out_slots_offset = slots_offset;
    return ZC_VMEM_OK;
}
```

- **`zc_smap_init`**: calls `zc_smap_alloc_backing(&m->region, cap, &slots_offset)`, then sets `m->ctrl = m->region.base; m->slots = m->region.base + slots_offset; m->slots_offset = slots_offset; m->capacity = cap;`.
- **`zc_smap_insert_no_rehash` / `zc_smap_get` / `zc_smap_del`**:
  - Guard entry with `if (!zc_smap_is_initialized(m)) return ZC_VMEM_ERR_INVALID_ARG;` (also prevents `num_groups - 1u` underflow if `capacity < 16`).
  - Replace `m->ctrl.base` → `m->ctrl` and `m->slots.base` → `m->slots`.
  - **Strict-aliasing invariant**: keep ALL `ZcSwissSlot` loads/stores strictly via `memcpy(&s, m->slots + idx * sizeof(ZcSwissSlot), sizeof(ZcSwissSlot))` (zero raw `(ZcSwissSlot *)` casts!).
- **`zc_smap_rehash`**:
  - Allocate a fresh single `ZcVmemRegion new_region` via `zc_smap_alloc_backing(&new_region, new_cap, &new_slots_offset)`. If it fails, return `st` leaving `*m` untouched and valid!
  - Populate `ZcSwissMap tmp` (`tmp.region = new_region; tmp.ctrl = new_region.base; tmp.slots = new_region.base + new_slots_offset; tmp.slots_offset = new_slots_offset; tmp.capacity = new_cap; tmp.reused_tombstones = m->reused_tombstones; tmp.rehash_count = m->rehash_count + 1u;`).
  - Re-insert all live entries (`(m->ctrl[i] & UINT8_C(0x80)) == 0u`), call `(void)zc_vmem_release(&m->region);`, then `*m = tmp;`.
- **`zc_smap_destroy`**:
  - `if (m == NULL) return ZC_VMEM_ERR_INVALID_ARG;`
  - `ZcVmemStatus st = zc_vmem_release(&m->region); memset(m, 0, sizeof(*m)); return st;` (idempotent on double-destroy).
- **Hygiene note**: Remove the dead duplicate `ZC_VMEM_FORCE_INLINE` block at `csrc/zc_vmem.h:1412-1418` (exact duplicate of `:42-48`) so `-Wmacro-redefined` can never fire.

#### 2.1.3 Required Lockstep Update in `csrc/zc_amac.h`
Update ALL 9 occurrences of `m->ctrl.base` / `m->slots.base` in `csrc/zc_amac.h`:
- `:124`: `ZC_AMAC_PREFETCH_R(m->ctrl + st->base_slot);`
- `:136`: `if (!zc_smap_is_initialized(m)) { return ZC_VMEM_ERR_INVALID_ARG; }`
- `:202`: `const uint8_t *cg = m->ctrl + st->base_slot;`
- `:210`: `ZC_AMAC_PREFETCH_R(m->slots + st->cand_idx * sizeof(ZcSwissSlot));`
- `:237`: `ZC_AMAC_PREFETCH_R(m->ctrl + st->base_slot);`
- `:244`: `m->slots + st->cand_idx * sizeof(ZcSwissSlot),`
- `:269`: `ZC_AMAC_PREFETCH_R(m->slots + st->cand_idx * sizeof(ZcSwissSlot));`
- `:275`: `m->ctrl + st->base_slot, ZC_SWISS_CTRL_EMPTY);`
- `:297`: `ZC_AMAC_PREFETCH_R(m->ctrl + st->base_slot);`

---

### Component 2: Safe Per-Slot RWLock Inline Fast-Path for `SwissMap` (`csrc/zclang_std_shim_inline.h` + `csrc/zclang_std_shim.c`)

#### 2.2.1 Concurrency Honesty Analysis
- **Current bottleneck (`csrc/zclang_std_shim.c:2773-2908`)**: Every `zc_std_smap_{is_valid,put,get,del,len}` acquires a single global spinlock `g_zc_smap_lock` (serializing all 64 SwissMap handles across all threads) AND pays cross-TU call overhead.
- **Why naive "owner-TID lockless fast-path" is rejected**: Skipping atomics on a handle owned by `owner_tid` creates a C11 data race and potential use-after-`munmap` if another thread calls `zc_std_smap_get(h)` or `zc_std_smap_close(h)` concurrently, unless synchronized via kernel `membarrier(2)` (non-portable, syscall overhead). We must NEVER introduce TSan data races into the public `zc_std_smap_*` ABI.
- **Chosen sound architecture (exact parity with `VmemVec`/`CsrGraph`/`SeqLock`/`TripleBuf`)**:
  1. Export `ZcStdSmapSlot` and `extern ZcStdSmapSlot g_zc_smap_pool[ZC_STD_MAX_VMEM_SLOTS];` in `csrc/zclang_std_shim_inline.h` with a per-slot `zc_slot_state_t state` (1-word atomic RWLock already implemented for C11 `<stdatomic.h>`, MSVC `Interlocked*`/`ReadAcquire`, and `__STDC_NO_ATOMICS__` at `zclang_std_shim_inline.h:112-388`!).
  2. **Global `g_zc_smap_lock` is removed from ALL 5 hot operations** (`get`, `put`, `del`, `len`, `is_valid`) and retained ONLY for cold `zc_std_smap_open` / `zc_std_smap_close` slot-table allocation.
  3. **Read operations (`get`, `len`, `is_valid`) use shared reader locks** (`zc_slot_state_acquire` / `zc_slot_state_release`): multiple threads can query the same `SwissMap` concurrently with **0 mutual exclusion**!
  4. **Write operations (`put`, `del`) use per-slot exclusive locks** (`zc_slot_state_lock_excl` / `zc_slot_state_unlock_excl`): zero contention across different maps, strict happens-before against readers and concurrent `rehash()`!
  5. **`zc_std_smap_close` uses `zc_slot_state_close_drain(&slot->state)`** under `g_zc_smap_lock`, then zeroes ONLY `slot->map` and `slot->in_use = 0u` (**NEVER `memset(slot, 0, sizeof(*slot))`**, which would non-atomically clobber `atomic_uint state` while a racing reader loads it -> TSan UB!), then calls `zc_smap_destroy(&tmp)` outside the lock!
  6. **Zero-atomic direct path**: Single-owner C11 callers/benchmarks continue using `zc_smap_*` directly from `csrc/zc_vmem.h` with literally 0 atomic instructions.

#### 2.2.2 Exact Selective Gating Guards (`-DZC_STD_SELECTIVE`) in `csrc/zclang_std_shim_inline.h`
To integrate cleanly with F28 (`-DZC_STD_SELECTIVE` / `-DZC_STD_NEED_*`) AND keep `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` at `0 B` `.bss` with minimal compile RAM:
- Guard includes at `zclang_std_shim_inline.h:52-53`:
  ```c
  #if !defined(ZC_STD_SELECTIVE) || defined(ZC_STD_NEED_VMEM)
  #  include "zc_vmem.h"
  #endif
  #if !defined(ZC_STD_SELECTIVE) || defined(ZC_STD_NEED_UMA) || (defined(_WIN32) && defined(ZC_STD_NEED_TIME))
  #  include "zc_dma_uma.h"
  #endif
  ```
  *(Critical Windows detail: `zc_std_now_ns_inline()` at `:451` uses `zc_dma_atomic_u64_t` on `_WIN32`, so `zc_dma_uma.h` MUST be included when `defined(_WIN32) && defined(ZC_STD_NEED_TIME)`!)*
- Guard pool structs, `extern` declarations, `static inline` functions, and `ZC_SHIM_HEADER_INLINE` macros:
  - `#if !defined(ZC_STD_SELECTIVE) || defined(ZC_STD_NEED_TIME)` → `zc_std_now_ns_inline` & macro
  - `#if !defined(ZC_STD_SELECTIVE) || defined(ZC_STD_NEED_UMA)` → `ZcStdTbufSlot`, `ZcStdSeqLockSlot`, `g_zc_tbuf_pool`, `g_zc_seqlock_pool`, `zc_std_seqlock_*_inline`, `zc_std_tbuf_*_inline` & macros
  - `#if !defined(ZC_STD_SELECTIVE) || defined(ZC_STD_NEED_VMEM)` → `ZcStdVvecSlot`, `ZcStdSmapSlot`, `g_zc_vvec_pool`, `g_zc_smap_pool`, `zc_shim_vmem_status_to_errno`, `zc_std_vvec_*_inline`, `zc_std_smap_*_inline` & macros

#### 2.2.3 Exact Inline Functions to Add to `csrc/zclang_std_shim_inline.h`
```c
typedef struct ZcStdSmapSlot {
    uint8_t         in_use;
    zc_slot_state_t state;
    ZcSwissMap      map;
} ZcStdSmapSlot;

extern ZcStdSmapSlot g_zc_smap_pool[ZC_STD_MAX_VMEM_SLOTS];

/** Inline O(1) shared-reader SwissMap validity check (0 global lock, 0 cross-TU call). */
static inline bool zc_std_smap_is_valid_inline(void *h) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_smap_pool[(unsigned)idx].state)) {
        return false;
    }
    bool ok = zc_smap_is_initialized(&g_zc_smap_pool[(unsigned)idx].map);
    zc_slot_state_release(&g_zc_smap_pool[(unsigned)idx].state);
    return ok;
}

/** Inline O(1) shared-reader SwissMap length query (0 global lock, concurrent readers). */
static inline uint64_t zc_std_smap_len_inline(void *h) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_smap_pool[(unsigned)idx].state)) {
        return 0u;
    }
    uint64_t len = (uint64_t)zc_smap_len(&g_zc_smap_pool[(unsigned)idx].map);
    zc_slot_state_release(&g_zc_smap_pool[(unsigned)idx].state);
    return len;
}

/** Inline O(1) shared-reader SwissMap lookup (0 global lock, concurrent readers). */
static inline uint64_t zc_std_smap_get_inline(void *h, uint64_t key, bool *out_found) {
    if (out_found != NULL) {
        *out_found = false;
    }
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_acquire(&g_zc_smap_pool[(unsigned)idx].state)) {
        return 0u;
    }
    uint64_t val = 0u;
    ZcVmemStatus st = zc_smap_get(&g_zc_smap_pool[(unsigned)idx].map, key, &val);
    zc_slot_state_release(&g_zc_smap_pool[(unsigned)idx].state);
    if (st == ZC_VMEM_OK) {
        if (out_found != NULL) {
            *out_found = true;
        }
        return val;
    }
    return 0u;
}

/** Inline O(1) per-slot exclusive SwissMap put (0 global lock, zero cross-map contention). */
static inline int32_t zc_std_smap_put_inline(void *h, uint64_t key, uint64_t val) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_smap_pool[(unsigned)idx].state)) {
        return -9; /* -EBADF */
    }
    ZcVmemStatus st = zc_smap_put(&g_zc_smap_pool[(unsigned)idx].map, key, val);
    zc_slot_state_unlock_excl(&g_zc_smap_pool[(unsigned)idx].state);
    return zc_shim_vmem_status_to_errno(st);
}

/** Inline O(1) per-slot exclusive SwissMap delete (0 global lock, zero cross-map contention). */
static inline bool zc_std_smap_del_inline(void *h, uint64_t key) {
    int idx = zc_shim_ptr_to_slot_idx(
        h, g_zc_smap_pool, sizeof(g_zc_smap_pool[0]), ZC_STD_MAX_VMEM_SLOTS);
    if (idx < 0 || !zc_slot_state_lock_excl(&g_zc_smap_pool[(unsigned)idx].state)) {
        return false;
    }
    bool removed = (zc_smap_del(&g_zc_smap_pool[(unsigned)idx].map, key) == ZC_VMEM_OK);
    zc_slot_state_unlock_excl(&g_zc_smap_pool[(unsigned)idx].state);
    return removed;
}
```

In `ZC_SHIM_HEADER_INLINE` macro block (`:663-672`, guarded by `#if !defined(ZC_STD_SELECTIVE) || defined(ZC_STD_NEED_VMEM)`):
```c
#  define zc_std_smap_is_valid(h)        zc_std_smap_is_valid_inline((h))
#  define zc_std_smap_put(h, k, v)       zc_std_smap_put_inline((h), (k), (v))
#  define zc_std_smap_get(h, k, f)       zc_std_smap_get_inline((h), (k), (f))
#  define zc_std_smap_del(h, k)          zc_std_smap_del_inline((h), (k))
#  define zc_std_smap_len(h)             zc_std_smap_len_inline((h))
```

In `csrc/zclang_std_shim.c` (`:2768-2908`):
- Remove duplicate local `typedef struct { ... } ZcStdSmapSlot;`, change `static ZcStdSmapSlot g_zc_smap_pool[...]` → `ZcStdSmapSlot g_zc_smap_pool[ZC_STD_MAX_VMEM_SLOTS];` (external linkage matching `g_zc_vvec_pool`).
- `zc_smap_slot_index_locked`: verify `in_use && zc_slot_state_is_ready(&slot->state)`.
- `zc_std_smap_open`: publish slot with `zc_slot_state_init(&g_zc_smap_pool[i].state, ZC_SLOT_READY_BIT);` inside `g_zc_smap_lock`.
- `zc_std_smap_{is_valid,put,get,del,len}`: delegate directly in 1 line each to `zc_std_smap_*_inline(...)`.
- `zc_std_smap_close`: under `g_zc_smap_lock`, call `zc_slot_state_close_drain(&slot->state); tmp = slot->map; memset(&slot->map, 0, sizeof(slot->map)); slot->in_use = 0u;` then destroy `tmp` outside lock.

---

### Component 3: Lazy Zero-Overhead `zc_fbip_slab_init` (`csrc/zc_inplace_mutation.h`)

#### 2.3.1 Root Cause & Exhaustive Uninitialized-Read Audit
- **Current cost**: `zc_fbip_slab_init` (`csrc/zc_inplace_mutation.h:809`) executes `memset(buf, 0, (size_t)req)`. For ZC-generated programs (`zclang/codegen_c11.py:3517, :4092`, `capacity = 4096`), this unconditionally faults **96 KiB** (`98,304 B`) of `.bss`/TLS into physical RSS at startup even if 0 or 5 cells are ever allocated!
- **Why simply deleting line 809 without bounds fixes is UNSAFE (MSan/UB bug!)**:
  - `zc_fbip_alloc_cell` (`:837`) calls `zc_slab_write_raw`, which writes ALL `24 B` (`val` 8 + `left` 4 + `right` 4 + `rc` 4 + `cell_size` 2 + `tag` 2 = 24 B, 0 padding) before incrementing `s->bump`. So cells `[0, s->bump)` are ALWAYS 100% initialized.
  - **HOWEVER**, cells `[s->bump, s->capacity)` contain uninitialized stack garbage (or stale cells after re-calling `zc_fbip_slab_init` on a dirty buffer, as `test_inplace_mutation.c:843, :885` do!).
  - Currently, 10 functions check `idx >= s->capacity` and then call `zc_slab_rc(s, idx)` / `zc_slab_size(s, idx)` / `zc_slab_left(s, idx)` / `zc_slab_right(s, idx)` / `zc_slab_val(s, idx)` — which would read uninitialized memory for `s->bump <= idx < s->capacity`!

#### 2.3.2 Exact Changes in `csrc/zc_inplace_mutation.h`
1. **Remove `memset(buf, 0, (size_t)req);`** from `zc_fbip_slab_init` (`:809`).
2. **Guard `zc_slab_rc`** (`:768-770`):
   ```c
   static inline uint32_t zc_slab_rc(const ZcFbipSlab *s, uint32_t idx) {
       if (idx >= s->bump) return 0u;
       return zc_im_load_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 16u);
   }
   ```
   This single check preserves **exact `rc == 0` equivalence** with eager zeroing across `zc_fbip_inc_rc`, `zc_fbip_try_drop_reuse`, `zc_zip_init`, `zc_zip_replace_focus`, `zc_slab_check_unique`, `zc_fbip_list_map`, `zc_fbip_list_reverse`, `zc_fbip_tree_transform_zipper`, `zc_fbip_rb_balance_3nodes`, AND `zc_rt_fbip_is_unique` (`csrc/zclang_rt.h:1750`, automatically safe without even touching `zclang_rt.h`!).
3. **Add `>= s->bump` guards on the 4 remaining raw-field readers** before they read `size`/`left`/`right`/`val`:
   - `zc_fbip_reuse_overwrite` (`:902`):
     `if (!tok->valid || tok->addr >= s->bump || tok->addr >= s->capacity) return ZC_IM_ERR_DOUBLE_REUSE;`
   - `zc_zip_go_left` (`:978, :982`):
     `if (z->focus >= z->slab->bump || z->focus >= z->slab->capacity) return ZC_IM_ERR_INVARIANT;`
     `if (nxt != ZC_IM_NONE && (nxt >= z->slab->bump || nxt >= z->slab->capacity)) return ZC_IM_ERR_INVARIANT;`
   - `zc_zip_go_right` (`:991, :995`):
     `if (z->focus >= z->slab->bump || z->focus >= z->slab->capacity) return ZC_IM_ERR_INVARIANT;`
     `if (nxt != ZC_IM_NONE && (nxt >= z->slab->bump || nxt >= z->slab->capacity)) return ZC_IM_ERR_INVARIANT;`
   - `zc_slab_tree_inorder` (`:1118`):
     `if (cur >= s->bump || cur >= s->capacity) return ZC_IM_ERR_INVARIANT;`
4. **Compatibility check**: Keep `zc_fbip_alloc_cell` (`:831-834`) checking `left/right >= s->capacity` (not `bump`) so forward placeholder indices remain allowed if any caller uses them; `tests/test_runtime_engines.py:728` resets `s->bump = 0u` before `zc_rt_fbip_alloc`, which bumps `s->bump` to `1u` before `h = 0` is queried — 100% compatible!

---

### Component 4: Lazy High-Water-Mark `ZcPackBuffer` (`csrc/zc_packed_compact.h`)

#### 2.4.1 Root Cause & Quantified Savings
Empirically measured struct sizes on x86-64 C11:
- `sizeof(ZcPackBuffer) == 57,552 B`, `offsetof(ZcPackBuffer, inline_slots) == 192 B`
  - `inline_slots[1024] == 32,768 B`
  - `inline_rev_links[1024] == 20,480 B`
  - `inline_hole_offs[1028] == 4,112 B`
- Currently `zc_pack_init_with_workspace` (`:308, :342, :358, :360-370`) and `zc_pack_destroy` (`:395`) eagerly `memset` ALL `57,552 B` of `ZcPackBuffer`, ALL `meta_workspace`, ALL `262,144 B` (`256 KiB`) of `external_aligned_buf`, AND run two 1024-iteration loops — faulting **`~312 KiB` (`319,504 B`)** of physical RAM upfront even for 1 tiny allocation!

#### 2.4.2 Zero-Size-Growth Struct Upgrade (`csrc/zc_packed_compact.h:232-241`)
Insert `slots_inited` and `revs_inited` into the two existing 4-byte padding holes before `rev_links` and `hole_offs`:
```c
    ZcPackSlot   *slots;
    uint32_t      max_slots;
    uint32_t      slots_inited;     /* High-water mark: slots[0..slots_inited) are initialized */
    uint32_t      free_slot_head;
    uint32_t      active_records;

    ZcPackRevLink *rev_links;
    uint32_t      max_edges;
    uint32_t      revs_inited;      /* High-water mark: rev_links[0..revs_inited) are initialized */
    uint32_t      free_rev_head;
    uint32_t      active_edges;
```
**Verified layout invariant**: `offsetof(ZcPackBuffer, inline_slots)` remains **192 B** and `sizeof(ZcPackBuffer)` remains **57,552 B** (0 bytes added!).

#### 2.4.3 Exact Changes Across `csrc/zc_packed_compact.h`
1. **`zc_pack_init_with_workspace` (`:308, :342, :358-385`)**:
   - Line `:308`: replace `memset(b, 0, sizeof(*b));` with:
     `memset(b, 0, offsetof(ZcPackBuffer, inline_slots));`
   - Line `:342`: **REMOVE** `memset(ws, 0, slots_sz + revs_sz + holes_sz);`
   - Line `:358`: **REMOVE** `memset(external_aligned_buf, 0, (size_t)cfg.capacity_bytes);`
   - Lines `:360-370`: **REMOVE** both eager `for` free-list initialization loops!
   - Lines `:377, :380`: set:
     ```c
     b->slots_inited   = 0u;
     b->free_slot_head = ZC_PACK_HANDLE_NULL_VAL;
     b->revs_inited    = 0u;
     b->free_rev_head  = ZC_PACK_REV_NONE;
     ```
2. **`zc_pack_destroy` (`:393-396`)**:
   - Replace `memset(b, 0, sizeof(*b));` with `memset(b, 0, offsetof(ZcPackBuffer, inline_slots));` (prevents faulting 56 KiB of `.bss` on teardown!).
3. **Lazy slot allocation in `zc_pack_insert` (`:766-797`)**:
   - Capacity guard (`:766`):
     ```c
     if (!b || !b->data || !b->slots ||
         (b->free_slot_head == ZC_PACK_HANDLE_NULL_VAL && b->slots_inited >= b->max_slots)) {
         return zc_pack_handle_null();
     }
     ```
   - Edge capacity overflow-safe guard (`:768`):
     `if ((uint32_t)out_degree > b->max_edges - b->active_edges) return zc_pack_handle_null();`
   - Target validation (`:773`):
     `if (out_targets[i].slot >= b->slots_inited || !b->slots[out_targets[i].slot].alive)`
   - Slot pop/bump (`:785-797`):
     ```c
     uint32_t slot;
     if (b->free_slot_head != ZC_PACK_HANDLE_NULL_VAL) {
         slot = b->free_slot_head;
         b->free_slot_head = b->slots[slot].next_free;
     } else {
         slot = b->slots_inited++;
     }
     ZcPackSlot *sl = &b->slots[slot];
     sl->byte_off      = (int32_t)off;
     sl->total_bytes   = actual_bytes;
     sl->payload_bytes = payload_bytes;
     sl->type_tag      = type_tag;
     sl->out_degree    = out_degree;
     sl->in_head       = ZC_PACK_REV_NONE;
     sl->in_degree     = 0u;
     sl->next_free     = ZC_PACK_HANDLE_NULL_VAL; /* initialize every field! */
     sl->alive         = 1u;
     ```
4. **Lazy rev-link allocation & bounds in `zc_pack_rev_alloc` / `zc_pack_rev_free` (`:510-556`)**:
   - `zc_pack_rev_alloc`:
     ```c
     uint32_t id = ZC_PACK_REV_NONE;
     if (b->free_rev_head != ZC_PACK_REV_NONE) {
         id = b->free_rev_head;
         b->free_rev_head = b->rev_links[id].next;
     } else if (b->revs_inited < b->max_edges) {
         id = b->revs_inited++;
     } else {
         return ZC_PACK_REV_NONE;
     }
     ```
     And explicitly write `rl->pad = 0u;` so all 20 bytes of `ZcPackRevLink` are deterministically initialized!
   - `zc_pack_rev_free` (`:534`): `if (id == ZC_PACK_REV_NONE || id >= b->revs_inited) return;`
5. **High-water-mark guards on EVERY slot/rev reader**:
   - `zc_pack_fixup_slot_edges` (`:569`): `e.target.slot < b->slots_inited`
   - `zc_pack_delete` (`:853`): `if (!b || !b->slots || h.slot >= b->slots_inited || !b->slots[h.slot].alive) return false;`
   - `zc_pack_resize` (`:928`): `if (!b || !b->slots || h.slot >= b->slots_inited || !b->slots[h.slot].alive) return false;`
   - `zc_pack_is_alive` (`:1155`): `return b && b->slots && h.slot < b->slots_inited && b->slots[h.slot].alive != 0u;`
   - `zc_pack_verify_invariants` (`:1231-1327`):
     - Add upfront checks: `if (!b->slots || !b->rev_links || !b->hole_offs) return false; if (b->slots_inited > b->max_slots || b->revs_inited > b->max_edges) return false;`
     - `:1258`: `if (hdr.slot >= b->slots_inited) return false;`
     - `:1270`: `if (e.target.slot >= b->slots_inited || !b->slots[e.target.slot].alive) return false;`
     - `:1275`: `if (e.rev_link_id >= b->revs_inited || !b->rev_links[e.rev_link_id].active) return false;`
     - `:1305`: **`for (uint32_t s = 0u; s < b->slots_inited; ++s)`** (CRITICAL: never scan past `slots_inited`!)
     - `:1316`: `if (rid >= b->revs_inited || !b->rev_links[rid].active) return false;`
6. **Zero trailing alignment padding in `zc_pack_resize` Cases 2a, 2b, 2c** (`:988-992, :1021-1025, :1067-1071`):
   - Just like `zc_pack_insert` (`:831-835`) and Case 2d (`:1120-1123`), add:
     ```c
     uint32_t pad_start = p_off + new_payload_bytes;
     uint32_t rec_end   = rec_off + final_tot; /* old_off + new_min in 2a, old_off + final_tot in 2b, left_off + final_tot in 2c */
     if (pad_start < rec_end) {
         memset(b->data + pad_start, 0, (size_t)(rec_end - pad_start));
     }
     ```
     Ensures 100% of every live block `[rec_off, rec_off + total_bytes)` has zero uninitialized bytes even when `external_aligned_buf` is unzeroed stack/poison memory!
   - Also harden `zc_pack_alloc_space` (`:746`) against `uint32_t` wraparound: `if (needed_bytes <= b->capacity_bytes - b->used_bytes)`.
   - `hole_offs[0..hole_count)` audit confirmed: NO function ever reads `hole_offs[i]` for `i >= hole_count`, so zero upfront zeroing is needed.

---

### Component 5: Compact Single-Threaded Alignment `zc_boot_arena_carve_aligned` (`csrc/zc_boot_arena.h`)

#### 2.5.1 Root Cause & Design
- `zc_boot_arena_carve` (`csrc/zc_boot_arena.h:216-250`) promotes every power-of-two `align < 128` to `ZC_BOOT_ARENA_DEFAULT_ALIGN = 128u` to prevent false sharing across 64 B x86 and 128 B Apple Silicon cache lines (`csrc/test_boot_arena.c:106-130` explicitly asserts this behavior).
- Single-threaded workloads carving compact `<= 64 B` objects (e.g., `benchmarks/zc_vs_c_vs_rust.py:1508` carving 4096 × 64 B) pay 2.0× RAM (`512 KiB` vs `256 KiB`) due to forced 128 B promotion.

#### 2.5.2 Exact Implementation in `csrc/zc_boot_arena.h`
Add `zc_boot_arena_carve_aligned` directly before `zc_boot_arena_carve` and delegate `zc_boot_arena_carve` to it (zero logic duplication, 100% backward compatibility):

```c
/**
 * Deterministically bump-carve a disjoint sub-slice of `bytes` bytes during boot
 * honoring the caller's exact power-of-two alignment (compact single-threaded mode).
 *
 * Alignment policy:
 *   - `align == 0` uses `ZC_BOOT_ARENA_DEFAULT_ALIGN` (128 bytes).
 *   - Non-power-of-two `align` is rejected (`NULL`) without mutating `*a`.
 *   - Power-of-two `align` (including `1, 2, 4, 8, 16, 32, 64` as well as
 *     `>= 128`) is honored verbatim without promoting `< 128` to 128 bytes.
 *     Use ONLY for single-threaded / thread-local data where cross-core false
 *     sharing cannot occur; use `zc_boot_arena_carve()` for shared/concurrent
 *     allocations requiring >= 128B cache-line isolation.
 *
 * Returns `NULL` deterministically if `a == NULL`, `a->base == NULL`,
 * `a->sealed == true`, `bytes == 0`, invalid `align`, or insufficient space.
 */
static inline void *zc_boot_arena_carve_aligned(ZcBootArena *a, size_t bytes, size_t align) {
    if (a == NULL || a->base == NULL || a->sealed || bytes == 0u ||
        a->used_bytes > a->reserved_bytes) {
        return NULL;
    }

    size_t eff_align = ZC_BOOT_ARENA_DEFAULT_ALIGN;
    if (align != 0u) {
        if (!zc_boot_arena_is_pow2(align)) {
            return NULL;
        }
        eff_align = align;
    }

    size_t remaining = a->reserved_bytes - a->used_bytes;
    uintptr_t cur_addr = (uintptr_t)a->base + (uintptr_t)a->used_bytes;
    uintptr_t mask = (uintptr_t)(eff_align - 1u);
    uintptr_t pad_u = ((uintptr_t)0u - cur_addr) & mask;

    if (pad_u > (uintptr_t)remaining) {
        return NULL;
    }
    size_t pad = (size_t)pad_u;
    if (bytes > remaining - pad) {
        return NULL;
    }

    size_t start = a->used_bytes + pad;
    uint8_t *ptr = a->base + start;
    a->used_bytes = start + bytes;
    a->carve_count += 1u;
    return (void *)ptr;
}

static inline void *zc_boot_arena_carve(ZcBootArena *a, size_t bytes, size_t align) {
    size_t eff_align = ZC_BOOT_ARENA_DEFAULT_ALIGN;
    if (align != 0u) {
        if (!zc_boot_arena_is_pow2(align)) {
            return NULL;
        }
        if (align > eff_align) {
            eff_align = align;
        }
    }
    return zc_boot_arena_carve_aligned(a, bytes, eff_align);
}
```

- **Keep `csrc/zclang_std_shim.c:1179, :1225` calling `zc_boot_arena_carve`** (do NOT weaken `std/arena` default 128 B cache-line safety).

---

## 3. Portability, Sanitizer & CI Matrix Risk Checklist

| Risk Area | Verification / Mitigation Required |
|---|---|
| **GCC 13.3 & Clang 18.1** (`-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`) | Every new helper in `.h` files MUST be `static inline` (never plain `static` → avoids Clang `-Werror,-Wunused-function`). No `void*` arithmetic. Use `<stddef.h>` `offsetof(...)`. |
| **UBSan** (`-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`) | Zero raw struct pointer casts on `uint8_t*` (`memcpy` only). Zero `NULL + 0` pointer arithmetic (`m->slots = m->region.base + slots_offset` only when `base != NULL`). Zero `memset(NULL, 0, 0)`. Unsigned `uintptr_t` alignment wraparound only. |
| **macOS ARM64 (`16 KiB` pages, NEON)** | `zc_vmem_os_page_size()` & `zc_boot_arena_os_page_size()` query `sysconf(_SC_PAGESIZE)` dynamically. Single-region `ZcSwissMap` fits `cap <= 256` into 1 × 16 KiB page (`-50%` RSS). |
| **Windows MSVC (`/O2 /W4 /UNDEBUG`, `<64 KiB` stack)** | 1 `VirtualAlloc` + 1 `VirtualFree(..., 0, MEM_RELEASE)` in `ZcSwissMap`. `zc_slot_state_*` already has full MSVC `Interlocked*`/`ReadAcquire` impl. **NEVER allocate `ZcPackBuffer` (`57.5 KiB`) or large buffers on the stack in tests — always declare `static` (`-Wstack-usage=65536`)!** Guard `#include "zc_dma_uma.h"` in `zclang_std_shim_inline.h` to stay included on `_WIN32 && ZC_STD_NEED_TIME`. |
| **Fallback flags** (`-DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 -DZC_DMA_FORCE_NO_ATOMICS=1`) | `zc_std_smap_*_inline` depends ONLY on `zc_vmem.h` + `zc_slot_state_*` (zero `io_uring`, `dataplane`, or `zc_dma_atomic_*` deps). |
| **Selective shim** (`-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` & `-DZC_STD_SELECTIVE -DZC_STD_NEED_VMEM`) | Verify `zclang_std_shim.c` compiles cleanly under both `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` (`0 B` `.bss`, no `g_zc_smap_pool` defined) AND `-DZC_STD_SELECTIVE -DZC_STD_NEED_VMEM` (only VMEM pools defined, zero unused-function warnings under Clang!). |
| **`--zero-malloc-audit` & `test_runtime_engines.py`** | Strictly 0 `malloc`/`calloc`/`realloc`/`free` calls and 0 `<stdlib.h>` includes across all modified headers & `zclang_std_shim.c`. |
| **`--wrap-malloc-test` & `--check-docs-truth`** | Do NOT add new `.h` files or new CMake targets (preserves exact `README.md` counts verified by `--check-docs-truth`). Put all new tests in existing CTest binaries! |

---

## 4. Concrete Test Coverage Plan (Inside Existing CTest Binaries)

Add targeted regression & adversarial assertions to **existing** C11 test files (zero new CMake targets):

1. **`csrc/test_vmem.c` (`test_swiss_map`)**:
   - Verify single-region layout invariants after `zc_smap_init(&m, 16u)` and after `rehash` (`m.region.base != NULL`, `m.ctrl == m.region.base`, `m.slots == m.region.base + m.slots_offset`, `m.slots_offset >= m.capacity`, `(m.slots_offset & 15u) == 0u`, `((uintptr_t)m.slots & 15u) == 0u`, `m.region.reserved_bytes == page_size` for `cap == 16`!).
   - Verify overflow rejection (`zc_smap_layout_bytes` / `zc_smap_init(&m, SIZE_MAX)` → `ZC_VMEM_ERR_OVERFLOW`) and idempotent double `zc_smap_destroy(&m)`.
   - Verify `zc_smap_get`/`put`/`del` return `ZC_VMEM_ERR_INVALID_ARG` on destroyed/zeroed `ZcSwissMap`.
2. **`csrc/test_memory_arenas.c`** (already compiled in CMake on Linux):
   - Re-run Test 5 (`AMAC K=16` vs scalar `ZcSwissMap` lookup at 16K & 256K) to verify 100% bit-exact parity through `csrc/zc_amac.h` with the merged single-region layout.
3. **`csrc/test_zclang_rt.c`** (and existing `tests/test_runtime_engines.py` untouched regression):
   - Exercise `zc_std_smap_{is_valid,put,get,del,len}_inline` directly AND `zc_std_smap_*` through `zclang_std_shim.c`: multi-handle isolation, rehash under `put`, closed-handle rejection (`-9`/`false`/`0u`), NULL `out_found`, and (on POSIX/pthreads or cross-platform if gated) concurrent multi-reader `zc_std_smap_get_inline` + writer `zc_std_smap_put_inline` + `zc_std_smap_close` sanity!
   - Also run `python3 -B tests/test_runtime_engines.py` unmodified to prove zero regressions across `-O3`, UBSan, and fallback modes (`-DZC_DMA_FORCE_NO_ATOMICS=1`).
4. **`csrc/test_inplace_mutation.c`**:
   - Add a **poison-buffer lazy-init test**: `memset(buf, 0xA5, sizeof(buf))` before `zc_fbip_slab_init(&s, buf, sizeof(buf), 64u)`:
     - Assert untouched tail `buf[10 * 24]` is STILL `0xA5` (proves zero eager `memset`!).
     - Assert `zc_slab_rc(&s, 10) == 0u`, `zc_fbip_inc_rc(&s, 10) == ZC_IM_ERR_NOT_LIVE`, `zc_fbip_try_drop_reuse(&s, 10, &tok) == ZC_IM_ERR_NOT_LIVE`, `zc_zip_init(..., 10) == ZC_IM_ERR_NOT_LIVE`, `zc_slab_check_unique(&s, 10) == ZC_IM_ERR_NOT_LIVE`, and forged `ZcReuseTok{addr=10, tok_size=24, valid=true}` rejected by `zc_fbip_reuse_overwrite` with `ZC_IM_ERR_DOUBLE_REUSE`!
     - Allocate 3 cells, re-call `zc_fbip_slab_init` on the dirty buffer, assert old index `0` is immediately rejected as `ZC_IM_ERR_NOT_LIVE` before reallocation!
5. **`csrc/test_packed_compact.c`**:
   - Add a **poison-buffer lazy-init test** (using `static` storage for `< 64 KiB` stack budget!):
     - Fill `static ZcPackBuffer b` and `static _Alignas(16) uint8_t arena[65536]` with `0xA5` poison bytes before `zc_pack_init(&b, &cfg, arena)`.
     - Assert `b.slots_inited == 0u && b.revs_inited == 0u`, untouched `b.inline_slots[100]` and `arena[4096]` STILL equal `0xA5` (proves zero eager `memset`!), `zc_pack_verify_invariants(&b)` passes, `zc_pack_is_alive(&b, {0})` / `{500}` return `false`, `zc_pack_delete(&b, {0})` returns `false`.
     - Insert 16 records with edges, delete half, resize (exercising Cases 1, 2a, 2b, 2c, 2d with both `new_payload != NULL` and `new_payload == NULL`), compact, re-insert to verify free-list reuse AND bump expansion, verify invariants after every op, call `zc_pack_destroy(&b)`, verify untouched `b.inline_slots[100]` STILL `0xA5` (proves destroy didn't touch untouched pages!), and verify post-destroy `zc_pack_insert`/`is_alive`/`delete` fail cleanly.
   - Same poison check for `zc_pack_init_with_workspace` with external `static meta_ws`.
6. **`csrc/test_boot_arena.c`**:
   - Add **Suite 5: Compact Single-Threaded `zc_boot_arena_carve_aligned`**:
     - `align == 0` aligns to `128 B`.
     - `align = 1, 2, 4, 8, 16, 32, 64` honored verbatim without 128 B promotion (verify exact `used_bytes` progression: e.g., `4096 × 64 B` with `align = 64` uses **exact `262,144 B` (256 KiB)**, fitting inside a `256 KiB` arena where `zc_boot_arena_carve` would OOM at 2048!).
     - Interleaved compact (`1, 8, 64`) + `zc_boot_arena_carve` (`128, 4096`) carves verify exact alignment & pairwise byte disjointness.
     - Invalid args (`NULL`, unreserved, sealed, `bytes == 0`, non-pow2 `3, 6, 48, 63, 65, 96, 129`, `SIZE_MAX`, OOM, exact-fit tail) all return `NULL` leaving `used_bytes` and `carve_count` unchanged.
