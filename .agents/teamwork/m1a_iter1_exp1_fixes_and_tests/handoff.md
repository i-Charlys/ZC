# Explorer 1 Handoff — Sub-Milestone M1a (Iteration 1)
## Scope: F15 (Baseline CI & Build Fixes) + M1a C11 Test Integration & CI Truth Gates

---

## 1. Files, Symbols & Line Numbers Examined

| File | Exact Symbols / Lines Inspected |
| :--- | :--- |
| `csrc/zc_ai_infer.h` | `zc_ai_u4_quantize_group_n` (`L269-323`), `zc_ai_u4_group_quantize` (`L325-330`), `zc_ai_u4_quantize_row` (`L345-368`), `zc_ai_u4_quantize_matrix` (`L370-392`); callers verified in `csrc/test_ai_infer.c` (`L158, 271, 304, 843`), `csrc/zc_gguf.h` (`L1106`), `csrc/zc_ai_fabric.h` (`L38`). |
| `csrc/zc_supercore.h` | `zc_sc_cpu_relax` (`L87-95`), atomics `zc_sc_au32`/`zc_sc_au64` (`L114-199`), `ZcScGhostSparseCtx` (`L421-438`), `zc_sc_ghost_sparse_helper` (`L440-495`), `zc_sc_ghost_sparse_walk_forced` (`L558-628`), `zc_sc_ghost_sparse_walk` (`L632-643`), `ZcScGhostChainCtx` (`L690-706`), `zc_sc_ghost_chain_helper` (`L708-745`), `zc_sc_ghost_chain_walk` (`L748-800`). |
| `csrc/test_supercore.c` | `test_mech1_ghost_core` (`L162-241`, failing assertion at `L231`), `stress_worker_fn` (`L723-798`), `main` (`L829-837`). |
| `tests/test_compiler_core.py` | Imports (`L16-27`), `test_cranelift_aegraph_and_fmcad_certs` (`L450-456`, text-only read), `test_zero_float_ast_audit_and_lean4` (`L702-755`, unguarded `lean` invocation at `L732-740`). |
| `CMakeLists.txt` | Compiler/SIMD flags (`L1-45`), 44 portable C11 targets (`L51-140`), 2 POSIX-only targets (`L142-152`), `test_zclang_rt` (`L154-170`), `zc-native` / `test_zc_native` (`L172-192`), `test_zclang_e2e` (`L194-200`). |
| `scripts/zc_ci_verify.py` | `WRAP_MALLOC_TARGETS` (`L58-79`), `strip_c_comments` (`L90-96`), `find_lean_binary` (`L148-165`), `gate_zero_malloc_audit` (`L180-214`), `gate_wrap_malloc_test` (`L264-341`), `_classify_portable_skip` (`L476-491`), `gate_check_docs_truth` (`L741-841`). |
| `.github/workflows/zc_ci.yml` | `linux-gcc` (`L13-91`), `linux-clang` (`L92-128`), `windows-msvc-mingw` `$msvcTargets` (`L149-160`), `macos-clang` (`L204-248`), `lean4-parity` (`L249-287`). |
| `README.md` | Exact counts verified by `--check-docs-truth`: `64` Lean modules, `59` C11 runtime headers, `3` Lean-generated headers, `31` stdlib `.zc` modules, `27` Windows MSVC targets, `47` C11 test suites (`49` CTest targets). |
| `csrc/test_ai_infer.c`, `csrc/test_zclang_rt.c`, `csrc/test_vmem.c`, `csrc/test_inplace_mutation.c`, `csrc/test_packed_compact.c`, `csrc/test_boot_arena.c` | Existing test structures, static-audit constraints, and exact integration hooks for all M1a features (`F15`, `F23`, `F27`, `F28`, `F29`). |
| `csrc/zclang_std_shim.c`, `csrc/zclang_std_shim_inline.h`, `csrc/zc_vmem.h`, `csrc/zc_inplace_mutation.h`, `csrc/zc_packed_compact.h`, `csrc/zc_boot_arena.h` | Confirmed `csrc/zclang_std_shim_inline.h` already exists (counted among the `59` `csrc/*.h` headers); verified eager `memset` sites (`zc_inplace_mutation.h:809`, `zc_packed_compact.h:308,358`) and dual-region `ZcSwissMap` (`zc_vmem.h:864-872`). |
| `tests/test_ai_u4_inference.py`, `tests/test_ai_ultra_mem.py`, `tests/test_supercore.py` | Secondary static audits on `csrc/zc_ai_infer.h`, `csrc/test_ai_infer.c`, and `csrc/zc_supercore.h` (strict token bans + `-Wvla -Wshadow -Wstrict-prototypes` + `-DZC_SC_FORCE_NO_ATOMICS`). |

---

## 2. Deep Root-Cause Analysis & Concrete Blueprints (F15)

### 2.1 F15a — `csrc/zc_ai_infer.h:314` (`-Werror=stringop-overflow=` on GCC 13.3)

#### Reproduced Error (Empirical)
Running a full CMake GCC 13.3.0 build (`-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -mavx2`) across all 49 CMake targets confirmed this is the **sole** GCC 13.3 build failure in the entire repository:
```text
In function ‘zc_ai_u4_quantize_group_n’,
    inlined from ‘zc_ai_u4_quantize_row’ at csrc/zc_ai_infer.h:360:9,
    inlined from ‘zc_ai_u4_quantize_matrix.part.0’ at csrc/zc_ai_infer.h:384:9:
csrc/zc_ai_infer.h:314:17: error: writing 1 byte into a region of size 0 [-Werror=stringop-overflow=]
  314 |         qbuf[i] = (uint8_t)qi;
      |         ~~~~~~~~^~~~~~~~~~~~~
csrc/zc_ai_infer.h:305:13: note: at offset 32 into destination object ‘qbuf’ of size 32
```

#### Root Cause
In `zc_ai_u4_quantize_group_n` (`csrc/zc_ai_infer.h:269-323`):
1. `n` is clamped to `[1, 32]` (`ZC_AI_U4_GROUP_SIZE`).
2. A stack array `uint8_t qbuf[32]` is populated by a variable-bound loop `for (uint32_t i = 0u; i < n; ++i) { ... qbuf[i] = (uint8_t)qi; }` followed by a tail-zero loop `for (uint32_t i = n; i < 32u; ++i) { qbuf[i] = 0u; }`, and then repacked into `dst_q4_16[0..15]`.
3. Under GCC 13.3 `-O3 -mavx2` when inlined into `zc_ai_u4_quantize_matrix`, GCC auto-vectorizes the `i < n` loop (vector factor 8 / 4) and clones a scalar epilogue loop starting at `i = niters_vector_mult_vf`. When `n == 32`, `niters_vector_mult_vf == 32`, and GCC's `-Wstringop-overflow` pass (`waccess`) analyzes a jump-threaded epilogue path where `i == 32` reaches `qbuf[i] = (uint8_t)qi` before proving that `i < n` is dead on that cloned path.

#### Genuine Bounds-Safe Fix (Zero `#pragma GCC diagnostic` hacks)
Eliminate the temporary `uint8_t qbuf[32]` stack buffer completely and pack directly into `dst_q4_16[0..15]` using a fixed constant loop bound `j < ZC_AI_U4_BYTES_PER_GROUP` (`16u`), split cleanly into the branchless full-group fast path (`n == ZC_AI_U4_GROUP_SIZE`) and the bounds-checked tail-group path (`n < ZC_AI_U4_GROUP_SIZE`):

```c
static inline uint8_t zc_ai_u4_quantize_nibble(float v, float min_v, float inv_scale) {
    float norm = (v - min_v) * inv_scale;
    int32_t qi = (int32_t)(norm + 0.5f);
    if (qi < 0) {
        qi = 0;
    } else if (qi > 15) {
        qi = 15;
    }
    return (uint8_t)qi;
}
```
Replace lines `305-322` inside `zc_ai_u4_quantize_group_n`:
```c
    if (n == ZC_AI_U4_GROUP_SIZE) {
        for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
            uint8_t lo = zc_ai_u4_quantize_nibble(src[j], min_v, inv_scale);
            uint8_t hi = zc_ai_u4_quantize_nibble(src[j + ZC_AI_U4_BYTES_PER_GROUP], min_v, inv_scale);
            dst_q4_16[j] = zc_ai_u4_pack_pair(lo, hi);
        }
    } else {
        for (uint32_t j = 0u; j < ZC_AI_U4_BYTES_PER_GROUP; ++j) {
            uint8_t lo = (j < n) ? zc_ai_u4_quantize_nibble(src[j], min_v, inv_scale) : 0u;
            uint8_t hi = (j + ZC_AI_U4_BYTES_PER_GROUP < n)
                ? zc_ai_u4_quantize_nibble(src[j + ZC_AI_U4_BYTES_PER_GROUP], min_v, inv_scale)
                : 0u;
            dst_q4_16[j] = zc_ai_u4_pack_pair(lo, hi);
        }
    }
```

#### Why This Fix Is Superior & Verified
- **Mathematically eliminates `qbuf` overflow analysis** (no variable-indexed stack buffer exists) and avoids 32 bytes of stack traffic.
- **Zero OOB reads on `src`**: `src[j]` is read iff `j < n`; `src[j + 16]` is read iff `j + 16 < n` (`j + 16 <= 31`, cannot overflow `uint32_t`).
- **Faster full-group path (`n == 32`)**: constant 16-iteration branchless loop over contiguous `src[0..15]` and `src[16..31]`.
- **Empirically tested in `/tmp`**:
  - 0 warnings / 0 errors under GCC 13.3 (`-O3 -mavx2`, `-O3 -march=native`, `-O3 -DZC_AI_FORCE_SCALAR`, `-O2`, `-O1 -fsanitize=undefined,address`), Clang 18.1 (`-O3 -mavx2`, UBSan+ASan), and empty-TU `-Wvla -Wshadow -Wstrict-prototypes` (`tests/test_ai_ultra_mem.py`).
  - Compiles cleanly with `test_ai_infer.c`, `test_ai_fabric.c`, and `test_gguf_llm.c`.
  - **Bit-exact parity verified** against the original algorithm across every `count` in `0..40` plus zero-span constant inputs.
  - Passes all static audits in `tests/test_ai_u4_inference.py` & `tests/test_ai_ultra_mem.py` (0 banned allocator tokens, 0 `<stdlib.h>`/`<math.h>`/POSIX headers, 0 `__int128`).

---

### 2.2 F15b — `csrc/test_supercore.c:231` & `csrc/zc_supercore.h` (Ghost Sparse Prefetch Race)

#### Reproduced Failure (Empirical)
1. Live run of `python3 -B scripts/zc_ci_verify.py --wrap-malloc-test --cc gcc` failed deterministically at:
   ```text
   [FAIL] --wrap-malloc-test: test_supercore triggered heap trap or failed (rc=1):
   [FAIL] /home/antigravity/i-Charlys/ZC/csrc/test_supercore.c:231: Ghost sparse issued 0 prefetches
   ```
2. A minimal warm-cache probe calling `zc_sc_ghost_sparse_walk` 5 times consecutively failed **4 out of 5 runs** with `spawned=1 pf=0 ff=0 spins=0`.

#### Root Cause (Two-Part Thread-Startup Race in `csrc/zc_supercore.h`)
In `zc_sc_ghost_sparse_walk_forced` (`csrc/zc_supercore.h:585-621`) and `zc_sc_ghost_chain_walk` (`csrc/zc_supercore.h:777-793`):
1. `test_supercore.c:210` executes `zc_sc_serial_sparse_walk` immediately before `zc_sc_ghost_sparse_walk`, warming `g_m1_indices` (1 MiB) and `g_m1_table` (8 MiB) into L3 cache.
2. `zc_sc_ghost_sparse_walk_forced` calls `zc_sc_thread_spawn(&helper, zc_sc_ghost_sparse_helper, &ctx)` and **immediately** starts executing all `M1_STEPS = 262,144` iterations without waiting for the helper thread to start.
3. Because `pthread_create` + OS thread scheduling latency on Linux/CI (especially under `-O2` `--wrap-malloc-test` or CPU contention) frequently exceeds the warm-cache loop time, the main thread finishes all 262,144 iterations, sets `ctx.main_step = n_steps` and `ctx.stop_flag = 1`, and calls `zc_sc_thread_join(&helper)` **before** the helper thread executes its first instruction.
4. When the helper finally wakes up, its very first check (`if (zc_sc_u32_load_acq(&ctx->stop_flag) != 0u) break;` at `L454`, and identically at `L722` in `zc_sc_ghost_chain_helper`) immediately exits with `prefetches_issued == 0`.
5. **Why a `test_supercore.c`-only change cannot be a genuine synchronization fix:** `zc_sc_ghost_sparse_walk` spawns and joins its helper thread internally inside `csrc/zc_supercore.h` with no external barrier/callback parameter. Any `test_supercore.c`-only workaround would either weaken `CHECK(st_sparse.prefetches_issued > 0u)` (forbidden) or add probabilistic retries/larger step counts (still racy on loaded CI runners and slower under ASan/UBSan).
6. **File-Ownership Note for Sub-Orchestrator & Worker:** `PROJECT.md:27` assigns **all** `csrc/zc_*.h` exclusively to **M1** (untouched by M2/M3/M4/M5). `csrc/zc_supercore.h` was not enumerated in the short subset list in `SCOPE.md:15-23`, so please note that adding `csrc/zc_supercore.h` to M1a's edit set is required for a genuine deterministic synchronization fix.

#### Why "Ready-on-Entry" Alone Is Still Racy (Adversarial Analysis)
Even if the helper merely set `helper_ready = 1` upon thread entry, the OS scheduler on a 2-vCPU CI runner could preempt the helper *between* `helper_ready = 1` and the first prefetch, allowing the main thread to finish and set `stop_flag = 1` -> helper resumes, checks `stop_flag`, breaks with `prefetches_issued == 0`.

#### Genuine Deterministic Fix ("Prime Initial Run-Ahead Window + Release Handshake")
In `csrc/zc_supercore.h`:
1. On POSIX (`#else` branch around `L56`), add `#  include <sched.h>` alongside `#  include <pthread.h>`.
2. Right after `zc_sc_cpu_relax()` (`L95`), add portable oversubscription-safe yield:
   ```c
   static inline void zc_sc_thread_yield(void) {
   #if defined(_WIN32)
       (void)SwitchToThread();
   #else
       (void)sched_yield();
   #endif
   }
   ```
3. After the portable atomics section (right before `ZcScGhostNode` at `L366`), add the acquire-wait helper:
   ```c
   static inline void zc_sc_wait_ready(zc_sc_au32 *ready_flag) {
       uint32_t spins = 0u;
       while (zc_sc_u32_load_acq(ready_flag) == 0u) {
           if ((spins & 255u) == 255u) {
               zc_sc_thread_yield();
           } else {
               zc_sc_cpu_relax();
           }
           spins += 1u;
       }
   }
   ```
   *(Yielding every 256 spins prevents starvation during `test_8thread_concurrent_stress` where 8 stress threads spawn 8 helpers = 16 threads on 2-vCPU CI runners, while executing 0 syscalls in the fast path.)*
4. Add a 128B cache-line-isolated `helper_ready` atomic to **both** `ZcScGhostSparseCtx` (`L434`) and `ZcScGhostChainCtx` (`L703`):
   ```c
       /* Acquire/release helper startup handshake on its own 128B line. */
       ZC_SC_ALIGNAS(ZC_SC_CACHELINE) zc_sc_au32 helper_ready;
       uint8_t pad_ready[ZC_SC_CACHELINE - sizeof(zc_sc_au32)];
   ```
   *(Adds only 128 B to stack context — total struct ~640 B, well under Windows 64 KiB stack limit.)*
5. In **`zc_sc_ghost_sparse_helper`** (`L451`), before entering `while (h_idx < n)`:
   - Prime up to `prime_end = min(dist, min(n, 64u))` initial run-ahead prefetches (`indices[0..prime_end-1]` into `&table[idx]`, incrementing `prefetched` and `h_idx`), then execute `zc_sc_u32_store_rel(&ctx->helper_ready, 1u);`.
   - Note: `n >= 1` is guaranteed by the early return at `L570`; capping `prime_end <= 64u` guarantees O(1) (~200 ns) bounded non-blocking startup even if a caller passes `lookahead = 1000000`, so `main` can **never** deadlock or stall.
6. In **`zc_sc_ghost_sparse_walk_forced`** (`L583-586`):
   ```c
       zc_sc_u32_store_rlx(&ctx.helper_ready, 0u);
       ZcScThread helper;
       bool spawned = zc_sc_thread_spawn(&helper, zc_sc_ghost_sparse_helper, &ctx);
       if (spawned) {
           zc_sc_wait_ready(&ctx.helper_ready);
       }
   ```
7. Apply the exact mirror in **`zc_sc_ghost_chain_helper`** (`L719`) and **`zc_sc_ghost_chain_walk`** (`L775-778`) so `test_supercore.c:232` (`st_chain.prefetches_issued > 0u`) is equally race-free under load.
8. In **`csrc/test_supercore.c`** (`test_mech1_ghost_core`, after `L233`):
   - Keep **every existing `CHECK(...)` intact** (`L227-233`, zero weakening!).
   - Add a deterministic warm-cache regression loop (e.g., 5 consecutive back-to-back calls to `zc_sc_ghost_sparse_walk` and `zc_sc_ghost_chain_walk` over `M1_STEPS / 4` steps on the already-warm L3 table, asserting `got == ref && st.helper_spawned == 1u && st.prefetches_issued > 0u` on **every** iteration).

#### Empirical Verification in `/tmp`
- **20/20** consecutive warm-cache runs passed (`st.prefetches_issued >= 64u` every single run).
- **3/3** full `test_supercore` runs with `-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free` passed, AND sparse ghost prefetching jumped from `63` prefetches (`40 ms`) to **`238,204` prefetches (`2.98 ms` vs `8.04 ms` serial — 2.7x speedup!)** because Core 1 is now actually running ahead of Core 0!
- Passed ASan + UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all -Wpedantic`) with 0 findings.
- Passed empty-TU strict compilation (`-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes`) on GCC 13.3, GCC 13.3 `-DZC_SC_FORCE_NO_ATOMICS`, and Clang 18.1.
- Satisfies every static token ban in `tests/test_supercore.py:247-270` (0 banned alloc tokens, 0 `<stdlib.h>`, 0 `__int128`, 0 `float`/`double`, 0 `typeof`, 0 `0b` literals).

---

### 2.3 F15c — `tests/test_compiler_core.py:735` (Clean Guard When `lean` Is Absent)

#### Audit of All `lean` References in `tests/test_compiler_core.py`
Full-file audit (`L1-772`) confirmed:
- `L450-456` (`test_cranelift_aegraph_and_fmcad_certs`): reads `lean4/ZcCoreIRCert.lean` as plain text only (no `lean` binary needed).
- `L702-755` (`test_zero_float_ast_audit_and_lean4`): the **only** subprocess invocation of `lean` in the file.
  - `L732-734` checks only `Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"` (missing `LEAN_BIN`/`LEAN4_BIN` env vars and Windows `lean.exe`), then blindly falls back to `Path("lean")` and crashes with `FileNotFoundError` at `L735` when Lean is not installed (confirmed: Lean is absent on this host).
  - `shutil` is not currently imported (`L16-27`).

#### Exact Fix Blueprint (`tests/test_compiler_core.py`)
1. Add `import shutil` (between `import re` and `import subprocess`, `L22-23`) and add `Optional` to `from typing import Dict, List, Optional, Set` (`L27`).
2. Add a helper matching `scripts/zc_ci_verify.py:148-165` (preserving the exact `"leanprover--lean4"` substring so `scripts/zc_ci_verify.py:484` `--portable-only` classification remains intact):
   ```python
   def _find_lean_bin() -> Optional[str]:
       env_bin = os.environ.get("LEAN_BIN") or os.environ.get("LEAN4_BIN")
       if env_bin and Path(env_bin).is_file():
           return env_bin
       pinned = (
           Path.home()
           / ".elan"
           / "toolchains"
           / "leanprover--lean4---v4.36.0"
           / "bin"
           / "lean"
       )
       if pinned.is_file():
           return str(pinned)
       pinned_win = pinned.with_suffix(".exe")
       if pinned_win.is_file():
           return str(pinned_win)
       return shutil.which("lean")
   ```
3. In `test_zero_float_ast_audit_and_lean4()` (`L732-754`):
   - Keep the 5-module zero-float AST audit (`L703-723`) AND static `ZcCoreIRCert.lean` `>= 10` theorems / zero-`sorry` regex assertions (`L726-730`) **always executing**.
   - Guard only the `subprocess.run` block:
     ```python
     lean_bin = _find_lean_bin()
     if lean_bin is None:
         print(
             f"  [PASS] 7. Zero-Float AST Audit (5 modules, 0 floats) & static Lean check "
             f"({len(thm_names)} theorems, 0 sorry) [SKIP: `lean` not found on PATH]"
         )
         return

     p_lean = subprocess.run(
         [lean_bin, "-DwarningAsError=true", str(lean_file)],
         capture_output=True,
         text=True,
         timeout=60,
     )
     ```
   - Result: exits `0` cleanly without `lean`, while executing the full `-DwarningAsError=true` + axiom audit whenever `lean` IS present (including the GitHub Actions `lean4-parity` job).

---

## 3. Audit of CI Truth Gates (`scripts/zc_ci_verify.py`) & Hard Constraints for M1a

### 3.1 Gate 6: `--check-docs-truth` (`scripts/zc_ci_verify.py:741-841`)
Exact assertions enforced against `README.md` (which **M1 CANNOT edit** — owned by M5):
1. `len(list(Path("lean4").glob("*.lean")))` == **`64`**
2. **`len(list(Path("csrc").glob("*.h")))` == `59`**
3. `len(list(Path("stdlib/std").glob("*.zc")))` == **`31`**
4. `len(csrc/*_gen.h with "AUTO-GENERATED BY LEAN")` == **`3`**
5. `.github/workflows/zc_ci.yml` `$msvcTargets` count == **`27`**
6. `README.md` hero ```` ```zc ```` block passes `compile_source(check_only=True, strict_syntax=True)` with zero legacy syntax (`mut`, `let`, `::`, etc.).
7. `"not formally verified"` appears in `README.md`.

**HARD CONSTRAINTS FOR M1a WORKER:**
- **DO NOT create ANY new `csrc/*.h` file!** Verified: `csrc/zclang_std_shim_inline.h` **already exists** and is already counted among the `59` headers. Adding even one `.h` file in `csrc/` immediately breaks `--check-docs-truth`.
- **DO NOT add new CMake test executables in `CMakeLists.txt`!** Keeping `CMakeLists.txt` untouched preserves `README.md`'s stated `47 C11 test suites` / `49 CTest targets` / `27 portable C11 targets on Windows MSVC` AND guarantees every new test automatically runs in **all** CI jobs (Linux GCC, Linux Clang, UBSan+ASan, Windows MSVC, Windows MinGW, macOS Clang, and `--wrap-malloc-test`) without needing `.github/workflows/zc_ci.yml` edits!

### 3.2 Gate 1: `--zero-malloc-audit` (`scripts/zc_ci_verify.py:180-214`)
- **Scanned files (62 total):** ALL `csrc/*.h` (59 files) + `csrc/zclang_std_shim.c` + `csrc/zclang_ffi_helpers.c` + `native_zc/zc_native.c`.
- **Comment/string stripping:** `strip_c_comments` (`L90-96`) strips `//...`, `/*...*/`, `"..."`, `'...'` — it does **NOT** strip `#if 0 ... #endif` dead blocks!
- **Regex (`L192`):** `\b(malloc|calloc|realloc|free)\s*\(`.
- **Stricter per-file token bans** in `tests/test_ai_u4_inference.py:164-184`, `tests/test_ai_ultra_mem.py:217-260`, `tests/test_supercore.py:36-40,251-269`: ban ANY identifier token matching `malloc`, `calloc`, `realloc`, `reallocarray`, `free`, `aligned_alloc`, `posix_memalign`, `valloc`, `pvalloc`, `alloca`, `strdup`, `strndup` (even as struct fields or local variable names!).
- **Rule for Worker:** Never name any identifier, parameter, struct field, or function pointer `free`/`malloc`/`calloc`/`realloc`/`strdup` in any `csrc/*.h`, `csrc/zclang_std_shim.c`, or `csrc/test_*.c` file. Use `avail`, `is_free`, `free_head`, `release`, etc. Never leave `malloc(` inside `#if 0`.

### 3.3 Gate 2: `--wrap-malloc-test` (`scripts/zc_ci_verify.py:264-341`)
- Links `WRAP_TRAP_C` (disables `stdout`/`stderr` buffering via `__attribute__((constructor))` `setvbuf`, aborts on ANY `malloc`/`calloc`/`realloc`/`free`) against the 20 single-file C11 binaries in `WRAP_MALLOC_TARGETS` (`L58-79`) using:
  `cc -std=c11 -O2 -Wall -Wextra -Werror -UNDEBUG -pthread -Icsrc csrc/<name>.c wrap_trap.o -Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free -lm`
- **Important for M1a:**
  - `test_boot_arena`, `test_packed_compact`, `test_ai_infer`, and `test_supercore` are ALL inside `WRAP_MALLOC_TARGETS`! All new tests added to them are automatically runtime-proven 0-heap.
  - Note for F23 (`zc_std_file_*`, `zc_std_fs_*`, `zc_std_stderr_write`, `zc_std_stdin_read*`) and F27 (`zc_std_print_i64`) in `csrc/zclang_std_shim.c`:
    - **Avoid `fopen()`/`fdopen()`** in `zc_std_fs_*` and `zc_std_file_*` because glibc `fopen()` internally calls `malloc()` for `FILE*` and its 4 KiB I/O buffer! Use direct OS file descriptors (`open`/`read`/`write`/`close` + `unlink`/`rename`/`mkdir`/`stat` on POSIX; `CreateFileA`/`ReadFile`/`WriteFile`/`CloseHandle` + `DeleteFileA`/`MoveFileExA`/`CreateDirectoryA`/`GetFileAttributesA` on Win32) stored in a fixed static table -> strictly **0 `malloc`** even inside libc!
    - For `zc_std_print_i64` (F27): format on stack (`char buf[128]` or direct `fwrite` of label + `": "` + stack decimal digits + `"\n"`), using `fwrite` (or POSIX `write(STDOUT_FILENO, ...)`? Wait: check `PROJECT.md:67,100` — contract explicitly specifies **stack-formatted + `fwrite`, no `printf`**, which avoids glibc's `printf` formatting machinery / lazy heap path while preserving `stdout` ordering with other `fwrite` calls like `zc_std_stdout_write`! Double-check `INT64_MIN` via unsigned negation `uint64_t mag = (val < 0) ? (0u - (uint64_t)val) : (uint64_t)val;` — 100% UBSan-clean!).

---

## 4. Comprehensive M1a C11 Test Integration Plan (Zero New CMake Targets, 100% Multi-OS CI Coverage)

Every M1a feature maps cleanly into an **existing** CTest binary that already runs across Linux GCC, Linux Clang, UBSan+ASan, macOS ARM64, Windows MSVC, and Windows MinGW:

| Feature | Target Test File (Existing) | Exact New Test Functions & Edge Cases to Add | CI Matrix Auto-Coverage |
| :--- | :--- | :--- | :--- |
| **F15a**: `zc_ai_infer.h` u4 quantize fix | `csrc/test_ai_infer.c` (inside `test_u4_packing_and_quantize`, `L221-286`) | Test `zc_ai_u4_quantize_group_n` across `count = 0, 1, 15, 16, 17, 31, 32, 33` (tail zero-padding of nibbles `>= count`, zero-span flat vector, dequantize roundtrip error `<= span/30 + eps`). Zero banned tokens/headers (`test_ai_u4_inference.py`). | Linux GCC/Clang, UBSan+ASan, Win MSVC, macOS, `--wrap-malloc-test` |
| **F15b**: `zc_supercore.h` ghost prefetch sync | `csrc/test_supercore.c` (inside `test_mech1_ghost_core`, after `L233`) | Keep all existing `CHECK`s unchanged. Add 5-iteration back-to-back warm-cache loop verifying `ser == gho && st.helper_spawned == 1u && st.prefetches_issued > 0u` for both sparse and chain walks. | Linux GCC/Clang, ASan+UBSan (`test_supercore.py`), macOS, `--wrap-malloc-test` |
| **F23 + F27**: Everyday shim primitives + stack-formatted `zc_std_print_i64` | `csrc/test_zclang_rt.c` (add `test_std_io_env_fs_time_net_v2()`, called in `main()` after `test_std_uma_shim()` at `L2046`) | **1. I/O (F27 + F23):** `zc_std_print_i64` with `0`, `1`, `-1`, `INT64_MAX`, `INT64_MIN` (`-9223372036854775808`), `NULL` label (`"(null)"`), and a 300-byte label (verify exact bytes on POSIX via `pipe`/`dup`/`dup2` capture; return/smoke checks on Win32). `zc_std_stderr_write` (empty `len=0`, negative `len=-1 -> -22`, `NULL`, normal write captured via `pipe`/`dup2` on POSIX). `zc_std_stdin_read` + `zc_std_stdin_read_line` (via POSIX `pipe`/`dup2`: normal line, `\r\n` stripping/contract, buffer-full `-2`, immediate EOF `0`, invalid args `-22`).<br>**2. Env (F23):** `zc_std_env_get` (existing env var e.g. `PATH`, missing var `-> -1`, tiny buffer `-> -2`, invalid `name_len<=0` or NUL byte `-> <0`). `zc_std_cwd` (valid non-empty path, tiny `out_cap=1 -> <0`, `NULL -> <0`). `zc_std_exit` (non-null function pointer check on all OSes; on POSIX `fflush(NULL)` + `fork()` + `zc_std_exit(42)` + `waitpid` verifying exit code `42`).<br>**3. FS (F23):** Using PID-scoped `/tmp/zc_rt_fs_<pid>*` on POSIX and CWD-cleaned `zc_rt_fs_*` on Win32: `zc_std_fs_write_file_bytes` with **`data_len == 0`** (creates/truncates empty file!), verify `zc_std_fs_exists == 1`; `zc_std_fs_append_file_bytes` appending bytes; `zc_std_fs_rename` (old disappears `exists == 0`, new `exists == 1`); `zc_std_fs_mkdir` + nested file + cleanup; `zc_std_file_open` (modes `0=read`, `1=write_trunc`, `2=append`, `3=read_write`), `zc_std_file_write`, `zc_std_file_read`, `zc_std_file_close`, double-close error, invalid handle error, embedded-NUL path rejection (`-22`), table-exhaustion + reclamation; `zc_std_fs_remove` cleanup leaving 0 files behind.<br>**4. Time (F23):** `zc_std_wall_clock_ns()` returns Unix epoch ns (`> 1700000000000000000LL`); `zc_std_sleep_ns(0)` returns `0`, `zc_std_sleep_ns(-1)` rejects `<0`, `zc_std_sleep_ns(1000000)` (~1 ms) returns `0` and monotonic `zc_std_now_ns()` advances.<br>**5. Net IPv4 UDP & TCP (F23):** Bind `0x7F000001u` (`127.0.0.1`) port `0` (ephemeral `*out_port > 0`). UDP `zc_std_udp_bind_ipv4` / `send_to_ipv4` / `recv_from_ipv4` (bounded retry loop for macOS `netisr`!) verifying payload, `*out_ipv4 == 0x7F000001u`, and `*out_port == sender_port`. TCP `zc_std_tcp_listen_ipv4(0x7F000001u, 0, &port)` -> `zc_std_tcp_accept(listener, 5)` timeout (`<0`) -> `zc_std_tcp_connect_ipv4(0x7F000001u, port)` -> `zc_std_tcp_accept(listener, 1000)` -> bidirectional `zc_std_tcp_write` / `zc_std_tcp_read` exact bytes -> `zc_std_tcp_close` (client + server + listener) + double-close safety + invalid handle guards.<br>**Stack hygiene:** Keep every local array `< 4 KiB` (`-Wstack-usage=65536` safe for Windows 1 MiB stack). | Linux GCC/Clang, UBSan+ASan (GCC+Clang), Win MSVC, Win MinGW (`-lws2_32`), macOS Clang |
| **F29a**: Single-region merged `ZcSwissMap` + inline lockless fast path | `csrc/test_vmem.c` (`test_swiss_map`, `L309-399`) + `csrc/test_zclang_rt.c` (`test_std_vmem_shim`, around `L1700-1716`) | In `test_vmem.c`: verify `ZcSwissMap` uses **1** backing `ZcVmemRegion` (e.g., `m.region.base != NULL`, `ctrl` and `slots` lie inside `[region.base, region.base + region.committed_bytes)`, `slots` offset is 16-byte aligned and disjoint from `ctrl`, single-region rehash from cap `16 -> 5000`, tombstone reuse, `zc_smap_destroy` idempotency, page-size agnostic on 4 KiB / 16 KiB pages).<br>In `test_zclang_rt.c`: test both `zc_std_smap_*` AND any new `zc_std_smap_*_inline` fast paths in `zclang_std_shim_inline.h` (put/get/update/del/len, absent key, NULL/closed handle rejection). | Linux GCC/Clang, UBSan+ASan, Win MSVC (`test_zclang_rt`), macOS Clang |
| **F29b**: Lazy `zc_fbip_slab_init` (remove eager 96 KiB `memset`) | `csrc/test_inplace_mutation.c` (add `6f` inside `suite_6_adversarial_regressions` at `L900`) | **Dirty-backing-buffer test:** `memset(sbuf, 0xFF, sizeof(sbuf))` on a 4096-cell (`96 KiB`) `static _Alignas(16)` buffer -> call `zc_fbip_slab_init(&s, sbuf, sizeof(sbuf), 4096u)` -> assert `sbuf[sizeof(sbuf) - 1u] == 0xFFu` (proves 0 eager `memset`!) -> assert `zc_fbip_inc_rc(&s, 0)` and `zc_fbip_try_drop_reuse(&s, 0, &tok)` fail cleanly (`idx >= s->bump`) even though raw bytes are `0xFF` -> allocate 16 cells and run `list_reverse`/`tree_transform_zipper` cleanly with 0 UB under UBSan+ASan! | Linux GCC/Clang, UBSan+ASan, Win MSVC, macOS Clang |
| **F29c**: Lazy `ZcPackBuffer` init (remove eager full-arena / full-inline `memset`) | `csrc/test_packed_compact.c` (add `test_lazy_init_dirty_backing()` called from `main()` at `L157`) | **Dirty-backing-buffer test:** `memset(arena, 0xCC, sizeof(arena))` and `memset(&b, 0xDD, sizeof(b))` -> `zc_pack_init(&b, &cfg, arena)` with `max_slots = 32, max_edges = 64` -> assert `arena[sizeof(arena) - 1u] == 0xCCu` (no eager full-arena zeroing!) -> insert/read/resize/delete/compact/verify_invariants cleanly with 0 uninitialized reads under ASan+UBSan and 0 heap calls under `--wrap-malloc-test`! | Linux GCC/Clang, UBSan+ASan (Linux+macOS), Win MSVC, Win MinGW, macOS, `--wrap-malloc-test` |
| **F29d**: `zc_boot_arena_carve_aligned` compact alignment | `csrc/test_boot_arena.c` (add `suite_5_compact_carve_aligned()` called from `main()` at `L351`) | Test `zc_boot_arena_carve_aligned(&arena, bytes, align)` with `align = 1, 8, 16, 32, 64, 128, 4096`: verify `align=8` / `align=16` does **NOT** pad up to 128 B (measure `arena.used_bytes` strictly compact — e.g. two 16B carves with `align=16` consume exactly `32 B`, NOT `144 B`!), verify pairwise byte disjointness, verify `align=0` behavior matches documented default, verify non-power-of-two `align` (3, 6, 96) rejected (`NULL`), verify `bytes=0` / `NULL` / sealed / overflow / OOM rejected (`NULL`) without mutating `used_bytes`/`carve_count`. | Linux GCC/Clang, UBSan+ASan, Win MSVC, Win MinGW, macOS, `--wrap-malloc-test` |

### 4.1 Verification Commands for F28 (`-DZC_STD_SELECTIVE`) & Fallback Dry-Compiles (M1a Gate)
Because `CMakeLists.txt` compiles `zclang_std_shim.c` in default (all-subsystems-on) mode for `test_zclang_rt`, the Worker and Gate MUST explicitly run these read-only `/tmp` compile & binary-size checks for F28 and portability:
1. **Selective `.bss` proof (`-DZC_STD_SELECTIVE -DZC_STD_NEED_IO`):**
   ```bash
   cc -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG -DZC_STD_SELECTIVE -DZC_STD_NEED_IO \
      -I csrc -c csrc/zclang_std_shim.c -o "$TD/shim_io.o"
   size "$TD/shim_io.o"   # Assert .bss is ~0 B (vs ~8.69 MB / 8.29 MiB when all subsystems compiled!)
   ```
2. **Per-subsystem compilation isolation sanity:** compile `csrc/zclang_std_shim.c` with `-DZC_STD_SELECTIVE -DZC_STD_NEED_<X>` for every active subsystem (`IO`, `ENV`, `FS`, `TIME`, `NET`, `MMAP`, `ARENA`, `VMEM`, `URING`, `NVME`, `UMA`, `DATAPLANE`, etc.) under both GCC 13.3 and Clang 18.1 with `-Wall -Wextra -Werror` to prove zero unused-function (`-Wunused-function` on Clang!) or missing-helper errors when only one subsystem is enabled!
   - **Clang Portability Warning (`zc-multi-os-ci` #2):** Any `static` helper in `csrc/zclang_std_shim.c` shared across a subset of subsystems (e.g., `zc_std_copy_cpath` at `L224`, `zc_std_wsa_init`, etc.) MUST either be guarded by the union of `#if` macros that use it OR marked `static inline` (or `ZC_UNUSED`), otherwise Clang `-Werror,-Wunused-function` will fail under `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO`!
3. **Fallback dry-compile (MSVC / no-atomics / no-uring / no-dataplane simulation from `zc-multi-os-ci` #4):**
   ```bash
   cc -std=c11 -O2 -Wall -Wextra -Werror -UNDEBUG \
      -DZC_SHIM_HAVE_URING_HEADER=0 -DZC_SHIM_HAVE_DATAPLANE_HEADER=0 \
      -DZC_DMA_FORCE_NO_ATOMICS=1 -I csrc -c csrc/zclang_std_shim.c -o "$TD/shim_fallback.o"
   ```
4. **Full Gate Commands:**
   - GCC 13.3 & Clang 18.1 CMake build + `ctest -E test_zclang_e2e --output-on-failure`
   - UBSan+ASan (`-std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG -fsanitize=undefined,address -fno-sanitize-recover=all`) on `test_ai_infer`, `test_supercore`, `test_vmem`, `test_inplace_mutation`, `test_packed_compact`, `test_boot_arena`, and `test_zclang_rt` (without `-Wpedantic` on `test_zclang_rt` matching `zc_ci.yml:57`, or with `-Wpedantic` if clean!)
   - `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth --wrap-malloc-test --cc gcc`
   - `python3 -B scripts/zc_ci_verify.py --wrap-malloc-test --cc clang`
   - `python3 -B tests/test_compiler_core.py` (without `lean`)

---

## 5. Risk Register & Guardrails Summary
1. **`csrc/*.h` count lock (`59`)**: Creating any new header in `csrc/` breaks `--check-docs-truth` (M1 cannot edit `README.md`). Reuse existing `csrc/zclang_std_shim_inline.h` and existing headers only.
2. **Clang `-Werror,-Wunused-function` under `-DZC_STD_SELECTIVE`**: Every non-inline `static` helper in `csrc/zclang_std_shim.c` must be `#if`-guarded or `static inline` so single-subsystem selective builds compile with 0 warnings on Clang 18.1.
3. **`csrc/zc_supercore.h` M1a scope note**: Fixing `test_supercore.c:231` cleanly requires the `helper_ready` prime handshake in `csrc/zc_supercore.h` (M1-owned per `PROJECT.md:27`).
4. **Zero `fopen` in F23 shim**: Use raw POSIX fds / Win32 `HANDLE`s in a fixed static table (0 hidden glibc `malloc`).
5. **Lazy-init safety (F29b/F29c)**: Removing eager `memset` in `zc_fbip_slab_init` and `zc_pack_init` requires checking `idx >= s->bump` (in `zc_inplace_mutation.h`) and only initializing active metadata ranges (in `zc_packed_compact.h`); dirty-buffer (`0xFF`/`0xCC`/`0xDD`) tests will catch any latent uninitialized read immediately under ASan/UBSan.
6. **Windows 1 MiB stack & macOS 16 KiB pages**: Keep test stack frames `< 64 KiB` (`-Wstack-usage=65536`), never hardcode `4096` for page alignment in `ZcSwissMap` or tests, and use bounded retry/timeout loops for loopback UDP tests on macOS `netisr`.
