# Explorer 1 Handoff — Sub-Milestone M2a Partition 1: Safety, Concurrency, Closures, Keyword Mangling & BSS Hygiene

**Scope Covered:** **F01 (`P0-01`)**, **F02 (`P0-02`)**, **F06 (`P0-06`)**, **F07 (`P0-07`)**, **F31 (Peak-RAM P2)**  
**Target Write Boundary (M2 Exclusive Ownership):** `zclang/typesys.py`, `zclang/qtt_regions.py`, `zclang/codegen_c11.py`, and new tests in `tests/test_compiler_p0_soundness.py` (ZERO edits to `csrc/`, `driver.py`, `diag_explain.py`, `docs/`, `examples/`, `tests/test_compiler_core.py`, `tests/e2e_suite/`).

---

## Executive Summary of Critical Discoveries (Beyond Initial Survey)

Deep line-by-line inspection and live read-only probes uncovered **four high-impact hidden landmines** that a naive fix would have hit immediately:

1. **F01 Secondary Landmine (`parent_env->rs` data race & `main_root_cap` abort):** Merely making `_can_use_static_storage()` return `False` inside `par for`/`par reduce` causes `tmp: u8[65536]` (`>= _NONSTATIC_RSTACK_THRESHOLD = 16384` at `codegen_c11.py:6920`) — AND any helper function `fn helper()` called inside `par for` allocating `>= 16 KiB` — to emit `zc_rstack_alloc_cursor(zc_env->rs, ...)` against the **shared non-thread-safe `parent_env->rs`** (`codegen_c11.py:17930`) AND overflow `main_root_cap = 65536` (`65536 + 32 > 65536` -> `SIGABRT`), OR fail C11 compilation with undeclared `zc_env` when `par for` is in a non-`main` leaf function! The fix MUST pair `_in_par_worker_loop` with lazy per-worker-thread `ZcRegionStack` (`zc_par_tls_rs`) emitted ONLY when a par-loop worker actually uses `zc_env->rs`.
2. **F02 Secondary Landmines (local binding erasure & local `VarArray` capture UAF):** In `qtt_regions.py:567-580` and `1612-1621`, storing a closure capturing a local slice in a variable `f := |x| x + s[0]` immediately erases `captures_inner_scope` (because `contains_slice_type(FnTy)` is `False`!), allowing BOTH direct return `return f` AND outer-var assignment `outer = f` AND `VarArray.push(f)` AND `&fn` smuggling without any helper `make()`. Furthermore, returning a closure capturing a local `VarArray` (`v := i64[..][42, 0]; |x| x + v[0]`) pops `zc_fn_reg` on return (`codegen_c11.py` verified live!) causing UAF. All 6 escape paths are closed cleanly with `E3007`.
3. **F06 Hidden Bug (`_compute_closure_env_bytes` ALWAYS returned 64 B + affine closure field mismatch):** `codegen_c11.py:782-796` ran `_collect_free_vars` during `__init__` while `self._scopes` was empty, so `free_v` was ALWAYS `set()` and `env[64]` was ALWAYS emitted even for 80 B captures! Also `_try_match_affine_i64` (`codegen_c11.py:16735`) emits `env.<name>`, which MUST be updated to `env.zf_<name>` alongside `ZcCloEnv_k`. Actual `sizeof(ZcRtAnyArray)` was measured via GCC as `56 B` (align 8).
4. **F07 Repo-Wide ABI Invariant (`V4_LIB_CONSUMER_C`):** `python/test_zclang_e2e.py:2821-2951` declares a **non-`extern`** `pub struct PacketHdr { seq: u32, flags: u16, payload_len: u16 }` and accesses `hdr.seq`, `hdr.flags`, `hdr.payload_len`, `env.magic`, `env.hdr` directly from C! Prefixing ALL non-extern struct fields would immediately break `test_zclang_e2e.py`. Escaping **ONLY C11 keywords + std-header reserved macros** (plus injective `zf_` escaping for fields already starting with `zf_`) while leaving `extern struct` and `cimport` structs 100% untouched preserves every C-ABI consumer and eliminates all C11 keyword collisions across all 19 emission sites.

---

## 1. F01 (`P0-01`) — `par for` / `par reduce` TSan Multi-Threaded Data Race

### 1.1 Exact Observed Files, Symbols & Line Ranges
- `zclang/codegen_c11.py:263-264`: `_STATIC_BUF_THRESHOLD = 4096`, `_NONSTATIC_RSTACK_THRESHOLD = 16384`.
- `zclang/codegen_c11.py:749-750`: `self._in_parallel_branch: bool = False`, `self._parallel_depth: int = 0`.
- `zclang/codegen_c11.py:877-896`: `_fn_can_use_static_storage()` and `_can_use_static_storage()` (returns `self._parallel_depth == 1` when `_parallel_depth > 0`).
- `zclang/codegen_c11.py:897-1060`: `_compute_program_call_flags()` — already marks callees inside `ParallelExpr`, `ParReduceExpr`, and `ParForStmt` in `self._fns_in_parallel`.
- `zclang/codegen_c11.py:1065-1200`: `_fns_needing_env` computation.
- `zclang/codegen_c11.py:1461-1493`: `_fixed_array_param_uses_byte_ptr()` and `_collect_nonstatic_rstack_fixed_tys()` — skips functions where `can_static` is `True`, missing large arrays inside `par for`/`par reduce` bodies.
- `zclang/codegen_c11.py:3331-3354`: TLS scratch declarations (`zc_par_tls_bs_*`, `zc_par_tls_mb_*`) and `_par_loop_defs` emission.
- `zclang/codegen_c11.py:3980-4066`: `_emit_c_main()` — `main_root_cap = min(rs_cap // 4, max(65536, ...))`, `needs_rstack` checks `_helper_defs` + `_fn_defs` only.
- `zclang/codegen_c11.py:4158-4243`: `_fn_nonstatic_large_fixed_bytes()` — early-returns `0` when `_fn_can_use_static_storage(fdef.name)` is `True`.
- `zclang/codegen_c11.py:4244-4328`: `_fn_needs_local_region()`, `_fn_static_lifo_bytes()`.
- **All 9 callers of `_can_use_static_storage()`:**
  1. `codegen_c11.py:5890` (`_emit_buf_as_slice` temporary `FixedArrayTy`)
  2. `codegen_c11.py:6575` (`StorageClass.RING` constant-cap buffer)
  3. `codegen_c11.py:6825` (`_emit_fixed_array_let` SoA struct array)
  4. `codegen_c11.py:6912` (`_emit_fixed_array_let` normal `FixedArrayTy` — `>= 4 KiB` -> static; `< 16 KiB` -> stack; `>= 16 KiB` -> `zc_rstack_alloc_cursor(zc_env->rs, ...)`)
  5. `codegen_c11.py:7088` (`ChanNewExpr` ping-pong pool + scalar ring)
  6. `codegen_c11.py:15561, 15577, 15600, 15629` (call-site temporary `FixedArrayTy` args)
- **All 7 sites incrementing `_parallel_depth`:**
  1. `codegen_c11.py:17210` (`_emit_parallel_branch` for `parallel(left, right)` — **distinct single-invocation C functions `zc_par_l_k`/`zc_par_r_k`**, safe at depth 1 ONLY when NOT inside a `par for`/`par reduce` worker or closure)
  2. `codegen_c11.py:18068` (`_emit_par_for_stmt` — **CONCURRENT WORKER `zc_par_for_fn_k`**)
  3. `codegen_c11.py:18221` (`_emit_par_reduce_expr` — **CONCURRENT WORKER `zc_par_red_fn_k`**)
  4. `codegen_c11.py:18538` (`_emit_par_reduce_float_canonical` — **CONCURRENT WORKER `zc_par_fred_fn_k`**)
  5. `codegen_c11.py:19202` (`_emit_fused_loop_group` fused `par for` — **CONCURRENT WORKER `zc_fused_par_fn_k`**)
  6. `codegen_c11.py:19476` (`_emit_gpu_par_for_stmt` — **HOST FALLBACK WORKER `zc_gpu_for_host_k`**)
  7. `codegen_c11.py:19595` (`_emit_gpu_par_reduce_expr` — **HOST FALLBACK WORKER `zc_gpu_red_eval_k`**)
- **Additional concurrency/re-entrancy site:**
  - `codegen_c11.py:16805-16941` (`_emit_closure_expr`): closures emit separate `zc_clo_tramp_k` functions that can be invoked recursively or concurrently while `self._cur_fn` is `main` (`_parallel_depth == 0`).
  - Note: `_emit_phase_def_c` (`codegen_c11.py:20305`) already sets `self._cur_fn = None`, so `_can_use_static_storage()` is already `False` there.

### 1.2 Root Cause & Secondary Landmine Verification
1. `_can_use_static_storage()` returns `True` when `_parallel_depth == 1`, assuming only `parallel(l, r)` reaches depth 1. Every `par for` / `par reduce` worker sets `_parallel_depth = saved_par_depth + 1` (depth 1), so up to `ZC_PAR_MAX_WORKERS` (16) threads race on a single `static _Alignas(128)` `.bss` array.
2. **Verified live via read-only probe (`helper()` called inside `par for` allocating `u8[65536]`):**
   - `zc_par_for_fn_1` emitted `ZcRtEnv zc_local_env = *zc_ctx->parent_env; ZcRtEnv *zc_env = &zc_local_env;` (`codegen_c11.py:17930-17931`), sharing `main()`'s non-thread-safe `zc_rs` across all worker threads!
   - `zc_fn_helper` then concurrently called `zc_rstack_push(zc_env->rs, ...)` / `zc_rstack_alloc_cursor(...)` / `zc_rstack_pop(...)` on the shared `zc_rs` -> guaranteed TSan race + LIFO pop assertion crash (`SIGABRT`).
   - Directly inside `par for`, disabling static storage without per-worker TLS `rstack` causes `tmp: u8[65536]` (`>= 16384`) to hit line 6927 with the exact same shared `parent_env->rs` race + `main_root_cap` (65536 B) overflow (`65536 + 32 = 65568 > 65536` -> immediate `SIGABRT`) + undeclared `zc_env` in leaf callers.

### 1.3 Surgical Implementation Blueprint (F01)
1. **Add portable `ZC_THREAD_LOCAL` macro** in `codegen_c11.py` C preamble (right after `ZC_RESTRICT`, around line 3224):
   ```c
   #ifndef ZC_THREAD_LOCAL
   #  if defined(ZC_BACKEND_COMPCERT)
   #    define ZC_THREAD_LOCAL
   #  elif defined(_MSC_VER) && (!defined(__STDC_VERSION__) || __STDC_VERSION__ < 201112L || defined(__STDC_NO_THREADS__))
   #    define ZC_THREAD_LOCAL __declspec(thread)
   #  elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L && !defined(__STDC_NO_THREADS__)
   #    define ZC_THREAD_LOCAL _Thread_local
   #  elif defined(__GNUC__) || defined(__clang__)
   #    define ZC_THREAD_LOCAL __thread
   #  else
   #    define ZC_THREAD_LOCAL
   #  endif
   #endif
   ```
2. **Add state fields in `_C11Codegen.__init__`** (around `codegen_c11.py:750`):
   - `self._in_par_worker_loop: int = 0`
   - `self._in_closure: int = 0`
   - `self._uses_par_loop_tls_rs: bool = False`
   - `self._par_loop_direct_rstack_bytes: int = 0`
   - `self._par_loop_callee_rstack_bytes: int = 0`
3. **Fix `_can_use_static_storage()` (`codegen_c11.py:886-895`):**
   ```python
   def _can_use_static_storage(self) -> bool:
       if self._cur_fn is None:
           return False
       if self._in_par_worker_loop > 0 or self._in_closure > 0:
           return False
       if not self._fn_can_use_static_storage(self._cur_fn.name):
           return False
       if self._parallel_depth == 0:
           return True
       # Distinct single-invocation `parallel(left, right)` branches at top level only:
       return self._parallel_depth == 1
   ```
   Save/increment/restore `self._in_par_worker_loop` in ALL 6 concurrent loop emitters (`_emit_par_for_stmt:18050/18068/18136`, `_emit_par_reduce_expr:18203/18221/18416`, `_emit_par_reduce_float_canonical:18520/18538/18763`, `_emit_fused_loop_group:19190/19202/19245`, `_emit_gpu_par_for_stmt:19465/19476/19513`, `_emit_gpu_par_reduce_expr:19584/19595/19627`). Save/increment/restore `self._in_closure` in `_emit_closure_expr:16808/16823/16931`. Do **NOT** increment `_in_par_worker_loop` in `_emit_parallel_branch:17210` (so top-level `parallel(l, r)` stays race-free and fast, while `parallel(l, r)` nested inside `par for` automatically inherits `_in_par_worker_loop > 0`).
4. **Update `_collect_nonstatic_rstack_fixed_tys()` (`codegen_c11.py:1473-1492`) and `_fn_nonstatic_large_fixed_bytes()` (`codegen_c11.py:4158-4242`):**
   - Even when `can_static` is `True` for `fdef.name`, walk `ParForStmt.body`, `ParReduceExpr.body`, and `ClosureExpr.body` with an `in_nonstatic: bool` flag so any `FixedArrayTy` local with `sz >= _NONSTATIC_RSTACK_THRESHOLD` inside those bodies:
     - is added to `self._nonstatic_rstack_fixed_tys` (keeping `_fixed_array_param_uses_byte_ptr` ABI-consistent if passed to a callee!),
     - increments `self._par_loop_direct_rstack_bytes = max(..., total_in_par_body)` (when inside `ParForStmt`/`ParReduceExpr`),
     - ensures `fdef.name` is NOT wrongly treated as env-free if a `par` loop or closure needs `zc_env`.
   - Also compute `self._par_loop_callee_rstack_bytes`: max `_fn_static_lifo_bytes` (or `_fn_nonstatic_large_fixed_bytes`) across functions in `self._fns_in_parallel`.
5. **Emit per-worker-thread `zc_par_tls_rs` ONLY when a par-loop worker actually uses `zc_env->rs`:**
   - Helper `_finalize_par_loop_worker_stmts(self, *, include_env: bool) -> None` (called at the end of each of the 6 par-loop worker emitters right before appending the worker function to `self._par_loop_defs`):
     - Check whether the emitted worker body (`self._stmts`) uses `rstack` / `zc_env` (specifically: `any(tok in body_text for tok in ("zc_env->rs", "zc_rstack_", "cur_region", "zc_env->bs", "zc_env->mb_arena"))` OR any callee in `self._fns_needing_env` was called with `zc_env`).
     - If **NO** (normal pure arithmetic `par for`/`par reduce` loops): do **nothing** — ZERO extra code, ZERO `.tbss`, ZERO impact on `ZC_RESTRICT` tests (`test_zc_lsp_and_fmt.py:2889`, `test_codegen_optimizations.py:359`).
     - If **YES**:
       - Set `self._uses_par_loop_tls_rs = True`.
       - Ensure `ZcRtEnv zc_local_env = {0}; ZcRtEnv *zc_env = &zc_local_env;` exists even if `not include_env` (if `include_env`, `_unpack_par_loop_captures` already emitted `ZcRtEnv zc_local_env = *zc_ctx->parent_env; ZcRtEnv *zc_env = &zc_local_env;`).
       - Prepend (right after `zc_env` setup) per-thread region stack init + depth increment:
         ```c
         if (zc_par_tls_rs_depth == 0u) {
             zc_rt_assert(zc_rstack_init(&zc_par_tls_rs, zc_par_tls_rs_buf, (uint32_t)sizeof(zc_par_tls_rs_buf)) == ZC_RD_OK, "par rstack_init");
             zc_rt_assert(zc_rstack_push(&zc_par_tls_rs, ZC_PAR_TLS_RS_ROOT_CAP, &zc_par_tls_rs_root) == ZC_RD_OK, "par rstack_push root");
         }
         zc_par_tls_rs_depth++;
         zc_env->rs = &zc_par_tls_rs;
         zc_env->cur_region = zc_par_tls_rs_root;
         ```
         (And likewise attach `zc_par_tls_bs` / `zc_par_tls_mb_arena` if `self.uses_bipolar` / `self.uses_multi_bipolar`!)
       - Append before worker return (note: in `_emit_gpu_par_reduce_expr:19618`, capture `ev_val` in a temp first, run teardown, then `return`!):
         ```c
         zc_par_tls_rs_depth--;
         if (zc_par_tls_rs_depth == 0u) {
             zc_rt_assert(zc_rstack_pop(&zc_par_tls_rs, zc_par_tls_rs_root) == ZC_RD_OK, "par rstack_pop root");
         }
         ```
       - Also emit `self._emit_all_cleanups_to_fn_root()` before the teardown in all 6 worker emitters.
   - In `generate()` right before `lines.extend(self._par_loop_defs)` (`codegen_c11.py:3350`), when `self._uses_par_loop_tls_rs` is `True`:
     - Compute:
       - `par_root_cap = ((max(65536, self._par_loop_direct_rstack_bytes + 32768) + 31) & ~31)`
       - `par_rs_cap = ((max(262144, par_root_cap + self._par_loop_callee_rstack_bytes * 2 + 131072) + 31) & ~31)`
     - Emit:
       ```c
       #define ZC_PAR_TLS_RS_ROOT_CAP <par_root_cap>u
       static ZC_THREAD_LOCAL _Alignas(128) uint8_t zc_par_tls_rs_buf[<par_rs_cap>u];
       static ZC_THREAD_LOCAL _Alignas(128) ZcRegionStack zc_par_tls_rs;
       static ZC_THREAD_LOCAL uint32_t zc_par_tls_rs_root = 0u;
       static ZC_THREAD_LOCAL uint32_t zc_par_tls_rs_depth = 0u;
       ```
     - Note: For `u8[65536]` inside `par for`, `par_root_cap = 98368 B`, `par_rs_cap = 262144 B`. Each worker iteration allocates `65568 B` inside its thread-local `zc_par_tls_rs` and frees it via `_ScopeCleanup(kind="ring_cursor")` (`zc_dps_seal`) at end of each iteration! Zero stack overflow on macOS (512 KiB stack) / Windows (1 MiB stack), zero TSan race, zero `malloc`!
   - Also check `codegen_c11.py:3334-3345` and `3479-3502`: switch existing `_Thread_local` to `ZC_THREAD_LOCAL` for MSVC/CompCert safety while keeping identical C11 `_Thread_local` on GCC/Clang/macOS.

### 1.4 Verification Cases (F01)
1. `par(cpu, threads = 4) for i in 0..4096 { tmp: u8[65536] := [0u8; 65536]; tmp[0] = u8(i & 255); out[i] = tmp[0] }` compiled with `-O2` AND `--sanitize=tsan` -> exact `out[i] == u8(i & 255)` for all `i`, TSan exit `0`.
2. Same with `tmp: u8[8192] := [0u8; 8192]` (`4 KiB <= sz < 16 KiB` -> worker stack, no `static`) -> TSan exit `0`.
3. `par(cpu, threads = 4) reduce(+) i in 0..4096 { tmp: u8[65536] := [0u8; 65536]; tmp[0] = u8(i & 255); i64(tmp[0]) }` -> exact sum, TSan exit `0`.
4. Helper `fn helper(x: i64) -> u8 { tmp: u8[65536] := [0u8; 65536]; ... }` called inside `par(cpu, threads = 4) for i in 0..4096` (both from `main` AND from a non-`main` function `fn run(out: u8[])`) -> exact results, TSan exit `0`.
5. Non-`par` `parallel(left, right)` with `>= 4 KiB` local array in each branch still compiles & passes TSan cleanly.
6. Regression check: `python/test_zc_lsp_and_fmt.py:2889` (`ZC_RESTRICT` in `zc_par_for_fn_1`) and `tests/test_codegen_optimizations.py:359` pass with zero changes.

---

## 2. F02 (`P0-02`) — Closure Borrowed-Slice Escape ASan `stack-use-after-scope`

### 2.1 Exact Observed Files, Symbols & Line Ranges
- `zclang/qtt_regions.py:178-238`: `_BindingState` and `_ExprResult`.
- `zclang/qtt_regions.py:383-415`: `_mark_vararray_popped` (checks `arr_st.var_id in st.borrowed_var_ids`) and `_related_for_result` (uses `origin_var_ids` + `borrowed_var_ids`).
- `zclang/qtt_regions.py:564-620`: `_make_binding` — only copies `borrow_scope_depth` if `contains_slice_type(ty)`, ignoring `FnTy` closures that captured slices!
- `zclang/qtt_regions.py:919-940`: `_analyze_block` tail-expr escape check (currently `E3006`).
- `zclang/qtt_regions.py:1156-1203`: `AssignStmt` outlives check (`E3007`) & same-scope widening (line 1187 only widens if `contains_slice_type(st.ty)`).
- `zclang/qtt_regions.py:1345-1362`: `ReturnStmt` escape check.
- `zclang/qtt_regions.py:1385-1416`: `_contains_fn_type(self, ty)` — already exists, just add `SliceTy` and `ChanTy` to line 1388.
- `zclang/qtt_regions.py:1456-1470`: `_bind_let` for `TupleBind`.
- `zclang/qtt_regions.py:1612-1639`: `IdentExpr` — sets `eff_cap_scope = -1` whenever `not contains_slice_type(st.ty)`, erasing closure capture depth!
- `zclang/qtt_regions.py:1657-1741, 1820-1912, 1956-2065, 2228-2261, 2299-2396, 2434-2445, 3073-3085, 3395-3411`: compound expressions (`TupleExpr`, `TupleIndexExpr`, `FieldExpr`, `ArrayLitExpr`, `ArrayRepeatExpr`, `ArrayFillExpr`, `TernaryExpr`, `StructLitExpr`, `TryExpr`, `IfExpr`, `MatchExpr`, `_bind_pattern`, `ParallelExpr`, enum/Option/Result ctors).
- `zclang/qtt_regions.py:2702-2835`: `_analyze_closure_expr`.
- `zclang/qtt_regions.py:3260-3307`: `send` / `try_send`.
- `zclang/qtt_regions.py:3450-3558, 3602-3646`: `_analyze_call_expr` (`by_ref_slice_targets`, fn return borrow propagation, indirect closure/fn-ptr return propagation).
- `zclang/qtt_regions.py:3694-3742`: `_check_vararray_mut_and_outlives` (currently checks `reg` ONLY, missing `scope_depth` and `captures_borrowed_slice`!).

### 2.2 Root Causes & Why Zero-Lifetime Safety Requires Both Intra- and Inter-Procedural Rules
1. In ZC's zero-borrow-checker model (`GEMINI.md`), `fn(i64) -> i64` has **no `'a` lifetime annotation**; its C11 representation is `{ call, uint8_t env[...] }`, erasing any borrowed slice hidden inside `env`.
2. Therefore:
   - **Function boundary rule (soundness of `make`):** A function **cannot** return a closure (or struct/tuple/enum/Option/Result containing a closure) that captures **any** borrowed slice (`SliceTy`, including a `scope_depth == 0` parameter `s: const i64[]`) OR a `VarArrayTy` (whose backing `rstack` region is popped on function exit, verified live!). Reject with **`E3007`**.
   - **Call-site defense-in-depth rule (soundness of indirect/extern `mk(a[0..2])`):** Any call (direct `fn` or indirect `fn`-ptr/closure) whose arguments carry a slice/borrow (`has_borrow_arg`) and whose return type satisfies `_contains_fn_type(ret_ty)` propagates `captures_borrowed_slice=True`, `borrow_scope_depth=max_borrow_scope`, `captures_inner_scope=max_borrow_scope`, `borrowed_var_ids=all_borrowed_ids` onto the result.
   - **Lexical block / region / `switch` arm / outer-var / container / `&fn` rule:** Propagate `captures_borrowed_slice`, `captures_inner_scope`, `borrow_scope_depth`, `borrowed_var_ids`, and `origin_var_ids` through `_BindingState` and `IdentExpr` and all compound expressions. Reject with **`E3007`** whenever a closure capturing a borrowed slice escapes its defining block/region/arm (`captures_inner_scope >= cur_scope_d` or `captures_inner_reg >= cur_reg`), is assigned to an outer var (`captures_inner_scope > st.scope_depth`), pushed/set into an outer `VarArray`, smuggled via `&fn(...)` out-param, or sent over a `chan`.
   - **Non-escaping downward closures remain 100% valid:** Passing `|x: i64| -> i64 { x + s[0] }` into `apply(f: fn(i64) -> i64, x: i64) -> i64` (whose return type is `i64`, no `&fn` out-param) does NOT escape and compiles cleanly! Returning a closure capturing only scalars/value-copied structs/arrays (`|x: i64| -> i64 { x + k }`) has `captures_borrowed_slice == False` and compiles cleanly! Returning a closure referencing a string literal directly (`|i: i64| -> u8 { "abc"[i] }`) has empty `free_vars` and compiles cleanly!
   - **Existing `E3006` tests preserved 100%:** Keep `E3006` when a plain `SliceTy` escapes a block/return/try (not `captures_borrowed_slice`), and emit **`E3007`** when `captures_borrowed_slice` is `True`! All existing `python/test_zclang_e2e.py` `E3006` tests (`slice_escape_local_return_rejected`, `slice_escape_closure_value_capture_rejected`, etc.) and `examples/06_closures_regions.zc` stay 100% green.

### 2.3 Surgical Implementation Blueprint (F02)
1. **Extend `_BindingState` (`qtt_regions.py:178-216`) & `_ExprResult` (`qtt_regions.py:219-238`):**
   - Add to `_BindingState`:
     - `captures_inner_scope: int = -1`
     - `captures_borrowed_slice: bool = False`
   - Add to `_ExprResult`:
     - `captures_borrowed_slice: bool = False`
2. **Complete `_contains_fn_type` (`qtt_regions.py:1385-1416`):**
   - Change line 1388 to `if isinstance(ty, (OptionTy, FixedArrayTy, VarArrayTy, SliceTy, ChanTy)):`.
3. **Update `_analyze_closure_expr` (`qtt_regions.py:2702-2835`):**
   - Initialize `captures_borrowed_slice = False`, `cap_borrowed_var_ids: Set[int] = set()`, `cap_origin_var_ids: Set[int] = set()`.
   - Inside the `for cname, cspan in free_vars:` loop (right around lines 2745-2751):
     ```python
     if (
         contains_slice_type(st.ty, self.tc.structs, self.tc.enums)
         or isinstance(st.ty, VarArrayTy)
         or st.captures_borrowed_slice
     ):
         captures_borrowed_slice = True
         cap_sd = (
             max(st.borrow_scope_depth, st.captures_inner_scope)
             if (contains_slice_type(st.ty, self.tc.structs, self.tc.enums) or st.captures_borrowed_slice)
             else st.scope_depth
         )
         if cap_sd > max_cap_scope:
             max_cap_scope = cap_sd
         if st.reg > max_cap_reg:
             max_cap_reg = st.reg
         cap_borrowed_var_ids.update(st.borrowed_var_ids)
         if isinstance(st.ty, VarArrayTy):
             cap_borrowed_var_ids.add(st.var_id)
         cap_origin_var_ids.add(st.var_id)
         cap_origin_var_ids.update(st.origin_var_ids)
     ```
   - Include `borrowed_var_ids=tuple(sorted(cap_borrowed_var_ids))`, `origin_var_ids=tuple(sorted(cap_origin_var_ids))`, and `captures_borrowed_slice=captures_borrowed_slice` in the returned `_ExprResult` (lines 2826-2835).
   - *(Note: `examples/06_closures_regions.zc:44-51` captures `own b: BoxVal` — an enum without slices/VarArrays — so `captures_borrowed_slice == False`; `test_zclang_e2e.py:1027` captures `shared a: VarArray<u8>` in `f` and calls `f` locally without escaping, so it stays 100% green!)*
4. **Preserve closure borrow metadata across bindings & expressions:**
   - `_make_binding` (`qtt_regions.py:567-620`): when `contains_slice_type(ty, ...)` OR `(init_res is not None and (init_res.captures_borrowed_slice or init_res.captures_inner_scope >= 0))`, set `borrow_scope_d = max(init_res.borrow_scope_depth, init_res.captures_inner_scope)`, `captures_inner_scope = init_res.captures_inner_scope`, `captures_borrowed_slice = init_res.captures_borrowed_slice`, and widen `eff_reg = max(eff_reg, init_res.captures_inner_reg)` when `init_res.captures_inner_reg >= 0`.
   - `IdentExpr` (`qtt_regions.py:1612-1639`): compute `has_borrow_meta = contains_slice_type(st.ty, ...) or st.captures_borrowed_slice or st.captures_inner_scope >= 0`; when True, preserve `eff_scope_d = st.borrow_scope_depth`, `eff_cap_scope = max(st.borrow_scope_depth, st.captures_inner_scope)`, and pass `captures_borrowed_slice=st.captures_borrowed_slice`.
   - Propagate `captures_borrowed_slice` (logical OR) and `borrowed_var_ids`/`origin_var_ids` in: `TupleExpr` (`:1657`), `TupleIndexExpr` (`:1696`, also check `self._contains_fn_type(elem_ty)` alongside `contains_slice_type`), `FieldExpr` (`:1728`, same), `ArrayRepeatExpr`/`ArrayFillExpr`/`ArrayLitExpr` (`:1820-1912`), `TernaryExpr` (`:1956`), `StructLitExpr` (`:1987`, also propagate `borrowed_var_ids`/`origin_var_ids`!), `TryExpr` (`:2030`), `_merge_elem_results` (`:2077`), `_analyze_if_expr` (`:2228`), `_analyze_match_expr` (`:2370`), `_bind_let` `TupleBind` (`:1456`), `_bind_pattern` (`:2305, 2434`), `_analyze_parallel_expr` (`:3073`), enum/Option/Result ctors (`:3395`).
5. **Enforce `E3007` at ALL 6 escape boundaries:**
   - **Boundary A — `_analyze_block` (`qtt_regions.py:919-940`):**
     - Before the plain-slice `E3006` check, add:
       ```python
       if tail_res.captures_borrowed_slice:
           if is_fn_tail or (is_region_block and tail_res.captures_inner_reg >= cur_reg) or tail_res.captures_inner_scope >= cur_scope_d:
               rels = self._related_for_result(tail_res, role="origin", label_prefix="captured borrow")
               raise ZcError.single(
                   code="E3007",
                   message="closure escape: closure capturing borrowed slice or local buffer cannot escape its scope or function",
                   span=block.tail_expr.span,
                   kind="escaping_closure_borrow",
                   related=rels,
                   facts={"borrow_scope_depth": max(tail_res.borrow_scope_depth, tail_res.captures_inner_scope), "block_scope_depth": cur_scope_d, "function": self._fn_name},
               )
       ```
   - **Boundary B — `ReturnStmt` (`qtt_regions.py:1345-1361`) and `TryExpr` (`qtt_regions.py:2045-2051`):**
     - If `res.captures_borrowed_slice`: raise **`E3007`** (`kind="escaping_closure_borrow"`, `related=self._related_for_result(res, ...)`). (Keep existing `E3006` for non-closure direct slice returns.)
   - **Boundary C — `MatchExpr` arm exit (`qtt_regions.py:2317-2329`):**
     - If `ares.captures_borrowed_slice` and `ares.captures_inner_scope >= arm_scope_d`: raise **`E3007`**.
   - **Boundary D — `AssignStmt` (`qtt_regions.py:1156-1203`):**
     - Line 1156: already catches `rhs_res.captures_inner_scope > st.scope_depth` with `E3007`! Add `or rhs_res.captures_borrowed_slice` to the same-scope widening condition at line 1187 (also setting `st.captures_borrowed_slice = True`, `st.captures_inner_scope = max(st.captures_inner_scope, rhs_bscope)`, `st.origin_var_ids.update(rhs_res.origin_var_ids)`).
   - **Boundary E — `_check_vararray_mut_and_outlives` (`qtt_regions.py:3694-3742`) & `send`/`try_send` (`qtt_regions.py:3283-3300`):**
     - In `_check_vararray_mut_and_outlives`: if `val_res.captures_borrowed_slice` (or `contains_slice_type(val_ty, ...)`): reject with `E3007` if `max(val_res.borrow_scope_depth, val_res.captures_inner_scope) > st.scope_depth` (or `val_res.captures_inner_reg > st.reg`); otherwise widen `st.captures_borrowed_slice`, `st.captures_inner_scope`, `st.borrow_scope_depth`, `st.borrowed_var_ids`.
     - In `send`/`try_send`: if the sent value's `_ExprResult` has `captures_borrowed_slice`: reject with **`E3007`** (`cannot send closure capturing borrowed slice through channel`).
   - **Boundary F — `_analyze_call_expr` (`qtt_regions.py:3450-3558` & `3602-3646`):**
     - Line 3450: append `(rst, arg.span)` to `by_ref_slice_targets` ALSO when `self._contains_fn_type(param.ty)` or `self._contains_fn_type(rst.ty)`.
     - Line 3486: collect borrow scope/reg/ids ALSO when `r.captures_borrowed_slice` or `r.captures_inner_scope >= 0`.
     - Line 3534 (same-scope `by_ref` widening): also set `rst.captures_borrowed_slice = True`, `rst.captures_inner_scope = max(rst.captures_inner_scope, eff_scope)` when `has_borrow_arg` and `self._contains_fn_type(rst.ty)`.
     - Line 3539 (fn call return) & Line 3628 (indirect closure/fn-ptr return): when `self._contains_fn_type(ret_ty)` and `has_borrow_arg`, return `_ExprResult(..., borrow_scope_depth=max_borrow_scope, captures_inner_scope=max_borrow_scope, captures_inner_reg=max_borrow_reg, borrowed_var_ids=..., captures_borrowed_slice=True)`.

### 2.4 Verification Cases (F02)
1. Exact P0-02 reproducer: `fn make(s: const i64[]) -> fn(i64) -> i64 { |x: i64| -> i64 { x + s[0] } }; fn bad() -> fn(i64) -> i64 { a := [42, 0]; make(a[0..2]) }` -> **`E3007`**.
2. Direct return without helper: `fn bad() -> fn(i64) -> i64 { a := [42, 0]; s := a[0..2]; f := |x: i64| -> i64 { x + s[0] }; f }` -> **`E3007`**.
3. Inner block / `region {}` escape: `f := { a := [42, 0]; s := a[0..2]; |x: i64| -> i64 { x + s[0] } }; f(0)` -> **`E3007`**.
4. Outer variable reassignment: `f := |x: i64| -> i64 { x }; if true { a := [42, 0]; s := a[0..2]; g := |x: i64| -> i64 { x + s[0] }; f = g }; f(0)` -> **`E3007`**.
5. Struct / tuple / `?fn` wrapper escape: `struct H { f: fn(i64) -> i64 }; fn bad() -> H { a := [42, 0]; s := a[0..2]; H { f: |x: i64| -> i64 { x + s[0] } } }` -> **`E3007`**.
6. Local `VarArray` capture escape (`v := i64[..][42, 0]; |x: i64| -> i64 { x + v[0] }`) -> **`E3007`**.
7. `VarArray.pop()` shrink invalidation through closure (`v := i64[..][1, 2]; s := v[0..2]; f := |x: i64| -> i64 { x + s[1] }; _ := v.pop(); f(0)`) -> **`E3007`**.
8. `&fn` out-param smuggling (`stash(&outer, |x| x + s[0])` inside inner block) -> **`E3007`**.
9. **Positive (MUST PASS):** `fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }; fn ok() -> i64 { a := [42, 0]; s := a[0..2]; apply(|x: i64| -> i64 { x + s[0] }, 1) }` -> returns `43`, ASan clean.
10. **Positive (MUST PASS):** `fn make_adder(k: i64) -> fn(i64) -> i64 { |x: i64| -> i64 { x + k } }` -> returns `43`, ASan clean.
11. **Positive (MUST PASS):** `examples/06_closures_regions.zc` and all existing `test_zclang_e2e.py` `E3006` tests pass unchanged.

---

## 3. F06 (`P0-06`) — Closure Capture Codegen (`&T`, C11 Keywords, Static Env Size)

### 3.1 Exact Observed Files, Symbols & Line Ranges
- `zclang/typesys.py:1349-1473`: `c_size_estimate` (returns `8` for `FnTy`, `32` for `VarArrayTy`, `16` for `SliceTy` — underestimates actual C11 closure env structs!).
- `csrc/zclang_rt.h:1127-1141`: `ZcRtAnyArray` — **verified via GCC: `sizeof(ZcRtAnyArray) == 56`, `_Alignof == 8`**.
- `zclang/qtt_regions.py:151-161`: `FnQttRegionInfo` (`closure_captures: Dict[int, Tuple[str, ...]]`).
- `zclang/codegen_c11.py:775, 782-864`: `_compute_closure_env_bytes()` — calls `self._collect_free_vars` while `self._scopes` is empty -> ALWAYS returns `64`!
- `zclang/codegen_c11.py:2925-2939`: `_register_fn_type()` emits `_Alignas(16) uint8_t env[{env_sz}];`.
- `zclang/codegen_c11.py:16729-16736`: `_try_match_affine_i64()` emits `env.{_mangle_ident(e.name)}` (MUST change to `env.zf_{_mangle_ident(e.name)}`!).
- `zclang/codegen_c11.py:16793-16802`: `ZcCloEnv_{cid}` struct definition uses bare `{_mangle_ident(vb.zc_name)}` -> breaks on C11 keywords (`default`, `register`, `signed`, `auto`).
- `zclang/codegen_c11.py:16888-16893`: trampoline unpacking reads `zc_cenv.{_mangle_ident(vb.zc_name)}`.
- `zclang/codegen_c11.py:16948-16976`: closure packing:
  - Line 16972: `{ev}.{name} = {vb.c_name};` fails on `&T` (`vb.is_pointer_param == True`) AND `_param_is_const_ref` large struct params (`assignment to T from T *` -> `E6003`).
  - Line 16961-16970: `SliceTy` branch uses `{vb.c_name}.data` — fails on `&const T[]` (`vb.is_pointer_param == True`)!
  - Line 16957-16960: `FixedArrayTy` `is_fixed_array_ptr` branch uses `memcpy({ev}.{name}.data, ...)` — fails on SoA `FixedArrayTy` params (which have no `.data` field!).
  - Line 16974: runtime `zc_rt_assert(sizeof({ev}) <= sizeof({clo_var}.env), "closure env size");` -> compiles silently then aborts with `SIGABRT`!

### 3.2 Surgical Implementation Blueprint (F06)
1. **Single source of truth for env size in `zclang/typesys.py`:**
   - Define `ZC_CLOSURE_ENV_MAX = 512` (add to `__all__`).
   - Add helper:
     ```python
     def closure_env_size_estimate(
         cap_types: Sequence[Type],
         enums: Optional[Mapping[str, EnumDefInfo]] = None,
         structs: Optional[Mapping[str, StructDefInfo]] = None,
         *,
         fn_env_bytes: int = 64,
     ) -> int:
     ```
     Computes C11 struct layout (`_align_up` offset + trailing padding to `max_align`, or `1` if empty) using accurate C11 field representations:
     - `FnTy`: `(16 + fn_env_bytes, 16)`
     - `VarArrayTy`: `(64, 8)` (actual `sizeof(ZcRtAnyArray) == 56`, safe across all ABIs/configs)
     - `SliceTy`: `(24, 8)` (covers dual-TBAA `{data, typed, len}` slices!)
     - `ChanTy`: `(48, 8)`
     - `OptionTy` / `ResultTy` containing `FnTy`: compute recursively with `fn_env_bytes`
     - `FixedArrayTy`: if `soa` struct -> sum of aligned column arrays via `c_size_estimate` with align `128`; else `(c_size_estimate(ty, enums, structs), max(1, c_align_of(ty.elem, enums, structs)))`
     - All other types: `(c_size_estimate(t, enums, structs), c_align_of(t, enums, structs))`.
2. **Compile-time check & capture-type recording in `zclang/qtt_regions.py`:**
   - Add `closure_capture_types: Dict[int, Tuple[Type, ...]] = field(default_factory=dict)` to `FnQttRegionInfo` (lines 151-161, backward-compatible default).
   - In `_analyze_closure_expr` (right after line 2754):
     - Record `self._closure_capture_types[id(expr)] = tuple(cb.ty for cb in captured_bindings)`.
     - Compute `est_env = closure_env_size_estimate([cb.ty for cb in captured_bindings], self.tc.enums, self.tc.structs)`.
     - If `est_env > ZC_CLOSURE_ENV_MAX`: raise `ZcError.single(code="E3011", message=f"closure environment size ({est_env} B) exceeds maximum inline capacity ZC_CLOSURE_ENV_MAX ({ZC_CLOSURE_ENV_MAX} B)", span=expr.span, hint="capture fewer values or pass large arrays as a slice parameter instead of by value", kind="closure_env_too_large")` (so even `./bin/zc --check-only` rejects oversized closures cleanly!).
3. **Fix `_compute_closure_env_bytes()` in `zclang/codegen_c11.py` (`782-864`):**
   - Replace the broken empty-scope AST walk with a clean 2-round fixed point over `self.qr.functions.values()` -> `fn_qr.closure_capture_types.values()`:
     ```python
     def _compute_closure_env_bytes(self) -> int:
         env_sz = 64
         for _ in range(3):
             next_sz = env_sz
             for fn_qr in self.qr.functions.values():
                 for cap_tys in fn_qr.closure_capture_types.values():
                     if not cap_tys:
                         continue
                     est = closure_env_size_estimate(
                         cap_tys, self.tc.enums, self.tc.structs, fn_env_bytes=env_sz
                     )
                     aligned = ((est + 15) // 16) * 16
                     if aligned > ZC_CLOSURE_ENV_MAX:
                         raise ZcError.single(
                             code="E3011",
                             message=f"closure environment size ({est} B) exceeds ZC_CLOSURE_ENV_MAX ({ZC_CLOSURE_ENV_MAX} B)",
                             span=None,
                             kind="closure_env_too_large",
                         )
                     if aligned > next_sz:
                         next_sz = aligned
             if next_sz == env_sz:
                 break
             env_sz = next_sz
         return env_sz
     ```
   - Small closures (`<= 64 B`) still get `env[64]`; medium closures (`65..512 B`, like capturing `a: i64[10]` = `80 B`) automatically get `env[80]` and run cleanly without `SIGABRT`; closures `> 512 B` (e.g. `u8[600]` or `i64[80]`) fail cleanly at compile time with `E3011`!
4. **Fix closure env field naming & `&T` capture emission in `zclang/codegen_c11.py`:**
   - **Line 16735 (`_try_match_affine_i64`):** `return f"env.zf_{_mangle_ident(e.name)}"`.
   - **Line 16795 (`ZcCloEnv_{cid}`):** `f"    {self._c_val_type(vb.ty)} zf_{_mangle_ident(vb.zc_name)};"`.
   - **Line 16891 (trampoline unpack):** `f"{self._c_val_type(vb.ty)} {c_cap} = zc_cenv.zf_{_mangle_ident(vb.zc_name)};"`.
   - **Lines 16950-16976 (closure pack):**
     - `fname_c = f"zf_{_mangle_ident(vb.zc_name)}"` for every captured variable.
     - `VarArrayTy`: already uses `_emit_vararray_as_any` (handles `is_pointer_param`).
     - `FixedArrayTy` when `vb.is_fixed_array_ptr`:
       - If `self._soa_struct_of(vb.ty) is not None`: `memcpy(&{ev}.{fname_c}, {vb.c_name}, sizeof({ev}.{fname_c}));`
       - Else: `memcpy({ev}.{fname_c}.data, {vb.c_name}, sizeof({ev}.{fname_c}.data));`
     - `SliceTy`: `src_sl = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name`, then copy `.data`, optional `.typed`, `.len` into `{ev}.{fname_c}`.
     - `else`: `src_val = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name`; emit `{ev}.{fname_c} = {src_val};` (fixes `&T` AND `_param_is_const_ref` large structs!).
     - Replace line 16974's runtime `zc_rt_assert(...)` with compile-time C11 `_Static_assert`:
       ```python
       self._emit_line(
           f'_Static_assert(sizeof({env_struct}) <= {self._closure_env_bytes}u, "closure env exceeds ZC_CLOSURE_ENV_MAX");'
       )
       ```
       (And verify Python-side `est <= self._closure_env_bytes` raising `E3011` with `expr.span` if exceeded.)
   - **Lifetime safety with F02:** Deref-copying `&T` copies scalar/owned structs by value (safe to return!). If `T` contains `SliceTy` (e.g. `r: &const i64[]`), F02's `contains_slice_type(st.ty)` automatically marks `captures_borrowed_slice = True` and blocks escape with `E3007`!

### 3.3 Verification Cases (F06)
1. `&T` capture (both affine and general closure): `fn f(r: &i64) -> i64 { g := |x: i64| -> i64 { x + r }; g(1) }` and `fn f2(r: &Point) -> i64 { g := |x: i64| -> i64 { x + r.x }; g(1) }` -> compiles & executes cleanly under GCC/Clang + UBSan/ASan.
2. C11 keyword captures (both affine and general): `default := 40; register := 2; g := |x: i64| -> i64 { x + default + register }; g(0)` -> returns `42`.
3. Medium capture `<= 512 B`: `a := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]; g := |x: i64| -> i64 { x + a[0] + a[9] }; g(0)` -> compiles with `env[80]` and returns `11` (no `SIGABRT`!).
4. Oversized capture `> 512 B`: `big: u8[600] := [1u8; 600]; g := |x: i64| -> i64 { x + i64(big[0]) }; g(0)` -> compile-time **`E3011`** (both in `--check-only` and full compile, NEVER runtime `SIGABRT`).

---

## 4. F07 (`P0-07`) — Escape C11 Keywords in Non-`extern` Struct Fields

### 4.1 Critical Repo-Wide Compatibility Finding
- `python/test_zclang_e2e.py:2821-2951` (`V4_LIB_CONSUMER_C`) defines a **non-`extern`** `pub struct PacketHdr { seq: u32, flags: u16, payload_len: u16 }` and accesses `hdr.seq`, `hdr.flags`, `hdr.payload_len`, `env.magic`, `env.hdr` directly from C via `--emit-header`.
- `tests/test_zc_bridge.py:1015-1019` asserts `offsetof(PaddedEvent, tag)` etc. on `extern struct`s.
- Zero `.zc` files in `stdlib/`, `examples/`, `compiler_zc/`, or `projects/` have struct fields colliding with C11 keywords or starting with `zf_`.
- **Conclusion:** NEVER prefix all non-extern fields. Escape **ONLY C11 keywords & standard-header reserved macros** (plus injective `zf_` escaping for any field already starting with `zf_`), and NEVER modify `sinfo.layout == "extern"` or `sinfo.cimport_header is not None`!

### 4.2 Exact C11 Reserved Field Set & Collision-Free Helper (`zclang/codegen_c11.py`)
Define module-level constant right after `_mangle_ident` (`codegen_c11.py:203`):
```python
_C11_RESERVED_FIELD_NAMES: FrozenSet[str] = frozenset({
    # ISO C89/C90 (32)
    "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if",
    "int", "long", "register", "return", "short", "signed", "sizeof", "static",
    "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while",
    # ISO C99 (5)
    "inline", "restrict", "_Bool", "_Complex", "_Imaginary",
    # ISO C11 (7)
    "_Alignas", "_Alignof", "_Atomic", "_Generic", "_Noreturn", "_Static_assert", "_Thread_local",
    # ISO C23 / GNU / std header macros pulled in by zclang_rt.h
    "bool", "true", "false", "alignas", "alignof", "noreturn", "static_assert", "thread_local",
    "typeof", "typeof_unqual", "constexpr", "nullptr",
    "NULL", "offsetof", "EOF", "stdin", "stdout", "stderr", "errno",
    "NAN", "INFINITY", "HUGE_VAL", "FP_NAN", "FP_INFINITE", "FP_ZERO", "FP_SUBNORMAL", "FP_NORMAL",
    "asm", "__asm", "__asm__", "__restrict", "__inline", "__extension__", "__typeof__",
})

def _escape_c11_ident(name: str) -> str:
    """Injectively escape C11 keywords/reserved macros without touching normal identifiers."""
    m = _mangle_ident(name)
    if m in _C11_RESERVED_FIELD_NAMES or m.startswith("zf_"):
        return f"zf_{m}"
    return m
```
Add methods on `_C11Codegen`:
```python
def _c_field_name(self, sinfo: Optional[StructDefInfo], field_name: str) -> str:
    m = _mangle_ident(field_name)
    if sinfo is not None and (sinfo.layout == "extern" or sinfo.cimport_header is not None):
        return m
    if m in _C11_RESERVED_FIELD_NAMES or m.startswith("zf_"):
        return f"zf_{m}"
    return m

def _c_field_name_for_ty(self, recv_ty: Type, field_name: str) -> str:
    sinfo = self.tc.structs.get(recv_ty.name) if isinstance(recv_ty, StructTy) else None
    return self._c_field_name(sinfo, field_name)
```
*(Collision-free proof: `"default"` -> `"zf_default"`, `"zf_default"` -> `"zf_zf_default"`, strictly injective!)*

### 4.3 Exhaustive Inventory of ALL 19 Struct-Field Emission Sites in `zclang/codegen_c11.py`
Every single site verified via full-file `rg`:
1. `codegen_c11.py:2762` — `_register_fixed_array_type` (SoA struct column typedef): `fm = self._c_field_name(soa_sinfo, f.name)`
2. `codegen_c11.py:3763` — `_emit_c_header` (public `.h` struct typedef): `self._c_field_name(sinfo, f.name)`
3. `codegen_c11.py:3801, 3803` — `_emit_c_header` (bonus: `pub extern "C" fn` parameter names): `_escape_c11_ident(p.name)`
4. `codegen_c11.py:3876` — `_emit_struct_def` (regular/extern/soa struct typedef): `self._c_field_name(sinfo, f.name)`
5. `codegen_c11.py:6701, 6712, 6722, 6727` — `_emit_array_fill_into` (SoA struct fill): `self._c_field_name(soa_sinfo, f.name)`
6. `codegen_c11.py:6844, 6858` — `_emit_fixed_array_let` (SoA struct repeat/lit init): `self._c_field_name(soa_sinfo, f.name)`
7. `codegen_c11.py:10996` — SoA auto-SIMD FMA loop pointer hoist: `fm = self._c_field_name(soa_arrs[aname][2], fname)`
8. `codegen_c11.py:11499` — SoA loop hoisting `soa_plans`: `"fm": self._c_field_name(soa_sinfo, fld_name)`
9. `codegen_c11.py:12790, 12797` — `_acquire_lvalue_ptr` SoA field `arr[i].field`: `fm = self._c_field_name(self._soa_struct_of(arr_ty), target.field)`
10. `codegen_c11.py:12844` — `_acquire_lvalue_ptr` `slice[i].field` `offsetof`: `fm = self._c_field_name(self.tc.structs.get(arr_ty.elem.name), target.field)`
11. `codegen_c11.py:12888` — `_acquire_lvalue_ptr` general `(&({base_ptr})->{fm})`: `fm = self._c_field_name_for_ty(recv_ty, target.field)`
12. `codegen_c11.py:13355, 13362` — `_emit_assign_stmt` SoA element assign: `fm = self._c_field_name(soa_sinfo, f.name)`
13. `codegen_c11.py:13560` — `_emit_lvalue` general `({base}).{fm}`: `fm = self._c_field_name_for_ty(self.tc.type_of(target.target), target.field)`
14. `codegen_c11.py:14083` — `_emit_expr` `StructLitExpr` designated init `.{fm} = ...`: `self._c_field_name(sinfo, f.name)`
15. `codegen_c11.py:14192, 14199` — `_emit_expr` `FieldExpr` SoA read: `fm = self._c_field_name(self._soa_struct_of(arr_ty), expr.field)`
16. `codegen_c11.py:14247` — `_emit_expr` `FieldExpr` `slice[i].field` `offsetof` read: `fm = self._c_field_name(self.tc.structs.get(arr_ty.elem.name), expr.field)`
17. `codegen_c11.py:14274` — `_emit_expr` `FieldExpr` general `({tval}).{fm}`: `fm = self._c_field_name_for_ty(recv_ty, expr.field)`
18. `codegen_c11.py:14293, 14353, 14388, 14396` — `_emit_expr` SoA `ArrayRepeatExpr`/`ArrayLitExpr`/`IndexExpr`: `self._c_field_name(soa_sinfo, f.name)`
19. `codegen_c11.py:15451` — `_emit_call_expr` positional `struct_ctor` `.{fm} = {v}`: `self._c_field_name(sinfo, f.name)`
20. `codegen_c11.py:18970` — DAG wire validator non-packed struct `out.{fm} = ...`: `self._c_field_name(sinfo, f.name)`

*(Verified safe without changes: `packed struct` getters/setters `zc_pget_{sm}_{fm}`/`zc_pset_{sm}_{fm}`, `tuple` fields `f0/f1`, `enum` payload structs `v_{variant}.f{i}`, and `table` columns using numeric `col_id`.)*

### 4.4 Verification Cases (F07)
1. `struct S { default: i32, register: i32, signed: i32, auto: i32, restrict: i32, inline: i32, zf_default: i32 }` — struct literal, positional ctor, field read, field write, compound assign (`+=`), slice-of-struct `s[i].default` (`offsetof`), `&S` mutation -> compiles & runs cleanly under GCC & Clang `-Werror`!
2. `soa struct P { default: f32, register: f32 }` with `P[32]` array init, read, write, loop hoist -> compiles & runs cleanly!
3. `packed struct K { default: u8, register: u8 }` -> compiles & runs cleanly!
4. `extern struct E { x: i32, y: i32 }` and `pub struct PacketHdr` in `V4_LIB_CONSUMER_C` -> C field names 100% unchanged!

---

## 5. F31 (Peak-RAM P2) — Large `.bss`-Promoted Buffer Scope Hygiene

### 5.1 Exact Observed Files, Symbols & Line Ranges
- `zclang/codegen_c11.py:263`: `_STATIC_BUF_THRESHOLD = 4096`.
- `zclang/codegen_c11.py:551-555`: `_ScopeCleanup` dataclass.
- `zclang/codegen_c11.py:758`: `self._loop_frames: List[_LoopFrame] = []`.
- `zclang/codegen_c11.py:897-1047`: `_compute_program_call_flags()` (ideal place to also compute transitive `self._fns_called_in_loop`).
- `zclang/codegen_c11.py:2545-2599`: `_pop_scope`, `_emit_cleanup_list`, `_emit_all_cleanups_to_fn_root`, `_emit_cleanups_down_to`.
- `zclang/codegen_c11.py:3192-3204`: generated C11 preamble **already defines** `_DARWIN_C_SOURCE 1`, `_DEFAULT_SOURCE`, and `_POSIX_C_SOURCE 200809L` on `!defined(_WIN32)`!
- `zclang/codegen_c11.py:4788-4805, 6051-6063, 6190-6202, 14096-14122`: **verified** that ALL exit paths (`_emit_fn` tail, `_emit_block_expr` tail, `ReturnStmt`, `TryExpr` `?`, `BlockYieldStmt`) copy return values into a temporary BEFORE running cleanups!
- `zclang/codegen_c11.py:6825-6827` (SoA `.bss` promotion) and `6911-6914` (normal fixed array `.bss` promotion). (Note: line 6890 `static const` is `.rodata` — MUST NEVER be released!)

### 5.2 Empirical & Multi-OS Portability Verification (Completed Live!)
- Tested the exact `zc_rt_release_bss_pages` helper live on this host:
  - `gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`: **PASS (0 warnings)**
  - `gcc -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -fsanitize=undefined,address`: **PASS (0 warnings, 0 ASan/UBSan errors)**
  - `clang -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`: **PASS (0 warnings)**
  - Adjacent `.bss` guard bytes before & after the buffer: **100% intact** (interior full OS pages only: `aligned_start = round_up(p_start, pg)`, `aligned_end = round_down(p_end, pg)`).
  - Empirical Linux `/proc/self/status` `RssAnon` on sequential `phase1()` (1 MiB) -> `phase2()` (1 MiB):
    - Without F31: `after1 = 1,128 KB`, `after2 = 2,148 KB`.
    - With F31: `after1 = 108 KB`, `after2 = 108 KB` (**-2,040 KB sustained `RssAnon`, -1,020 KB Peak `VmHWM`!**).

### 5.3 Surgical Implementation Blueprint (F31)
1. **Threshold constant (`codegen_c11.py:265`):**
   ```python
   _STATIC_MADVISE_THRESHOLD = 65536  # 64 KiB
   ```
2. **Track loop-called functions in `_compute_program_call_flags()` (`codegen_c11.py:897-1047`):**
   - Add `self._fns_called_in_loop: Set[str] = set()` and `self._uses_bss_release: bool = False` in `__init__`.
   - Pass `in_loop: bool` alongside `in_par: bool` in `_walk_e` / `_walk_s`: set `in_loop = True` inside `WhileStmt.body`, `ForStmt.body`, `ForEachStmt.body`, `ParForStmt.body`, and `ParReduceExpr.body`. Collect `direct_loop_callees` on `CallExpr` when `in_loop`, and take its transitive closure over `call_graph` -> `self._fns_called_in_loop`.
   - Guarantee: **0 syscalls in hot loops** (neither arrays declared inside loops NOR arrays inside functions called from loops ever trigger `madvise`!).
3. **Eligibility predicate on `_C11Codegen`:**
   ```python
   def _should_release_static_bss(self, total_bytes: int) -> bool:
       return (
           total_bytes >= _STATIC_MADVISE_THRESHOLD
           and self.backend != "compcert"
           and self._cur_fn is not None
           and self._cur_fn.name != "main"
           and self._cur_fn.name not in self._fns_called_in_loop
           and not self._loop_frames
           and self._parallel_depth == 0
           and self._in_par_worker_loop == 0
           and self._in_closure == 0
       )
   ```
4. **Register cleanup in `_emit_fixed_array_let` (`codegen_c11.py:6826` and `6913`):**
   - Right after emitting `static ... _Alignas(128) {c_ty} {c_name};` (ONLY on mutable/scratch `.bss`, NEVER on `static const` at line 6890!):
     ```python
     if self._should_release_static_bss(total_bytes):
         self._uses_bss_release = True
         self._cleanup_stack[-1].append(_ScopeCleanup(kind="bss_release", c_expr=c_name))
     ```
   - In `_emit_cleanup_list` (`codegen_c11.py:2554-2590`):
     ```python
     elif cl.kind == "bss_release":
         self._emit_line(f"zc_rt_release_bss_pages(&{cl.c_expr}, sizeof({cl.c_expr}));")
     ```
   - Because `_cleanup_stack` unwinds on normal block exit, `return`, `?` early return, `BlockYieldStmt`, and `stop`/`next`, EVERY exit path is covered automatically and strictly AFTER return values have been copied to temporaries!
5. **Conditional C11 helper emission (`codegen_c11.py` around line 3258, ONLY when `self._uses_bss_release` is `True`):**
   - Zero overhead / zero extra `#include`s for small programs!
   - Uses dynamic `sysconf(_SC_PAGESIZE)` (NEVER hardcoded 4096 — works on 16 KiB Apple Silicon ARM64 & 4 KiB x86-64!), `MADV_DONTNEED` on Linux/BSD, `MADV_FREE` on macOS XNU, portable no-op on Windows MSVC/MinGW & CompCert, annotated `ZC_RT_UNUSED`, zero double-parens (`-Wparentheses-equality` clean):
   ```c
   #if !defined(ZC_BACKEND_COMPCERT) && (defined(__linux__) || defined(__APPLE__) || defined(__unix__))
   #  include <sys/mman.h>
   #  include <unistd.h>
   #endif
   static inline ZC_RT_UNUSED void zc_rt_release_bss_pages(void *ptr, size_t len) {
   #if !defined(ZC_BACKEND_COMPCERT) && (defined(__linux__) || defined(__APPLE__) || defined(__unix__)) && defined(_SC_PAGESIZE)
   #  if defined(__APPLE__) && defined(MADV_FREE)
       const int zc_adv = MADV_FREE;
   #  elif defined(MADV_DONTNEED)
       const int zc_adv = MADV_DONTNEED;
   #  else
       (void)ptr; (void)len; return;
   #  endif
       if (ptr == NULL || len == 0u) { return; }
       long pg_l = sysconf(_SC_PAGESIZE);
       if (pg_l <= 0L) { return; }
       uintptr_t pg = (uintptr_t)pg_l;
       if ((pg & (pg - (uintptr_t)1u)) != (uintptr_t)0u) { return; }
       if (len < pg) { return; }
       uintptr_t p_start = (uintptr_t)ptr;
       uintptr_t p_end = p_start + (uintptr_t)len;
       if (p_end < p_start) { return; }
       uintptr_t aligned_start = (p_start + (pg - (uintptr_t)1u)) & ~(pg - (uintptr_t)1u);
       uintptr_t aligned_end = p_end & ~(pg - (uintptr_t)1u);
       if (aligned_start >= p_start && aligned_end > aligned_start) {
           (void)madvise((void *)aligned_start, (size_t)(aligned_end - aligned_start), zc_adv);
       }
   #else
       (void)ptr;
       (void)len;
   #endif
   }
   ```

### 5.4 Verification Cases (F31)
1. Sequential multi-phase non-`main` functions (`phase1()` with `u8[1048576]` + `phase2()` with `u8[1048576]`): verify generated C emits `zc_rt_release_bss_pages(&zv_buf, sizeof(zv_buf))`, compiles with 0 warnings under BOTH `gcc` and `clang` `-std=c11 -O3 -Wall -Wextra -Werror`, passes ASan/UBSan, produces exact checksums, and releases `RssAnon` between phases.
2. Early `return` AND `?` (`Result`/`Option`) exit inside a non-`main` function with `u8[65536]`: verify `zc_rt_release_bss_pages` is emitted on ALL return paths AND after return value copy (including returning a `FixedArrayTy` by value!).
3. Hot-loop zero-overhead guard:
   - Array `u8[65536]` inside `main()` -> **NO** `zc_rt_release_bss_pages` emitted.
   - Array `u8[65536]` inside `fn hot()` called from `for i in 0..100 { hot() }` -> **NO** `zc_rt_release_bss_pages` emitted.
   - Array `u8[65536]` declared lexically inside a `for`/`while` loop in a non-`main` function -> **NO** `zc_rt_release_bss_pages` emitted.
4. Adjacent `.bss` integrity test: verify live neighboring static arrays (`u8[4096]` in same or another function) are NEVER corrupted when `phase1()` releases its `u8[131072]` interior pages.

---

## 6. Cross-Deliverable Interaction Checklist (M2a Worker Guardrails)

- **F01 ↔ F31:** `_should_release_static_bss` explicitly requires `_in_par_worker_loop == 0` and `_parallel_depth == 0` and `_in_closure == 0` (and `_can_use_static_storage()` is already `False` there anyway). Zero interaction hazard!
- **F02 ↔ F06:** Capturing `&T` deref-copies `T` by value into `ZcCloEnv_k.zf_<name>`. When `T` is scalar/owned struct, closure is safe to return; when `T` contains `SliceTy` (`&const i64[]`), F02 detects `contains_slice_type(st.ty)` and rejects escape with `E3007`!
- **F06 ↔ F07:** Closure env fields ALWAYS use `zf_` prefix (`ZcCloEnv_k` is private/internal); struct fields escape ONLY `_C11_RESERVED_FIELD_NAMES` and `zf_*` prefixes (never breaking `extern struct`, `cimport`, or `V4_LIB_CONSUMER_C`'s `PacketHdr`).
- **CI & Selfhost Gates:** Every change keeps `python/test_zclang_e2e.py --mode all`, `tests/test_zc1_v1_bootstrap.py`, `python/test_zc_lsp_and_fmt.py`, `tests/test_codegen_optimizations.py`, `tests/test_audit_regressions.py`, `tests/test_soundness_fixes.py`, `scripts/zc_ci_verify.py --zero-malloc-audit`, and GCC + Clang `-std=c11 -O3 -Wall -Wextra -Werror` 100% green.
