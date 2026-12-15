# Adversarial Challenger 1 Handoff (`e2e1_iter1_challenger_1`)

**Scope Audited**: `tests/e2e_suite/harness.py`, `tests/e2e_suite/run_e2e.py`, `tests/e2e_suite/tier1_core_lang.py`, `tests/e2e_suite/tier1_control_modules.py`, `tests/e2e_suite/tier2_soundness_safety.py`.  
**Constraint Hygiene**: Zero repository files modified; all adversarial reproducers ran in ephemeral `/tmp/zc_challenger1_*` directories and were deleted completely (`CHALLENGER_TMP_CLEAN`, `E2E_TMP_CLEAN`, zero `__pycache__` under `tests/e2e_suite/`).

> **Concurrent M2 Track Disclosure**: Midway through probing, parallel Milestone M2 edited `zclang/aara_verifier.py` to import `MAX_STACK_FRAME_BYTES` / `MAX_STATIC_BSS_BYTES` before updating `zclang/typesys.py`, transiently causing `ImportError` on `./bin/zc`. All initial Tier 1 (`T1_A1`, `T1_A2`, `T1_A3`), Tier 2 (`T2_A1_01/02/04/05`, `T2_A3_05/07`, `T2_A6_01..05`), and harness isolation probes ran directly against `./bin/zc` prior to that edit window. For the remaining targeted reproducers (`P1`–`P10`, `T2_A3_09..11`), an ephemeral `/tmp` wrapper injected those two missing constants purely in memory (zero repo modifications) so every reproducer could be empirically verified live.

---

## 1. Material Defects Found (Blocking `CONFIRM`)

### Defect 1 — [CRITICAL FALSE NEGATIVE] `T1_A3_04` fails to test `&T` capture AND will deterministically fail (`rc=1`) even after M2 fixes F06
- **File**: `tests/e2e_suite/tier1_core_lang.py:467-488` (`T1_A3_04_closure_ref_capture_and_keyword_locals`, Feature `F06`)
- **Why it is broken**:
  - `T1_A3_04` declares `ctr := Counter { value: 10 }` as a **plain value local** inside `fn main()` (line 474), NOT a `by_ref` `&Counter` parameter.
  - In ZC (`zclang/codegen_c11.py:16887-16906`), closures capture plain local values **by value** into `const void *zc_raw_env` and copy them to a fresh stack variable on every call (`ZcStruct_Counter zv_ctr_2 = zc_cenv.ctr;`). Only `by_ref` parameters (`fn f(ctr: &Counter)`) are captured by reference (`ZcStruct_Counter *`).
  - Therefore, `T1_A3_04`:
    1. **Never exercises** the F06 `P0-06` `&T` capture codegen bug at all; and
    2. **Will fail at runtime (`rc=1`) even after M2 fixes F06 100%**, because `r1 == 25`, `r2 == 35` (not `50`), and `ctr.value == 10` (not `50`).
- **Live Reproducer & Verbatim Output**:
  - Probe `P1_T1_A3_04_inspect_values` (same test with `default`/`register` renamed to `d`/`r`, simulating F06's `zf_` keyword escaping):
    ```text
    === P1_T1_A3_04_without_keywords (run, rc=0) ===
      RUN rc=20 stdout='' stderr=''
    === P1_T1_A3_04_inspect_values (run, rc=0) ===
      RUN rc=0 stdout='r1: 25\nr2: 35\nctr: 10\n' stderr=''
    ```
  - Probe `P1b_closure_real_ref_param` (moving `bump` into `fn run_bump(ctr: &Counter) -> i64` and calling `run_bump(&ctr)` immediately reproduces the genuine F06 `&T` capture bug):
    ```text
    === P1b_closure_real_ref_param (run, rc=7) ===
      DIAG: E6003 | C11 backend `/usr/bin/gcc` failed (rc=1):
    out.c:94:21: error: incompatible types when assigning to type ‘ZcStruct_Counter’ from type ‘ZcStruct_Counter *’
       94 |     zc_cenv_5.ctr = zv_ctr;
    ```
- **Required Fix**: Move the closure into `fn run_bump(ctr: &Counter) -> i64` called via `run_bump(&ctr)` from `main()` while keeping C11-keyword locals `default := 3` and `register := 7` inside `run_bump`.

---

### Defect 2 — [CRITICAL LIVE FALSE POSITIVE] `T2_A1_03` passes on invalid, uncompilable C11 code with unescaped `.default`/`.register`
- **File**: `tests/e2e_suite/tier2_soundness_safety.py:77-107` (`T2_A1_03_extern_struct_preserves_c_abi_field_names`, Feature `F07`)
- **Why it is broken**:
  - `T2_A1_03` runs `zc_emit_c` and only asserts that `re.search(r"\bint32_t\s+(?:default|register)\s*;", c_code)` is absent (line 105).
  - It never checks struct literal initializers (`.default = ...`) or field accesses (`(zv_k).default`), and never compiles the emitted C.
- **Live Proof (Active Right Now)**:
  - Probe `P6_T2_A1_03_emit_c` against the current partial M2 F07 implementation shows emitted C has escaped struct definition fields (`zf_default`, `zf_register`) **but unescaped `.default` and `.register` in literals and member reads**:
    ```c
    C:67: typedef struct ZcStruct_KwRec {
    C:68:     int32_t zf_default;
    C:69:     int32_t zf_register;
    C:70: } ZcStruct_KwRec;
    C:83:     ZcStruct_KwRec zc_st_6 = { .default = zc_sf_4, .register = zc_sf_5 };
    C:94:     if (ZC_RT_UNLIKELY((((zv_k).default) + ((zv_k).register)) != ((int32_t)3))) {
    ```
  - `T2_A1_03` **PASSES** on this broken C11 output that fails GCC compilation!
- **Required Fix**: Also forbid unescaped member accesses/designators (`re.search(r"\.\s*(?:default|register)\b", c_code)`) AND compile+run `src` via `zc_compile_and_run` (in addition to verifying unmangled `extern struct CAbiRec` fields `int32_t alpha;` / `uint64_t beta;` in `--emit-c`).

---

### Defect 3 — [CRITICAL FALSE POSITIVE] `T2_A1_02` (`src_mismatch`) passes trivially even when F05 (`Box[bool]`) is completely broken
- **File**: `tests/e2e_suite/tier2_soundness_safety.py:62-75` (`T2_A1_02_generic_struct_literal_wrong_arity_rejected`, Feature `F05`)
- **Why it is broken**:
  - Lines 67–70 write:
    ```zc
    fn main() -> i32 {
        b := Box[bool] { val: 42 }
        cold if b.val => return 1i32
        0i32
    }
    ```
  - If `comptime.py` drops `StructLitExpr.type_args` (the exact F05 `P0-05` bug), `b := Box[bool] { val: 42 }` silently degrades to `Box[i64] { val: 42 }`. Line 69 (`cold if b.val => return 1i32`) then **still** fails with `E2001` (exit `3`: `expected 'bool', found 'i64'`), making `assert_diag_code(r2, p2, "E2001", expected_exit=3)` pass trivially!
- **Live Reproducer & Verbatim Output**:
  - Probe `P2_T2_A1_02_false_pos_repro` (with `[bool]` completely removed: `b := Box { val: 42 }`):
    ```text
    === P2_T2_A1_02_false_pos_repro (check, rc=3) ===
      DIAG: E2001 | type mismatch: expected `bool`, found `i64`
    ```
  - By contrast, Probe `T2_A1_02_mismatch_no_if` (replacing line 69 with `_ := b`) only emits `E2001 | integer literal cannot have type 'bool'` when F05 is genuinely working, and would silently return `rc=0` if `[bool]` were dropped!
- **Required Fix**: Replace `cold if b.val => return 1i32` (line 69) with `_ := b`.

---

### Defect 4 — [HIGH FALSE POSITIVE] `T2_A1_04` (`src_neg`) accepts lexer/parser errors (`E1003`/`E1005`, exit `2`) for `-1usize`
- **File**: `tests/e2e_suite/tier2_soundness_safety.py:109-125` (`T2_A1_04_isize_usize_invalid_negative_and_suffix_rejected`, Feature `F11`)
- **Why it is broken**:
  - `r1` tests `u: usize := -1usize` with `assert_any_diag_code(r1, p1, ("E1003", "E1005", "E2001", "E2010"), expected_exits=(2, 3))`.
  - If `usize` integer suffix support were missing or regressed in the lexer, `-1usize` would fail with `E1003: invalid integer literal suffix 'usize'` (exit `2`), and `T2_A1_04` (`r1` and `r2`) would **both pass trivially**!
  - Live Probe `T2_A1_04_neg_usize` confirmed the genuine error is a semantic type error (`rc=3`):
    ```text
    === T2_A1_04_neg_usize (rc=3) ===
      DIAG: E2001 | cannot negate value as unsigned type `u64`
    ```
- **Required Fix**: Tighten `r1` to `("E2001", "E2010")` with `expected_exits=(3,)`.

---

### Defect 5 — [HIGH FALSE POSITIVE + UNDISCRIMINATED `E2001`] `T2_A1_05` passed before F13 existed and fails differently after F13 landed
- **File**: `tests/e2e_suite/tier2_soundness_safety.py:143-187` (`T2_A1_05_generic_impl_arity_and_type_mismatch_rejected`, Feature `F13`)
- **Why it is broken**:
  1. **Pre-F13 False Positive**: During Worker's run (when `T1_A1_05` was FAILING), `T2_A1_05` passed because `r2` (`b := Box[i64] { val: 1 }; b.set(true)`) only asserted bare `E2001` (exit `3`), which equally matched `"no method 'set' on type Box__i64"` even when generic `impl[T] Box[T]` was completely unimplemented (when even valid `b.set(42)` failed with `E2001`!).
  2. **Post-F13 Live Behavior on `r1`**: Once M2 landed F13 (`T1_A1_05` now PASSES!), `r1` (`impl[T, U] Box[T]` with empty `fn main() -> i32 { 0i32 }` never calling `get()`) now compiles with **`rc=0`** (`T2_A1_05_arity (rc=0)`), whereas:
     - Calling `b.get()` on `impl[T, U] Box[T]` (`P7_impl_TU_BoxT_called`) yields `rc=3`, `E2001 | cannot infer type parameter 'U' for Box::get`;
     - Wrong target arity `impl[T, U] Box[T, U]` (`P7_impl_TU_BoxTU`) immediately yields `rc=3`, `E2001 | generic struct 'Box' expects 1 generic argument(s), found 2`.
- **Required Fix**:
  - In `r2`, guard against `"no method 'set'"` false positives by verifying a valid sibling call `b.set(42)` compiles cleanly (`rc=0`) OR asserting the `E2001` message is a type/generic-inference mismatch (not unknown/missing method).
  - In `r1`, explicitly test wrong target arity (`impl[T, U] Box[T, U]` -> `E2001`), and if also enforcing rejection of unconstrained impl params (`impl[T, U] Box[T]`), keep that as a distinct labeled check (or call `b.get()`).

---

### Defect 6 — [HIGH OVERLY LOOSE NEGATIVE CHECKS] `T2_A3_04` and `T2_A3_08` accept ANY `rc != 0` diagnostic
- **Files**:
  - `tests/e2e_suite/tier2_soundness_safety.py:366-389` (`T2_A3_04_oversized_closure_env_rejected_at_compile_time`, Feature `F06`)
  - `tests/e2e_suite/tier2_soundness_safety.py:489-505` (`T2_A3_08_huge_10tb_static_array_rejected_at_compile_time`, Feature `F14`)
- **Why they are broken**:
  - Both tests only assert `res.rc != 0` and `bool(parsed.get("diagnostics"))` — never checking exit code, diagnostic code, or message text! Any unrelated syntax (`E1005`), strict-syntax (`E4002`), or type (`E2001`) error makes both tests pass trivially.
- **Live Verified Genuine Diagnostics**:
  - `P8_T2_A3_04_oversized_env`: `rc=4`, `DIAG: E3011 | closure environment size (4096 B) exceeds maximum inline closure capacity (512 B)`
  - `P8_T2_A3_08_10tb`: `rc=6`, `DIAG: E5601 | fixed array '[u8; 9999999999999]' requires 9999999999999 B (9.09 TiB), exceeding the maximum static object size of 268435456 B (256 MiB)`
- **Required Fix**:
  - `T2_A3_04`: Use `assert_any_diag_code(res, parsed, ("E3011", "E5601"), expected_exits=(4, 6), ...)` (or verify `"closure"` + `"env"`/`"capacity"`/`"size"` in diagnostic messages).
  - `T2_A3_08`: Use `assert_any_diag_code(res, parsed, ("E5601", "E5602", "E2010"), expected_exits=(3, 6), ...)` and verify message references static/size/limit/budget (not syntax error).

---

## 2. Non-Blocking Hardening Recommendations

1. **`T2_A3_06` (`tests/e2e_suite/tier2_soundness_safety.py:446-478`)**:
   - All 3 modes currently genuinely reproduce real UBSan errors (`division by zero`, `division of -9223372036854775808 by -1`, `shift exponent 64 is too large`).
   - However, line 448 discards the `Result` of `arg_copy(1i32, abuf[0..8])`; if `arg_copy` ever fails, `abuf[0]` stays `0`, `abuf[0] - '0'` underflows, and modes `1`/`2` would silently fall through to mode `3`. Guard with `cold if abuf[0] < '1' or abuf[0] > '3' => return 99i32`, and reject `rc in (-8, 136, -4, 132, -11, 139, 99)` (SIGFPE/SIGILL/SIGSEGV/arg-failure).
2. **`T2_A3_01` (`tests/e2e_suite/tier2_soundness_safety.py:300`)**:
   - `r"\bstatic\b[^;]*(?:8192|zv_tmp\b)"` works on current C output (`T2_A3_01_REGEX_ON_ORIG` matches `static _Alignas(128) Zc_ARR_P_u8_8192 zv_tmp`; `T2_A3_01_REGEX_ON_FIXED` returns `None`). Tightening `[^;]*` to `[^\n;{]*` prevents future multiline matches across `static` function signatures.
3. **`harness.py:870-905` (`assert_any_diag_code`)**:
   - Unlike `assert_diag_code` (line 856), `assert_any_diag_code` does not cross-check `parsed.get("exit_code") in allowed_exits`. Adding that check brings parity with `assert_diag_code`.
4. **Advisory (Not a Test Defect) on `T1_A1_08` (`tier1_core_lang.py:290`)**:
   - `extern "C" { fn snprintf(dst: *u8, n: usize, fmt: cstr, ...) -> i32 }` verbatim matches `PROJECT.md § Interface Contracts #3` (line 147). Note for M2: Probe `P10_extern_c_memcmp` confirmed `codegen_c11.py:3183` currently emits `extern int32_t memcmp(const uint8_t *, ...);` which conflicts with `<string.h>`/`<stdio.h>` under GCC `-Werror`; M2 must handle standard C header prototype conflicts when implementing F25.

---

## 3. Verified Genuine & Clean Items

- **Tier 2 Passing Negative Tests Verified 100% Genuine (with positive controls where applicable)**:
  - `T2_A1_01` (`E2001`: `cannot mutate const binding a`; positive control `rc=0`)
  - `T2_A3_05` (`E2010`: `division by zero in comptime expression`, `shift count 64 out of bounds in comptime expression`; positive control `const GOOD_DIV := 10 / 2` `rc=0`)
  - `T2_A3_07` (`E1005`: `maximum syntax nesting depth (96) exceeded`)
  - `T2_A3_09` (`E2012` exclusivity; `E2015` uninitialized read)
  - `T2_A3_10` (`E3001` linear double-use; `E3002` linear drop; `E5301` `#[deterministic]` calling `now_ns`)
  - `T2_A3_11` (`E2050` static OOB; `E5601` `--ram-budget 16`; `E5205` unproved cubic under `--contracts=strict`)
  - `T2_A6_01`..`T2_A6_05` (all 5 passed live; `SHIM_IO_FDATA_SECTIONS_BSS = 0 B`, `nm -u` zero `printf`, `--wrap=malloc` negative self-check aborts)
- **Tier 1 Syntax & Failure-Reason Audit (`tier1_core_lang.py`, `tier1_control_modules.py`)**:
  - All tests **except `T1_A3_04` (Defect 1)** verified clean! Specifically verified in isolation: `FixedBuf[u8, 64]` (`rc=0`), `impl[T] Box[T]` (`rc=0`), `none` and `None` (`rc=0`), `EitherI64U32` payload enum (`rc=0`), generic `fn make_filled[T](val: T) -> T[..8]` (`rc=0`), `as_mut_bytes_ptr(buf)` inside `raw {}` + `buf[0] != 'v'` (`rc=0`), `push_t(&t, 10)` reborrow (`rc=0`), `i64[..][1, 3, 5]` (`rc=0`), `pub` struct fields + `b"zc"` (`rc=0`), `flags Perms: u8` (`rc=0`), and `T1_A3_01` live ThreadSanitizer data race (`rc=66`).
- **Harness Stress, Cache Isolation & Leak Audit (`harness.py`, `run_e2e.py`)**:
  - `E2ESession` cleanup on raised exception: `SESSION_CLEANUP_ON_EXC: True`
  - Timeout cleanup & `ASSERTION` vs `INTERNAL_HARNESS_ERROR` separation: `TIMEOUT_RESULT: False ASSERTION td_cleaned= True`, `CRASH_RESULT: False INTERNAL_HARNESS_ERROR`
  - `ZC_RT_CACHE_DIR` isolation: `ZC_RT_CACHE_ISOLATED: repo_changed= False session_rt_cache_count= 1`
  - `measure_elf_bss_bytes` + `readelf_bss_bytes` on `-fdata-sections` `.o` and `.a`: `OBJ_BSS: 12288 readelf: 12288`, `ARC_BSS: 12288 readelf: 12288`
  - Temp/repo hygiene after runs: `CHALLENGER_TMP_CLEAN`, `E2E_TMP_CLEAN`, zero `__pycache__` in `tests/e2e_suite/`.

---

VERDICT: CHALLENGE_FAILED
