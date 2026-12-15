# M2 Decomposition Plan (`SCOPE.md`)

Because Milestone M2 touches 12 tightly coupled compiler modules across `zclang/` and spans 14 P0 soundness fixes, Peak-RAM `.bss` hygiene, 6 major P1/P2 language feature clusters, and canonical diagnostic rewrites, M2 is decomposed into **4 sequential, self-contained sub-milestones**. Each sub-milestone executes a full **3 Explorers -> 1 Worker -> Parallel Verification Wave (2 Reviewers + 2 Challengers + 1 NON-SKIPPABLE Forensic Auditor) -> Gate** cycle.

All 4 sub-milestones strictly inherit M2's Exclusive Write Ownership boundary (never touching `csrc/*`, `CMakeLists.txt`, `benchmarks/*`, `tests/test_compiler_core.py`, `zclang/{driver,buildsys,formatter,strict_syntax,diag_explain,lsp_server}.py`, `editors/*`, `docs/*`, `README.md`, `examples/*`, `tests/e2e_suite/*`, `TEST_INFRA.md`, `TEST_READY.md`).

---

## Sub-Milestone M2a — P0 Soundness, Safety & Codegen Fixes (F01–F14 core) + Large-BSS Scope Hygiene (F31)
- **Objective**: Eliminate all 14 core compiler P0 soundness/safety/codegen/crash defects and add safe large-`.bss` scope hygiene (F31) while keeping all existing E2E, syntax, selfhost, examples, and stdlib checks 100% green.
- **Features**:
  - **F01 (`P0-01`)**: `par for`/`par reduce` multi-threaded TSan data race (`_can_use_static_storage()` in `zclang/codegen_c11.py` must NEVER promote local arrays to shared `static` inside `par for`/`par reduce` worker loops).
  - **F02 (`P0-02`)**: Closure borrowed-slice escape ASan `stack-use-after-scope` (`E3007` in `zclang/qtt_regions.py` when returning/escaping closures capturing borrowed `SliceTy`).
  - **F03 (`P0-03`)**: `as_bytes_ptr` const preservation (`PtrTy(U8_TY, is_const=True)` for `const u8[]` in `zclang/typecheck.py` + minimal `const *u8` extern-sig updates in affected `stdlib/std/*.zc`, verified with `--strict-syntax` and `zc fmt --check`).
  - **F04 (`P0-04`)**: Preserve `const` immutability on `const T[N]` / `const T[..]` and fix parsing of `const Generic[T][]` (e.g., `const Box[i64][]`) in `parser.py` & `typecheck.py`.
  - **F05 (`P0-05`)**: Preserve `StructLitExpr.type_args` in `zclang/comptime.py` (`_ComptimeLowerer._lower_expr`), restoring explicit generic struct literals (`FixedBuf[u8, 64] { ... }`) and wrong-arity checks.
  - **F06 (`P0-06`)**: Closure `&T` capture emission, C11-keyword env fields (`zf_` prefix), and compile-time `env_size <= ZC_CLOSURE_ENV_MAX` check (`zclang/codegen_c11.py`, `typecheck.py`).
  - **F07 (`P0-07`)**: Escape C11 reserved keywords in non-`extern` struct fields (`zclang/codegen_c11.py`) while keeping `extern struct` ABI untouched.
  - **F08 (`P0-08`)**: Resolve `const` identifiers in `switch` patterns (never silently shadow as catch-all variable), add `_check_int_lit_range` on `LitPat`, and fix `_parse_pattern` `Block` copy-paste bug (`parser.py:3340`).
  - **F09 (`P0-09`)**: Stop swallowing `ZcError` in `comptime.py:2318`; reject static `/0`, `%0`, and OOB shifts in `typecheck.py`; emit safe defined runtime C11 helpers (annotated `ZC_RT_UNUSED`, elided when Farkas-proved safe) for `/0`, `INT_MIN/-1`, OOB shifts, and signed overflow so 100% safe ZC code passes UBSan.
  - **F10 (`P0-10`)**: Add explicit parser recursion depth guard (e.g., 256) raising structured `E1005` instead of Python `RecursionError`.
  - **F11 (`P0-11`)**: Implement `isize` primitive across `lexer.py`, `parser.py`, `typesys.py`, `typecheck.py`, `codegen_c11.py` + `1usize`/`1isize` literal suffixes (aligned with `bridge.py` & `docs/syntax.md` without breaking existing `usize` code or macOS/Linux ABI).
  - **F12 (`P0-12` core half)**: Isolate/mangle non-`pub` module-private symbols across imported modules in `comptime.py`/`typecheck.py` so two modules defining private `fn helper()` do not collide with `E2004`.
  - **F13 (`P0-13`)**: Support generic `impl[T] Box[T] { ... }` parsing (`parser.py`) and monomorphization (`monomorphize.py`).
  - **F14 (`P0-14` core half)**: Reject absurdly large static BSS allocations (e.g. `[0u8; 9999999999999]`) at compile time with clear AARA/RAM budget error instead of emitting 0 B AARA and crashing at runtime.
  - **F31 (Peak-RAM P2)**: For large non-`main` `.bss`-promoted local arrays (`>= 64 KiB`) in `codegen_c11.py`, safely release physical pages (`madvise(MADV_DONTNEED)` guarded by `#if defined(__linux__) || defined(__APPLE__) || defined(__unix__)` + `<sys/mman.h>` / dynamic page alignment `sysconf(_SC_PAGESIZE)` — never hardcoded 4096!) at function/scope exit without overhead in hot loops or breakage under `par for`/recursion/Clang `-Werror`.
- **Target Files**: `zclang/{lexer,ast,parser,typesys,comptime,monomorphize,typecheck,qtt_regions,aara_verifier,mem_budget,codegen_c11}.py`, minimal `const *u8` extern-sig fixes in `stdlib/std/*.zc`, new `tests/test_compiler_p0_soundness.py`.
- **Verification**: New `tests/test_compiler_p0_soundness.py` (incl. TSan for F01, ASan/UBSan for F02/F03/F09, GCC & Clang `-Werror`), `python/test_zclang_e2e.py --mode all`, `tests/test_zc1_v1_bootstrap.py`, all 6 core `tests/test_*.py` suites, `examples/*.zc` & `stdlib/std/*.zc` `--check-only --strict-syntax` + `zc fmt --check`.

---

## Sub-Milestone M2b1 — Modern Control Flow, Qualified Module Namespaces & Slice Iteration (F16, F17, F18)
- **Objective**: Implement scoped LIFO `defer`, qualified `import "path" as alias` module namespaces, `for x in slice`/`for i, x in slice` zero-BCE iteration, and open slice range shorthands (`a[lo..]`, `a[..hi]`, `a[..]`).
- **Features**:
  - **F16 (`P1-01`)**: `defer stmt` / `defer { ... }` executing LIFO on normal scope exit, `return`, `?` propagation, `stop`, and `next` (integrating cleanly with QTT/regions and `_cleanup_stack` in `codegen_c11.py`).
  - **F17 (`P1-02`)**: `import "std/fs" as fs` qualified module namespaces (`fs.fn(...)`, `fs.Type`, `fs.CONST`), 100% backward-compatible with bare `import "std/fs"`, building on M2a's F12 module isolation.
  - **F18 (`P1-03`)**: `for x in slice_or_arr` and `for i, x in slice_or_arr` (over `const T[]`, `T[]`, `T[N]`, `T[..]`) with zero-BCE codegen + open slice ranges `a[lo..]`, `a[..hi]`, `a[..]`.
- **Target Files**: `zclang/{lexer,ast,parser,comptime,monomorphize,typecheck,qtt_regions,aara_verifier,codegen_c11}.py`, new `tests/test_lang_p1_control_modules.py`.
- **Verification**: New `tests/test_lang_p1_control_modules.py` (GCC & Clang + ASan/UBSan), full E2E, selfhost bootstrap, 6 core tests, `examples/*.zc` & `stdlib/std/*.zc` checks.

---

## Sub-Milestone M2b2 — Type Grammar, Generic Enums/Aliases, Modern `switch` & Ergonomics (F19, F20, F25)
- **Objective**: Complete the type grammar and generic algebraic types, modernize `switch` & control-flow unwrapping, and deliver struct/tuple/lexer/FFI ergonomics.
- **Features**:
  - **F19 (`P1-04`)**: `(Type)` type grouping (`?(i32 ! i32)`, `(?i32)[4]`, `(const u8[])[]`), split `??` token in type position (`??T`), generic `enum Name[T] { ... }`, `type Alias[T] = Target` (both non-generic and generic type aliases), and preserve `VarArrayType.cap`/`ChanType.cap` in `monomorphize.py`.
  - **F20 (`P1-05`)**: `switch` OR-patterns (`1 | 2 =>`, `'a' | 'e' =>`), match guards (`n if n > 0 =>`), `flags` matching, `.Variant` dot-shorthand, `while true` (without reachable `stop`) recognized as diverging, and `if (v := res)` unwrap for `T ! E`.
  - **F25 (`P2-01`, `P2-04`, `P2-06`)**: Struct literal field shorthand (`Point { x, y }`) and struct update (`Point { x: 1, ..prev }`), nested tuple destructuring (`(a, (b, c)) := expr`), `\'` escape in `"..."`, consistent primitive keyword rules (verified against all existing `.zc` files in repo), embedded-NUL warning in `c"..."`, and `extern "C"` variadics `...` + safe `&x` out-param ergonomics.
- **Target Files**: `zclang/{lexer,ast,parser,typesys,comptime,monomorphize,typecheck,qtt_regions,codegen_c11}.py`, new `tests/test_lang_p1_types_switch_ergonomics.py`.
- **Verification**: New `tests/test_lang_p1_types_switch_ergonomics.py` (GCC & Clang + ASan/UBSan), full E2E, selfhost bootstrap, 6 core tests, `examples/*.zc` & `stdlib/std/*.zc` checks.

---

## Sub-Milestone M2c — Canonical Diagnostics (`F22` compiler half) & Final M2 Full Verification Gate
- **Objective**: Modernize `Type.pretty()` and all 36+ compiler diagnostics to canonical ZC syntax, resolve the `E2008`/`E2016` collision, transparently update only affected legacy diagnostic test assertions, and verify the entire M2 compiler surface end-to-end.
- **Features**:
  - **F22 (compiler half)**:
    - Update `Type.pretty()` in `zclang/typesys.py` to emit canonical ZC syntax: `const T[]`, `T[]`, `T[N]`, `T[..]`/`T[..N]`, `?T`, `T ! E`, `*T`, `const *T`, `&T`, `(T1, T2)`, `fn(T1) -> R`.
    - Update 36+ diagnostic messages across `zclang/typecheck.py`, `zclang/qtt_regions.py`, `zclang/storage_coloring.py`, and `zclang/typesys.py` to remove legacy `Slice<T>`, `MutSlice<T>`, `Option<T>`, `Result<T, E>`, `VarArray<T>`, `ptr<T>`, `declare with mut`, `match`, `Color::G`.
    - Split `E2008`: keep `E2008` strictly for monomorphization recursion limit (`monomorphize.py`), assign **`E2016`** for `raw {}` gating (`typecheck.py`).
    - Update ONLY test assertions in `tests/` (never `tests/test_compiler_core.py` or `tests/e2e_suite/*`) and `python/test_zclang_e2e.py` where legacy `Type.pretty()` or `E2008` strings changed, logging every single diff line transparently in `handoff.md` for Forensic Auditor verification.
    - Add dedicated diagnostic regression test `tests/test_compiler_canonical_diags.py`.
- **Target Files**: `zclang/{typesys,typecheck,qtt_regions,storage_coloring}.py`, `tests/test_compiler_canonical_diags.py`, minimal diagnostic-assertion sync in affected `tests/*.py` and `python/test_zclang_e2e.py`.
- **Verification**: All new M2 tests + `python3 -B python/test_zclang_e2e.py --mode all` + `python3 -B tests/test_zc1_v1_bootstrap.py` + `tests/test_{v1_syntax,ergonomics_v1,soundness_fixes,audit_regressions,unified_string_literals,unused_var_warning}.py` + all 12 `examples/*.zc` & all `stdlib/std/*.zc` (`--check-only --strict-syntax` & `zc fmt --check`).

---

## Sub-Milestone Execution Status
| Sub-Milestone | Scope | Status | Iterations | Gate Result |
|---|---|---|---|---|
| M2a | F01–F14 (core), F31 | PENDING | 0 | — |
| M2b1 | F16, F17, F18 | PENDING | 0 | — |
| M2b2 | F19, F20, F25 | PENDING | 0 | — |
| M2c | F22 (compiler half) + full M2 gate | PENDING | 0 | — |
