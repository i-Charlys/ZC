# Dispatch Record — Sub-Orchestrator M2 (`sub_orch_m2_compiler_core`)

- **Timestamp**: 2026-12-15T20:03:17Z
- **Parent Orchestrator**: `3ad5dec40e06d6752b1688e361fbf572`
- **Project Root**: `/home/antigravity/i-Charlys/ZC`
- **State Folder**: `/home/antigravity/i-Charlys/ZC/.agents/teamwork/sub_orch_m2_compiler_core`
- **Original Request**: `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md`
- **Master Plan**: `/home/antigravity/i-Charlys/ZC/PROJECT.md`
- **Guardrails**: `/home/antigravity/i-Charlys/ZC/GEMINI.md`

## Assigned Scope
Milestone M2 — Compiler Core Soundness Fixes & Modern Language Features:
- **F01–F14 (core)**: All 14 P0 soundness, memory-safety, const-correctness, comptime, closure, keyword-mangling, switch, arithmetic UB, recursion guard, `isize`/suffixes, module private-symbol isolation, generic `impl[T] Box[T]`, and huge static BSS rejection fixes.
- **F31**: Large `.bss`-promoted buffer scope hygiene (`>= 64 KiB` non-`main` arrays; safe POSIX `madvise(MADV_DONTNEED)` / disjoint overlay without hot-loop penalty or `par for`/recursion breakage).
- **F16–F20, F25**: `defer` LIFO cleanup, qualified module namespaces (`import "..." as alias`), `for x in slice`/`for i, x in slice` + open slice ranges (`a[lo..]`, `a[..hi]`, `a[..]`), complete type grammar (`(Type)`, `??T`, generic `enum Name[T]`, `type Alias[T] = Target`, `VarArrayType`/`ChanType` cap preservation), modern `switch` (OR-patterns, guards, `flags`, `.Variant`, `while true` divergence, `if (v := res)` unwrap for `T ! E`), and ergonomics (struct literal shorthand & `..prev` update, nested tuple destructuring, `\'` in `"..."`, consistent primitive keyword rules, embedded-NUL warning in `c"..."`, `extern "C"` variadics `...` & safe `&x` out-param ergonomics).
- **F22 (compiler half)**: Canonical `Type.pretty()` and 36+ diagnostic messages in canonical ZC syntax; `E2008` (monomorph recursion ONLY) vs `E2016` (`raw {}` gating) split; transparent updates to legacy test assertions only where diagnostics changed.

## Exclusive Write Ownership (STRICT — M1 & E2E Track running concurrently!)
- **ALLOWED**:
  - `zclang/{lexer,ast,parser,typesys,comptime,monomorphize,typecheck,qtt_regions,aara_verifier,storage_coloring,mem_budget,codegen_c11}.py`
  - Minimal `const *u8` extern-sig fixes in `stdlib/std/*.zc` (ONLY for F03 `as_bytes_ptr`)
  - Compiler tests in `tests/` (NEVER `tests/test_compiler_core.py` or `tests/e2e_suite/*`!)
  - `python/test_zclang_e2e.py`
- **FORBIDDEN**:
  - `csrc/*`, `CMakeLists.txt`, `benchmarks/*`, `tests/test_compiler_core.py`
  - `zclang/{driver,buildsys,formatter,strict_syntax,diag_explain,lsp_server}.py`
  - `editors/*`, `docs/*`, `README.md`, `examples/*`
  - `tests/e2e_suite/*`, `TEST_INFRA.md`, `TEST_READY.md`
