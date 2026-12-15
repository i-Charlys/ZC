# M2 Briefing & Architectural Notes

## Cross-Cutting Compiler Invariants (Pass to ALL M2 Subagents)
1. **Single canonical compiler (`zclang/`)**: Preserve `compiler_zc/zc1.zc` 3-stage SHA-256 selfhost bootstrap (`python3 -B tests/test_zc1_v1_bootstrap.py`).
2. **Canonical ZC syntax (`strict_syntax.py` & `zc fmt --check`)**: Mutable slice is `T[]`, read-only slice is `const T[]`, bindings `:=`, results `T ! E`, optionals `?T`, raw pointers `*T`, control flow `switch`/`stop`/`next`, member access `.`. Never emit or introduce legacy syntax (`let`, `mut`, `Slice<T>`, `MutSlice<T>`, `Result<T, E>`, `Option<T>`, `ptr<T>`, `match`, `break`, `continue`, `::`).
3. **Zero-borrow-checker safety model**: Enforce Law of Exclusivity (`E2012`), non-escaping slices (`E3007`), QTT `{0,1,ω}`, scoped `region {}`, static Farkas + `LDL^T` SOS contracts, and AARA stack bounds.
4. **C11 Multi-OS & Clang `-Werror` Codegen Rules (`zc-multi-os-ci`)**:
   - Annotate EVERY new generated `static inline` helper in `zclang/codegen_c11.py` with `ZC_RT_UNUSED`.
   - Wrap EVERY emitted C11 `if (...)` condition in `zclang/codegen_c11.py` with `_strip_outer_parens(...)` (prevents Clang `-Wparentheses-equality`).
   - Never hardcode `4096` for OS/MMU page size (query `sysconf(_SC_PAGESIZE)` dynamically; guard POSIX/Linux APIs like `madvise` with `#if defined(__linux__) || defined(__APPLE__) || defined(__unix__)` or `#ifdef __linux__` + portable fallback for Windows MSVC/MinGW).
   - Generated C11 must compile with 0 warnings under BOTH `gcc` and `clang` (`-std=c11 -O3 -Wall -Wextra -Werror`) and pass UBSan/ASan/TSan where applicable.
   - Strict aliasing: never cast raw pointers inside `uint8_t[]` buffers; use `memcpy` + `_Alignas`.
5. **Exclusive Write Ownership**:
   - ONLY touch: `zclang/{lexer,ast,parser,typesys,comptime,monomorphize,typecheck,qtt_regions,aara_verifier,storage_coloring,mem_budget,codegen_c11}.py`, minimal `const *u8` extern-sig fixes in `stdlib/std/*.zc` (ONLY for F03 `as_bytes_ptr`), compiler tests in `tests/` (NEVER `tests/test_compiler_core.py` or `tests/e2e_suite/*`), and `python/test_zclang_e2e.py`.
   - NEVER touch: `csrc/*`, `CMakeLists.txt`, `benchmarks/*`, `tests/test_compiler_core.py`, `zclang/{driver,buildsys,formatter,strict_syntax,diag_explain,lsp_server}.py`, `editors/*`, `docs/*`, `README.md`, `examples/*`, `tests/e2e_suite/*`, `TEST_INFRA.md`, `TEST_READY.md`.
6. **Note on `python3 -B`**: Always run Python commands with `-B` so `__pycache__` is never left dirty in the repo.
7. **Note on `GEMINI.md` vs `strict_syntax.py`**: `strict_syntax.py` enforces `T[]` (mutable by default) and `const T[]` (read-only) — do NOT use `mut T[]` in `.zc` code or canonical `Type.pretty()`.
