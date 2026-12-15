# Project: ZC Language Elevation, Documentation Overhaul & Peak-RAM Optimization

## Architecture
ZC (`zc 4.5.0`, ISO C11 + Lean 4.36.0 certified runtime) is a zero-malloc, zero-borrow-checker systems programming language compiling via a single canonical Python Stage-0 compiler (`zclang/`) to strict ISO C11 (with `--cc zig`, `--backend compcert`, and Stage-1 self-hosted `compiler_zc/zc1.zc`), backed by header-only C11 runtime engines (`csrc/`), a C11 standard shim (`csrc/zclang_std_shim.c`), and a zero-malloc standard library (`stdlib/std/`).

### Architectural Invariants (Mandatory Across All Milestones — from `GEMINI.md`)
1. **Single canonical compiler**: All language/compiler work lives in `zclang/`; preserve `compiler_zc/zc1.zc` 3-stage SHA-256 selfhost bootstrap (`tests/test_zc1_v1_bootstrap.py`).
2. **Single canonical syntax**: All `.zc` code must pass `--strict-syntax` (`E4002`) and `./bin/zc fmt --check`. Note verified compiler rule (`strict_syntax.py` & `zc_ci_verify.py`): mutable slices are `T[]` (no `mut` keyword!), read-only slices are `const T[]`, bindings use `:=`, results `T ! E`, optionals `?T`, raw pointers `*T`, control flow `switch`/`stop`/`next`, member access `.`.
3. **Zero-borrow-checker safety model**: Enforce Law of Exclusivity (`E2012`), non-escaping slices (`E3007`), QTT `{0,1,ω}`, scoped `region {}`, static Farkas + `LDL^T` SOS contracts, and AARA stack bounds — never Rust `'a` lifetimes.
4. **Hardware-first data plane & ARM64/UMA safety**: 0 syscalls and 0 `malloc` on hot data-plane paths; dynamic `sysconf(_SC_PAGESIZE)` (never hardcode 4096); 128 B alignment (`ZC_PAR_CACHELINE`) for shared hot atomics; `acq_rel` on cross-thread signals; strict-aliasing-safe C11 (`memcpy` + `_Alignas`, never raw pointer casts inside `uint8_t[]`).
5. **Multi-OS C11 portability**: Every C11 header/test must compile cleanly under GCC & Clang `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG` + UBSan (`-fsanitize=undefined -fno-sanitize-recover=all -Wpedantic`) + `--wrap-malloc-test`, while remaining portable to macOS ARM64, Windows MSVC (`/UNDEBUG`, `<64 KiB` stack frames), and MinGW (see `zc-multi-os-ci` skill).
6. **Honesty & CI truth**: Strictly separate Lean 4.36.0 proved mathematical models + 3 SHA-256 generated headers from rigorously tested (not formally verified) compiler/runtime code. Keep `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth` green (preserve README CI regexes and exact counts). Never push to a remote.
7. **User Follow-up Constraint (`ORIGINAL_REQUEST.md` 2026-12-15T19:43:39Z)**: Do **NOT** compare docs against prior/historical git versions; ground all documentation 100% in the real current ZC language and toolchain.

### Data Flow & Track Topology
- **Implementation Track** (6 milestones M1–M6):
  - Wave 1 (parallel): **M1** (C11 Runtime, Peak-RAM, Shim Primitives & Benchmarks) || **M2** (Compiler Core Soundness & Language Features)
  - Wave 2 (parallel, after M1+M2): **M3** (CLI Driver, Selective Shim Gating, BuildSys, Formatter, Strict-Syntax, Diagnostics, LSP/VS Code) || **M4** (Everyday Zero-Malloc Standard Library)
  - Wave 3 (after M3+M4): **M5** (Comprehensive Documentation Overhaul, Examples & Peak-RAM Analysis Report)
  - Wave 4 (after M5 + `TEST_READY.md`): **M6** (Final Milestone: Phase 1 E2E Tiers 1–4 Pass -> Phase 2 Tier 5 Adversarial Coverage Hardening)
- **E2E Testing Track** (parallel with Implementation Track):
  - Independent opaque-box, requirement-driven 4-tier test suite under `tests/e2e_suite/` publishing `TEST_INFRA.md` and `TEST_READY.md` at project root.

## Code Layout & Exclusive Milestone Write Ownership
| Path / Module Boundary | Owner Milestone | Purpose |
|---|---|---|
| `csrc/zc_*.h`, `csrc/zclang_std_shim.c`, `csrc/zclang_std_shim_inline.h`, `csrc/test_*.c`, `CMakeLists.txt` | **M1** | C11 runtime headers, Peak-RAM runtime optimizations, modularized C shim + everyday OS/net/fs shim primitives, C11 tests |
| `benchmarks/zc_vs_c_vs_rust.py`, `tests/test_compiler_core.py` | **M1** | Honest RSS/VmHWM/USS/`MiB·s` benchmark suite + `C1` fix + `SwissMap` comparison + Lean-absence test guard |
| `zclang/{lexer,ast,parser,typesys,comptime,monomorphize,typecheck,qtt_regions,aara_verifier,storage_coloring,mem_budget,codegen_c11}.py`, compiler unit/regression tests (`tests/test_compiler_p0_*.py`, `tests/test_lang_p1_*.py`, updates to existing compiler tests), minimal `const *u8` extern-sig fix in `stdlib/std/{io,net}.zc` | **M2** | All P0 compiler soundness/codegen fixes + P1/P2 language features + canonical diagnostic formatting |
| `zclang/{driver,buildsys,formatter,strict_syntax,diag_explain,lsp_server}.py`, `editors/vscode-zc/*`, tooling tests (`python/test_zc_lsp_and_fmt.py`, `tests/test_tooling_*.py`) | **M3** | Selective shim driver gating, `--gc-sections`/`--as-needed`, `zc check`, buildsys parity, `diag_explain` sync, formatter/strict-syntax/LSP/VS Code fixes |
| `stdlib/std/*.zc`, stdlib tests (`tests/test_stdlib_*.py`) | **M4** | Everyday zero-malloc stdlib upgrades (`io`, `env`, `fs`, `fmt`, `string`, `time`, `net`, `json`) + new pure-ZC modules (`math`, `mem`, `collections`, `path`, `rand`, `hash`, `testing`) |
| `docs/*.md`, `README.md`, `compiler_zc/README.md`, `examples/*.zc` | **M5** | Full `docs/syntax.md` expansion, new `docs/{cli,stdlib,diagnostics,memory_and_benchmarks}.md`, upgraded `docs/{bridge,cldms,ultra_memory}.md`, `README.md` sync, examples |
| `tests/e2e_suite/*`, `TEST_INFRA.md`, `TEST_READY.md` | **E2E Track** | Opaque-box requirement-driven 4-tier E2E test infrastructure & test cases |
| Cross-repo bugfixes & Tier-5 adversarial tests (`tests/e2e_suite/tier5_*`) | **M6** | Final Milestone E2E Tiers 1–4 pass + Tier 5 adversarial coverage hardening |

## Feature Inventory
Every finding from Survey Explorers 1, 2, and 3 is assigned to a milestone below (0 unassigned).

| # | Feature / Fix | Description | Milestone | Source |
|---|---------------|-------------|-----------|--------|
| F01 | Fix `par for` / `par reduce` TSan data race (`P0-01`) | Never emit shared `static _Alignas(128)` for >=4 KiB local arrays inside concurrent `par for`/`par reduce` worker loops (`codegen_c11.py:886-895`) | M2 | survey_1 |
| F02 | Fix closure borrowed-slice UAF (`P0-02`) | Reject returning/escaping closures that capture borrowed `SliceTy` (`E3007` in `qtt_regions.py:2745-2835`) — closes ASan `stack-use-after-scope` | M2 | survey_1 |
| F03 | Fix `as_bytes_ptr` const stripping (`P0-03`) | Return `const *u8` for `as_bytes_ptr` on `const u8[]` (`typecheck.py:6388-6391`) — prevents `.rodata` SEGFAULT; update read-only `extern "C"` sigs in `std/io.zc`, `std/net.zc` | M2 | survey_1 |
| F04 | Fix `const` fixed arrays & `const Generic[T][]` (`P0-04`) | Preserve immutability on `const T[N]`/`const T[..]` and allow `const Box[i64][]` in `parser.py:2047-2088` & `typecheck.py` | M2 | survey_1 |
| F05 | Fix `comptime` dropping `StructLitExpr.type_args` (`P0-05`) | Preserve `type_args` in `_ComptimeLowerer._lower_expr` (`comptime.py:1995-2000`), fixing explicit generic struct literals and arity validation | M2 | survey_1 |
| F06 | Fix closure capture codegen & static env size (`P0-06`) | Fix `&T` capture emission, C11-keyword env fields (`zf_` prefix), and compile-time `env_size <= ZC_CLOSURE_ENV_MAX` check (`codegen_c11.py:16793-16970`) | M2 | survey_1 |
| F07 | Escape C11 keywords in struct fields (`P0-07`) | Prevent `struct S { default: i32, register: i32 }` from crashing C11 backend (`E6003`) while keeping `extern struct` ABI untouched | M2 | survey_1 |
| F08 | Fix `switch` const matching, `LitPat` range & parser bug (`P0-08`) | Resolve `const` identifiers in `switch` patterns instead of silent catch-all binding; range-check `LitPat` (`typecheck.py:8049-8123`); fix `_parse_pattern` `Block` copy-paste (`parser.py:3340`) | M2 | survey_1 |
| F09 | Fix swallowed const eval errors & runtime arithmetic UB (`P0-09`) | Surface `comptime` const errors (`comptime.py:2318`), reject static `/0` & OOB shifts in `typecheck`, emit safe defined runtime helpers for `/0`, `INT_MIN/-1`, OOB shifts & signed overflow (elided when Farkas-proved safe) | M2 | survey_1 |
| F10 | Parser recursion depth guard (`P0-10`) | Replace unhandled Python `RecursionError` on deep nesting with structured `E1005` (`parser.py:242,300,2457`) | M2 | survey_1 |
| F11 | Implement `isize` primitive & `usize`/`isize` suffixes (`P0-11`) | Support `isize` throughout lexer/parser/typesys/typecheck/codegen + `1usize`/`1isize` suffixes (aligned with `bridge.py` and `docs/syntax.md`) | M2 | survey_1, survey_2 |
| F12 | Module private-symbol isolation & `--strict-syntax` on imports (`P0-12`) | Scope/mangle non-`pub` module-private symbols to prevent cross-module `E2004` collisions; enforce `--strict-syntax` on imported `.zc` files | M2, M3 | survey_1 |
| F13 | Fix generic `impl[T] Box[T]` blocks (`P0-13`) | Parse optional type args on `impl` target and monomorphize generic `impl` methods (`parser.py:1752-1789`, `monomorphize.py:2045-2102`) | M2 | survey_1 |
| F14 | Static BSS overflow cap & clean missing-`main` diagnostic (`P0-14`) | Reject absurd static BSS arrays (e.g. 10 TB `[0u8; 9999999999999]`) at compile time with clear RAM/AARA error; emit clean frontend error instead of raw GNU `ld` error when `fn main` is missing in binary mode | M2, M3 | survey_1 |
| F15 | Fix baseline GCC 13.3 build, flaky `test_supercore` & `lean` test guard (`P0-15`) | Fix `csrc/zc_ai_infer.h:314` (`-Werror=stringop-overflow=`), make `csrc/test_supercore.c:231` deterministic under `--wrap-malloc-test`, guard `tests/test_compiler_core.py:735` when `lean` is absent | M1 | survey_1 |
| F16 | `defer` scoped LIFO cleanup (`P1-01`) | Implement `defer stmt` / `defer { ... }` executing LIFO on normal exit, `return`, `?`, `stop`, `next` | M2 | survey_1 |
| F17 | Qualified module namespaces (`P1-02`) | Support `import "std/fs" as fs` with `fs.fn(...)` / `fs.Type` qualified access, backward-compatible with bare `import` | M2 | survey_1 |
| F18 | `for x in slice` & open slice ranges (`P1-03`) | Support `for x in s` / `for i, x in s` over slices, fixed arrays, and `T[..]`; support `a[lo..]`, `a[..hi]`, `a[..]` subslice shorthands | M2 | survey_1 |
| F19 | Complete type grammar & generic enums/aliases (`P1-04`) | Support `(Type)` grouping, `??T` token split, generic `enum Name[T]`, `type Alias = Target`, and preserve `VarArrayType`/`ChanType` cap in `monomorphize.py` | M2 | survey_1 |
| F20 | Modern `switch` & control-flow ergonomics (`P1-05`) | Support `switch` OR-patterns (`1 \| 2`), guards (`n if n > 0`), `flags` matching, `.Variant` shorthand, `while true` divergence, and `if (v := res)` unwrap for `T ! E` | M2 | survey_1 |
| F21 | First-class CLI & project buildsys (`P1-06`) | Add `zc check [file.zc]`, add `--diag`/`--contracts`/`--ram-budget`/`--tiny`/`--no-fusion`/`--simd avx512` to `buildsys.py`, remove legacy `let` from test harness injection, unify version banner | M3 | survey_1 |
| F22 | Canonical diagnostics & `diag_explain.py` sync (`P1-07`) | Format `Type.pretty()` and 36+ error messages in canonical ZC syntax; split `E2008` collision (`E2016` for `raw {}`); add `E2016`/`E2050`/`E2051` to `diag_explain.py`; remove phantom `#[fast_math]` & legacy `mut`/`<T>`/`@virtual` examples; note `LDL^T` SOS in `E5205` | M2, M3 | survey_1, survey_2 |
| F23 | Everyday zero-malloc C11 shim primitives (`P1-08` runtime layer) | Add portable zero-malloc C11 shim functions in `csrc/zclang_std_shim.c` for stderr/stdin, env/cwd/exit, 0-byte fs write + remove/rename/mkdir/append/File, sleep/wall-clock, non-loopback IPv4 UDP & TCP | M1 | survey_1 |
| F24 | Everyday zero-malloc standard library (`P1-08` ZC layer) | Upgrade `std/{io,env,fs,fmt,string,time,net,json}.zc` (incl. float fmt, `\uXXXX` validation, `defer` cleanup) + add pure-ZC `std/{math,mem,collections,path,rand,hash,testing}.zc` | M4 | survey_1 |
| F25 | Struct/tuple/lexer/FFI ergonomics (`P2-01`, `P2-04`, `P2-06`) | Struct field shorthand `P { x, y }` & update `P { x: 1, ..prev }`, nested tuple destructuring `(a, (b, c)) :=`, `\'` in `"..."`, consistent primitive keywords, embedded-NUL warning in `c"..."`, `extern "C"` variadics `...` & `&x` out-param support | M2 | survey_1 |
| F26 | Formatter, strict-syntax, LSP & VS Code polish (`P2-02`, `P2-03`, `P2-05`) | Fix `c ? a? : b?` & multiline contract indent in `formatter.py` + support M2 syntax; fix duplicate overlapping `E4002` spans in `strict_syntax.py`; add `zc.toml` loading + `documentSymbol`/`references`/`rename`/`signatureHelp` in `lsp_server.py`; update `editors/vscode-zc/` grammar & remove stale `zcmath` refs | M3 | survey_1, survey_2 |
| F27 | Peak-RAM P0: Stack-formatted `fwrite` in `zc_std_print_i64` | Replace `printf` in `csrc/zclang_std_shim.c:250-252` with stack decimal formatter + `fwrite` (`-128 KB ru_maxrss`, 0 heap, 5/5 Crux parity) | M1 | survey_3 |
| F28 | Peak-RAM P0: Modularized/gated `zclang_std_shim.c` + `--gc-sections` + `--as-needed` | Add `-DZC_STD_SELECTIVE` / `-DZC_STD_NEED_*` subsystem guards in `csrc/zclang_std_shim.c` (M1) + wire `tc.extern_fns` selection, `-ffunction-sections -fdata-sections`, and `-Wl,--as-needed` in `zclang/driver.py` (M3) — eliminates `8.29 MiB` `.bss` leak in `--emit-lib` & cuts `--flto` compiler peak RSS (`87 MB -> ~20 MB`) | M1, M3 | survey_3 |
| F29 | Peak-RAM P1: Single-region `ZcSwissMap` & lazy slab/compact/arena init | Merge `ZcSwissMap` `ctrl`+`slots` into 1 `ZcVmemRegion` + inline lockless fast path (`csrc/zc_vmem.h`, `zclang_std_shim_inline.h`); remove eager 96 KiB `memset` in `zc_fbip_slab_init` & lazy-init `ZcPackBuffer`; add `zc_boot_arena_carve_aligned` for compact single-threaded alignment | M1 | survey_3 |
| F30 | Peak-RAM P2: Honest memory metrics in `benchmarks/zc_vs_c_vs_rust.py` | Add C `wait4`/procfs measurement helper reporting `(Median ms, Peak ru_maxrss, VmHWM, USS, Memory-Time MiB·s)` + geometric mean ratios; fix `C1`'s 2 MiB over-prefault; add dynamic `SwissMap` vs C vs Rust `HashMap` comparison | M1 | survey_3 |
| F31 | Peak-RAM P2: Large `.bss`-promoted buffer scope hygiene | For large non-`main` `.bss`-promoted arrays (>=64 KiB) in `codegen_c11.py`, release physical pages (`madvise(MADV_DONTNEED)`) or overlay disjoint scopes safely without hurting hot-loop latency | M2 | survey_3 |
| F32 | Complete `docs/syntax.md` Language Reference overhaul | Expand `docs/syntax.md` (~1,100–1,400 lines) with all 32 existing subsystems + all new M2 features, design rationales, precedence/keyword/attribute/builtin tables, EBNF, 0 false syntax, every standalone snippet verified with `--check-only --strict-syntax` | M5 | survey_2 |
| F33 | New dedicated reference docs (`cli.md`, `stdlib.md`, `diagnostics.md`, `memory_and_benchmarks.md`) | Document all 20 CLI subcommands + `zc.toml` + exit codes (`cli.md`), all stdlib modules (`stdlib.md`), all diagnostic codes (`diagnostics.md`), and the full honest TMBB/Léandre Crux Peak-RAM forensic analysis + standalone metric critique + verified before/after ZC memory optimizations (`memory_and_benchmarks.md`) | M5 | survey_2, survey_3 |
| F34 | Sync specialized docs, `README.md`, `compiler_zc/README.md` & `examples/` | Upgrade `docs/bridge.md` (v3, `21+12=33` thms), `docs/cldms.md` (fixed counts `19/19/14`, Waves 2–11, drop `aosoa`), `docs/ultra_memory.md` (fix `@virtual`/`bitpacked`/`q8.4` distinction + v2), `README.md` (Docs Map, accurate counts passing `--check-docs-truth`), `compiler_zc/README.md`, and `examples/` (clean comments + add showcase examples for new features) | M5 | survey_2 |
| F35 | Independent 4-Tier Opaque-Box E2E Suite (`TEST_INFRA.md` / `TEST_READY.md`) | Build requirement-driven 4-tier E2E suite in `tests/e2e_suite/` covering all features F01–F34 across Tiers 1–4 and publish `TEST_READY.md` | E2E Track | project_pattern |
| F36 | Final Milestone: 100% E2E Pass (Tiers 1–4) + Tier 5 Adversarial Hardening | Pass all 4 E2E tiers sequentially + full repo CI matrix, then run Tier 5 inverted Challenger->Worker->Reviewer->Auditor hardening loop until 0 gaps remain | M6 | project_pattern |

## Milestones
| # | Name | Scope | Dependencies | Status |
|---|------|-------|--------------|--------|
| M1 | C11 Runtime, Peak-RAM Optimizations, Shim Primitives & Benchmarks | F15, F23, F27, F28 (csrc half), F29, F30 | none | IN_PROGRESS (`e5fa4cfcf24f5df8bd3797ab59bc5169`) |
| M2 | Compiler Core Soundness Fixes & Modern Language Features | F01–F14 (core), F16–F20, F22 (compiler half), F25, F31 | none | IN_PROGRESS (`e90375eb120b10cf23dc76bbd7b89ae1`) |
| E2E | E2E Testing Track (Opaque-Box Tiers 1–4) | F35 (`TEST_INFRA.md`, `tests/e2e_suite/`, `TEST_READY.md`) | none | IN_PROGRESS (`a8f1081167bf713777329272cdc551d6`) |
| M3 | CLI Driver, Selective Shim Gating, BuildSys, Formatter, Strict-Syntax, Diagnostics & LSP/VS Code | F12 (driver/buildsys), F14 (driver), F21, F22 (`diag_explain.py`), F26, F28 (driver half) | M1, M2 | PLANNED |
| M4 | Everyday Zero-Malloc Standard Library | F24 (`stdlib/std/*.zc` upgrades & new pure-ZC modules) | M1, M2 | PLANNED |
| M5 | Documentation Overhaul, Examples & Peak-RAM Analysis Report | F32, F33, F34 (`docs/*.md`, `README.md`, `compiler_zc/README.md`, `examples/`) | M1, M2, M3, M4 | PLANNED |
| M6 | Final Milestone: E2E Tiers 1–4 Pass + Tier 5 Adversarial Hardening | F36 (Phase 1 sequential Tiers 1–4 + full regression; Phase 2 Tier 5 adversarial loop) | M1, M2, M3, M4, M5, E2E | PLANNED |

## Interface Contracts

### 1. M1 (`csrc/zclang_std_shim.c`) ↔ M3 (`zclang/driver.py`) — Selective Shim Compilation
- **Default behavior (backward-compatible)**: When compiled WITHOUT `-DZC_STD_SELECTIVE`, `csrc/zclang_std_shim.c` compiles ALL subsystems identically to today (so existing `CMakeLists.txt`, direct C tests, and manual `cc` invocations never break).
- **Selective behavior (for `driver.py`)**: When compiled WITH `-DZC_STD_SELECTIVE`, each subsystem is compiled only if its corresponding flag is defined (`-DZC_STD_NEED_IO`, `ZC_STD_NEED_ENV`, `ZC_STD_NEED_FS`, `ZC_STD_NEED_TIME`, `ZC_STD_NEED_NET`, `ZC_STD_NEED_MMAP`, `ZC_STD_NEED_ARENA`, `ZC_STD_NEED_VMEM`, `ZC_STD_NEED_URING`, `ZC_STD_NEED_NVME`, `ZC_STD_NEED_UMA`, `ZC_STD_NEED_DATAPLANE`, `ZC_STD_NEED_GPU`, `ZC_STD_NEED_BRIDGE`, `ZC_STD_NEED_DBSP`, `ZC_STD_NEED_CLDMS`, `ZC_STD_NEED_AI`, `ZC_STD_NEED_ULTRA`, `ZC_STD_NEED_SIM`, `ZC_STD_NEED_ZCRUDP`, `ZC_STD_NEED_QUORUM`, `ZC_STD_NEED_INTERCONNECT`, `ZC_STD_NEED_CPU`, `ZC_STD_NEED_CODEC`, `ZC_STD_NEED_CORE`).
- M1 documents the exact mapping table (`zc_std_<prefix>*` symbol prefix → `ZC_STD_NEED_<SUBSYS>` macro) in a header comment at the top of `csrc/zclang_std_shim.c` AND in M1's `handoff.md` so M3 wires `driver.py` with zero guesswork.
- Core lightweight symbols (`zc_std_print_i64`, `zc_std_print_str`, `zc_std_stdout_write`, `zc_std_stderr_write`, `zc_std_stdin_read`) have `0 B` static `.bss` pools and live under `ZC_STD_NEED_IO`.

### 2. M1 (`csrc/zclang_std_shim.c`) ↔ M4 (`stdlib/std/*.zc`) — Everyday Stdlib C11 Shim ABI
All functions use fixed-width C11 ABI types (`uint8_t`, `int32_t`, `int64_t`, `uint64_t`, `const uint8_t *`, `uint8_t *`), zero `malloc`, `const`-correct read buffers, and return negative POSIX-like error codes on failure (`0` or byte count `>= 0` on success):
- **I/O (`ZC_STD_NEED_IO`)**:
  - `void zc_std_print_i64(const char *label, int64_t val)` (stack-formatted + `fwrite`, no `printf`)
  - `int64_t zc_std_stderr_write(const uint8_t *buf, int64_t len)`
  - `int64_t zc_std_stdin_read(uint8_t *buf, int64_t cap)` (single read/chunk, `0` on EOF, `<0` on error)
  - `int64_t zc_std_stdin_read_line(uint8_t *buf, int64_t cap)` (reads up to `\n` or `cap`, strips optional `\r\n` or preserves per documented contract; returns bytes read, `-2` on buffer full, `0` on immediate EOF)
- **Env (`ZC_STD_NEED_ENV`)**:
  - `int64_t zc_std_env_get(const uint8_t *name, int64_t name_len, uint8_t *out, int64_t out_cap)` (`>=0` bytes copied; `-1` not found; `-2` buffer too small)
  - `int64_t zc_std_cwd(uint8_t *out, int64_t out_cap)` (`>=0` bytes copied; `<0` error)
  - `void zc_std_exit(int32_t code)`
- **Filesystem (`ZC_STD_NEED_FS`)**:
  - `int64_t zc_std_fs_write_file_bytes(const uint8_t *path, int64_t path_len, const uint8_t *data, int64_t data_len)` (supports `data_len == 0` creating/truncating an empty file!)
  - `int64_t zc_std_fs_append_file_bytes(const uint8_t *path, int64_t path_len, const uint8_t *data, int64_t data_len)`
  - `int32_t zc_std_fs_remove(const uint8_t *path, int64_t path_len)`
  - `int32_t zc_std_fs_rename(const uint8_t *old_p, int64_t old_len, const uint8_t *new_p, int64_t new_len)`
  - `int32_t zc_std_fs_mkdir(const uint8_t *path, int64_t path_len)`
  - `int32_t zc_std_fs_exists(const uint8_t *path, int64_t path_len)` (`1` exists, `0` absent, `<0` invalid)
  - `int64_t zc_std_file_open(const uint8_t *path, int64_t path_len, int32_t mode)` (`mode`: `0=read`, `1=write_trunc`, `2=append`, `3=read_write`; returns handle `>=0` or `<0` error; bounded static fd-table slot, 0 malloc)
  - `int64_t zc_std_file_read(int64_t handle, uint8_t *buf, int64_t cap)`
  - `int64_t zc_std_file_write(int64_t handle, const uint8_t *buf, int64_t len)`
  - `int32_t zc_std_file_close(int64_t handle)`
- **Time (`ZC_STD_NEED_TIME`)**:
  - `int32_t zc_std_sleep_ns(int64_t ns)` (handles `EINTR` / Windows `Sleep`)
  - `int64_t zc_std_wall_clock_ns(void)` (Unix epoch nanoseconds)
- **Networking (`ZC_STD_NEED_NET`)**:
  - `int64_t zc_std_udp_bind_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port)`
  - `int64_t zc_std_udp_send_to_ipv4(int64_t sock, uint32_t ipv4_host_order, uint16_t port, const uint8_t *buf, int64_t len)`
  - `int64_t zc_std_udp_recv_from_ipv4(int64_t sock, uint8_t *buf, int64_t cap, uint32_t *out_ipv4, uint16_t *out_port)`
  - `int64_t zc_std_tcp_listen_ipv4(uint32_t ipv4_host_order, uint16_t port, uint16_t *out_port)`
  - `int64_t zc_std_tcp_accept(int64_t listener_handle, int32_t timeout_ms)`
  - `int64_t zc_std_tcp_connect_ipv4(uint32_t ipv4_host_order, uint16_t port)`
  - `int64_t zc_std_tcp_read(int64_t stream_handle, uint8_t *buf, int64_t cap)`
  - `int64_t zc_std_tcp_write(int64_t stream_handle, const uint8_t *buf, int64_t len)`
  - `int32_t zc_std_tcp_close(int64_t handle)`
  *(All socket handles use bounded fixed static tables — 0 malloc, thread-safe, portable Linux/macOS/Windows Winsock2.)*

### 3. M2 (`zclang/` core) ↔ M3 (`zclang/` tooling) & M4 (`stdlib/std/`) — Language & Diagnostic Contracts
- **Diagnostic code split**: `E2008` = monomorphization recursion limit ONLY; `E2016` = `raw {}` block required for raw pointer dereference/arithmetic; `E2050` = static OOB index; `E2051` = `#[memo]`/`#[memo_ring]` validation/purity.
- **Canonical `Type.pretty()`**: `const T[]`, `T[]`, `T[N]`, `T[..]`/`T[..N]`, `?T`, `T ! E`, `*T`, `const *T`, `&T`, `(T1, T2)`, `fn(T1) -> R`.
- **Canonical new language syntax** (must be supported by `formatter.py`, `strict_syntax.py`, `lsp_server.py`, `zc.tmLanguage.json`, and `docs/syntax.md`):
  - `isize`, `usize`, `1isize`, `1usize`
  - `defer stmt` / `defer { ... }`
  - `import "path" as alias` (with `alias.symbol`)
  - `for x in slice_or_arr { ... }`, `for i, x in slice_or_arr { ... }`
  - `a[lo..]`, `a[..hi]`, `a[..]`
  - `(Type)`, `??T`, `enum Name[T] { ... }`, `type Alias[T] = Target`, `impl[T] Box[T] { ... }`
  - `switch` OR-patterns (`p1 | p2 =>`), guards (`p if cond =>`), `.Variant`, `flags` patterns, `const` patterns
  - `if (v := result_expr) { ... }` (unwrapping `T ! E`)
  - `Point { x, y }`, `Point { x: 1, ..prev }`, nested `(a, (b, c)) := expr`
  - `extern "C" { fn snprintf(dst: *u8, n: usize, fmt: cstr, ...) -> i32 }` (optional C variadics)

### 4. M1–M4 ↔ M5 (`docs/`, `README.md`) & CI Truth Gate
- `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth` MUST exit `0`.
- `README.md` MUST maintain exact regex-checked counts matching live `lean4/*.lean`, `csrc/*.h`, Lean-generated headers, `stdlib/std/*.zc`, and `CMakeLists.txt` MSVC targets, plus a compilable hero `zc` snippet and `"not formally verified"` disclosure.
- Every standalone ` ```zc` block in `docs/syntax.md` and `README.md` MUST pass `./bin/zc --check-only --strict-syntax`.

### 5. Implementation Track ↔ E2E Testing Track
- Entry points: `./bin/zc` CLI (`zc <file.zc>`, `zc build`, `zc run`, `zc check`, `zc test`, `zc fmt --check`, `zc verify`, `zc explain`, `zc doctor`, `zc lsp`), exit codes `0`–`7`, `--strict-syntax`, `--diag=ai|json|sarif`, `--sanitize=ubasan|tsan`.
- E2E Track writes exclusively to `tests/e2e_suite/`, `TEST_INFRA.md`, and `TEST_READY.md` (zero edits to implementation code or existing test files).
- Runner command documented in `TEST_READY.md` must support running all tiers (`--tier 1|2|3|4|all`) so M6 Phase 1 can run Tiers 1 → 2 → 3 → 4 sequentially!
