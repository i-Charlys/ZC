# ZC Independent Opaque-Box E2E Test Infrastructure (`TEST_INFRA.md`)

> **Owner**: E2E Testing Track (`sub_orch_e2e_testing_track`, Feature `F35`)  
> **Scope**: Requirement-driven, opaque-box 4-tier E2E verification covering `ORIGINAL_REQUEST.md` and `PROJECT.md § Feature Inventory` (`F01`–`F34`) and `§ Interface Contracts` (§1–§5).  
> **Write Boundary**: Exclusively `TEST_INFRA.md`, `TEST_READY.md`, and `tests/e2e_suite/*`. Zero edits to implementation code, docs, scripts, or existing `tests/test_*.py`.

---

## 1. Design Principles

1. **Requirement-Driven & Opaque-Box**:
   - Every test exercises ZC strictly as an end user via `./bin/zc` (`zc <file.zc>`, `zc build`, `zc run`, `zc check`, `zc test`, `zc fmt --check`, `zc explain`, `zc verify`, `zc audit`, `zc doctor`, `zc lsp`, `--strict-syntax`, `--diag=ai|json|sarif`, `--sanitize=ubasan|tsan`, `--emit-c`, `--emit-lib`, `--print-cc-cmd`), `python3 -B scripts/zc_ci_verify.py`, standard C11 compiler/ELF tools (`gcc`, `size`, `readelf`), and OS process metrics (`wait4` `ru_maxrss`).
   - **Zero internal compiler coupling**: `tests/e2e_suite/` MUST NEVER import `zclang.*` modules or inspect internal AST/IR structures.
2. **Independent Requirement-Area Decomposition**:
   - Organized by user-facing requirement area (`A1`–`A7`) and verification tier (`Tier 1`–`Tier 4`), NOT by implementation milestone (`M1`–`M5`).
3. **Zero Working-Tree Pollution & Deterministic Cleanup**:
   - Every test compiles and runs inside a fresh `tempfile.TemporaryDirectory(prefix="zc_e2e_")` under `/tmp`, cleaned up unconditionally even on failure.
   - All subprocesses inherit `PYTHONDONTWRITEBYTECODE=1` and `ZC_RT_CACHE_DIR=<session_tmp>/rt_cache` (preventing `./bin/zc` from writing `<repo>/.zc-cache/rt/`).
   - **Never run `python3 -m py_compile <repo_file>` in-place**: `py_compile` ignores `-B`/`PYTHONDONTWRITEBYTECODE=1` and writes `<dir>/__pycache__/*.pyc` into the repo working tree. Validate Python syntax via in-memory `ast.parse(...)` + `compile(..., "exec")` or `py_compile.compile(..., cfile=<session_tmp>/out.pyc, doraise=True)`.
   - No hardcoded network ports (always bind ephemeral port `0` with bounded timeouts).
4. **Canonical ZC Syntax Only**:
   - Every valid `.zc` test program uses verified canonical ZC syntax (`:=`, `T[]` mutable slice — never `mut T[]`, `const T[]` read-only slice, `?T`, `T ! E`, `*T`/`const *T`, `switch`, `stop`/`next`, `.`) and passes `--strict-syntax` (`E4002`). Legacy syntax appears ONLY inside explicit Tier 2 negative `E4002` tests.
5. **Honest Contract Enforcement (No Weakening / No Fake Passes)**:
   - Because Implementation Track milestones `M1`–`M5` execute concurrently/sequentially after E2E suite creation, tests targeting not-yet-implemented features are expected to **FAIL** cleanly until those milestones land. Tests MUST NOT be skipped, xfailed, or weakened to obtain artificial passes.

---

## 2. Suite Layout (`tests/e2e_suite/`)

| File | Tier | Purpose / Requirement Areas |
|---|---|---|
| `tests/e2e_suite/__init__.py` | Infra | Package marker & shared constants |
| `tests/e2e_suite/harness.py` | Infra | Opaque-box CLI runner (process-group timeout kill), session temp/cache isolation, `--diag` parsers, end-anchored C `posix_spawn`+`wait4` Peak-RAM probe, ELF `.bss` inspector (`size -B`/`readelf -SW`), `--wrap=malloc` zero-heap trap helper, framed `Content-Length` LSP client, Markdown ` ```zc ` standalone block extractor (incl. `extern "C"` & indented fences), sanitizer probes |
| `tests/e2e_suite/run_e2e.py` | Infra | Canonical CLI entry point (`--tier <1|2|3|4|all> [--verbose] [--filter <substr>]`), deterministic test discovery, per-tier & per-area summary table, exits `0` iff all selected tests pass |
| `tests/e2e_suite/tier1_core_lang.py` | Tier 1 | Feature coverage (happy paths): **A1** Core Types, Generics & Syntax Ergonomics + **A3** Safe Concurrency, Memory & Arithmetic Happy Paths |
| `tests/e2e_suite/tier1_control_modules.py` | Tier 1 | Feature coverage (happy paths): **A2** Control Flow, `defer`, `for x in`, Open Ranges, Modern `switch`, Qualified `import ... as` & Module Isolation |
| `tests/e2e_suite/tier1_cli_stdlib_docs.py` | Tier 1 | Feature coverage (happy paths): **A4** CLI/Tooling/LSP/Diagnostics + **A5** Everyday Zero-Malloc Stdlib + **A6** Peak-RAM/Static `.bss`/Runtime Efficiency + **A7** Documentation Integrity & CI Truth |
| `tests/e2e_suite/tier2_soundness_safety.py` | Tier 2 | Boundary & negative soundness cases: **A1**, **A3**, **A6** (P0 soundness bugs, TSan/UBSan safety, `E3007`, `const *u8`, `const T[N]`, generic arity, closure env overflow, static/runtime arithmetic UB incl. signed overflow, `E1005` recursion guard, 10 TB BSS cap, `E2012`/`E2016`/`E2008`/`E2050`/`E2051`/`E5101`/`E5102`/`E5205`/`E5601`, selective shim `.bss`, `--wrap=malloc` negative self-check, `F30` benchmark memory-metrics/C1 boundary `T2_A6_07`, `F31` large non-`main` `.bss` scope-hygiene boundary `T2_A6_08`) |
| `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py` | Tier 2 | Boundary & negative cases: **A2**, **A4**, **A5**, **A7** (`switch` `const`/`LitPat` overflow, private symbol isolation, `--strict-syntax` on imports, missing `fn main` clean error, section-aware `diag_explain` phantom/legacy scan, formatter `c ? a? : b?`, `strict_syntax` no duplicate spans, 0-byte `fs_write_file`, invalid `\uXXXX` JSON, `FmtBuf`/`str_parse_i64`/env/stdin/net boundaries, `docs/syntax.md` & `README.md` & `docs/ultra_memory.md` zero uncontextualized false claims, code-stripped relative Markdown link audit) |
| `tests/e2e_suite/tier3_combinations.py` | Tier 3 | Pairwise cross-feature combination tests spanning **A1–A7** *(added in Sub-Milestone E2E-2)* |
| `tests/e2e_suite/tier4_scenarios.py` | Tier 4 | ≥10 realistic multi-feature end-user application workloads & full doc/memory audits *(added in Sub-Milestone E2E-2)* |

---

## 3. Harness Architecture & Host-Verified Probes (`harness.py`)

### 3.1 Session Isolation & Subprocess Environment
- Session context (`E2ESession`) creates a single `/tmp/zc_e2e_session_<rand>/` directory containing:
  - `rt_cache/` -> exported as `ZC_RT_CACHE_DIR` so `./bin/zc` caches compiled runtime shim objects without touching `<repo>/.zc-cache/`.
  - `bin/_zc_wait4_probe` -> lazily compiled once per session via `gcc -O2`.
  - `wrap_trap.c` -> zero-malloc ELF linker trap (`__wrap_{malloc,calloc,realloc,free} -> abort()` + unbuffered stdio constructor).
- Every individual test executes inside its own nested `tempfile.TemporaryDirectory(prefix="zc_e2e_")` (`cwd=td`).
- All subprocesses launch with `start_new_session=True` and clean up via `os.killpg(proc.pid, signal.SIGKILL)` on timeout so no orphaned `gcc` or `zc lsp` children ever survive.
- All Python invocations use `[sys.executable, "-B", ...]` with `PYTHONDONTWRITEBYTECODE=1`.

### 3.2 Accurate Per-Child Peak-RAM Probe (`measure_peak_rss_kib`)
- **Why not Python `resource.getrusage` / `os.wait4` directly?** On Linux, Python's `fork()` copies the Python interpreter's own `~11.5 MiB` `hiwater_rss` into every child process, completely masking sub-MiB ZC binaries (`384 KiB` vs `512 KiB`). Moreover, `/usr/bin/time` is absent on this host.
- **Solution**: `harness.py` compiles a minimal 25-line C launcher using `posix_spawn` + `wait4(pid, &status, 0, &ru)` once per session (`~384 KiB` baseline floor, `0 KiB` variance across runs). The `__ZC_WAIT4_RC` / `__ZC_WAIT4_MAXRSS_KIB` trailer parser is strictly anchored to end-of-stderr (`\Z`) so child stderr output cannot spoof probe results.
- **Unwrapped vs. Wrapped Separation (Mandatory)**: Peak RSS MUST be measured strictly on **unwrapped** binaries (`wrap_malloc=False, measure_rss=True`) matching `get_baseline_noio_rss_kib()`, because `wrap_trap.c`'s `setvbuf(stdout, NULL, _IONBF, 0)` constructor alters stdio buffering and masks glibc `printf()`'s `+128 KiB` RSS bloat. `zc_compile_and_run` rejects combining `wrap_malloc=True` with `measure_rss=True`; zero-heap verification runs in a separate `wrap_malloc=True, measure_rss=False` call.
- Peak-RAM assertions use **relative deltas** against a minimal pure-ZC baseline (`zc_noio`, currently `384 KiB` on this host):
  - `F27` (`print_i64` stack-formatted `fwrite`, no `printf`): `rss(zc_print_i64) <= rss(zc_noio) + 32 KiB` (unwrapped baseline with `printf` is `+128 KiB` = `512 KiB`).
  - `F31` (4–5 sequential `256 KiB` non-`main` `.bss`-promoted local arrays): `rss(zc_big) <= rss(zc_noio) + 640 KiB` (proving physical pages are released via `madvise` or overlaid rather than accumulating `>= 1,024 KiB`).

### 3.3 ELF `.bss` & Dynamic Dependency Inspection (`measure_elf_bss_bytes`)
- Primary inspector: `size -B <path>` (works uniformly on ELF executables, `.o`, `.so`, and `.a` archives by summing column 2 across all members).
- Cross-check / fallback: `readelf -SW <path>` summing all `NOBITS` sections whose name is `.bss` or starts with `.bss.` (essential under `-fdata-sections`).
- `F28` threshold: `std/io`-only `--emit-lib` `.a` and `.so` MUST have `total .bss < 65,536 B` (baseline is `8,286,816 B` = `7.90 MiB` due to un-gated `g_zc_uring_pool` + `g_zc_io_ring_pool`).

### 3.4 Sanitizer & Host Toolchain Capabilities
- Host verified: `gcc` 13.3.0 (`ubasan=True`, `tsan=True`), `clang` 18.1.3 (no compiler-rt sanitizer runtime), `rustc`, `cmake`, `ctest`, `size`, `readelf`, `nm`, `python3` 3.12 (stdlib only). `lean`, `zig`, and `ccomp` are NOT installed; E2E tests MUST NOT require them.
- Sanitized builds (`sanitize != "none"`) default to `timeout >= 120.0s` to accommodate cold GCC `-fsanitize=undefined,address` compilation of `zclang_std_shim.c` under parallel load.
- The `F15` no-Lean guard test (`T1_A6_01`) isolates `HOME=<td_path>`, removes `LEAN_BIN`/`LEAN4_BIN`, and strips `lean`/`lean.exe` directories from `PATH` so hosts with `~/.elan` genuinely exercise the no-Lean path.
- **TSan pure-ZC rule**: Pure-ZC `par for` programs compile and run cleanly under `--sanitize=tsan`. Importing `std/io` fails GCC `-Werror=tsan` on monolithic `zclang_std_shim.c` (`atomic_thread_fence`). Therefore, TSan concurrency tests MUST be pure-ZC and verify correctness via exit codes (zero `std/io` import).

### 3.5 Diagnostic & Documentation Verification Helpers
- `--diag=json`, `--diag=ai`, `--diag=sarif`: stderr JSON parsers verifying exact schema keys (`exit_code`, `diagnostics[].code`, `span`/`loc`, SARIF `2.1.0` `runs[].results[].ruleId`) and semantic exit codes `0`–`7` (`assert_diag_code` & `assert_any_diag_code` both enforce `parsed["exit_code"]` parity).
- Fenced ` ```zc ` standalone block classifier (`extract_zc_code_blocks`): preserves `extern "C"` (regular and variadic) as `STANDALONE`, supports indented fences, enforces canonical zero-legacy / zero-phantom lexical hygiene across all non-`bad` blocks, and enforces anti-cheat minimum standalone coverage (`>= 15` passing standalone blocks in `docs/syntax.md`, `>= 1` in `README.md`).
- A7 documentation audits scan BOTH fenced ` ```zc` blocks AND Markdown prose/tables/headings (allowing explicit negative disclaimers), anchor live Lean `#print axioms` theorem counts to exact module names, and strip fenced blocks / inline code spans before validating relative Markdown links (so ZC generic calls like `make_filled[i64](9)` never false-fail while backtick-labeled links remain checked).

---

## 4. Runner CLI Contract (`tests/e2e_suite/run_e2e.py`)

```bash
python3 -B tests/e2e_suite/run_e2e.py --tier <1|2|3|4|all> [--verbose] [--filter <substr>]
```

- `--tier {1,2,3,4,all}` (required or defaults to `all`): selects which tier(s) to execute.
- `--verbose`: prints per-test status, timing, failure reason, and captured diagnostic excerpts.
- `--filter <substr>`: runs only tests whose ID or area contains `<substr>` (case-insensitive).
- **Output**: Deterministic per-tier and per-area summary table (`Tier | Total | Passed | Failed | HarnessErr | Duration`).
- **Exit Code**: `0` iff **every** selected test passed (and at least 1 test matched); `1` if any test failed; `2` on invalid CLI arguments or zero matched tests.

---

## 5. Requirement Area Taxonomy (`A1`–`A7`) & Feature Mapping (`F01`–`F34`)

| Area | Domain | Features Covered | Tier 1 Min | Tier 2 Min |
|---|---|---|---:|---:|
| **A1** | Core Types, Generics & Syntax Ergonomics | F04, F05, F07, F11, F13, F19, F25 | ≥ 5 | ≥ 5 |
| **A2** | Control Flow, Pattern Matching & Modules | F08, F12, F16, F17, F18, F20 | ≥ 5 | ≥ 5 |
| **A3** | Memory Safety, Concurrency & Arithmetic Soundness | F01, F02, F03, F06, F09, F10, F14, F31 | ≥ 5 | ≥ 5 |
| **A4** | CLI Toolchain, Diagnostics, Formatter & BuildSys | F12, F14, F21, F22, F26 | ≥ 5 | ≥ 5 |
| **A5** | Everyday Zero-Malloc Standard Library | F23, F24 | ≥ 5 | ≥ 5 |
| **A6** | Peak-RAM Footprint, Static `.bss` & Runtime Efficiency | F15, F27, F28, F29, F30, F31 | ≥ 5 | ≥ 5 |
| **A7** | Documentation Truth, Syntax Reference & CI Parity | F32, F33, F34 | ≥ 5 | ≥ 5 |

*E2E-1 delivers **109 tests** (`56` Tier 1 + `53` Tier 2) with **100% (`34/34`) `F01`–`F34` coverage in BOTH Tier 1 AND Tier 2** (`>= 6` tests per area `A1`–`A7` in each tier). E2E-2 adds Tier 3 pairwise cross-feature combinations across `A1`–`A7` and Tier 4 (≥10 realistic multi-feature end-user application workloads).*
