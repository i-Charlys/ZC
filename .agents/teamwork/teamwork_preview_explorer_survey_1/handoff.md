# Survey Explorer 1 — ZC Language, Compiler, Runtime & Stdlib Technical Audit

**Executive Summary:** ZC already has a remarkably ambitious compiler and zero-malloc C11 runtime (42 modules in `zclang/`, 108 files in `csrc/`, 64 Lean 4 proofs, 31 `stdlib/std/` modules, LSP, formatter, self-hosted `zc1`), and its 48 Clang C11/native tests plus core syntax/LSP/selfhost suites pass cleanly. However, deep end-to-end auditing exposed **15 verified P0 bugs** — including a live multi-threaded data race with silent corruption in `par for` (TSan `rc=66`), an ASan `stack-use-after-scope` dangling-slice escape through closures, `.rodata` SEGFAULT via const-stripping `as_bytes_ptr`, silently dropped `const` on fixed arrays and `type_args` on generic struct literals, a GCC 13.3 `-Werror=stringop-overflow` build break in `csrc/zc_ai_infer.h`, C11 backend crashes on keyword struct fields/const-div-zero/OOB switch literals, and parser `RecursionError` tracebacks — alongside **high-impact language/stdlib/CLI gaps** (`isize` missing, no `impl[T] Box[T]`, no generic enums, no `defer`, no module namespaces/private-symbol isolation, no `for x in slice` or `a[1..]`/`a[..n]` slicing, no `(Type)` grouping or `??T`, no `zc check`, and a razor-thin everyday stdlib missing `stderr`/`stdin`/`math`/`collections`/TCP/float formatting/0-byte file writes) that currently prevent ZC from feeling like a mature, trustworthy systems language.

---

## 1. Observation

### 1.1 Repository & Codebase Map (`/home/antigravity/i-Charlys/ZC`)

| Directory / File | Contents & Scale | Role |
|---|---|---|
| `zclang/` | 42 Python modules (~4.4 MB total; largest: `codegen_c11.py` 20,804 lines / 1.02 MB, `typecheck.py` 11,577 lines / 527 KB, `parser.py` 4,872 lines / 201 KB, `driver.py` 5,294 lines / 198 KB, `aara_verifier.py` 298 KB, `c_lift.py` 230 KB, `bridge.py` 207 KB, `contract_verifier.py` 179 KB, `monomorphize.py` 4,146 lines / 177 KB, `qtt_regions.py` 3,757 lines / 167 KB, `lsp_server.py` 3,367 lines / 133 KB, `comptime.py` 2,352 lines / 94 KB, `buildsys.py` 2,547 lines / 93 KB, `formatter.py` 1,181 lines, `strict_syntax.py` 986 lines, `errors.py` 948 lines, `lexer.py` 985 lines, `ast.py` 1,315 lines, `typesys.py` 1,940 lines) | Single canonical Stage-0 compiler, verifier, formatter, LSP, project build system, bridge, C-lifter |
| `bin/` | `bin/zc`, `bin/zclang` (`100755`) | Thin Python CLI entrypoints invoking `zclang.driver.main` |
| `csrc/` | 108 files: 59 `zc_*.h` / `zcrudp_*.h` headers (incl. 3 Lean-generated SHA-256 parity headers `zc_farkas_cert_gen.h`, `zc_magic_div_gen.h`, `zc_zerocopy_validator_gen.h`), `zclang_rt.h` (271 KB), `zclang_std_shim.c` (137 KB), `zclang_std_shim_inline.h`, `zclang_ffi_helpers.c`, 47 `test_*.c` | Zero-malloc C11 runtime headers, stdlib C shim, and C11 test suite |
| `stdlib/std/` | 31 `.zc` modules (53 `.zc` files repo-wide) | Standard library (22+ hardware/AI/algebra/research modules; 9 general-purpose modules: `io`, `env`, `fs`, `time`, `net`, `fmt`, `string`, `json`, `sort`) |
| `compiler_zc/` | `zc1.zc` (222 KB), `README.md` | Self-hosted Stage-1 native incremental compiler (3-stage SHA-256 bootstrap via `zc --selfhost` / `zc selfhost`) |
| `native_zc/` | `zc_native.c` (6,802 lines / 271 KB), `test_zc_native.c` | Standalone C11 bootstrap compiler (`zc-native` CMake target) |
| `examples/` | 12 `.zc` showcase files (`01`..`12`) + `procedural_64kb_demo.c` | Language & runtime showcase examples |
| `projects/` | `zcrudp_node/`, `math_cert_hunter/`, `zc_stream_unify/` (each with `zc.toml`) | Multi-file `zc.toml` projects |
| `tests/` | 66 `test_*.py` suites + `c_lift_corpus/` | Compiler, soundness, selfhost, bridge, lifter, and subsystem test suites |
| `python/` | 25 `.py` files (`test_zclang_e2e.py` 376 KB, `test_zc_lsp_and_fmt.py` 127 KB, `test_zc_install_and_doctor.py`, C11/Lean exact verification suites, `bench_zclang_vs_c11.py`) | E2E compiler tests, LSP/fmt/install tests, Lean/C11 parity checkers |
| `benchmarks/` | `zc_vs_c_vs_rust.py` (103 KB) | Head-to-head ZC vs C vs Rust benchmark suite |
| `lean4/` | 64 standalone Pure Lean 4.36.0 Core proof modules (`Zc*.lean`, `Zcrudp*.lean`) | Formal runtime/compiler proofs & C header generators |
| `docs/` | `syntax.md` (452 lines), `bridge.md`, `cldms.md`, `ultra_memory.md` | Documentation |
| `editors/vscode-zc/` | `extension.js`, `package.json`, `language-configuration.json`, `syntaxes/zc.tmLanguage.json` | VS Code extension + TextMate grammar |
| `scripts/` | `zc_ci_verify.py` (892 lines), `install.sh`, `install.ps1`, `package_zc.py` | CI gatekeeper, installer, zipapp packager |
| `CMakeLists.txt` & `.github/workflows/zc_ci.yml` | 48 C11/native CTest targets + `test_zclang_e2e`; 5 CI jobs (Linux GCC, Linux Clang, Windows MSVC+MinGW, macOS Clang, Lean 4.36.0) | Build & multi-OS CI definition |

### 1.2 Recent Git Evolution (`git log -n 15 --oneline`)

Key recent milestones:
- `0433c8f` — portable `strcmp` for macOS `size_t`/`uint64_t` ABI parity
- `52100fe` — repo filename cleanup (`zc_*`, `Zc*`, `docs/syntax.md`)
- `fb94c05` — unified string literals (`"..."` -> `const u8[]`, `c"..."` -> `cstr`)
- `b08d303` / `fa57958` — `docs/syntax.md` rewrite/tightening
- `6de7b95` — `W2002` unused local variable warning
- `ebd08fe` — zero-overhead main startup, branchless SoA if-conv, non-trapping IEEE-754
- `0bf28a6` — self-hosted `compiler_zc/zc1.zc` v1.0 3-stage SHA-256 bootstrap

### 1.3 Verified Baseline Health (Host: Linux x86_64, Python 3.12.16, GCC 13.3.0, Clang 18.1.3, CMake 3.28.3, Rustc 1.100.0; `zig`/`ccomp`/`lean` not installed)

| Check / Canonical Command | Result | Exact Observed Output / Details |
|---|---|---|
| `git status --short` | CLEAN | Only `?? .agents/teamwork/` before & after audit |
| `python3 -B bin/zc fmt --check stdlib examples projects compiler_zc` | **PASS** (exit 0) | 0 formatting drift across all repo `.zc` files |
| Strict-syntax scan (`find_legacy_syntax` across all 53 repo `.zc` files) | **PASS** | `Total .zc files: 53`, `Files with strict-syntax findings: 0` |
| `compile_source(..., check_only=True, strict_syntax=True)` on all 12 `examples/*.zc` | **PASS** (12/12) | 0 errors, 0 warnings |
| `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth` | **PASS** | 0 heap calls in 62 C files; README counts verified (`lean4=64, csrc_h=59, gen_h=3, stdlib=31`) |
| `cmake -S . -B <scratch>/build-gcc -DCMAKE_C_COMPILER=gcc && cmake --build ...` | **FAIL** (exit 2) | **`csrc/zc_ai_infer.h:314:17: error: writing 1 byte into a region of size 0 [-Werror=stringop-overflow=]`** in `test_ai_infer` (`zc_ai_u4_quantize_group_n` inlined into `zc_ai_u4_quantize_matrix.part.0`) |
| `ctest --test-dir <scratch>/build-gcc -E '(test_ai_infer\|test_zclang_e2e)'` | **PASS** (47/47) | All 47 other GCC C11/native targets pass |
| `cmake -S . -B <scratch>/build-clang -DCMAKE_C_COMPILER=clang && cmake --build ... && ctest -E test_zclang_e2e` | **PASS** (48/48) | 100% pass (95.04s), including `test_ai_infer` and `test_zc_native` |
| `python3 -B python/test_zc_lsp_and_fmt.py` | **PASS** | `ALL ZC LSP & FORMATTER TESTS PASSED` |
| `python3 -B python/test_zc_install_and_doctor.py` | **PASS** | `ALL SEUIL #1 INSTALL & DOCTOR TESTS PASSED!` |
| `python3 -B scripts/zc_ci_verify.py --wrap-malloc-test --cc gcc` | **FAIL** (exit 1) | 17/18 passed; failed on `test_supercore`: **`csrc/test_supercore.c:231: Ghost sparse issued 0 prefetches`** (pthread scheduling race) |
| `python3 -B tests/test_compiler_core.py` | **FAIL** (crash) | 6/7 passed; crashed at `tests/test_compiler_core.py:735` with `FileNotFoundError: [Errno 2] No such file or directory: 'lean'` |
| `tests/test_{v1_syntax,ergonomics_v1,soundness_fixes,audit_regressions,unified_string_literals,unused_var_warning,zc1_v1_bootstrap}.py` | **PASS** (7/7) | All passed cleanly (incl. 3-stage SHA-256 selfhost bootstrap) |
| `zc init` -> `zc build` -> `zc test` -> `zc fmt --check` (in scratch dir) | **PASS** (4/4) | All exit 0 |

### 1.4 Direct Code & Reproduction Observations of Bugs and Gaps

1. **P0 Multi-threaded `par for` data race & silent memory corruption (`zclang/codegen_c11.py:886-895, 17210, 18068, 18221, 18538`)**:
   - `_can_use_static_storage()` returns `self._parallel_depth == 1` assuming only `parallel(left, right)` single-invocation branches reach depth 1.
   - However, `par for` / `par reduce` workers ALSO set `self._parallel_depth = saved_par_depth + 1` (depth 1 at top level).
   - Emitted C11 inside the multi-threaded `zc_par_for_fn_1` loop body contains:
     ```c
     static _Alignas(128) Zc_ARR_P_u8_65536 zv_tmp;
     memset(zv_tmp.data, 0, (size_t)65536u * sizeof(uint8_t));
     ```
   - Reproduced with `par(cpu, threads = 4) for i in 0..4096`: **silent data corruption under `-O2` (`rc=1`)** and **ThreadSanitizer failure (`rc=66`, `WARNING: ThreadSanitizer: data race ... in zc_par_for_fn_1`)**.

2. **P0 Memory-safety escape bug: dangling slice via closure return (`zclang/qtt_regions.py:2745-2750, 2826-2835`)**:
   - Repro:
     ```zc
     fn make(s: const i64[]) -> fn(i64) -> i64 { |x: i64| -> i64 { x + s[0] } }
     fn bad() -> fn(i64) -> i64 { a := [42, 0]; make(a[0..2]) }
     fn main() -> i32 { f := bad(); i32(f(0)) }
     ```
   - Compiles with 0 errors/warnings; under `--sanitize=ubasan`, crashes with **`AddressSanitizer: stack-use-after-scope` (READ of size 8 in `zc_clo_tramp_1`)**.
   - Root cause: `s` has `borrow_scope_depth == 0`, so returning a closure capturing `s` is not flagged by `E3006`/`E3007`, and `contains_slice_type(FnTy)` is `False`, so `bad()` does not propagate `a`'s stack lifetime through `make(a[0..2])`.

3. **P0 Const-safety violation in `as_bytes_ptr` (`zclang/typecheck.py:6388-6391`)**:
   - `as_bytes_ptr` returns mutable `PtrTy(U8_TY)` (`*u8`) unconditionally, even for `const u8[]` (e.g. `.rodata` string literals).
   - Repro: `fn f(s: const u8[]) { raw { p := as_bytes_ptr(s); raw_write(p, 1u8) } }; fn main() -> i32 { f("hi"); 0i32 }` compiles cleanly and **SEGFAULTS (`AddressSanitizer:DEADLYSIGNAL`)** writing into `.rodata`. Also allows passing `const u8[]` to `extern "C"` mutable `*u8` params (`std/io.zc:5,13`, `std/net.zc:10,41`).

4. **P0 `const` silently discarded on fixed arrays & breaks `const Generic[T][]` (`zclang/parser.py:2047-2088`)**:
   - `x: const u8[4] := [0u8; 4]; x[0] = 1u8` **passes typecheck and mutates `x`** because `parser.py:2084-2087` constructs `FixedArrayType` and resets `is_const = False` without recording constness (likewise for `VarArrayType` and scalar `const i64` parameter types).
   - `fn f(xs: const Box[i64][]) -> i64` fails with `E1005: expected positive integer or const identifier in T[N]` because `parser.py:2060` guards generic bracket parsing with `and not is_const`.

5. **P0 `comptime.py` drops `StructLitExpr.type_args` (`zclang/comptime.py:1995-2000`)**:
   - `_ComptimeLowerer._lower_expr` reconstructs `StructLitExpr(name=..., fields=..., span=...)` **omitting `type_args=expr.type_args`**.
   - Consequence 1: `struct FixedBuf[T, const N: usize] { len: i64 }; FixedBuf[u8, 64] { len: 10 }` fails with `E2001: cannot infer type parameter T for struct FixedBuf; specify FixedBuf[...]` even though the user explicitly specified it.
   - Consequence 2: `Box[i32, i32] { v: 1i32 }` (wrong generic arity on 1-param `struct Box[T]`) silently compiles because `type_args` was erased to `()` before `monomorphize.py:2542` checked arity.

6. **P0 Closure codegen & size-check bugs (`zclang/codegen_c11.py:16793-16802, 16943-16970`)**:
   - Capturing a `&T` parameter (`fn f(r: &i64) -> i64 { g := |x: i64| -> i64 { x + r }; g(1) }`) emits invalid C11 (`assignment to int64_t from int64_t *` -> GCC `E6003`).
   - Capturing a local named after a C11 keyword (`default := 40; |x: i64| -> i64 { x + default }`) emits `int64_t default;` in `ZcCloEnv_1` -> GCC `E6003`.
   - Capturing > 64 B (`a := [1..10]; |x: i64| -> i64 { x + a[0] + a[9] }`) compiles with 0 errors and **aborts at runtime (`SIGABRT`, `rc=-6`)**: `zclang runtime trap: closure env size (0, 0)`.

7. **P0 Unescaped C11 keywords in struct fields (`zclang/codegen_c11.py:201-202, 3876`)**:
   - `_mangle_ident` only replaces non-alnum chars; local vars get `zv_` prefix and functions `zc_fn_`, but struct fields (`codegen_c11.py:3876`) emit bare names.
   - `struct S { default: i32, register: i32 }` passes ZC frontend and crashes GCC with `E6003`.

8. **P0 `switch` semantic & parser bugs (`zclang/typecheck.py:8049-8094, 8104-8123`, `zclang/parser.py:3340-3346`)**:
   - **Const shadowing footgun**: `const MAGIC: i64 := 42; switch x { MAGIC => 1i32, _ => 2i32 }` does NOT resolve `MAGIC` in `self.consts`; it silently binds a catch-all pattern variable `MAGIC` matching every value of `x` (returning `1` for `x=7`) and emits `W2001` on `_`.
   - **Missing literal range check on `LitPat`**: `switch x_u8 { 999 => 1i32, _ => 0i32 }` and `switch x_i8 { 200 => 1i32, _ => 0i32 }` pass typecheck (`typecheck.py:8104-8123` never calls `_check_int_lit_range`, unlike `RangePat` at lines 8135-8136) and crash GCC with `E6003`.
   - **Copy-paste parser bug**: `parser.py:3340-3346` inside `_parse_pattern` parses `foo: { 1 }` as a labeled `Block` (`Expr`, not `Pattern`), leaking internal error `E2002: unsupported pattern Block`.

9. **P0 Arithmetic UB & swallowed `comptime` const errors (`zclang/comptime.py:2312-2322`, `zclang/codegen_c11.py:12722-12747`)**:
   - `const X := 1 / 0`, `const X := 1 << 9999999`, `const X := 1 << -5` throw `ZcError` inside `comptime.py:2315`, which is **caught and silently swallowed** at line 2318 (`except ZcError: pass`), falling through to C11 and crashing GCC with `E6003`.
   - Expression-level `10 / 0` and `1u32 << 32u32` pass typecheck and crash GCC (`E6003`).
   - Runtime `a / 0`, `INT64_MIN / -1`, `u32 << 33`, and signed `i64` overflow emit raw unguarded C11 operators (`codegen_c11.py:12722-12747`), all triggering **UBSan runtime errors (`rc=1`)** in 100% safe ZC code.

10. **P0 Parser `RecursionError` crash (`zclang/parser.py:300, 2457`)**:
    - 400 nested parens or 300 nested blocks crash `compile_source` with unhandled Python `RecursionError` traceback instead of a structured `ZcError`.

11. **P0 Documented `isize` primitive completely missing (`docs/syntax.md:38`, `zclang/parser.py:193, 2184, 4471`, `zclang/typecheck.py:236`)**:
    - `x: isize := 1` fails with `E2001: unknown type isize` despite `docs/syntax.md:38` documenting `usize, isize -> size_t, ptrdiff_t` and `bridge.py`/`driver.py:4172` supporting `isize`.
    - `1usize` / `1isize` fail lexing (`E1003`, `lexer.py:209-223`). `usize` aliases `u64` (`uint64_t`) instead of `size_t` (which differs from `uint64_t` on macOS/LP64 C headers, as seen in commit `0433c8f`).

12. **P0 Module isolation & `--strict-syntax` import bypass (`zclang/comptime.py:2126-2343`, `zclang/driver.py:2178-2192`, `zclang/buildsys.py:1177-1192`, `zclang/typecheck.py:1390-1430`)**:
    - All imported modules are flattened into one global namespace; two modules `a.zc` and `b.zc` defining **private** (`not is_pub`) `fn helper()` collide with `E2004: duplicate function definition 'helper'`.
    - `_run_strict_syntax_check` only runs on the root file; imported `.zc` files containing legacy `let` / `match` / `Slice<T>` silently pass `--strict-syntax`.

13. **P0 `impl` blocks broken on generic structs (`zclang/parser.py:1752-1789`, `zclang/monomorphize.py:2045-2055`)**:
    - `impl[T] Box[T] { ... }` fails parse (`E1005: expected { to open impl block`); `impl[T] Box { ... }` fails `E2001: cannot define impl block for unknown type Box` because `monomorphize.py:2049` checks `self.structs`, not `self.generic_structs`.

14. **P0 Unbounded static array allocation crash + missing `main` UX (`zclang/codegen_c11.py`, `zclang/driver.py`)**:
    - `a := [0u8; 9999999999999]` compiles with AARA reporting `hwm_const=0 B`, emits a 10 TB `static _Alignas(128)` BSS struct + `memset`, and immediately **SIGSEGVs (`rc=-11`)**.
    - Compiling an empty `.zc` file without `--emit-lib` fails in GNU `ld` (`E6003: undefined reference to main`) instead of a clean frontend diagnostic.

15. **P0 GCC 13.3 CMake build break (`csrc/zc_ai_infer.h:314`) & flaky `--wrap-malloc-test` (`csrc/test_supercore.c:231`)**:
    - Verified directly in Section 1.3 above.

16. **Additional Verified P1/P2 Compiler, Formatter, CLI, LSP & Stdlib Observations**:
    - **Type grammar holes (`parser.py:1998, 2149-2173`)**: `??i32` fails `E1005` (`QUESTION_QUESTION` token not split into two `?`); `(Type)` grouping fails `E1005: tuple type requires at least two element types`, making `?(i32 ! i32)`, `(?i32)[4]`, `(i32 ! i32) ! i32`, `(const u8[])[]` impossible to write.
    - **`while true` non-termination (`typecheck.py:3302`)**: `fn f(x: i32) -> i32 { while true { if x > 0i32 { return 1i32 } else { return 2i32 } } }` fails with `E2001: block returns unit, expected i32`.
    - **Diagnostic hygiene & code collisions**:
      - `typesys.py:143-216` (`Type.pretty()`) and 36+ error lines across `typecheck.py` (33), `qtt_regions.py` (1), `storage_coloring.py` (1), `typesys.py` (1) print **legacy** syntax (`Slice<T>`, `MutSlice<T>`, `Option<T>`, `Result<T, E>`, `VarArray<T>`, `ptr<T>`, `declare with mut`, `match`, `Color::G`).
      - `E2008` is used for **two unrelated errors**: monomorphization recursion limit (`monomorphize.py:4053` + `diag_explain.py:207`) AND `raw {}` gating (`typecheck.py:4944, 6909`).
      - 9 emitted codes are missing from `zc explain`: `E2050`, `E2051` (`typecheck.py:2479, 5157`) and LSP fallback codes `E1998`, `E1999`, `E2998`, `E2999`, `E3999`, `E4999`, `E5999` (`lsp_server.py:509-630`).
      - `diag_explain.py:247` still shows legacy `mut a: i64[]` and `<T>` in examples.
    - **`strict_syntax.py` issues (`strict_syntax.py:275, 620, 650, 681, 706, 734`)**: emits duplicate/overlapping `E4002` diagnostics on nested legacy types (`Option<Slice<u8>>` produces 5 findings instead of 2 because `i += 1` instead of `i = close_idx + 1`); line 275 still exempts legacy `let (a, b) = ...` claiming `(a, b) :=` doesn't exist, even though flat `(a, b) :=` already works (nested `(a, (b, c)) :=` does not).
    - **`formatter.py` bugs (`formatter.py:617-642, 1018-1084`)**: `Ok(c ? a? : b?)` is misformatted as `Ok(c ? a ? : b?)`; multiline `requires(...)`/`ensures(...)`/`invariant(...)`/`decreases(...)` clauses are un-indented to column 0.
    - **`buildsys.py` & CLI drift (`buildsys.py:404, 1194-1238, 1815, 1822, 2293`, `driver.py:5016-5085`)**:
      - No `zc check` subcommand (neither single-file nor project mode).
      - `_inject_test_harness_main` (`buildsys.py:1815,1822`) injects legacy `let _zc_rc: ... = ...;`.
      - `_VALID_SIMDS` (`buildsys.py:404,2293`) omits `"avx512"` (supported in `driver.py:2831`).
      - `zc build`/`run`/`test` omit `--diag=ai|json|sarif`, `--contracts`, `--ram-budget`, `--tiny`, `--no-fusion`.
      - Version string mismatch: `driver.py:223` (`ZC_VERSION = "4.5.0"`) vs `docs/syntax.md:1` (`v1.0`) vs `lsp_server.py:3188` (`1.0.0`).
    - **Lexer / parser ergonomics & inconsistencies (`lexer.py:147-206, 660-700`, `parser.py`)**:
      - `\'` escape rejected in `"..."` (`E1004`), accepted in `b"..."` (`lexer.py:760`).
      - Inconsistent keyword set: `i32`/`i64`/`u64` are keywords, while `u8`/`u16`/`u32`/`f32`/`f64` are `IDENT` and can be used as local variable names (`u32 := 5i32`).
      - Missing everyday language features: `defer`, module namespaces (`import "std/fs" as fs`), `for x in slice` / `for i, x in slice`, slice range shorthands (`a[1..]`, `a[..3]`, `a[..]`), generic `enum Name[T]`, `type` aliases, struct literal shorthand (`P { x, y }`) & update (`P { x: 1, ..old }`), `switch` OR-patterns (`1 | 2`), guards (`n if n > 0`), `flags` matching, `.Variant` shorthand, nested tuple destructuring, `if (v := res)` for `T ! E`, C variadics in `extern "C"`, and slice/struct `==`.
    - **LSP & VS Code (`lsp_server.py:516-522, 3166-3191`, `editors/vscode-zc/syntaxes/zc.tmLanguage.json`)**:
      - `analyze_document` never loads `zc.toml` (`include_dirs`, `defines`, `strict_syntax`).
      - LSP lacks `documentSymbol` (outline), `references`, `rename`, `signatureHelp`, `semanticTokens`.
      - VS Code TextMate grammar misses `b"..."`/`c"..."` prefixes, `isize`, `par`/`reduce`/`flags`/`contract`/`uninit`/`linear`/`table`/`state`/`incremental`/`view`/`phase`/`reads`/`writes`/`transitions`/`requires`/`ensures`/`invariant`/`decreases`.
    - **Stdlib imbalance (`stdlib/std/*.zc`, `csrc/zclang_std_shim.c`)**:
      - `std/io.zc` (27 lines): no `stderr_write`/`eprint`/`eprintln`, no `stdin_read`/`stdin_read_line`, no `print`/`println` for `const u8[]`/ints/floats.
      - `std/env.zc` (20 lines): no `env_get`, no `cwd`, no `exit`.
      - `std/fs.zc` (77 lines): mmap-only — rejects 0-byte `fs_write_file` (`data.len <= 0`), no `remove`/`rename`/`mkdir`/`read_dir`/`append`/streaming `File`; manually repeats `mmap_close(mf)` across error paths due to missing `defer`.
      - `std/fmt.zc` (152 lines): hardcoded 4096 B `FmtBuf`, no float formatting (`f32`/`f64`).
      - `std/string.zc` (198 lines): no `str_find` (substring), `str_cmp`, `str_parse_u64`/`f64`/`hex`, case conversion, or split cursor.
      - `std/time.zc` (27 lines): no `sleep_ms`/`sleep_ns`, no wall-clock epoch time.
      - `std/net.zc` (103 lines): loopback UDP only (no arbitrary IPv4/IPv6 UDP, no TCP).
      - `std/json.zc:114-118`: `\uXXXX` does not validate hex digits.
      - Completely missing everyday modules: `std/math`, `std/mem`, `std/collections` (zero-malloc generic `RingBuf`, `FixedMap`, `BitSet`, `Heap`), `std/path`, `std/rand`, `std/hash`, `std/testing` (`assert_eq`/`assert_true` with file:line reporting).

---

## 2. Logic Chain

1. **Safety & correctness come first (P0 blockers)**: A systems language whose core value proposition is zero-malloc memory/concurrency safety cannot ship with (a) a real multi-threaded data race & silent corruption in `par for` (Obs 1.4.1), (b) an ASan stack-use-after-scope through closure-captured slices (Obs 1.4.2), (c) const-stripping `as_bytes_ptr` segfaulting `.rodata` (Obs 1.4.3), (d) silently mutable `const u8[N]` arrays (Obs 1.4.4), (e) silent erasure of `StructLitExpr.type_args` (Obs 1.4.5), or (f) GCC 13.3 `-Werror` build failure on its own runtime header (Obs 1.3). Fixing these closes every observed unsoundness and C11 backend failure (`E6003`) while preserving 100% of `GEMINI.md`'s zero-borrow-checker, zero-malloc, hardware-first invariants.
2. **Coherence & completeness of the core language (P1)**: Once the compiler is sound, what makes ZC feel "unfinished" vs Rust/Zig/Odin is a tight cluster of core gaps directly evidenced in Obs 1.4.11–1.4.16:
   - Missing `isize` despite being in `docs/syntax.md`; broken `impl[T] Box[T]`; no generic `enum`; no `(Type)` grouping or `??T`.
   - Flat textual imports causing private-symbol collisions (`E2004`) and forcing C-style manual prefixes (`str_*`, `fmt_*`, `fs_*`, `mmap_*`) across the entire stdlib instead of real module scoping & qualified imports.
   - Missing `defer` forcing manual duplicated cleanup (`mmap_close` x3 in `std/fs.zc`).
   - Missing everyday ergonomics (`for x in slice`, `a[1..]`/`a[..n]`/`a[..]`, `while true` divergence, `switch` const patterns + OR-patterns + guards, struct literal shorthand, `type` aliases, `zc check`).
   - Diagnostics leaking legacy syntax (`Slice<T>`, `declare with mut`, `match`, `::`) even on 100% canonical ZC code, plus `E2008` code collision and missing `zc explain` entries.
3. **Everyday stdlib parity without sacrificing zero-malloc (P1)**: ZC has world-class specialized hardware/research stdlib modules (`nvme`, `uma`, `io_uring`, `vmem`, `dbsp`, `sort`, `json`), yet writing a normal CLI tool, HTTP/TCP server, test suite, or numeric program hits immediate walls (`std/io` has no `stderr`/`stdin`/`println`; `std/fmt` can't format floats; `std/fs` can't write empty files or delete/rename/mkdir; `std/env` can't read env vars; `std/net` only talks to loopback UDP; there is no `std/math`, `std/mem`, `std/collections`, or `std/testing`). All of these can be built cleanly on top of ZC's zero-malloc caller-buffer / fixed-capacity / arena discipline.
4. **Tooling polish (P2)**: Fixing `formatter.py` (`c ? a? : b?`, contract indent), `strict_syntax.py` (overlapping spans, `let (a, b)` exemption), `buildsys.py` (harness `let`, `avx512`, `--diag`), `lsp_server.py` (`zc.toml` awareness + `documentSymbol`/`references`/`rename`/`signatureHelp`), VS Code grammar, and `test_compiler_core.py` Lean-absence guard brings the whole developer experience up to first-class standards.

---

## 3. Caveats

- **Full `python/test_zclang_e2e.py` (376 KB) and all 66 `tests/test_*.py` suites were not run to completion** due to survey time budget; we ran all 48 C11/native Clang tests, 47 GCC tests + observed `test_ai_infer` GCC 13.3 failure, `test_zc_lsp_and_fmt.py`, `test_zc_install_and_doctor.py`, `--zero-malloc-audit`, `--check-docs-truth`, `--wrap-malloc-test`, and 8 core `tests/test_*.py` suites (catching `test_compiler_core.py`'s unguarded `lean` call).
- **Lean 4.36.0 (`--lean-strict`), Zig (`--cc zig`), and CompCert (`--backend compcert`)** are not installed on this VM, so those external backends were audited statically rather than executed live.
- **Documentation history comparison** (`docs/syntax.md` vs prior git commits) and **TMBB RAM peak comparison** are Pillar 2 and Pillar 3 (owned by Survey Explorers 2 & 3) and were intentionally left out of scope here.
- **Changing `Type.pretty()` or diagnostic wording** (e.g. `Slice<T>` -> `const T[]`, `match` -> `switch`) will require updating existing tests in `python/test_zclang_e2e.py` and `tests/` that assert legacy error substrings — plan for a coordinated test update when modernizing diagnostics.

---

## 4. Conclusion — Prioritized Feature & Bug Inventory

### P0 — Critical Bugs (Soundness, Data Races, Crashes, Silent Miscompilation, Build Breaks)

| ID | Module Boundary | Exact Location | Issue & Reproduction Evidence | Dependencies |
|---|---|---|---|---|
| **P0-01** | `zclang/codegen_c11.py` | `codegen_c11.py:886-895`, `17210`, `18068`, `18221`, `18538` | **Multi-threaded data race & silent corruption in `par for`/`par reduce`**: `_can_use_static_storage()` returns `True` for `_parallel_depth == 1`, emitting shared `static _Alignas(128)` for >=4 KiB local arrays inside concurrent worker loops. Confirmed `-O2` corruption (`rc=1`) & TSan `rc=66`. Fix: track `_in_parallel_worker_loop: bool` (or only allow static storage in distinct `parallel(l, r)` branches, never inside `par for`/`par reduce`). | None |
| **P0-02** | `zclang/qtt_regions.py` | `qtt_regions.py:2745-2750`, `2826-2835` | **ASan `stack-use-after-scope` via closure capturing borrowed slice**: `fn make(s: const i64[]) -> fn(i64) -> i64 { \|x\| x + s[0] }` escapes caller's stack array because `contains_slice_type(FnTy)` is `False` and closure return does not reject borrowed-slice captures (`E3007`). Fix: forbid returning/storing closures that capture borrowed `SliceTy`, or taint `FnTy` with non-escaping borrow depth. | None |
| **P0-03** | `zclang/typecheck.py` | `typecheck.py:6388-6391` | **`as_bytes_ptr` strips `const` -> `.rodata` SEGFAULT**: returns mutable `PtrTy(U8_TY)` instead of `PtrTy(U8_TY, is_const=True)` for `const u8[]` (confirmed ASan `DEADLYSIGNAL` via `raw_write`). Fix: return `PtrTy(U8_TY, is_const=True)` for `as_bytes_ptr` (updating `stdlib/std/io.zc:5` & `net.zc:10,12` extern decls to `const *u8`). | Update `std/io.zc`, `std/net.zc` extern sigs |
| **P0-04** | `zclang/parser.py`, `zclang/typecheck.py` | `parser.py:2047-2088`, `1883-1958` | **`const` silently discarded on fixed arrays & breaks `const Generic[T][]`**: `x: const u8[4] := ...; x[0] = 1u8` compiles & mutates; `const Box[i64][]` fails `E1005` (`parser.py:2060` checks `and not is_const`). Fix: preserve `is_const` on `FixedArrayType`/binding immutability and parse `NamedType` bracket args before consuming `const` on outer `[]`. | None |
| **P0-05** | `zclang/comptime.py` | `comptime.py:1995-2000` | **`_ComptimeLowerer` drops `StructLitExpr.type_args`**: breaks explicit generic struct literals (`FixedBuf[u8, 64] { len: 10 }` -> `E2001`) AND silently bypasses wrong-arity checks (`Box[i32, i32] { v: 1i32 }` compiles!). Fix: preserve `type_args=expr.type_args` (and recursively lower any `TypeExpr` dims). | None |
| **P0-06** | `zclang/codegen_c11.py`, `zclang/typecheck.py` | `codegen_c11.py:16793-16802`, `16943-16970` | **Closure capture codegen crashes & runtime abort**: (a) capturing `&T` emits `int64_t = int64_t *` (`E6003`); (b) capturing C11-keyword local (`default`) emits `int64_t default;` (`E6003`); (c) capturing >64 B (`i64[10]`) compiles cleanly then `SIGABRT`s (`closure env size (0, 0)`). Fix: deref `&T` on value capture (or forbid with clear error), prefix env fields `zf_`, and statically enforce `env_size <= ZC_CLOSURE_ENV_MAX` at compile time. | Coordinate field prefix with P0-07 |
| **P0-07** | `zclang/codegen_c11.py` | `codegen_c11.py:201-202`, `3876` (and field accesses) | **C11 keyword struct fields crash backend (`E6003`)**: `struct S { default: i32, register: i32 }` emits raw C keywords. Fix: escape C11 reserved keywords in `_mangle_ident` (for non-`extern` structs/fields/closure envs) or prefix non-extern fields `zf_`. | None |
| **P0-08** | `zclang/typecheck.py`, `zclang/parser.py` | `typecheck.py:8049-8094`, `8104-8123`; `parser.py:3340-3346` | **`switch` semantic & parser bugs**: (a) `const MAGIC` in `switch x { MAGIC => ... }` silently shadows as catch-all variable instead of matching constant value; (b) `LitPat` misses `_check_int_lit_range` (`switch x_u8 { 999 => ... }` -> GCC `E6003`); (c) `_parse_pattern` copy-paste parses `foo: { 1 }` as `Block` AST node. | None |
| **P0-09** | `zclang/comptime.py`, `zclang/typecheck.py`, `zclang/codegen_c11.py` | `comptime.py:2312-2322`; `codegen_c11.py:12722-12747` | **Swallowed const errors & runtime arithmetic C11 UB**: (a) `comptime.py:2318` swallows `ZcError` on `const X := 1 / 0`, `1 << 9999999`, `1 << -5` -> GCC `E6003`; (b) constant `10 / 0`, `1u32 << 32u32` not rejected in `typecheck`; (c) runtime `/ 0`, `INT64_MIN / -1`, OOB shifts, and signed overflow emit raw C11 UB (UBSan fails). Fix: surface const eval errors, check static `/ 0` and shift bounds, and emit safe checked/defined runtime helpers (elided by Farkas when statically proven safe!). | Farkas BCE/contract integration for 0-overhead elision |
| **P0-10** | `zclang/parser.py` | `parser.py:242`, `300`, `2457` | **Unhandled Python `RecursionError` crash on deep nesting**: 400 nested parens or 300 nested blocks leak raw Python traceback. Fix: add explicit `_recursion_depth` cap (e.g. 256) raising structured `E1005`. | None |
| **P0-11** | `zclang/parser.py`, `zclang/typecheck.py`, `zclang/lexer.py` | `parser.py:193,2184,4471,4482`; `typecheck.py:236`; `lexer.py:209-223` | **Documented `isize` missing (`E2001`), no `usize`/`isize` literal suffixes**: `docs/syntax.md:38` promises `usize`/`isize` (`size_t`/`ptrdiff_t`), but `isize` is undefined everywhere in frontend, and `1usize`/`1isize` fail `E1003`. Also consider distinct `size_t`/`ptrdiff_t` C emission for macOS ABI parity. | None |
| **P0-12** | `zclang/comptime.py`, `zclang/driver.py`, `zclang/buildsys.py`, `zclang/typecheck.py` | `comptime.py:2126-2343`; `driver.py:2178-2192`; `buildsys.py:1177-1192`; `typecheck.py:1390-1430` | **Module private-symbol collision & `--strict-syntax` import bypass**: (a) private `fn helper()` in two imported modules triggers `E2004`; (b) `--strict-syntax` never checks imported `.zc` files. Fix: check strict syntax on every loaded `.zc` file inside `expand_imports_*`, and mangle/scope non-`pub` module-private symbols by module path. | Foundation for P1-02 qualified imports |
| **P0-13** | `zclang/parser.py`, `zclang/monomorphize.py` | `parser.py:1752-1789`; `monomorphize.py:2045-2102` | **`impl` blocks completely broken on generic structs**: `impl[T] Box[T]` fails parse (`E1005`); `impl[T] Box` fails `E2001`. Fix: parse optional `[...]` target args on `ImplBlock` and monomorphize generic `impl` methods alongside `generic_structs`. | None |
| **P0-14** | `zclang/aara_verifier.py`, `zclang/mem_budget.py`, `zclang/driver.py`, `zclang/typecheck.py` | `codegen_c11.py:15560+`, `driver.py` | **Unbounded static array (`[0u8; 9999999999999]`) SIGSEGV & missing `main` linker error**: 10 TB BSS array reports `hwm_const=0 B` and segfaults (`rc=-11`); empty file in binary mode leaks raw GNU `ld` error instead of frontend `E2xxx: missing fn main()`. | None |
| **P0-15** | `csrc/zc_ai_infer.h`, `csrc/test_supercore.c`, `tests/test_compiler_core.py` | `zc_ai_infer.h:305-315`; `test_supercore.c:231`; `test_compiler_core.py:735` | **Baseline CI/build breaks**: (a) GCC 13.3 fails `test_ai_infer` with `-Werror=stringop-overflow=` (`qbuf[i]` needs `i < ZC_AI_U4_GROUP_SIZE` bound in loop); (b) `test_supercore.c:231` flaky thread race fails `--wrap-malloc-test`; (c) `test_compiler_core.py:735` crashes with `FileNotFoundError` when `lean` binary is absent. | None |

---

### P1 — High-Impact Language, Stdlib & CLI Features (Making ZC Feel Like a Real Systems Language)

| ID | Module Boundary | Exact Location | Gap & Proposed Capability | Dependencies |
|---|---|---|---|---|
| **P1-01** | `zclang/lexer.py`, `parser.py`, `ast.py`, `typecheck.py`, `qtt_regions.py`, `codegen_c11.py` | Core pipeline (cf. `stdlib/std/fs.zc:26-75`) | **`defer` statement (scoped LIFO cleanup)**: Zero-cost lexical cleanup (`defer mmap_close(mf)` / `defer { ... }`) running on normal exit, `return`, `?` early-return, `stop`, and `next`. Eliminates manual cleanup duplication seen across `std/fs.zc` and FFI code while fitting ZC's existing `_cleanup_stack` in `codegen_c11.py`. | None |
| **P1-02** | `zclang/parser.py`, `comptime.py`, `typecheck.py`, `monomorphize.py` | `comptime.py:2200-2241`, `typecheck.py:1305-1430` | **Real module namespaces (`import "std/fs" as fs`)**: Qualified module access (`fs.read_file_into(...)`, `io.println(...)`) + private symbol isolation, ending forced C-style prefixes (`str_*`, `fmt_*`, `fs_*`). Backward-compatible with bare `import "std/fs"`. | Depends on P0-12 |
| **P1-03** | `zclang/parser.py`, `typecheck.py`, `codegen_c11.py`, `aara_verifier.py` | `typecheck.py:11037` (`_check_for_each_stmt`), `parser.py:2791` | **Ergonomic slice/array iteration & range shorthands**: (a) `for x in slice` / `for i, x in slice` (and fixed arrays / `T[..]`) with zero-BCE codegen; (b) open/full subslice shorthands `a[1..]`, `a[..n]`, `a[..]` (disambiguating `T[..]` type constructor vs `expr[..]` subslice). | None |
| **P1-04** | `zclang/parser.py`, `ast.py`, `monomorphize.py`, `typecheck.py` | `parser.py:1998, 2149-2173`; `ast.py:94` | **Complete type grammar & generics**: (a) parenthesized type grouping `(Type)` so `?(i32 ! i32)`, `(?i32)[4]`, `(i32 ! i32) ! i32`, `(const u8[])[]` work; (b) split `??` token in type position so `??T` works; (c) generic `enum Name[T] { ... }`; (d) `type Alias = Target` (and generic `type Alias[T] = ...`); (e) preserve `VarArrayType.cap`/`ChanType.cap` in `monomorphize.py:228,232`. | Pairs with P0-13 |
| **P1-05** | `zclang/parser.py`, `ast.py`, `typecheck.py`, `codegen_c11.py` | `parser.py:3170-3394`; `typecheck.py:7873-8268` | **Modern `switch` & control-flow ergonomics**: (a) OR-patterns (`1 \| 2 \| 3 =>`, `'a' \| 'e' =>`); (b) match guards (`n if n > 0 =>`); (c) `switch` on `flags` and `.Variant` dot-shorthand; (d) `while true` (without reachable `stop`) recognized as diverging (`typecheck.py:3302`); (e) `if (v := res)` unwrap for `T ! E` matching `?T`. | Pairs with P0-08 |
| **P1-06** | `zclang/driver.py`, `zclang/buildsys.py` | `driver.py:5016-5085`; `buildsys.py:404, 1194-1238, 1815, 2293` | **First-class CLI & project workflow**: Add `zc check [file.zc]` (fast frontend/AARA/contract check in both single-file and `zc.toml` project mode); support `--diag=ai\|json\|sarif`, `--contracts`, `--ram-budget`, `--tiny`, `--no-fusion`, and `--simd avx512` in `buildsys.py`; fix legacy `let` in `_inject_test_harness_main`; unify version banner (`1.0.0` vs `4.5.0`). | None |
| **P1-07** | `zclang/typesys.py`, `typecheck.py`, `qtt_regions.py`, `storage_coloring.py`, `diag_explain.py` | `typesys.py:143-216`; `typecheck.py` (33 lines + `4944,6909`); `diag_explain.py` | **Canonical diagnostics & error-code integrity**: Format `Type.pretty()` and all 36+ diagnostic messages/hints in canonical ZC syntax (`const T[]`, `T[]`, `?T`, `T ! E`, `*T`, `T[N]`, `T[..]`, `switch`, `Enum.Variant`, `&T` instead of `declare with mut`); resolve `E2008` collision (assign dedicated `E2016` for `raw {}` gating); add `zc explain` entries for `E2050`, `E2051`, and clean legacy examples in `diag_explain.py`. | Update test assertions matching old `pretty()` strings |
| **P1-08** | `stdlib/std/` + `csrc/zclang_std_shim.c` | `stdlib/std/{io,env,fs,fmt,string,time,net,json}.zc` + new modules | **Everyday zero-malloc standard library completeness**: (a) `std/io`: `stderr_write`/`eprintln`, `stdin_read`/`stdin_read_line`, `print`/`println` for `const u8[]` & formatted ints/floats; (b) `std/env`: `env_get`, `cwd`, `exit`; (c) `std/fs`: allow 0-byte `fs_write_file`, add `fs_remove`/`fs_rename`/`fs_mkdir`/`fs_append`/`File` streaming API; (d) `std/fmt`: slice-backed `FmtWriter` + `fmt_push_f64`/`f32`; (e) `std/string`: `str_find`, `str_cmp`, `str_parse_u64`/`f64`/`hex`, ASCII case, split cursor; (f) `std/time`: `sleep_ms`/`sleep_ns`, wall-clock epoch; (g) `std/net`: non-loopback IPv4 UDP + TCP (`TcpListener`/`TcpStream`); (h) new pure-ZC modules: `std/math`, `std/mem`, `std/collections` (generic fixed-cap `RingBuf`, `FixedMap`, `BitSet`), `std/path`, `std/rand`, `std/hash`, `std/testing` (`assert_eq`/`assert_true`); (i) fix `\uXXXX` hex validation in `std/json.zc:114-118`. | `std/collections` benefits greatly from P0-05 + P0-13; `std/fs` benefits from P1-01 (`defer`) |

---

### P2 — Ergonomics, Tooling & Polish

| ID | Module Boundary | Exact Location | Issue / Improvement | Dependencies |
|---|---|---|---|---|
| **P2-01** | `zclang/parser.py`, `typecheck.py` | `parser.py:4543-4597`, `2309-2326` | **Struct & tuple ergonomics**: Struct literal field shorthand (`Point { x, y }`), struct update syntax (`Point { x: 1, ..prev }`), nested tuple destructuring `(a, (b, c)) := expr`, and `==`/`!=` on `const T[]` byte slices (or explicit documented `str_eq` hint). | None |
| **P2-02** | `zclang/formatter.py` | `formatter.py:617-642`, `1018-1084` | **Formatter bugs**: Fix `_classify_ternary` misclassifying postfix `?` in `c ? a? : b?` (emits `a ? :`); preserve 4-space indent on multiline `requires`/`ensures`/`invariant`/`decreases` clauses. | None |
| **P2-03** | `zclang/strict_syntax.py` | `strict_syntax.py:275, 620, 650, 681, 706, 734` | **Strict-syntax precision**: Advance `i = close_idx + 1` on `Slice<T>`/`MutSlice<T>`/`Result<T,E>`/`Option<T>`/`ptr<T>` to eliminate duplicate overlapping `E4002` diagnostics; migrate flat `let (a, b) = ...` -> `(a, b) := ...` once nested destructuring lands. | Pairs with P2-01 |
| **P2-04** | `zclang/lexer.py` | `lexer.py:147-206`, `660-700` | **Lexer consistency**: Support `\'` escape in `"..."` strings (matching `b"..."` at line 760); make primitive type keyword reservation consistent (don't allow `u32 := 5i32` while rejecting `i32 := 5i32`); consider warning on embedded NUL in `c"..."` literals (`c"a\x00b"`). | None |
| **P2-05** | `zclang/lsp_server.py`, `editors/vscode-zc/` | `lsp_server.py:516-522, 3166-3191`; `zc.tmLanguage.json:56-108` | **IDE / LSP maturity**: Load project `zc.toml` (`include_dirs`, `defines`, `strict_syntax`) in `analyze_document`; implement LSP `textDocument/documentSymbol`, `references`, `rename`, `signatureHelp`; update `zc.tmLanguage.json` for `b"..."`/`c"..."`, `isize`, and all v1/v2 keywords (`par`, `reduce`, `flags`, `contract`, `uninit`, `linear`, `table`, `phase`, `requires`, `ensures`). | None |
| **P2-06** | `zclang/parser.py`, `typecheck.py`, `codegen_c11.py` | `parser.py:1635-1673` | **C FFI variadics & out-param ergonomics**: Support `...` variadics in `extern "C"` prototypes (e.g. `printf`/`snprintf`), and allow passing `&x` directly to `extern "C"` `*T` out-params so stdlib doesn't need `[0i32; 1]` + `as_ptr(err_buf)` boilerplate (`std/arena.zc:18-19`). | None |

---

## 5. Verification Method

All observations and bugs above can be independently reproduced without modifying the repository (using a scratch dir outside `/tmp`):

1. **Baseline CMake GCC 13.3 vs Clang 18.1**:
   ```bash
   cmake -S . -B "$SCRATCH/build-gcc" -DCMAKE_C_COMPILER=gcc && cmake --build "$SCRATCH/build-gcc" -j
   # Expected currently: fails on test_ai_infer at csrc/zc_ai_infer.h:314 (-Werror=stringop-overflow)
   cmake -S . -B "$SCRATCH/build-clang" -DCMAKE_C_COMPILER=clang && cmake --build "$SCRATCH/build-clang" -j
   ctest --test-dir "$SCRATCH/build-clang" --output-on-failure -E test_zclang_e2e
   # Expected currently: 48/48 pass
   ```
2. **Baseline Static, Formatter, LSP, Doctor, Selfhost & CI Gates**:
   ```bash
   python3 -B bin/zc fmt --check stdlib examples projects compiler_zc
   python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth
   python3 -B scripts/zc_ci_verify.py --wrap-malloc-test --cc gcc   # reproduces test_supercore.c:231 flake
   python3 -B python/test_zc_lsp_and_fmt.py
   python3 -B python/test_zc_install_and_doctor.py
   python3 -B tests/test_zc1_v1_bootstrap.py
   python3 -B tests/test_compiler_core.py                           # reproduces FileNotFoundError: 'lean' when lean absent
   ```
3. **Direct P0 Compiler Reproducers (each via `zclang.driver.compile_source` or `bin/zc`)**:
   - **P0-01 (`par for` TSan race)**: Compile `par(cpu, threads = 4) for i in 0..4096 { tmp: u8[65536] := [0u8; 65536]; ... }` with `--sanitize=tsan` -> TSan exits 66 on `zc_par_for_fn_1`.
   - **P0-02 (closure slice UAF)**: Compile `fn make(s: const i64[]) -> fn(i64) -> i64 { |x: i64| -> i64 { x + s[0] } }; fn bad() -> fn(i64) -> i64 { a := [42, 0]; make(a[0..2]) }; fn main() -> i32 { f := bad(); i32(f(0)) }` with `--sanitize=ubasan` -> ASan `stack-use-after-scope`.
   - **P0-03 (`as_bytes_ptr` `.rodata` write)**: Compile `fn f(s: const u8[]) { raw { p := as_bytes_ptr(s); raw_write(p, 1u8) } }; fn main() -> i32 { f("hi"); 0i32 }` with `--sanitize=ubasan` -> ASan `DEADLYSIGNAL`.
   - **P0-04 (`const` array mut / generic slice)**: Check `x: const u8[4] := [0u8; 4]; x[0] = 1u8` (currently passes!) and `fn f(xs: const Box[i64][]) -> i64` (currently `E1005`).
   - **P0-05 (`comptime` drops `type_args`)**: Check `struct FixedBuf[T, const N: usize] { len: i64 }; fn main() -> i32 { b := FixedBuf[u8, 64] { len: 10 }; i32(b.len) }` -> currently fails `E2001`.
   - **P0-06/07/08/09/10/11/12/13/14**: Compile the exact 1–5 line snippets cited in Section 1.4 via `python3 -B bin/zc --check-only` / `bin/zc --sanitize=ubasan`.

**Invalidation Conditions**: Any fix landing in `zclang/` or `csrc/` invalidates the corresponding P0/P1 entry once the reproducer produces the expected compile-time diagnostic or clean UBSan/ASan/TSan pass with zero regressions in `ctest`, `python/test_zclang_e2e.py`, `python/test_zc_lsp_and_fmt.py`, and `tests/test_*.py`.
