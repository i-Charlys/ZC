# Explorer 1 Handoff — ZC CLI Interface, Canonical Syntax, Diagnostics & Host Toolchain (`e2e1_iter1_explorer_cli_syntax`)

## 1. Executive Summary & Critical E2E Findings

This report grounds the E2E-1 opaque-box test harness (`TEST_INFRA.md`, `tests/e2e_suite/harness.py`) and Tier 1 / Tier 2 test suites in the **exact current ZC toolchain** (`./bin/zc`, `zclang/`) and the **documented M1–M5 interface contracts** in `PROJECT.md`.

### Key Discoveries for `harness.py` & Test Writers
1. **Zero working-tree pollution (`ZC_RT_CACHE_DIR` + `PYTHONDONTWRITEBYTECODE=1`)**:
   - By default, `zclang/driver.py:1752-1768` caches compiled `zclang_std_shim.c` `.o` objects in `<ZC_HOME>/.zc-cache/rt/` unless `ZC_RT_CACHE_DIR` is set.
   - **Action**: `harness.py` MUST set `ZC_RT_CACHE_DIR=<suite_temp_dir>/rt_cache` (shared across tests in one runner invocation for speed, deleted on exit) and `PYTHONDONTWRITEBYTECODE=1` in every subprocess env so running E2E tests writes **0 bytes** inside the repo tree.
2. **Host toolchain & sanitizer availability (live-probed on this Linux x86_64 host)**:
   - `gcc` (`/usr/bin/gcc`, Ubuntu 13.3.0): **available** (auto-default native CC), `ubasan=True`, `tsan=True`.
   - `clang` (`/usr/bin/clang`, Ubuntu clang 18.1.3): **available**, `ubasan=False`, `tsan=False` (compiler-rt sanitizer runtime not installed for clang).
   - `zig`: **not installed**; `ccomp`: **not installed**.
   - OS capabilities (`./bin/zc doctor --json`): `os="Linux"`, `arch="x86_64"`, `page_size=4096`, `io_uring=True`, `memfd_create=True`, `udmabuf=False`, `af_xdp.privileged=False`.
   - **CRITICAL TSan Discovery**: Pure-ZC programs (not importing `std/*` shim functions) compile and execute cleanly with `./bin/zc <file.zc> --strict-syntax --sanitize=tsan -o <bin>` (`rc=0`, verified live on `par for`). However, any program importing `std/io` currently **fails** `--sanitize=tsan` (`rc=7`, `E6003`) under GCC 13.3 because monolithic `csrc/zclang_std_shim.c` pulls in `csrc/zc_io_uring.h:1215` and `csrc/zc_dma_uma.h:182,186,190` (`atomic_thread_fence`, rejected by GCC `-Werror=tsan`). **Therefore, TSan concurrency tests (e.g., F01 `par for`/`par reduce`) MUST be pure-ZC (communicate results via process exit code `0i32`/non-zero, no `import "std/io"`).**
3. **Diagnostic output stream convention**:
   - Single-file compiler errors & warnings (`./bin/zc file.zc --diag=human|ai|json|sarif`) are printed to **`stderr`** (`zclang/driver.py:5231, 5235`).
   - Successful reports (`zc doctor --json`, `zc explain`, `zc verify` on pass, `zc audit` on pass, `zc --dump-analysis`, `zc --version`) are printed to **`stdout`**.
   - On `zc verify` / `zc audit` failure, diagnostics go to **`stderr`**.
4. **Canonical slice syntax note (Crucial!)**:
   - Verified in `zclang/strict_syntax.py:9-10,19-20` and `PROJECT.md:8`: mutable slices are **`T[]`** (NO `mut` keyword!), read-only slices are **`const T[]`**. Writing `mut T[]` or `mut x: T[]` is **REJECTED with `E4002`** under `--strict-syntax`!
   - *(Note: `GEMINI.md` mentions `mut T[]` in prose, and old `diag_explain.py` examples still say `mut`, which is explicitly scheduled to be cleaned up in F22 — all E2E test `.zc` code MUST use `T[]` for mutable slices and `const T[]` for immutable slices!)*
5. **`FixedBuf` does NOT exist in ZC stdlib/compiler**:
   - Repo-wide search confirms `FixedBuf` does not exist in `zclang/` or `stdlib/std/` (only C11 `ZcUringFixedBufPool` in `csrc/zc_io_uring.h:2533`). The existing pure-ZC fixed-capacity formatting buffer is `FmtBuf` (4096 B) in `stdlib/std/fmt.zc:10-14` (`fmt_new`, `fmt_push_byte`, `fmt_push_bytes`, `fmt_push_u64`, `fmt_push_i64`, `fmt_push_hex`, `fmt_push_bool`).

---

## 2. Real ZC CLI Interface (`bin/zc`, `driver.py`, `buildsys.py`, `formatter.py`, `lsp_server.py`)

Entrypoint: `/home/antigravity/i-Charlys/ZC/bin/zc` (`bin/zc:13-16` invokes `zclang.driver.main(prog="zc")`).
Version banner (`zclang/driver.py:223-224`):
```text
zc 4.5.0 (ISO C11 + Lean 4.36.0 certified runtime)
```

### 2.1 Existing Subcommands (`zclang/driver.py:5020-5082`)

| Subcommand | Source Citation | Verified Flags & Behavior |
|---|---|---|
| `zc --version` / `-V` | `driver.py:5022-5024` | Prints `ZC_VERSION_BANNER`, exits `0`. |
| `zc <file.zc> [extra.c/.o ...]` | `driver.py:2687-2879, 5083-5247` | Single-file compile/check/run. Defaults to `-o a.out` (or `<stem>.o`/`.lib` under `--emit-lib`) when no `--check-only`/`--emit-c`/`--dump-*`/`--print-cc-cmd` is given. |
| `zc run [flags...] <file.zc> [prog_args...]` | `driver.py:2643-2684, 5078-5083` | Single-file mode (triggered when a `.zc` file appears before `--`): compiles to temp exe, runs with `prog_args`, forwards exit code. Also supports `-- <args>`. |
| `zc run [build_flags...] [-- prog_args...]` | `driver.py:5078-5081`, `buildsys.py:2408-2464` | Project mode (`zc.toml`): builds project binary (`mode="bin"`), runs it, forwards exit code. Rejects `kind = "lib"` with `E0001` (exit `1`). |
| `zc init [dir]` | `buildsys.py:2344-2363` | Scaffolds `zc.toml`, `src/main.zc` (or `src/lib.zc` with `--lib`), `tests/basic_test.zc`. Flags: `--name <name>`, `--lib`, `--force`. |
| `zc build` | `buildsys.py:2253-2405` | Incremental SHA-256 cached project build (`out/<name>` or `out/lib<name>.a` + `out/<name>.h`). Flags: `--release`/`--debug`, `--lib`, `--opt O0..O3`, `--cc`, `--backend`, `--target`, `-g`/`--debug-lines`, `--flto`, `--march`, `--simd {auto,scalar,sse2,ssse3,avx2,neon}`, `--sanitize {none,ubsan,asan,ubasan,tsan}`, `--target-os`, `--target-arch`, `--cimport-preprocess`, `--strict-syntax`, `--manifest <path>`. |
| `zc test` | `buildsys.py:2467-2504` | Discovers `fn test_*() -> i32|i64|unit` in `src/**/*.zc` and tests in `tests/**/*.zc` (runs `fn main` if present, else synthesizes harness per `fn test_*`). Common build flags + `--filter <substr>`. Exits `0` if all pass, `1` if any fail. |
| `zc clean` | `buildsys.py:2507-2525` | Removes `.zc-cache/` and `out/` under project root. Flag: `--manifest <path>`. |
| `zc fmt` | `formatter.py:1159-1176` | Formats `.zc` files or directories recursively. Flags: `--check` (exits `1` if any file differs), `--stdout` (prints formatted output without modifying disk). |
| `zc explain` | `driver.py:2959-3019` | `zc explain <CODE>` or `zc explain --list`. Flag: `--diag`/`--error-format {human,ai,json}`. Unknown code exits `1` (`E0001`). |
| `zc fix <file.zc>` | `driver.py:3059-3147` | Speculatively verifies & applies compiler/legacy fixes. Flags: `--dry-run`, `--strict-syntax`, `--diag {human,ai,json}`, `-I`, `-D`. |
| `zc verify <file.zc>` | `driver.py:3150-3360` | Static Farkas/QTT/AARA verifier (skips C11 backend). Flags: `--diag {human,ai,json,sarif}`, `--strict` (reject Tier-3 with `E5205`), `--strict-syntax`, `--emit-proof-cert <out.json>`, `--check-cert <cert.json>`, `-I`, `-D`. |
| `zc doctor` | `driver.py:5025-5028`, `doctor.py:244+` | Environment & toolchain diagnostics. Flag: `--json`. |
| `zc lsp` | `driver.py:5071-5077`, `lsp_server.py:3354-3362` | JSON-RPC 2.0 LSP server over stdio (`Content-Length` framing). |
| `zc bridge <input>` | `driver.py:3363-3771` | Polyglot verified ABI bus (`.zc`/`.h`/`.rs`). Flags: `--mode`, `--emit-rust`, `--emit-header`, `--emit-rust-shim`, `--emit-c-shim`, `--emit-java`, `--emit-csharp`, `--emit-go`, `--emit-python`, `--emit-cert`, `--auto-plan`, `--print-lto-cmd`, `--allow-unchecked-c`, `--diag {human,ai,json}`, etc. |
| `zc holes <file.zc>` | `driver.py:3774-3845` | Inspect typed holes (`_?`, `hole()`, `synth()`). Flag: `--diag {human,ai,json}`. |
| `zc synth <file.zc>` | `driver.py:3848-3942` | Farkas CEGIS hole synthesis. Flags: `--apply`, `--dry-run`, `--diag {human,ai,json}`. |
| `zc agent-loop <file.zc>` | `driver.py:3945-4004` | Single-call JSON oracle (default `--diag=ai`). Flags: `--diag {ai,json,human}`, `--strict`, `--ram-budget <int>`. |
| `zc pack <input.json>` | `driver.py:4007-4114` | Kolmogorov LUT synthesizer. Flags: `--emit-c <out.h>`, `--emit-zc <out.zc>`, `--name`, `--elem-bits {8,16,32,64}`, `--signed`/`--unsigned`, `--diag`. |
| `zc mem-plan <spec.json\|file.zc>` | `driver.py:4274-4444` | Static phase overlay & `#[ram_budget]` planner. Flags: `--ram-budget <int>`, `--sram <int>`, `-I`, `-D`, `--diag {human,ai,json}`. |
| `zc audit <file.zc>` | `driver.py:4447-4696` | Whole-program static verification & memory audit. Flags: `--ram-budget <int>`, `--emit-cert`/`--emit-proof-cert`, `--strict`, `--strict-syntax`, `--diag {human,ai,json}`, `-I`, `-D`. |
| `zc lift <file.c>` | `driver.py:4699-4775` | Deterministic C11-to-ZC lifter. Flags: `-o <out.zc>`, `--verify`, `--report`, `--preprocess`, `--allow-raw`. |
| `zc selfhost [verify\|build\|version]` | `driver.py:4917-5013` | Native Stage-1 `compiler_zc/zc1.zc` management. Flags: `-o`, `--cc`. |

### 2.2 Single-File Compiler Flags (`zclang/driver.py:2706-2879`)
Exact verified flag spellings:
- Output/mode: `-o`/`--output <path>`, `--run`, `--check-only`, `--emit-c <path>`, `--emit-lib`, `--emit-header <path>`, `--keep-c`, `--print-cc-cmd`, `--dump-analysis`, `--selfhost`
- Verification/contracts/budget: `--strict-syntax`, `--contracts {check,debug,assume,strict}`, `--ram-budget <int>`, `--emit-proof-cert <path>`, `--dump-fusion`, `--no-fusion`, `--dump-dbsp`, `--dump-phases`, `--emit-gpu {wgsl,msl,opencl,all}`, `--emit-gpu-dir <dir>`
- Diagnostics: `--diag {human,ai,json,sarif}` (alias `--error-format`)
- Backend/codegen: `--cc {auto,gcc,clang,clang-cl,cl,zig,zig cc,ccomp}`, `--backend {auto,c11,compcert}`, `--target <triple>`, `--opt {O0,O1,O2,O3}`, `--tiny`, `-g`/`--debug-lines`, `--flto`, `--fast-math`, `--cflag <flag>`, `--march <cpu>`, `--simd {auto,scalar,sse2,ssse3,avx2,avx512,neon}`, `--sanitize {none,ubsan,asan,ubasan,tsan}`
- Preprocessor/imports/links: `--target-os {auto,linux,windows,macos}`, `--target-arch {auto,aarch64,x86_64}`, `--cimport-preprocess`, `-I <dir>`, `-D <macro>`, `-L <dir>`, `-l <lib>`

### 2.3 Planned M3 CLI & Tooling Additions (NOT yet in current baseline — test against M3 contract!)
- **`zc check [file.zc]`** (`F21`): Not yet dispatched in `driver.py:5020-5082` (currently falls through to `_parse_cli_args` and fails `E0001` unless a `.zc` file is passed without `check`). In M3, `zc check <file.zc>` checks a file and `zc check` checks a `zc.toml` project.
- **`buildsys.py` parity flags (`F21`)**: `--diag`, `--contracts`, `--ram-budget`, `--tiny`, `--no-fusion`, and `--simd avx512` are currently missing from `zclang/buildsys.py:404, 2253-2332`.
- **`zc test` harness legacy `let` (`F21`)**: `zclang/buildsys.py:1815, 1822` injects `let _zc_rc: i32 = ...` (will be canonicalized to `_zc_rc: i32 := ...`).
- **`--strict-syntax` on imports (`F12`)**: Currently `driver.py:2178-2179` and `buildsys.py:1880-1881` only check the root file before `expand_imports_cimports_and_comptime`; M3 enforces `--strict-syntax` on imported `.zc` files too.
- **Missing `fn main` clean frontend error (`F14`)**: Currently `codegen_c11.py:3373` silently omits C `main()` when `"main" not in self.tc.fns`, causing a raw GNU `ld` `undefined reference to 'main'` (`E6003`, exit `7`). M2/M3 will emit a clean frontend diagnostic instead of raw `ld` output.
- **Selective shim gating (`F28`)**: Currently `driver.py:2350-2357` links the entire `zclang_std_shim.c` whenever any `zc_std_*` extern exists; M1+M3 add `-DZC_STD_SELECTIVE` + `-DZC_STD_NEED_*` + `-ffunction-sections -fdata-sections` + `-Wl,--as-needed`.
- **LSP methods (`F26`)**: Currently `lsp_server.py:3260-3330` supports `inlayHint`, `hover`, `definition`, `completion`, `formatting`, `codeAction` (returns `-32601 Method not found` for others). M3 adds `zc.toml` loading + `documentSymbol`, `references`, `rename`, `signatureHelp`.

### 2.4 Exit Codes (`zclang/errors.py:22-29, 169-189`)

| Exit Code | Constant | Diagnostic Prefix / Meaning |
|---|---|---|
| `0` | `EXIT_OK` | Success (warnings `W*` and notes `N*` also return `0`) |
| `1` | `EXIT_CLI_IO` | `E0xxx` (CLI/IO/manifest errors), `zc fmt --check` failure, `zc test` failure, unknown `zc explain` code |
| `2` | `EXIT_SYNTAX` | `E1xxx` (lexer `E1001–E1004`, parser/recursion `E1005`, bad lvalue `E1006`, bad attr `E1007`, bad extern ABI `E1008`, circular import `E1009`) |
| `3` | `EXIT_TYPE` | `E2xxx` (type/arity `E2001`, bad switch/pat `E2002`, non-exhaustive `E2003`, duplicate `E2004`, C-ABI `E2005`, slice/ptr misuse `E2006`, mono limit `E2008`, private symbol `E2009`, const-eval `E2010`, contract bound `E2011`, exclusivity `E2012`, definite assign `E2015`, `raw {}` gate `E2016` [M2 split from `E2008`], static OOB `E2050`, memo `E2051`, holes/synth `E2090–E2091`) |
| `4` | `EXIT_QTT_REGION` | `E3xxx` (linear double-use `E3001`, unconsumed `E3002`, mult conv `E3003`, erased use `E3004`, branch mismatch `E3005`, region depth `E3006`, escaping slice/closure `E3007`, parallel/chan `E3008–E3012`) |
| `5` | `EXIT_STORAGE` | `E4xxx` (storage coloring `E4001`, `--strict-syntax` legacy token `E4002`) |
| `6` | `EXIT_AARA` | `E5xxx` (AARA `E5001–E5003`, Farkas `par for`/`par reduce` `E5101–E5102`, GPU `E5105–E5106`, contracts `E5201–E5205`, determinism `E5301`, phases/tables `E5401–E5404`, bridge `E5501–E5503`, RAM budget/ultra-mem `E5601–E5604`) |
| `7` | `EXIT_C11_BACKEND` | `E6xxx` (codegen `E6001`, missing cc/sanitizer/SDK `E6002`, cc/linker failure `E6003`) |

### 2.5 Exact Diagnostic Schemas (`zclang/errors.py:615-842`, verified live)

1. **`--diag=json`** (`errors.py:697-711`, pretty-printed JSON on stderr):
```json
{
  "exit_code": 5,
  "diagnostics": [
    {
      "code": "E4002",
      "severity": "error",
      "message": "legacy `let` declaration; use canonical `x := ...`",
      "span": {
        "file": "/tmp/.../bad.zc",
        "start_line": 2,
        "start_col": 5,
        "end_line": 2,
        "end_col": 12,
        "start_offset": 0,
        "end_offset": 0
      },
      "hint": "replace `let x =` with `x :=`",
      "kind": "legacy_syntax",
      "fixes": [
        {
          "title": "Convert `let x` to `x :=`",
          "edits": [{"file": "...", "start_line": 2, "start_col": 5, "end_line": 2, "end_col": 12, "new_text": "x :="}],
          "confidence": "exact",
          "verified": false
        }
      ]
    }
  ]
}
```
*(Optional keys on each diagnostic item: `kind`, `root` [only if `false`], `related`, `facts`, `fixes`.)*

2. **`--diag=ai`** (`errors.py:615-689`, compact single-line JSON, zero ANSI, on stderr):
```json
{"exit_code":5,"diagnostics":[{"code":"E4002","severity":"error","kind":"legacy_syntax","root":true,"loc":"/tmp/.../bad.zc:2:5","src":"    let x = 1","message":"legacy `let` declaration; use canonical `x := ...`","related":[],"facts":{},"fixes":[...],"hint":"..."}]}
```
Top-level keys: `exit_code`, `diagnostics`. Each item has `code`, `severity`, `kind`, `root`, `loc`, `src`, `message`, `related`, `facts`, `fixes`, and optional `hint`.

3. **`--diag=sarif`** (`errors.py:737-842`, SARIF 2.1.0 JSON):
Top-level keys: `"$schema": "https://json.schemastore.org/sarif-2.1.0.json"`, `"version": "2.1.0"`, `"runs": [{"tool": {"driver": {"name": "zc", "version": "4.5.0", "rules": [...]}}, "results": [{"ruleId": "...", "level": "error|warning|note", "message": {"text": "..."}, "locations": [{"physicalLocation": {"artifactLocation": {"uri": "..."}, "region": {"startLine": ..., "startColumn": ..., "endLine": ..., "endColumn": ...}}}]}]}]`.

### 2.6 Exact `zc.toml` Manifest Format (`zclang/buildsys.py:550-785, 1573-1591`)
Required section: `[package]` with non-empty `name` (no `/`, `\`, quotes, `..`, whitespace, or control chars).
Canonical template emitted by `zc init` (`buildsys.py:1573-1591`):
```toml
[package]
name = "demo"
version = "0.1.0"      # optional, default "0.1.0"
kind = "bin"           # "bin" | "lib" (also accepts `mode` in [package] or [build], default "bin")
entry = "src/main.zc"  # default "src/main.zc" for bin, "src/lib.zc" for lib

[build]
opt = "O3"             # "O0" | "O1" | "O2" | "O3"
cc = "auto"            # "auto" | "gcc" | "clang" | "clang-cl" | "cl" | "zig" | "zig cc" | "ccomp"
backend = "auto"       # "auto" | "c11" | "compcert"
strict_syntax = true   # bool, default false
include_dirs = ["src"]
c_sources = []
libs = []              # bare lib names e.g. ["m"], NOT ["-lm"] (flags rejected E0003)
lib_dirs = []
defines = []
debug_lines = false
flto = false
simd = "auto"          # currently: auto|scalar|sse2|ssse3|avx2|neon (M3 adds avx512)
sanitize = "none"      # none|ubsan|asan|ubasan|tsan
cimport_preprocess = false

[links]
common = []
linux = []
windows = []
macos = []
```
Test discovery (`buildsys.py:1725-1802`):
- Scans `src/**/*.zc` + `manifest.entry` for zero-arg `fn test_*()` returning `i32`, `i64`, or `unit`.
- Scans `tests/**/*.zc`: if the file defines `fn main`, executes `fn main`; otherwise executes each `fn test_*()` via synthesized harness.
- Naming format in stdout: `test <rel_path>::<fn_name> ... PASS (AARA: OK (...), ...ms)` or `test <rel_path> ... PASS`.

---

## 3. Canonical ZC Syntax Reference (Verified Under `--strict-syntax` & `zc fmt --check`)

### 3.1 Legacy Constructs Rejected with `E4002` (`zclang/strict_syntax.py:560-951`)
Never write any of these in valid canonical E2E `.zc` test programs (use them ONLY in negative `E4002` / `zc fix` tests!):
1. `let [mut|own|shared|erased] x[: T] = expr` -> use `[own|shared|erased] x[: T] := expr`.
   *(Note: currently `let (a, b) = expr` is exempted in `strict_syntax.py:276`, while flat `(a, b) := expr` ALREADY parses in `parser.py:2572-2596`! Use `(a, b) := expr` for canonical flat tuple destructuring; F25 adds nested `(a, (b, c)) := expr`.)*
2. `Slice<T>` -> `const T[]`
3. `MutSlice<T>` -> `T[]`
4. `Result<T, E>` -> `T ! E`
5. `Option<T>` -> `?T`
6. `ptr<T>` / `ptr<const T>` -> `*T` / `const *T`
7. `match` -> `switch`
8. `break` -> `stop`
9. `continue` -> `next`
10. `::` (`Enum::Variant`, `Type::method`) -> `.` (`Enum.Variant`, `Type.method`)
11. `flags enum` -> `flags`
12. `mut` in params/exprs (`mut self` -> `&self`, `mut s: T[]` -> `s: T[]`, `mut r: T` -> `r: &T`, `mut buf[0..n]` -> `buf[0..n]`)
13. `VarArray<T>` -> `T[..]`
14. `vararray<T>(cap)` / `vararray<T>[...]` -> `T[..cap]` / `T[..][...]`

*(Bug note for F26 test: `strict_syntax.py:620,650,681,706,734` increments `i += 1` instead of `i = close_idx + 1`, producing duplicate overlapping `E4002` spans on nested legacy types like `Option<Slice<i64>>` or `Result<MutSlice<u8>, i32>`!)*

### 3.2 Canonical Syntax Templates (Verified Working Today)

**Entry point & I/O** (`codegen_c11.py:3980-4149`, `examples/09_syntax_tour.zc:108`, `stdlib/std/io.zc`):
- Valid `main` signatures: `fn main() -> i32`, `fn main() -> i64`, or `fn main()` (void -> C returns `0`). Return value is cast to `(int)zc_main_ret`.
- Print helpers (`import "std/io"`): `print_i64("label", val)` (prints `label: <val>\n`), `stdout_write(b"hi")`, `stdout_writeln("hi")`.
- String literals: `"hello"` has type `const u8[]` (binary-safe slice into `.rodata`); `b"hello"` is byte string `const u8[]`; `c"hello"` has type `cstr` (NUL-terminated `const char *`, also `"literal"` coerces when passed directly to `cstr` params like `print_i64("ok", 42)`).

**Bindings & constants** (`parser.py:611-642, 2572-2596`, `examples/09_syntax_tour.zc:3-6,116`):
```zc
const MAX_N := 64                  // top-level untyped const (infers i64)
const MAGIC: u32 := 0x5A43_4D34    // top-level typed const (`:=` canonical; `=` also parses)
pub const LIMIT: i64 := 1024

fn demo() -> i32 {
    const LOCAL_K := 10            // local const
    x := 42                        // mutable local, inferred i64
    y: u32 := 7u32                 // explicit type
    buf: u8[64] := uninit          // opt-out zero-init
    uninit_val: i32                // definite-assignment checked (E2015 if read uninitialized)
    uninit_val = 1
    (a, b) := (10, 20)             // flat tuple destructuring (works today!)
    0i32
}
```

**Arrays, Slices, VarArrays & `raw {}`** (`parser.py:1984-2088`, `examples/09_syntax_tour.zc:234-241`, `examples/11_soa_simd_magic_div.zc:148-186`):
```zc
arr := [0u32; 16]                  // fixed array u32[16]
fill: u8[8] := [1u8, 2u8, ..0u8]   // prefix + fill
rw: u32[] := arr[0..8]             // mutable slice (NO `mut` keyword!)
ro: const u32[] := arr[0..8]       // read-only slice
va := i64[..16]                    // VarArray with cap 16
va_lit := i64[..][1, 2, 3]         // VarArray literal; supports va.push(x), va.pop(), va.len

raw_val := raw {
    p := as_ptr(arr)               // *u32 (or const *T on const slice/param)
    p2 := ptr_add(p, 2)            // *u32
    raw_write(p2, 99u32)           // requires mutable *T inside raw {}
    raw_read(p2)                   // requires *T inside raw {}
}
// `as_bytes_ptr(buf)` / `as_mut_bytes_ptr(buf)` require u8 buffer, allowed inside `raw {}` or directly in `extern "C"` call args.
```

**Structs, Enums, Flags, Impl, Contracts & Generics** (`parser.py:1393-1790`, `examples/08_udp_fbip_generics.zc`, `examples/09_syntax_tour.zc`, `examples/11_soa_simd_magic_div.zc`):
```zc
struct AutoPt { tag: u8, ts: u64, flag: u8 }         // auto-reordered
extern struct CAbiPt { tag: u8, ts: u64, flag: u8 }  // C-ABI order
packed struct WireHdr { ver: u2, flg: u6, seq: u32 } // bit-packed
soa struct Body { x: f32, y: f32, vx: f32, vy: f32 } // 128B odd-stride SoA in Body[N]
linear struct Handle { fd: i32 }                     // QTT linear struct

struct Box[T] { val: T }                             // bracket generics (canonical)
fn copy_n[const N: usize](dst: &u8[N], const src: u8[N]) { ... }

enum Color: u8 { Red = 1u8, Green = 2u8, Blue = 3u8 }
enum Shape { Empty, Rect(i64, i64) }                 // tagged union enum

flags Perms: u8 { Read = 1u8, Write = 2u8, Exec = 4u8 } // NOT `flags enum`!

impl AutoPt {
    fn new(ts: u64) -> AutoPt { AutoPt { tag: 0u8, ts: ts, flag: 0u8 } }
    fn bump(&self, d: u64) { self.ts += d }          // `&self`, NOT `mut self`!
    fn get_ts(self) -> u64 { self.ts }
}

contract Hashable[T] {
    fn hash(x: T) -> u64
}
fn hash_it[T: Hashable](x: T) -> u64 { hash(x) }
```

**Control flow, `switch`, `region {}`, Closures, `par for` / `par reduce`, Contracts, `extern "C"`, `import`**:
```zc
import "std/io"                    // stdlib module (no `.zc` needed)
import "helper.zc"                 // relative local module

extern "C" {
    fn abs(x: i32) -> i32
}

// `switch` (canonical; NO `match`), `stop`/`next` (NO `break`/`continue`), labeled loops:
outer: for i in 0..8 {
    for j in 0..=4 {
        if j == 2 => next
        if i == 5 => stop outer
    }
}
val := switch opt {
    Some(v) => v
    none => 0                      // both `none` and `None` parse in patterns (`parser.py:3282`)
}

// Scoped arena region:
region {
    tmp := i64[..8]
    tmp.push(1)
}

// Closures (`parser.py:3544-3586`, `examples/06_closures_regions.zc:45,70,76`):
scale := 3
f: fn(i64) -> i64 := |x: i64| -> i64 { x * scale + 1 }
g: fn() -> i64 := || -> i64 { 42 }
// Linear closure capturing `own` resource:
// own clo: fn(i64) -> i64 := |k: i64| -> i64 { ... }

// Proof-carrying parallelism (`parser.py:2933-3023`):
par for i in 0..64 {
    out[i] = i * 2
}
// Optional clause: `par(cpu, threads = 4) for i in 0..n { ... }`
total := par reduce(+) i in 0..64 {
    i * i
}
// Allowed `par reduce` ops: `+`, `*`, `^`, `min`, `max`.

// Static Farkas contracts (`parser.py:1818-1832, 2743-2765`):
fn bounded_inc(x: i64) -> i64 requires(x >= 0) ensures(result == x + 1) {
    x + 1
}
// Loop contracts: `while i < n invariant(0 <= i and i <= n) decreases(n - i) { i += 1 }`
```

### 3.3 New Canonical Syntax Added by M2 (Interface Contract 3 — NOT yet parsed in baseline!)
E2E tests covering M2 features (`F04`, `F05`, `F07`, `F11`, `F13`, `F16–F20`, `F25`) MUST use these exact canonical forms from `PROJECT.md:134-147`:
- `F04`: `const u8[16]` (immutable fixed array), `const Box[i64][]` (const slice of generic struct)
- `F05`: `Box[i64] { val: 42 }` (explicit generic struct literal)
- `F07`: `struct Kw { default: i32, register: i32 }` (C11 keyword struct fields; `extern struct` ABI untouched)
- `F11`: `isize`, `usize`, `1isize`, `1usize`, `isize(x)`, `usize(x)`
- `F13`: `impl[T] Box[T] { fn get(self) -> T { self.val } }`
- `F16`: `defer stmt` and `defer { ... }` (LIFO execution on normal exit, `return`, `?`, `stop`, `next`)
- `F17`: `import "std/fs" as fs` -> `fs.fs_file_exists(...)` / `fs.Type`
- `F18`: `for x in s { ... }`, `for i, x in s { ... }`, and open subslices `a[lo..]`, `a[..hi]`, `a[..]`
- `F19`: `(Type)` grouping, `??T` nested optional (currently `??` lexes as `QUESTION_QUESTION`!), `enum Maybe[T] { Just(T), Nothing }`, `type Word = u64`, `type Pair[T] = (T, T)`
- `F20`: `switch` OR-patterns (`1 | 2 =>`), guards (`n if n > 0 =>`), `flags` matching, `.Variant` shorthand, `while true` divergence, `if (v := res_expr) { ... }` unwrapping `T ! E`
- `F25`: Struct field shorthand `Point { x, y }`, struct update `Point { x: 1, ..prev }`, nested tuple destructuring `(a, (b, c)) := expr`, `\'` escape in `"..."`, embedded-NUL warning in `c"..."`, variadic `extern "C" { fn snprintf(dst: *u8, n: usize, fmt: cstr, ...) -> i32 }` & `&x` out-params.

---

## 4. Diagnostic Codes & Soundness Audit Matrix (`F01–F26`)

| Code | Exit | Current Location(s) | Current Status vs M2/M3 Target Contract |
|---|---|---|---|
| `E1005` | `2` | `parser.py:261,313,...` | Parse error. **F10**: currently NO recursion depth guard in `parser.py:242-252` (deep nesting raises unhandled Python `RecursionError`); M2 replaces with structured `E1005`. |
| `E2004` | `3` | `typecheck.py:1417,...`, `monomorphize.py:2059` | Duplicate definition. **F12**: currently non-`pub` private symbols from two imported modules collide globally with `E2004`; M2 isolates/mangles module-private symbols. |
| `E2008` | `3` | `monomorphize.py:4053,4061,4069` **AND** `typecheck.py:4944,6909` | **Collision bug (F22)**: `monomorphize.py` uses `E2008` for mono recursion limit, while `typecheck.py:4944` (raw ptr cast) & `typecheck.py:6909` (`raw_read`/`raw_write`/`ptr_add` outside `raw {}`) ALSO emit `E2008`! M2 splits `raw {}` requirement to **`E2016`** and reserves `E2008` for mono recursion limit ONLY. |
| `E2012` | `3` | `typecheck.py:7015,7138` | Law of Exclusivity (aliased mutable borrow / slice aliasing). Exists and documented in `diag_explain.py:242-250`. |
| `E2016` | `3` | **Planned (F22)** | New code split from `E2008` for `raw {}` block required (`raw_read`, `raw_write`, `ptr_add`, raw ptr casts). Also added to `diag_explain.py` in M3. |
| `E2050` | `3` | `typecheck.py:5157,5166` | Static OOB index (`arr[N]` on `T[N]`, or negative const index `s[-1]`). Currently **missing** from `diag_explain.py` (added in M3/F22). |
| `E2051` | `3` | `typecheck.py:2479-2506,7630-7651` | `#[memo(N)]` / `#[memo_ring(K)]` validation & purity errors. Currently **missing** from `diag_explain.py` (added in M3/F22). |
| `E3007` | `4` | `qtt_regions.py:444,1144,1173,1809,1888,3525,3716,3735` | Escaping slice / region lifetime violation. **F02**: `qtt_regions.py:2745-2835` currently misses rejecting returned/escaping closures that capture borrowed `SliceTy` (causing ASan `stack-use-after-scope`); M2 enforces `E3007`. |
| `E4002` | `5` | `strict_syntax.py:977` | Legacy syntax rejected under `--strict-syntax`. **F26**: fix duplicate overlapping spans on nested legacy types (`strict_syntax.py:620,650,681,706,734`). |
| `E5101` | `6` | `typecheck.py:8294-9493` | Farkas `par for` disjoint-write violation or illegal control flow (`return`/`stop`/`next`) escaping `par for`. |
| `E5102` | `6` | `typecheck.py:10134,10147` | Non-associative FP `par reduce` (e.g. `par reduce(*)` on `f64`) or non-integer/invalid reduction type. Note: `par reduce(+)` on `f32`/`f64` IS allowed (canonical tree sum, `typecheck.py:10115`). |
| `E5205` | `6` | `contract_verifier.py:2159,2420,3809,4081,4176` | Unproved non-linear contract rejected under `--strict` / `--contracts=strict` (`W5205` warning without `--strict`). Note: `contract_verifier.py:1479` already supports `LDL^T` SOS quadratic proofs (F22 updates `diag_explain.py:513-520` to note `LDL^T` SOS!). |
| `E5601` | `6` | `mem_budget.py` / `driver.py:4361,4428` | Static RAM budget exceeded (`#[ram_budget(...)]` or `--ram-budget N`). |
| `E6003` | `7` | `driver.py:746,2539`, `buildsys.py:1434,1511,2083` | C11 backend compilation / linker / archiver failure. **F07**: currently triggered by C11 keyword struct fields (`default`, `register`). **F14**: currently triggered by raw `ld` on missing `fn main`. |

### Exact Status of F01, F02, F03, F06 Soundness Bugs (Verified in Code)
- **F01 (`par for` TSan race)**: `codegen_c11.py:886-895` (`_can_use_static_storage`) returns `True` at `_parallel_depth == 0`, promoting `>= 4 KiB` local arrays (e.g., `tmp := [0u8; 4096]` inside `par for i in 0..N`) to shared `static _Alignas(128)` across concurrent worker threads! Reproducible with pure-ZC `--sanitize=tsan`!
- **F02 (closure borrowed-slice UAF)**: `qtt_regions.py:2745-2835` does not reject returning a closure `fn(i64) -> i64` that captures a local slice `s := local_arr[0..4]` (passes compile today, crashes ASan `--sanitize=ubasan` with `stack-use-after-scope`!). M2 must reject at compile time with `E3007` (exit `4`).
- **F03 (`as_bytes_ptr` const stripping)**: `typecheck.py:6391` returns `PtrTy(U8_TY)` (`is_const=False`) even when given `const u8[]` (e.g. `"hello"` in `.rodata`), allowing `raw { p := as_bytes_ptr("abc"); raw_write(p, 65u8) }` to compile and SEGFAULT at runtime! M2 returns `const *u8` so `raw_write` is rejected at compile time with `E2001` (exit `3`).
- **F06 (closure capture codegen & env size)**: `codegen_c11.py:782-795` caps `_closure_env_bytes` at `512` bytes and `codegen_c11.py:16974` only checks `sizeof(env) <= sizeof(clo.env)` at runtime (`zc_rt_assert`), instead of compile-time rejection; plus `codegen_c11.py:16795` lacks `zf_` escaping for C11 keywords and mis-emits `&T` captures.

---

## 5. Recommended Tier 1 & Tier 2 Test Assertion Checklist (For E2E-1)

### Harness Requirements (`tests/e2e_suite/harness.py`)
- Always invoke `[sys.executable, str(REPO_ROOT / "bin" / "zc"), ...]` (or `[str(REPO_ROOT / "bin" / "zc"), ...]`) with `env` overriding `ZC_RT_CACHE_DIR` to a runner-scoped temp dir and `PYTHONDONTWRITEBYTECODE=1`.
- Every test runs inside its own `tempfile.TemporaryDirectory(prefix="zc_e2e_")` (`cwd=td`) — zero writes to repo tree.
- Provide helpers:
  - `zc_check(src, *, strict=True, diag="json", extra_args=())` -> `(rc, stdout, stderr, parsed_diags)`
  - `zc_compile_and_run(src, *, strict=True, sanitize="none", extra_args=(), run_args=(), stdin_bytes=None)` -> `(compile_res, run_res)`
  - `zc_fmt_check(src)` -> `(rc, stdout, stderr)`
  - `zc_cli(args, *, cwd=..., env=...)` -> `CompletedProcess`
  - `assert_diag_code(parsed, expected_code, expected_exit=None)` validating both JSON/AI structure AND exit code `0–7`.
  - `has_gcc_tsan()` / `has_gcc_ubasan()` capability guards (probing once at startup — both are `True` on this host!).
  - Pure-ZC helper convention: for `--sanitize=tsan` tests, NEVER import `std/io` (use exit codes to verify values).

### Tier 1 Checklist (Feature Happy Paths — Strict Canonical Syntax + `zc fmt --check`)
- **A1 Core Types, Generics & Syntax (`tier1_core_lang.py`)**:
  1. `F04`: `const u8[8]` immutable fixed array reads + `const Box[i64][]` generic const slice param (compile + run under `--strict-syntax`).
  2. `F05`: Explicit generic struct literal `Box[i64] { val: 42 }` and multi-param `Pair[i64, u8] { a: 1, b: 2u8 }`.
  3. `F07`: Struct with C11 keyword fields (`default`, `register`, `volatile`, `auto`) compiles cleanly under GCC/Clang `-Werror` without `E6003`; `extern struct` keeps exact C ABI `sizeof`.
  4. `F11`: `isize` & `usize` variables, casts, arithmetic, and `1usize` / `1isize` / `-5isize` literals.
  5. `F13`: Generic `impl[T] Box[T]` with `self` and `&self` methods + static constructor.
  6. `F19`: `(Type)` grouping, `??i64` nested optional (`Some(Some(7))`, `Some(none)`, `none`), generic `enum Maybe[T] { Just(T), Nothing }`, `type Id = u64` / generic `type Alias[T]`, `VarArrayType`/`ChanType` cap preservation.
  7. `F25`: Struct field shorthand `Pt { x, y }`, struct update `Pt { x: 10, ..p }`, nested tuple destructuring `(a, (b, c)) := (1, (2, 3))`, `\'` inside `"it\'s"`, variadic `extern "C"` `snprintf` + `&out` param.
  8. **A3 Safe Happy Paths**: `par for` with `>= 4 KiB` local scratch array passing under `--sanitize=tsan` (`F01`), non-escaping closure capturing slice & value (`F02`/`F06`), `as_bytes_ptr` on `const u8[]` passed to `const *u8` read-only extern (`F03`), safe arithmetic & non-zero division (`F09`), large `.bss`-promoted non-`main` buffer scope hygiene (`F31`).
- **A2 Control Flow, Pattern Matching & Modules (`tier1_control_modules.py`)**:
  1. `F08`: `switch` matching top-level & local `const` identifiers (distinguishing match vs non-match, NOT catch-all!), integer/byte/range patterns.
  2. `F12`: Two imported modules each defining a private (non-`pub`) helper with the same name `fn helper() -> i32` coexist without `E2004`.
  3. `F16`: `defer` LIFO execution across normal block exit, early `return`, `?` error propagation, `stop`, and `next`.
  4. `F17`: `import "mod.zc" as m` qualified `m.fn(...)` / `m.Type` access alongside backward-compatible bare `import`.
  5. `F18`: `for x in s`, `for i, x in s` over slice / fixed array / `T[..]`, plus open subslices `a[2..]`, `a[..3]`, `a[..]`.
  6. `F20`: `switch` OR-patterns (`1 | 2 | 3 =>`), guards (`n if n > 10 =>`), `flags` matching, `.Variant` shorthand, `while true { ... stop }`, `if (v := res) { ... }` unwrapping `T ! E`.
- **A4 CLI/Tooling, A5 Stdlib, A6 Peak-RAM, A7 Docs (`tier1_cli_stdlib_docs.py`)**:
  1. `F21`: `zc check <file.zc>`, `zc check` on `zc.toml` project, `zc init`/`build`/`run`/`test`/`clean` lifecycle, `zc build --tiny`, `--contracts=strict`, `--ram-budget`, `--no-fusion`, `--diag=json`.
  2. `F22`: `zc explain --list`, `zc explain E2016`, `zc explain E2050`, `zc explain E2051`, `zc explain E5205` (mentions `LDL^T`), canonical `Type.pretty()` (`const u8[]`, `u8[]`, `?i64`, `i64 ! i32`, `*u8`, `const *u8`) in error messages.
  3. `F26`: `zc fmt --check` idempotence on `c ? a? : b?`, multiline contracts, and new M2 syntax (`defer`, `import ... as`, `for x in s`, `switch` OR/guards); `zc lsp` JSON-RPC `initialize` + `documentSymbol`/`references`/`rename`/`signatureHelp`.
  4. `F23/F24`: Smoke tests for upgraded `std/{io,env,fs,fmt,string,time,net,json}` + new `std/{math,mem,collections,path,rand,hash,testing}` (stdin/stderr, env/cwd, 0-byte `fs_write_file`, remove/rename/mkdir/File, float fmt, TCP/UDP loopback).
  5. `F15/F27/F28/F29/F30`: Peak RSS (`ru_maxrss`/`VmHWM`) & `.bss` size check (`size`/`readelf`) on minimal `std/io` program (`print_i64` zero-printf, selective shim gating -> tiny `.bss`, `--emit-lib` no `8.29 MiB` `.bss` leak).
  6. `F32/F33/F34`: `python3 -B scripts/zc_ci_verify.py --zero-malloc-audit --check-docs-truth` exits `0`; presence & non-empty sections of `docs/{syntax,cli,stdlib,diagnostics,memory_and_benchmarks,bridge,cldms,ultra_memory}.md`.

### Tier 2 Checklist (Boundary, Corner & Negative Soundness Cases)
- **Soundness & Safety (`tier2_soundness_safety.py`)**:
  1. `F01`: `par for` with `>= 4 KiB` local buffer under `--sanitize=tsan` (must pass race-free); plus `par for` colliding writes rejected with `E5101` (exit `6`), and non-associative FP `par reduce(*)` rejected with `E5102` (exit `6`).
  2. `F02`: Returning a closure capturing a local slice MUST be rejected at compile time with `E3007` (exit `4`) — never compile into ASan UAF!
  3. `F03`: `raw { p := as_bytes_ptr("hello"); raw_write(p, 65u8) }` MUST be rejected at compile time with `E2001` (exit `3`) because `as_bytes_ptr` on `const u8[]` returns `const *u8`!
  4. `F04`: Mutating `const a: u8[4]` or `const s: Box[i64][]` rejected at compile time (`E2001`, exit `3`).
  5. `F05`: Wrong generic arity on `Box[i64, i64] { val: 1 }` rejected at compile time (`E2001`, exit `3`).
  6. `F06`: Closure capturing `&T` / C11 keyword variable works cleanly; oversized closure capture env (`> ZC_CLOSURE_ENV_MAX`) rejected at **compile time** (non-zero compile error, not silent runtime abort).
  7. `F09`: Static `const X := 1 / 0`, `1 / 0`, `1 << 64`, `const Y: u8 := 300` rejected at compile time (`E2010`/`E2001`); runtime `x / 0`, `INT64_MIN / -1`, OOB shift `x << 64` exhibit safe defined behavior under `--sanitize=ubsan` (no UBSan trap / SIGFPE crash or defined trap per M2 contract).
  8. `F10`: Deeply nested expression `((((...1...))))` (e.g. 500 levels) returns clean structured **`E1005`** (exit `2`), NOT Python `RecursionError` traceback!
  9. `F14`: Absurd static BSS array `[0u8; 9999999999999]` rejected cleanly at compile time (not OOM/ld crash); missing `fn main` in binary mode produces a clean frontend diagnostic (NOT raw GNU `ld: undefined reference to 'main'`).
  10. Exclusivity `E2012` (aliased mutable slice args, exit `3`), static OOB `E2050` (`arr[4]` on `i64[4]`, exit `3`), `raw {}` gate `E2016` (`raw_read`/`raw_write`/`ptr_add` outside `raw {}`, exit `3`), monomorphization recursion limit `E2008` (exit `3`), `#[memo]` violation `E2051` (exit `3`), `--contracts=strict` unproved non-linear `E5205` (exit `6`), `--ram-budget` exceeded `E5601` (exit `6`).
- **Parser, CLI, Stdlib & Docs Boundaries (`tier2_parser_cli_stdlib_docs.py`)**:
  1. `F08`: Out-of-range `LitPat` in `switch` on `u8` (e.g. `300 =>`) rejected with `E2002`/`E2010` (exit `3`); malformed `ident:{` inside `switch` pattern returns clean `E1005` (exit `2`), not internal AST crash!
  2. `F12`: Importing a module containing legacy `let x = 1` with `--strict-syntax` MUST reject with `E4002` (exit `5`); accessing non-`pub` symbol from imported module rejected with `E2009` (exit `3`).
  3. `F22/F26`: `--diag=ai`, `--diag=json`, `--diag=sarif` schema validity on every error category; nested legacy syntax `Option<Slice<i64>>` under `--strict-syntax` produces non-overlapping `E4002` spans; `zc fmt --check` returns exit `1` on unformatted code and `0` after `zc fmt`; `zc explain` rejects unknown code with exit `1`; `zc explain` examples contain no legacy `mut`/`<T>`/`::` or phantom `#[fast_math]`.
  4. `F23/F24`: Stdlib error/edge paths — `fs_write_file` with 0 bytes creates empty file; `fs_read_file_into` into too-small buffer returns `Err(FS_ERR_RANGE)`; `env_get` missing var / small buffer; `json` invalid `\uXXXX` rejected; `fmt` overflow sticky flag; `str_parse_i64` overflow / `INT64_MIN` / empty.
  5. `F32/F33/F34`: Every standalone ` ```zc` fenced snippet in `docs/syntax.md` and `README.md` passes `./bin/zc --check-only --strict-syntax` (0 false syntax).
