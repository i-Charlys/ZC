# Adversarial Challenger 2 Handoff (`e2e1_iter1_challenger_2`)

**Wave**: E2E-1 Parallel Verification Wave  
**Scope Audited**: `tests/e2e_suite/harness.py`, `tests/e2e_suite/tier1_cli_stdlib_docs.py`, `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py`, `tests/e2e_suite/tier2_soundness_safety.py` (A6), Peak-RAM/ELF probes, LSP client, Markdown block classifier, Contract §2 signatures, and repo/temp hygiene.  
**Isolation**: Zero repository files modified. All adversarial probes ran inside dedicated `mktemp -d /tmp/zc_chal2_*` directories and were deleted unconditionally (`CHAL2_TMP_CLEAN` verified).

---

## Executive Summary

Adversarial probing uncovered **7 material defects** (2 CRITICAL, 5 HIGH) plus **4 MEDIUM hardening gaps** across Peak-RAM testing, repo working-tree pollution, Markdown block classification, documentation anti-drift checks, `zc explain` auditing, LSP/formatter assertions, and M4 stdlib forward-compatibility.

On the positive side, the core infrastructure primitives (`measure_peak_rss_kib` C `posix_spawn`+`wait4` launcher, `measure_elf_bss_bytes` across `.o`/`.a`/`.so`/`-fdata-sections`, `_lsp_frame`/`lsp_session_exchange` UTF-8 framing & zombie-free shutdown, and character-for-character Contract §2 ABI signatures) are fundamentally sound.

---

## Material Defects Found (Must Fix Before E2E-1 Sign-Off)

### D1 [CRITICAL — FALSE POSITIVE]: `T1_A6_02` masks the exact `F27` `printf` `+128 KiB` RSS bloat via `wrap_malloc=True`
- **Location**: `tests/e2e_suite/tier1_cli_stdlib_docs.py:995-1023` & `tests/e2e_suite/harness.py:114-122`
- **Defect**: `T1_A6_02_print_i64_no_printf_peak_rss` passes BOTH `wrap_malloc=True` AND `measure_rss=True` in the same `zc_compile_and_run` call (`tier1_cli_stdlib_docs.py:1001-1002`), while comparing against `session.get_baseline_noio_rss_kib()` (which compiles with `wrap_malloc=False`).
  - `wrap_trap.c` (`harness.py:117-121`) installs a `__attribute__((constructor))` that executes `setvbuf(stdout, NULL, _IONBF, 0);` before `main()`.
  - Because `stdout` is forced unbuffered before `main()` runs, even the **unfixed glibc `printf()` implementation** of `zc_std_print_i64` never allocates glibc's stdio buffer/heap arena, drops from `512 KiB (+128 KiB)` to `384 KiB (+0 KiB)`, and exits `0` without tripping `__wrap_malloc`!
  - Thus `T1_A6_02` **passes falsely even when `F27` is completely unimplemented**!
- **Exact Reproducer & Output** (`/tmp` probe via `measure_peak_rss_kib` on old `printf("%s: %" PRId64 "\n", ...)`):
  ```text
  noio baseline              : med=384 KiB samples=[384, 384, 384]
  old printf WITHOUT wrap    : rc=0 med=512 KiB (delta=+128 KiB) samples=[512, 512, 512]
  old printf WITH wrap_trap.c: rc=0 med=384 KiB (delta=+0 KiB)   samples=[384, 384, 384] -> T1_A6_02 limit=416 KiB -> FALSE PASS=True
  ```
- **Required Fix**: Measure Peak RSS on an **unwrapped** end-user binary (`wrap_malloc=False, measure_rss=True`) so it matches real user binaries and `get_baseline_noio_rss_kib()`, and run the `--wrap=malloc` zero-heap assertion in a separate `zc_compile_and_run(..., wrap_malloc=True, measure_rss=False)` call.

---

### D2 [CRITICAL — REPO WORKING-TREE POLLUTION]: `T1_A6_06` writes `benchmarks/__pycache__/*.pyc` inside the repository
- **Location**: `tests/e2e_suite/tier1_cli_stdlib_docs.py:1218-1223`
- **Defect**: `T1_A6_06_benchmark_honest_memory_metrics_and_c1_fix` invokes:
  ```python
  run_cmd([sys.executable, "-B", "-m", "py_compile", str(bench_path)], cwd=REPO_ROOT, ...)
  ```
  `py_compile` ignores `-B` and `PYTHONDONTWRITEBYTECODE=1`, writing `benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc` directly into the repository working tree on every Tier 1 run. This violates `TEST_INFRA.md §1.3` ("Zero Working-Tree Pollution") and `GEMINI.md` ("Never commit ... `__pycache__`").
- **Live Evidence**:
  ```text
  find tests/e2e_suite benchmarks -name '__pycache__'
  -> benchmarks/__pycache__
  -> [('zc_vs_c_vs_rust.cpython-312.pyc', 1797367582.0914261)]
  ```
- **Required Fix**: Replace `py_compile` with in-memory `ast.parse(bench_path.read_text(encoding="utf-8"), filename=str(bench_path))` (or `py_compile.compile(..., cfile=str(td_path / "bench.pyc"))` inside `session.tempdir()`). Also remove the already-created `benchmarks/__pycache__` artifact during remediation.

---

### D3 [HIGH — CLASSIFIER BUG]: `extract_zc_code_blocks` strips `"C"` before matching `extern "C"`, misclassifying all `extern "C"` blocks as `FRAGMENT`
- **Location**: `tests/e2e_suite/harness.py:573-575, 616, 640-645, 665-683`
- **Defect**:
  1. `extract_zc_code_blocks` runs `stripped = _strip_zc_comments_and_strings(code)` (`harness.py:665`), which replaces every string literal — including `"C"` in `extern "C"` — with `" "` (`harness.py:575`).
  2. `_has_fragment_ellipsis(stripped)` (`harness.py:640-645`) then runs `re.sub(r'extern\s+"C"\s*\{[^}]*\}', "", stripped_code, flags=re.S)`. Because `"C"` is gone, **this regex NEVER matches**, so EVERY valid standalone ` ```zc` block containing `extern "C"` variadics (`fn snprintf(..., ...)`) is misclassified as `FRAGMENT` (`placeholder ellipsis '...'`) and silently skipped by `T1_A7_02` and `T2_A7_02`!
  3. `_TOP_LEVEL_ITEM_RE` (`harness.py:616`) checks `r'extern\s+"C"'` against `first_line` from `stripped` (`"extern   {"`). **This regex ALSO NEVER matches**, so EVERY standalone ` ```zc` block starting with `extern "C" { ... }` (even without variadics!) is misclassified as `FRAGMENT` (`non-top-level starter 'extern   {'`)!
  4. Minor: Line 654 regex `r"^```zc([^\n]*)\n(.*?)^```"` misses indented fenced ` ```zc` blocks inside Markdown lists (dropped completely in Probe 6).
- **Exact Reproducer Output** (Probe 6 in `/tmp`):
  ```text
  blk#0 (extern "C" { fn snprintf(..., ...) } + fn main): kind=FRAGMENT reason='placeholder ellipsis `...`'
  blk#1 (fn helper() + extern "C" { fn snprintf(..., ...) }): kind=FRAGMENT reason='placeholder ellipsis `...`'
  blk#2 (extern "C" { fn puts(s: cstr) -> i32 } + fn main): kind=FRAGMENT reason='non-top-level starter `extern   {`'
  blk#8 (indented ```zc inside Markdown bullet list): NOT EXTRACTED (9/10 blocks returned)
  ```
- **Required Fix**: Match `extern "C"` on comment-stripped (pre-string-stripped) text or replace string literals with `""` while preserving `"C"` (or match `extern\s+(?:"C"\s*)?\{` in `_TOP_LEVEL_ITEM_RE` and `_has_fragment_ellipsis`), and allow optional leading indentation on Markdown fences (`^[ \t]*```zc...`).

---

### D4 [HIGH — FALSE POSITIVE]: `T2_A7_01` and `T2_A7_06` miss `@virtual`/`bitpacked struct`/`aosoa`/`#[fast_math]` false claims in Markdown prose
- **Location**: `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:895-910` (`T2_A7_01`) and `:1027-1034` (`T2_A7_06`)
- **Why `T2_A7_01` passed on baseline**: `T2_A7_01` ONLY calls `check_zc_block_hygiene(blk)` on fenced ` ```zc` blocks in `README.md` and `docs/syntax.md`. It **never scans Markdown prose or inline code ticks** (`` `@virtual` ``, `` `bitpacked struct` ``, `` `aosoa` ``, `` `#[fast_math]` ``) outside fenced blocks!
- **Exact Reproducer Output** (Probe C):
  - Synthetic `docs/syntax.md` containing prose: ``ZC supports `@virtual` annotations, `bitpacked struct Foo { x: u3 }`, `aosoa struct Bar {}`, and `#[fast_math]` attributes`` + valid `fn main() -> i32 { 0i32 }`:
    ```text
    T2_A7_01 on prose with @virtual + bitpacked struct + aosoa + #[fast_math]: violations=[] (FALSE PASS!)
    ```
  - Worse, in `T2_A7_06` (`tier2_parser_cli_stdlib_docs.py:1027-1034`), `docs/ultra_memory.md` has **0 ` ```zc` blocks** (`len(extract_zc_code_blocks(ultra_txt)) == 0`), ALREADY contains `"mem_budget.py"` at line 110, and makes unqualified prose claims for `@virtual` (line 128) and `bitpacked struct` (line 142). So `T2_A7_06`'s `ultra_memory.md` sub-check **already passes vacuously on baseline** without verifying the `F34` requirement to clarify that `@virtual`/`bitpacked struct`/`q8.4` are `mem_budget.py` planner/codegen concepts rather than ZC parser syntax!
- **Required Fix**:
  - In `T2_A7_01`: Scan prose + inline code of `docs/syntax.md` and `README.md` (excluding explicit "not part of ZC syntax / legacy / removed" disclaimer lines if needed, or strictly forbidding `@virtual`, `bitpacked struct`, `aosoa`, `#[fast_math]`).
  - In `T2_A7_06`: Explicitly assert `docs/ultra_memory.md` documents the separation between `mem_budget.py` planner/C11 codegen (`@virtual` / `bitpacked struct` / `q8.4`) and the ZC frontend parser (e.g., matching `"not"`/`"parser"`/`"planner"`/`"mem_budget"` alongside `@virtual`/`bitpacked struct`, not merely `"mem_budget" in ultra_txt`).

---

### D5 [HIGH — FALSE NEGATIVE ON VALID M3]: `T2_A4_05` falsely rejects legitimate `E5501` (Rust `Vec<u8>`) and `W4002` (legacy syntax warning), while skipping `E4002`'s own `fix` line (`mut T[]`)
- **Location**: `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:453-470`
- **Defect**:
  1. Line 455 applies `r"\b(?:Box|Wrap|Vec|Pair|Slice|MutSlice|Result|Option|VarArray|ptr)<"` to every code except `E4002`.
  2. **`E5501`** (`zclang/diag_explain.py:574`) explains `zc bridge` rejecting **Rust** non-C-ABI types with a Rust `bad=` example: `pub struct BadMsg { name: String, data: Vec<u8> }`. Flagging `Vec<` on `E5501` is a **guaranteed false negative** even after M3 finishes `F22`!
  3. **`W4002`** (`zclang/diag_explain.py:696-703`) is the legacy-syntax warning sibling of `E4002` whose `cause=` legitimately lists `Slice<T>`. Line 466 only exempted `E4002` (`if code != "E4002":`), forgetting `W4002` — another **guaranteed false negative**!
  4. Conversely, exempting the entirety of `E4002` ignores `E4002`'s `fix:` line (`zclang/diag_explain.py:408`), which currently still recommends legacy `mut T[]`!
- **Performance note**: `T2_A4_05` also takes **`39.83s`** (measured live) because it spawns ~80–100 separate `./bin/zc explain <code>` Python processes.
- **Required Fix**: For `E4002` and `W4002`, exempt `cause`/`bad` sections while still auditing `good`/`fix` for canonical syntax (no `mut T[]` / `<T>`). For `E5501`, exempt Rust `Vec<` in `bad`/`cause` (or check only ZC code sections).

---

### D6 [HIGH — BRITTLE / FALSE-PASSING REGEXES IN A6 & A7]
Multiple A6/A7 assertions already false-pass on unmodified stale baseline files:
1. **`T1_A7_05` (`tier1_cli_stdlib_docs.py:1467-1484`)**: Live Lean `#print axioms` counts (`bridge=21+12=33`, `cldms=19/19/14`, `ultra_v2=13`) **already match stale baseline docs** (which still claim `17/17` and `16/13/6`!):
   ```text
   bridge.md baseline match for '21': ...'Bear (`P1 = 2013265921`) and KoalaBear (`P2 ='...
   bridge.md baseline match for '12': ...'of Exclusivity (`E2012`), C11 `restrict` audi'...
   bridge.md baseline match for '33': ...'Bear (`P2 = 2130706433`) moduli packed as `(h'...
   cldms.md  baseline match for '19': ...'0.71 µs` (dense) | `19.98 µs` / `38.11 µs`'...
   cldms.md  baseline match for '14': ...' `5.00` bpw) | `190.14 µs` (`4096 KB` FP32'...
   ultra_memory.md has '13' already? True (bit `13..15` at L97), has 'mem_budget'? True (L110)
   ```
   **100% of `T1_A7_05`'s `docs/cldms.md` checks ALREADY PASS on stale baseline `docs/cldms.md`!**
   - **Fix**: Anchor theorem counts to their Lean module names on the same line/sentence (e.g. `ZcBridgeAntiToctou\.lean.*?\b21\b`, `ZcCldsmAlgebra\.lean.*?\b19\b`, `ZcSubBitCodec\.lean.*?\b19\b`, `ZcAiInferCert\.lean.*?\b14\b`, `ZcAiUltraMemV2Cert\.lean.*?\b13\b`).
2. **`T1_A7_01` (`tier1_cli_stdlib_docs.py:1349`)**: `("switch OR-pattern", r"\bswitch\b")` only checks for the word `switch`, NOT OR-patterns (`| ... =>`)! Baseline `docs/syntax.md` has `switch` without OR-patterns and passes this check.
3. **`T1_A6_06` (`tier1_cli_stdlib_docs.py:1236`)**: `("Memory-Time MiB*s", r"mib")` matches existing `# B6: Byte scan 2 MiB x 20 = 40 MiB` (`benchmarks/zc_vs_c_vs_rust.py:928`) on baseline! Should match `mib[·*\s\-\.]*s|memory.?time` and check for actual `wait4`/procfs measurement helper code.
4. **`T2_A7_04` (`tier2_parser_cli_stdlib_docs.py:979`)**: `rf"\b(?:std/)?{re.escape(m)}\b"` makes `std/` optional, so ordinary English prose containing words like `path`, `hash`, `time`, `string`, `math`, `collections`, `testing`, `net`, `io` passes with `missing=[]` (verified in Probe `task-94`). Require explicit `std/{m}`!
5. **`T1_A7_04` (`tier1_cli_stdlib_docs.py:1443-1448`)**: Bare `\b{sc}\b` and `\b{code}\b` (for `0..7`) match ordinary prose words (`check`, `run`, `test`, `build`, `clean`, `fix`, `pack`) and dates/versions; anchor to `zc <subcmd>` and exit-code table context.

---

### D7 [HIGH — VACUOUS PASSES & BRITTLE DISCOVERY IN A4 & A5]
1. **`T1_A5_04` float formatter discovery (`tier1_cli_stdlib_docs.py:608-634`)** (note: float discovery lives in `T1_A5_04`, not `T1_A5_06`):
   - `re.search(r"pub\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*\bf64\b[^)]*)\)", fmt_text)` does not strip comments, does not check that param 1 is `&FmtBuf` or return type is `bool`, and breaks on valid M4 signatures (verified in Probe 4):
     - `prec: u8` or `prec: usize` -> emits bare `2` (`i64`), causing a **false-negative type error**!
     - Any helper `pub fn fmt_f64_is_nan(x: f64) -> bool` defined before the formatter -> matches 1-param fn and fails with `FAIL(len=1)`!
     - Comment containing `// pub fn ... f64 ...` -> matched falsely!
   - **Fix**: Strip comments first, iterate `re.finditer` to find a `pub fn` taking `&FmtBuf` + `f64` (2 or 3 params) returning `bool`, and parse the exact integer suffix (`u8`/`i8`/`u16`/`i16`/`i32`/`u32`/`i64`/`u64`/`usize`/`isize`) after `:` on param 3.
2. **`T1_A5_09` 7 new M4 pure-ZC modules (`tier1_cli_stdlib_docs.py:853-885`)**:
   - Passes **vacuously** on 50-byte comment-only stub files (`// std/math.zc — placeholder module for math library\n`) because it only checks `len >= 40`, no `malloc(`, `import "std/{mod}"` with an empty `main() { 0i32 }`, and `zc fmt --check` — never checking `pub fn` presence or compiling/running any exported function!
   - **Fix**: Assert each module exports `pub fn` definitions (e.g., `>= 2` `pub fn` declarations per module), has zero legacy syntax under `--strict-syntax`, and compiles cleanly when imported (plus in Tier 3/4 once M4 APIs exist, exercise real calls).
3. **`T1_A4_06` LSP assertions (`tier1_cli_stdlib_docs.py:259-368`)**:
   - For `textDocument/references` (id 3), `textDocument/rename` (id 4), and `textDocument/signatureHelp` (id 5), only checks `"result" in resp` and `"error" not in resp`. A stub returning `{"result": null}` or `{"result": []}` **passes falsely**!
   - Also does NOT genuinely test `zc.toml` `include_dirs = ["src"]`, because `helper.zc` sits in `src/` alongside `src/main.zc` (same parent dir resolves without `zc.toml`!), and never verifies `textDocument/publishDiagnostics` reports 0 errors.
   - **Fix**: Put `helper.zc` in a sibling directory (`lib/helper.zc`) with `include_dirs = ["lib"]`, verify `publishDiagnostics` has 0 error diagnostics, `references` returns `>= 2` locations, `rename` returns workspace edits containing `"calc_val"`, and `signatureHelp` returns non-empty `signatures`.
4. **`T1_A4_05` formatter contract indentation (`tier1_cli_stdlib_docs.py:213-257`)**:
   - Title claims to test multiline contracts indentation, yet lines 244–256 only assert `"c ? a? : b?" in formatted1` and idempotence — never asserting that `requires(true)` is indented (`"\n    requires(true)\n"`).

---

## Medium Hardening Notes & Answers to Specific Mission Questions

### M1. Contract §2 `extern "C"` Audit (`T1_A5_*`, `T2_A5_*` vs `PROJECT.md:97-132`)
- **Character-for-character match**: All 27 Contract §2 `extern "C"` declarations across `T1_A5_01`, `T1_A5_02`, `T1_A5_03`, `T1_A5_06`, `T1_A5_07`, `T2_A5_01`, `T2_A5_04`, `T2_A5_05`, `T2_A5_06` match `PROJECT.md:97-132` and `csrc/zclang_std_shim.c` **100%** (names, param types, `const *u8` vs `*u8`, return types, `-1`/`-2`/`-22` error codes).
- **Forward-compatibility hazard (Probe 3)**: ZC allows duplicate `extern "C"` declarations when types match exactly (even with different parameter names: Probe 3a/3b `rc=0`), **BUT rejects type mismatches with `E2004: duplicate function declaration`** (Probe 3c `rc=3`). If M4 wraps `zc_std_file_open` or `zc_std_tcp_listen_ipv4` with `opaque` handle types in `stdlib/std/{fs,net}.zc` (following existing `std/net.zc` `UdpSocket`), redeclaring `fn zc_std_tcp_listen_ipv4(...) -> i64` in the same file as `import "std/net"` will fail with `E2004`! Recommend isolating direct Contract §2 C-ABI shim tests (without `import "std/fs"` / `import "std/net"`) from high-level `std/fs` / `std/net` wrapper tests. Also close `u_sock` via `zc_std_tcp_close(u_sock)` in `T1_A5_07:759`.

### M2. Why Tier 2 `A5` Took `109.41s`
- Live measurement (`task-94`): a single uncached `gcc -std=c11 -O2 -fsanitize=undefined,address -c csrc/zclang_std_shim.c` takes **`17.82s`** on an unloaded host (`22.91s` at `-O3` in `T2_A6_03`).
- In Tier 2 `A5`, `T2_A5_01`, `T2_A5_04`, `T2_A5_05` (2 separate compiles: `src_eof` and `src_full`), `T2_A5_06`, and `T2_A5_07` all pass `sanitize="ubasan"`. During the worker's run, concurrent M1 edits to `csrc/zclang_std_shim.c` / headers busted `ZC_RT_CACHE_DIR`'s SHA-256 hash (`zclang/driver.py:1885-1888`), triggering ~6 full `ubasan` shim recompiles (`~6 × 18s ≈ 108s`).
- **Recommendation**: Combine `T2_A5_05`'s two binaries (`src_eof` + `src_full`) into one binary parameterized by `run_args` to eliminate a redundant ASan+UBSan compile, and raise `zc_compile_and_run`'s default compile timeout from `60.0s` to `90.0s` when `sanitize != "none"` to prevent flaky timeouts under CI load prior to M3 selective shim gating.

### M3. `T1_A6_01` No-Lean Guard Bypass on Hosts with `~/.elan` (`tier1_cli_stdlib_docs.py:966-968`)
- `T1_A6_01` strips `lean` from `PATH`, but `tests/test_compiler_core.py:710-716` checks `Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"` **before** `shutil.which("lean")`. On any machine where Lean 4.36.0 is installed in `~/.elan`, `T1_A6_01` never exercises the no-Lean guard unless `env_nolean["HOME"] = str(td_path)` is also set.

### M4. `measure_peak_rss_kib` Trailer Spoof & `T1_A6_05` Substring Check
- `harness.py:406-407`: `re.search(r"__ZC_WAIT4_RC=(-?\d+)", res.stderr)` matches the *first* occurrence rather than anchoring to end-of-stderr (`$`). Probe 1 (`c_stderr_spoof`) proved child stderr printing `__ZC_WAIT4_RC=99\n__ZC_WAIT4_MAXRSS_KIB=1\n` spoofed `rc=99, med=1 KiB` instead of `rc=7, med=384 KiB`. Anchor both groups to `\n?$` at the end of `res.stderr`.
- `tier1_cli_stdlib_docs.py:1134-1136` (`T1_A6_05`): `"zc_boot_arena_carve_aligned" not in arena_hdr` passes even on a comment; also never checks single-region `ZcSwissMap` struct layout or compact `< 128 B` alignment behavior.

---

## Verified-Good Components (Probed & Confirmed)

1. **`measure_peak_rss_kib` C `posix_spawn` + `wait4` launcher (`harness.py:85-112, 376-420`)**:
   - Accurately distinguishes sub-MiB footprints with 0 KiB variance and **no Python `fork()` 11.5 MiB floor**:
     - `c_min`: `384 KiB` `[384, 384, 384]`
     - `c_touch_128k`: `512 KiB` `[512, 512, 512]`
     - `c_touch_512k`: `896 KiB` `[896, 896, 896]`
     - `c_touch_2m`: `2432 KiB` `[2432, 2432, 2432]`
     - `c_printf` (unwrapped): `512 KiB` vs `c_fwrite`: `384 KiB`
   - Cleanly reports non-zero exit codes (`c_rc42 -> rc=42`) and signals (`c_sigabrt -> rc=134`), preserves stderr without trailing newline (`c_stderr_nonl -> 'hello_err'`), and cleans up its temp binary on session exit.
2. **`measure_elf_bss_bytes` & `readelf_bss_bytes` (`harness.py:502-549`)**:
   - Probe 2 confirmed exact `.bss` detection across plain `.o` (`8,390,656 B`), `-fdata-sections` `.o` (`8,390,656 B`), multi-member `-fdata-sections` `.a` (`9,439,232 B`), and `-fdata-sections` `.so` (`9,439,264 B`) — catching `.bss.g_zc_uring_pool` in all formats. (Minor note: `readelf_bss_bytes` skips `_Thread_local` `.tbss`, whereas primary `size -B` catches it at `4,194,304 B`.)
3. **`lsp_session_exchange` (`harness.py:738-795`)**:
   - Probe 5 confirmed exact UTF-8 byte `Content-Length` framing (`"héllo — café 日本語"` roundtrip exact), multi-header tolerance (`Content-Type` + `Content-Length`), clean `shutdown`/`exit` handshake (`rc=0`), and **zero lingering/zombie `zc lsp` processes**. (Minor: wrap `json.loads` at `harness.py:765` to raise `E2EFailure` rather than `INTERNAL_HARNESS_ERROR` on malformed server frames.)
4. **`T2_A4_06` (`strict_syntax.py` overlapping spans)**: Verified against `zclang/strict_syntax.py:706` (`i += 1` after `_canonicalize_type_fragment` on `Option<Slice<i64>>` genuinely emits overlapping edits) — test is valid.
5. **`T2_A6_03` / `T2_A6_04` / `T2_A6_05`**: Executed live against M1's updated `csrc/zclang_std_shim.c` — all 3 PASS cleanly (`22.91s`, `0.51s`, `1.16s`).

---

VERDICT: CHALLENGE_FAILED
