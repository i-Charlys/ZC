# Secondary Reviewer Handoff (`e2e1_iter1_reviewer_secondary`)

**Scope**: E2E-1 Parallel Verification Wave — Deep Code/Syntax Audit + Target-Scoped Independent Verification of `TEST_INFRA.md` and `tests/e2e_suite/*` (Infra + Tier 1 + Tier 2).  
**Mandate**: Strictly read-only on all repository files; wrote ONLY this `handoff.md`.

---

## 1. Executive Summary

- **Architecture & Opaque-Box Hygiene**: All 8 files under `tests/e2e_suite/` parse cleanly via `ast.parse`, use 100% Python 3 stdlib, and have **0 `zclang` imports**. Runner CLI contract (`--tier`, `--filter`, `--verbose`, exit codes `0`/`1`/`2`, summary tables) matches `TEST_INFRA.md §4`. All 34 features `F01`–`F34` are covered across Tier 1 (`56` tests) + Tier 2 (`51` tests) = `107` tests with `≥ 6` tests per area `A1`–`A7` in both tiers and zero skip/xfail hacks.
- **Canonical ZC Syntax**: Every positive `.zc` snippet uses strict canonical ZC syntax (`:=`, `T[]` mutable slice with no `mut`, `const T[]`, `?T`, `T ! E`, `*T`/`const *T`, `switch`, `stop`/`next`, `.`) and runs under `strict=True` (`--strict-syntax`).
- **Blocking Defects Found (3)**:
  1. **Working-tree pollution (`benchmarks/__pycache__`)** caused by `T1_A6_06` invoking `python3 -B -m py_compile benchmarks/zc_vs_c_vs_rust.py` in-place (`tests/e2e_suite/tier1_cli_stdlib_docs.py:1218-1223`). Independently verified `benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc` now exists in the repo!
  2. **Broken runtime oracle & missing `&T` capture in `T1_A3_04` (F06)** (`tests/e2e_suite/tier1_core_lang.py:467-488`): `ctr := Counter { value: 10 }` is a by-value local, NOT `&Counter`. In ZC, closures capture local values by copy (`codegen_c11.py:16972`), so `r2 == 35` and `ctr.value == 10` (never `50`). Empirically confirmed: removing the C11-keyword names compiles with `rc=0` and fails at runtime (`rc=12`). Even after M2 fixes F06 100%, `T1_A3_04` will permanently fail AND never tests `&T` capture emission.
  3. **Documentation phantom-claim blind spots in `T2_A7_01` & `T2_A7_06`** (`tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:895-910`, `1027-1033`): `T2_A7_01` inspects ONLY ` ```zc ` blocks in `docs/syntax.md` and `README.md` (ignoring prose, Markdown tables, headings, and untagged blocks where `@virtual`/`bitpacked struct`/`aosoa`/`#[fast_math]` claims can appear), and `T2_A7_06`'s `docs/ultra_memory.md` check is vacuous (`extract_zc_code_blocks` returns **0 blocks** on `docs/ultra_memory.md`, while its real `@virtual` / `bitpacked struct` claims are in prose/headings at `docs/ultra_memory.md:128,142`, and `"mem_budget"` already appears at `:110,196`).
- **Medium / Non-Blocking Findings (2)**:
  4. **60s UBSan compile timeout & orphaned `gcc` children** (`tests/e2e_suite/harness.py:259-276, 440`): Explains why `T2_A5` took `109.41s` in Worker's run (0 excessive sleeps — only 20ms+20ms in `T2_A5_06`; all time is cold GCC `-O2 -fsanitize=undefined,address` compilation of monolithic `csrc/zclang_std_shim.c`). Under parallel CPU contention, a 2-line `import "std/net"` UBSan compile hit the `60.0s` timeout and left orphaned `gcc` child processes (`ppid=462`).
  5. **Minor assertion-strength / handoff gaps**: `T1_A4_06` LSP `references`/`rename`/`signatureHelp` only checks `"result" in resp` (would pass on `null`/`[]`), `T2_A3_06` omits F09 runtime signed overflow (`INT64_MAX + 1`), `T1_A7_01` `"switch OR-pattern"` regex only checks `\bswitch\b`, `T1_A7_04` exit-code check `\b[0-7]\b` matches any digit, and Worker's `handoff.md:38` overstated "100% of F01–F34 in BOTH Tier 1 & Tier 2" (`F30` and `F31` are only tagged in Tier 1, though `T1 | T2` covers 100%).

---

## 2. Detailed Code & Requirement Audit (with `file:line` Evidence)

### 2.1 Blocking Defects

#### Defect B1 — Working-Tree Pollution via In-Place `py_compile` (`tier1_cli_stdlib_docs.py:1218-1223`)
- **Location**: `tests/e2e_suite/tier1_cli_stdlib_docs.py:1216-1225` (`_t1_a6_06_benchmark_honest_memory_metrics_and_c1_fix`)
- **Code**:
  ```python
  r_py = run_cmd(
      [sys.executable, "-B", "-m", "py_compile", str(bench_path)],
      cwd=REPO_ROOT,
      env=session.make_env(),
      timeout=30,
  )
  ```
- **Observed Evidence**: `-B` (`PYTHONDONTWRITEBYTECODE=1`) does NOT stop `python3 -m py_compile` from writing `__pycache__/*.pyc`. Independent check immediately found:
  ```text
  benchmarks/__pycache__
  benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc
  ```
- **Invariant Violated**: `GEMINI.md` ("Never commit ... `__pycache__`"), `TEST_INFRA.md §1.3` ("Zero Working-Tree Pollution"), and `harness.py:6-7` ("zero bytes are written inside the repository working tree").
- **Required Fix**: Replace `py_compile` subprocess with in-memory `ast.parse(bench_path.read_text(encoding="utf-8"), filename=str(bench_path))` (or `py_compile.compile(str(bench_path), cfile=str(td_path / "bench.pyc"), doraise=True)` inside `session.tempdir()`), and remove the generated `benchmarks/__pycache__`.

#### Defect B2 — Broken Closure Capture Semantics in `T1_A3_04` (`tier1_core_lang.py:467-488`)
- **Location**: `tests/e2e_suite/tier1_core_lang.py:467-488` (`_t1_a3_04_closure_ref_capture_and_keyword_locals`)
- **Code**:
  ```zc
  fn main() -> i32 {
      ctr := Counter { value: 10 }
      default := 3
      register := 7
      bump: fn(i64) -> i64 := |step: i64| -> i64 {
          ctr.value += step + default + register
          ctr.value
      }
      r1 := bump(5)
      r2 := bump(15)
      cold if r1 != 25 or r2 != 50 or ctr.value != 50 => return 1i32
      0i32
  }
  ```
- **Root Cause**:
  1. `ctr` in `main()` is a local value `Counter`, NOT a `&Counter` (`RefTy`) reference. ZC closures copy value captures into `ZcCloEnv_1` (`zclang/codegen_c11.py:16972`), so mutations inside `bump` mutate a fresh copy on each call (`r1 = 25`, `r2 = 35`, `ctr.value = 10`).
  2. Independently verified by replacing only `default`/`register` with `d1`/`r1v`: compilation succeeded (`rc=0`), execution failed at `r2 != 50` (`rc=12`).
  3. Therefore `T1_A3_04` will **permanently fail even after M2 fixes F06**, AND never actually exercises `PROJECT.md` F06's `&T` capture emission requirement.
- **Required Fix**: Pass `ctr: &Counter` into a helper function `fn run_bump(ctr: &Counter) -> i32` that defines the closure capturing `ctr` (`&Counter`), `default`, and `register`, and invoke `run_bump(&ctr)` from `main()`.

#### Defect B3 — Prose / Non-` ```zc ` Phantom-Claim Blind Spots in `T2_A7_01` & `T2_A7_06` (`tier2_parser_cli_stdlib_docs.py:895-910, 1027-1033`)
- **Location 1**: `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:895-910` (`_t2_a7_01_docs_syntax_and_readme_zero_legacy_or_phantom_tokens`)
  - Only runs `check_zc_block_hygiene(blk)` on fenced ` ```zc ` blocks in `README.md` and `docs/syntax.md`.
  - Prose, Markdown tables, headings, and untagged ` ``` ` / ` ```ebnf ` code blocks in `docs/syntax.md` and `README.md` are **never checked** for phantom `@virtual`, `bitpacked struct`, `aosoa`, or `#[fast_math]` claims. (That is also why `T2_A7_01` passed on baseline in `0.02s`.)
- **Location 2**: `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:1027-1033` (`_t2_a7_06_specialized_docs_zero_stale_claims_and_clean_examples`)
  - Checks `extract_zc_code_blocks(ultra_txt)` on `docs/ultra_memory.md` — independently verified `docs/ultra_memory.md` contains **0 ` ```zc ` blocks**, so the loop performs zero checks!
  - Meanwhile, `docs/ultra_memory.md` actually presents `@virtual` (`docs/ultra_memory.md:128`) and `### D. \`bitpacked struct\` C11 Codegen` (`docs/ultra_memory.md:142`) in prose/headings, and `"mem_budget"` ALREADY exists at `docs/ultra_memory.md:110,196` on baseline. Thus the `ultra_memory.md` check in `T2_A7_06` is vacuous against `PROJECT.md` F34 ("fix `@virtual`/`bitpacked`/`q8.4` distinction + v2").
- **Required Fix**:
  - Extend `T2_A7_01` to audit BOTH fenced ` ```zc ` blocks AND prose/tables/untagged blocks in `docs/syntax.md` and `README.md` for uncontextualized phantom syntax claims (`@virtual`, `bitpacked struct`, `aosoa`, `#[fast_math]`).
  - Strengthen `T2_A7_06`'s `docs/ultra_memory.md` audit to check prose/headings (not only ` ```zc ` blocks) so `ultra_memory.md` explicitly distinguishes `mem_budget.py` Python planner / C11 codegen (`@virtual`, `bitpacked struct`, `q8.4`) from parsed `.zc` surface syntax.

---

### 2.2 Medium / Non-Blocking Findings

#### Finding M1 — `T2_A5` ~109s Duration Root Cause, Tight 60s UBSan Compile Timeout & Orphaned `gcc` Children (`harness.py:259-276, 440`)
- **Investigation of Worker's `T2_A5` = `109.41s`**:
  - Audited all 7 tests in `T2_A5` (`tier2_parser_cli_stdlib_docs.py:554-888`): **zero excessive sleeps/timeouts** (`T2_A5_06` uses 20 ms UDP timeout + 20 ms TCP accept timeout = 40 ms total runtime).
  - All 7 tests (8 compile invocations) compile with `sanitize="ubasan"` against stdlib modules that pull in monolithic `csrc/zclang_std_shim.c`.
  - Independently reproduced: `T2_A5_06` alone took **`56.88s`** (passing `1/1`), and a standalone 2-line `import "std/net"; fn main() -> i32 { 0i32 }` cold UBSan compile **timed out at `60.08s`** under concurrent VM load!
  - Worse, `subprocess.run(..., timeout=timeout)` in `harness.py:263` only killed `./bin/zc`, leaving child `/usr/bin/gcc ... -fsanitize=undefined,address -c zclang_std_shim.c` processes orphaned (`ppid=462`).
- **Recommendation**:
  - In `harness.py:440`, bump compile timeout for sanitized builds (`timeout = max(timeout, 120.0)` when `sanitize != "none"`).
  - In `harness.py:263`, use `subprocess.Popen(..., start_new_session=True)` + `os.killpg(proc.pid, signal.SIGKILL)` on timeout so timed-out compiles never orphan `gcc`.

#### Finding M2 — Assertion Strength & Coverage Polish
1. **`T1_A4_06` (`tier1_cli_stdlib_docs.py:359-367`)**: `references`, `rename`, and `signatureHelp` only check `"error" not in resp` and `"result" in resp` (would pass if the LSP returned `result: null` or `[]`). Assert non-empty `references` (`len >= 2`), non-empty `rename` `changes`, and non-empty `signatureHelp` `signatures`.
2. **`T2_A3_06` (`tier2_soundness_safety.py:427-478`)**: Tests runtime `x / 0`, `INT64_MIN / -1`, and `1i64 << 64` under UBSan, but omits runtime **signed integer overflow** (`INT64_MAX + 1`, explicitly listed in `PROJECT.md` F09). Also compiles the identical `.zc` file 3 separate times instead of compiling once and running 3 modes.
3. **`T1_A7_01` (`tier1_cli_stdlib_docs.py:1349`)**: `("switch OR-pattern", r"\bswitch\b")` checks only `\bswitch\b`, not OR-pattern syntax.
4. **`T1_A7_04` (`tier1_cli_stdlib_docs.py:1446-1448`)**: `rf"\b{code}\b"` for `code in range(8)` matches any digit `0`–`7` anywhere in `docs/cli.md` rather than exit-code entries.
5. **Worker `handoff.md:38`**: Overstated `"100% of F01–F34 in BOTH Tier 1 & Tier 2"`; `F30` and `F31` appear in Tier 1 only (`Missing from T1: []`, `Missing from T2: ['F30', 'F31']`, `Missing from T1|T2: []`).

---

### 2.3 Deep Audit Checklist of Key Non-Tautological Assertions (Verified Sound)

| Requirement | Test(s) | Audit Result |
|---|---|---|
| F01 TSan + `--emit-c` | `T1_A3_01`, `T2_A3_01` | **Verified strong**: `T1_A3_01` (pure-ZC, 512 iters > 128 threshold) reproduced live TSan race (`rc=66`, `WARNING: ThreadSanitizer: data race` in `zc_par_for_fn_1`). `T2_A3_01` regex `r"\bstatic\b[^;]*(?:8192|zv_tmp\b)"` + `E5101` + `E5102` is solid. |
| F02 `E3007` | `T1_A3_02`, `T2_A3_02` | **Verified strong**: `T2_A3_02` reproduced baseline soundness bug (`rc=0` instead of `E3007` exit 4). |
| F03 `const *u8` | `T1_A3_03`, `T2_A3_03` | **Verified strong**: Read-only C helper + `raw_write` rejection (`E2001` exit 3). |
| F04 `const T[N]` & `const Generic[T][]` | `T1_A1_01`, `T2_A1_01` | **Verified strong**: `T1_A1_01` passed (`rc=0`) after M2 landed F04. |
| F05 `Box[u32]`, `FixedBuf[u8, 64]`, wrong arity | `T1_A1_02`, `T2_A1_02` | **Verified strong**: `T1_A1_02` passed (`rc=0`) after M2 landed F05; `T2_A1_02` checks `Box[i32, i32]` and `Box[bool]{val:42}`. |
| F06 `&T` / keyword / env overflow | `T1_A3_04`, `T2_A3_04` | **Defect B2 in `T1_A3_04`** (captures `Counter` by value, not `&Counter`); `T2_A3_04` verified passing via real `E3011` (`4096 B > 512 B`). |
| F07 C11 keyword fields + `extern struct` ABI | `T1_A1_03`, `T2_A1_03` | **Verified strong**: `T1_A1_03` failed cleanly on `int32_t default;` / `register;` / `volatile;` / `restrict;` on baseline; `T2_A1_03` verifies `extern struct` preserves unmangled C ABI names. |
| F08 `switch` `const` + 0 `W2001` + `LitPat` overflow | `T1_A2_01`, `T2_A2_01` | **Verified strong**: `T1_A2_01` failed cleanly on `ZC_TAG__CODE_ALPHA` bug on baseline and checks zero `W2001`; `T2_A2_01` checks `300` on `u8` and `foo:{` -> `E1005`. |
| F09 static + runtime UBSan | `T1_A3_05`, `T2_A3_05`, `T2_A3_06` | **Mostly strong** (`T2_A3_06` should also include signed overflow `INT64_MAX + 1`, Finding M2.2). |
| F10 450 nested parens `E1005` | `T1_A3_06`, `T2_A3_07` | **Verified strong**. |
| F14 10 TB array + missing-main clean error | `T1_A4_01`, `T2_A3_08`, `T2_A4_02` | **Verified strong**: `T2_A4_02` explicitly rejects raw linker `E6003` / `undefined reference to` / exit 7. |
| F22 `E2016` split + `diag_explain` zero `#[fast_math]` | `T1_A4_04`, `T1_A4_07`, `T2_A4_04`, `T2_A4_05` | **Verified strong**: Probed `T1_A4_04` live — confirms `zclang` emits all 3 type-mismatch diagnostics in one `--check-only` pass; `T1_A4_07` passed (`rc=0`). |
| F27 RSS delta + zero `printf` | `T1_A6_02`, `T2_A6_05` | **Verified strong**: Checked `csrc/zclang_std_shim.c:613` confirms `(label != NULL) ? label : "(null)"`, matching `T2_A6_05`. |
| F28 `--emit-lib` `.a`/`.so` `.bss` + selective shim | `T1_A6_03`, `T2_A6_03`, `T2_A6_04` | **Verified strong**. |
| F31 4×256 KiB RSS hygiene | `T1_A3_07`, `T1_A6_07` | **Verified strong**: Exact arithmetic oracle `4 * 1024 * 32640 = 133,693,440` confirmed. |
| F32–F34 docs truth | `T1_A7_01`–`06`, `T2_A7_01`–`06` | **Defect B3 in `T2_A7_01` & `T2_A7_06`**; `T2_A7_02` verified catching 3 broken blocks (`#7`, `#8`, `#16`) in baseline `docs/syntax.md`; `T1_A7_06` passed (`rc=0`). |

---

## 3. Independent Verification Commands & Exact Observed Outputs

All commands were executed independently from `/home/antigravity/i-Charlys/ZC` (zero reliance on Worker logs):

1. **Repo Hygiene & Temp Check**:
   - Command: `git status --short --untracked-files=all tests/e2e_suite/ benchmarks/ TEST_INFRA.md && echo "---PYCACHE---" && find tests/e2e_suite benchmarks -name '__pycache__' -o -name '*.pyc' 2>/dev/null || true`
   - Exit code: `0`
   - Observed:
     - `tests/e2e_suite/` has 0 `__pycache__`/`.pyc` files.
     - **POLLUTION FOUND**: `benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc` (created by `T1_A6_06`'s `py_compile`).

2. **AST Syntax + Stdlib-Only + Zero-`zclang`-Import Audit**:
   - Command: Python AST walker across all 8 `tests/e2e_suite/*.py` checking `ast.parse` and `sys.stdlib_module_names` (allowing only `tests.*` internal package imports and rejecting `zclang` or third-party modules).
   - Exit code: `0`
   - Observed: `FILES: ['__init__.py', 'harness.py', 'run_e2e.py', 'tier1_cli_stdlib_docs.py', 'tier1_control_modules.py', 'tier1_core_lang.py', 'tier2_parser_cli_stdlib_docs.py', 'tier2_soundness_safety.py']`, `BAD_IMPORTS: []`, `AST_PARSE_AND_STDLIB_OPAQUE_BOX_OK`.

3. **Feature Coverage Audit (`F01`–`F34`)**:
   - Command: `discover_tests((1,))` & `discover_tests((2,))` coverage script.
   - Exit code: `0`
   - Observed:
     ```text
     Tier 1: 56 tests, areas: {'A1': 8, 'A2': 12, 'A3': 7, 'A4': 7, 'A5': 9, 'A6': 7, 'A7': 6}
     Tier 2: 51 tests, areas: {'A1': 7, 'A2': 7, 'A3': 11, 'A4': 7, 'A5': 7, 'A6': 6, 'A7': 6}
     Missing from T1: []
     Missing from T2: ['F30', 'F31']
     Missing from T1|T2: []
     ```

4. **Target-Scoped `--filter` E2E Runs (Spanning A1–A7)**:
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 1 --filter T1_A1 --verbose` -> **exit `1`** (`4/8 PASS`: `T1_A1_01`, `T1_A1_02`, `T1_A1_04`, `T1_A1_05`; `4/8 FAIL`: `T1_A1_03` C11 keywords, `T1_A1_06` generic enum, `T1_A1_07` type alias, `T1_A1_08` `\'` escape; `0 HarnessErr`; `38.46s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 1 --filter T1_A2_01 --verbose` -> **exit `1`** (`0/1 PASS`; failed cleanly on F08 `ZC_TAG__CODE_ALPHA` bug; `7.47s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 1 --filter T1_A3_01 --verbose` -> **exit `1`** (`0/1 PASS`; reproduced live ThreadSanitizer data race `rc=66` in `zc_par_for_fn_1`; `9.28s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 1 --filter T1_A3_04 --verbose` -> **exit `1`** (`0/1 PASS`; failed on `int64_t default;` / `register;`; `8.01s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 1 --filter T1_A4_07 --verbose` -> **exit `0`** (`1/1 PASS`; `9.51s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 1 --filter T1_A7_06 --verbose` -> **exit `0`** (`1/1 PASS`; `45.09s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 2 --filter T2_A3_02 --verbose` -> **exit `1`** (`0/1 PASS`; reproduced F02 `rc=0` instead of `E3007` exit 4; `2.74s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 2 --filter T2_A3_04 --verbose` -> **exit `0`** (`1/1 PASS`; independently probed to confirm real `E3011` `exit_code=4`, `4096 B > 512 B`; `3.39s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 2 --filter T2_A5_06 --verbose` -> **exit `0`** (`1/1 PASS`; **`56.88s`** due to cold UBSan shim build under load).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 2 --filter T2_A6_02 --verbose` -> **exit `0`** (`1/1 PASS`; `0.42s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 2 --filter T2_A7_01 --verbose` -> **exit `0`** (`1/1 PASS`; `0.02s` — confirms prose blind spot!).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 2 --filter T2_A7_02 --verbose` -> **exit `1`** (`0/1 PASS`; caught `docs/syntax.md` `block#7@L182`, `block#8@L216`, `block#16@L410`; `5.45s`).
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 2 --filter T2_A7_05 --verbose` -> **exit `1`** (`0/1 PASS`; `docs/memory_and_benchmarks.md` missing; `0.00s`).

5. **Runner CLI Edge-Case Contract Checks**:
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 3` -> **exit `2`** (`[ERROR] Zero tests matched (--tier=3, --filter='').`)
   - `python3 -B tests/e2e_suite/run_e2e.py --tier 1 --filter nonexistent_xyz` -> **exit `2`** (`[ERROR] Zero tests matched (--tier=1, --filter='nonexistent_xyz').`)

6. **Direct Defect-Confirmation Probes**:
   - **`T1_A3_04` without keyword names**: Compiled `rc=0`, exited **`rc=12`** (`r2 != 50`), proving by-value capture bug.
   - **`docs/ultra_memory.md` ` ```zc ` extraction**: `ultra_memory zc blocks: 0 violations: []`, proving `T2_A7_06` `ultra_memory.md` block loop is vacuous.
   - **Cold UBSan compile timeout probe (`import "std/net"; fn main() -> i32 { 0i32 }`)**: Timed out at `60.08s` (`TimeoutExpired` in `harness.py:263`); per-test dir `/tmp/zc_e2e_vbf2pa6f` was cleaned up cleanly (`VBF2PA6F_CLEANED_ON_TIMEOUT`), but child `gcc` processes were left orphaned (`ppid=462`).
   - **Other `/tmp/zc_e2e_*` dirs**: Verified via `ps -ef` that active `/tmp/zc_e2e_*` dirs present during review belonged strictly to concurrent peer reviewer runs (`pid 205012`, `pid 207360`); zero temp dirs leaked by our completed runs.

---

VERDICT: REJECT
