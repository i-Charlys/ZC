# E2E-1 Primary Reviewer Handoff (`e2e1_iter1_reviewer_primary`)

**Target**: E2E-1 Deliverables (`TEST_INFRA.md` + 8 files under `tests/e2e_suite/`)  
**Reviewer Role**: Independent Primary Reviewer (Full-Suite Execution + Code/Contract Audit)  
**Repository Edits Made by Reviewer**: **NONE** (strictly read-only outside this `handoff.md`).

---

## 1. Independent Verification Commands, Exit Codes & Verbatim Outputs

### 1.1 Syntax, Temp-Dir Bytecode Compilation & Zero-`zclang` / Stdlib-Only AST Audit
Command (compiled `.pyc` strictly into `tempfile.mkdtemp(prefix="zc_rev_pyc_")` under `/tmp` and deleted in `finally`):
```bash
python3 -B -c '
import ast, glob, os, py_compile, shutil, sys, tempfile
files = sorted(glob.glob("tests/e2e_suite/*.py"))
td = tempfile.mkdtemp(prefix="zc_rev_pyc_")
try:
    stdlib = sys.stdlib_module_names
    local_mods = {"tests", "harness", "run_e2e"} | {os.path.splitext(os.path.basename(f))[0] for f in files}
    bad_imports, zclang_refs = [], []
    for f in files:
        tree = ast.parse(open(f, encoding="utf-8").read(), filename=f)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    if top == "zclang" or "zclang" in alias.name:
                        zclang_refs.append((f, node.lineno, alias.name))
                    if top not in stdlib and top not in local_mods:
                        bad_imports.append((f, node.lineno, alias.name))
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                top = mod.split(".")[0] if mod else ""
                if top == "zclang" or "zclang" in mod:
                    zclang_refs.append((f, node.lineno, f"from {mod}"))
                if node.level == 0 and top and top not in stdlib and top not in local_mods:
                    bad_imports.append((f, node.lineno, f"from {mod}"))
        py_compile.compile(f, cfile=os.path.join(td, os.path.basename(f) + "c"), doraise=True)
    assert not zclang_refs and not bad_imports
    print("ALL_SYNTAX_BYTECODE_AND_IMPORT_CHECKS_PASSED")
finally:
    shutil.rmtree(td, ignore_errors=True)
'
```
- **Exit code**: `0`
- **Observed output**:
  - 8 files validated: `__init__.py`, `harness.py`, `run_e2e.py`, `tier1_cli_stdlib_docs.py`, `tier1_control_modules.py`, `tier1_core_lang.py`, `tier2_parser_cli_stdlib_docs.py`, `tier2_soundness_safety.py`.
  - Dynamic import noted: `tests/e2e_suite/run_e2e.py:57` (`importlib.import_module(mod_name)` restricted to hardcoded `_TIER_MODULES` under `tests.e2e_suite.*`).
  - `zclang_refs: []`, `bad_imports: []` -> `ALL_SYNTAX_BYTECODE_AND_IMPORT_CHECKS_PASSED`.
  - All `subprocess.run` calls (`harness.py:263`, `harness.py:782`) enforce explicit `timeout=`.
  - Zero `xfail` / `skipTest` / `pytest.skip` hacks.

---

### 1.2 Full Tier 1 Execution
Command:
```bash
python3 -B tests/e2e_suite/run_e2e.py --tier 1 --verbose
```
- **Exit code**: `1` (expected while parallel M1/M2 are in progress and M3–M5 have not started)
- **Verbatim summary tables**:
```text
=== E2E Summary by Tier ===
Tier     | Total | Passed | Failed | HarnessErr |  Duration
--------------------------------------------------------------
Tier 1   |    56 |     25 |     31 |          0 |   233.28s
--------------------------------------------------------------
TOTAL    |    56 |     25 |     31 |          0 |   233.29s

=== E2E Summary by Requirement Area ===
Area | Requirement Domain                                 | Total |  Pass |  Fail | Duration
--------------------------------------------------------------------------------------------
A1   | Core Types, Generics & Syntax Ergonomics           |     8 |     4 |     4 |   11.59s
A2   | Control Flow, Pattern Matching & Modules           |    12 |     3 |     9 |   14.54s
A3   | Memory Safety, Concurrency & Arithmetic Soundness  |     7 |     5 |     2 |   26.75s
A4   | CLI Toolchain, Diagnostics, Formatter & BuildSys   |     7 |     2 |     5 |   12.14s
A5   | Everyday Zero-Malloc Standard Library              |     9 |     6 |     3 |   23.67s
A6   | Peak-RAM Footprint, Static .bss & Runtime Efficien |     7 |     4 |     3 |  128.32s
A7   | Documentation Truth, Syntax Reference & CI Parity  |     6 |     1 |     5 |   16.27s
```
- **`INTERNAL_HARNESS_ERROR`**: `0`
- **Notable live observations**:
  - M1 & M2 parallel progress already turned 13 additional Tier 1 tests green (`T1_A1_02`, `T1_A1_05`, `T1_A3_03`, `T1_A2_02`, `T1_A5_01`, `T1_A5_02`, `T1_A5_06`, `T1_A5_07`, `T1_A5_08`, `T1_A6_01`, `T1_A6_02`, `T1_A6_04`, `T1_A6_05`).
  - `T1_A3_01` reproduced the genuine ThreadSanitizer data race (`rc=66`, `WARNING: ThreadSanitizer: data race` in `zc_par_for_fn_1`).
  - **HOWEVER**, running `T1_A6_06` polluted the repository working tree with `benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc` (see Defect #1 below).
  - Inspecting `T1_A3_04`'s generated C in the failure log exposed a genuine test-design bug where `ctr` is captured by value instead of `&Counter` (see Defect #2 below).

---

### 1.3 Full Tier 2 Execution
Command:
```bash
python3 -B tests/e2e_suite/run_e2e.py --tier 2 --verbose
```
- **Exit code**: `1` (expected while M1–M5 are in progress)
- **Verbatim summary tables**:
```text
=== E2E Summary by Tier ===
Tier     | Total | Passed | Failed | HarnessErr |  Duration
--------------------------------------------------------------
Tier 2   |    51 |     13 |     38 |          0 |   136.10s
--------------------------------------------------------------
TOTAL    |    51 |     13 |     38 |          0 |   136.11s

=== E2E Summary by Requirement Area ===
Area | Requirement Domain                                 | Total |  Pass |  Fail | Duration
--------------------------------------------------------------------------------------------
A1   | Core Types, Generics & Syntax Ergonomics           |     7 |     3 |     4 |   13.02s
A2   | Control Flow, Pattern Matching & Modules           |     7 |     0 |     7 |    5.76s
A3   | Memory Safety, Concurrency & Arithmetic Soundness  |    11 |     4 |     7 |   82.33s
A4   | CLI Toolchain, Diagnostics, Formatter & BuildSys   |     7 |     0 |     7 |    5.12s
A5   | Everyday Zero-Malloc Standard Library              |     7 |     0 |     7 |    5.82s
A6   | Peak-RAM Footprint, Static .bss & Runtime Efficien |     6 |     5 |     1 |   20.18s
A7   | Documentation Truth, Syntax Reference & CI Parity  |     6 |     1 |     5 |    3.87s
```
- **`INTERNAL_HARNESS_ERROR`**: `0`
- **Notable live observations**:
  - `T2_A3_02` (F02 `E3007`), `T2_A3_03` (F03 `E2001`), `T2_A3_04` (F06 oversized closure env), `T2_A6_03` (backward-compat shim), `T2_A6_04` (selective IO `.bss <= 256 B`), and `T2_A6_05` (`zc_std_print_i64` edge values + 0 `printf` refs + 0 malloc) all PASSED!
  - `T2_A3_06` timed out after `60.06s` during cold UBSan+ASan compilation of monolithic `zclang_std_shim.c` under concurrent CPU load (see Finding #7 below).
  - From test `[14/51]` onward, parallel M2 edits briefly introduced a transient `ImportError: cannot import name 'MAX_STACK_FRAME_BYTES' from 'zclang.typesys'`, which the harness cleanly classified as test `FAIL` (via `assert_no_python_traceback`), never as `INTERNAL_HARNESS_ERROR`.

---

### 1.4 Runner CLI Contract & Hygiene Checks
Commands & observed results:
1. `python3 -B tests/e2e_suite/run_e2e.py --tier 3`
   - **Exit code**: `2`
   - **Output**: `[ERROR] Zero tests matched (--tier=3, --filter='').`
2. `python3 -B tests/e2e_suite/run_e2e.py --tier 1 --filter nonexistent_xyz`
   - **Exit code**: `2`
   - **Output**: `[ERROR] Zero tests matched (--tier=1, --filter='nonexistent_xyz').`
3. `python3 -B tests/e2e_suite/run_e2e.py --tier 2 --filter T2_A6_02 --verbose`
   - **Exit code**: `0`
   - **Output**: `1/1 PASS (0.12s)` (`T2_A6_02_wrap_malloc_negative_selfcheck`)
4. Working-tree & `/tmp` hygiene checks:
   - `find tests/e2e_suite -name '__pycache__' -o -name '*.pyc'` -> *(empty)*
   - `ls -d /tmp/zc_e2e_* 2>/dev/null || echo TMP_CLEAN` -> `TMP_CLEAN`
   - `.zc-cache` -> untouched by E2E runs (mtime predates review start; `ZC_RT_CACHE_DIR` isolation works).
   - **`find benchmarks -name '__pycache__' -o -name '*.pyc'`** -> **POLLUTED**:
     ```text
     benchmarks/__pycache__
     benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc
     ```

---

## 2. Coverage & Canonical Syntax Audit

- **Per-Area Counts (`A1`–`A7`)**: All areas meet `>= 5` Tier 1 and `>= 5` Tier 2 tests (`A1`: 8/7, `A2`: 12/7, `A3`: 7/11, `A4`: 7/7, `A5`: 9/7, `A6`: 7/6, `A7`: 6/6; Total = **107 tests**: 56 Tier 1 + 51 Tier 2).
- **Feature Coverage (`F01`–`F34`)**:
  - Overall (`Tier 1 ∪ Tier 2`): **34/34 (100%)** covered (`Missing: []`).
  - Tier 1 alone: **34/34 (100%)** covered.
  - Tier 2 alone: **32/34** covered — **`F30` and `F31` have no Tier 2 test** (note: Worker's handoff table line 38 inaccurately claimed `"100% of F01–F34 in BOTH Tier 1 & Tier 2"`).
- **Canonical ZC Syntax Audit**:
  - AST-scanned all multiline ZC source strings across `tier1_*.py` and `tier2_*.py` for legacy tokens (`let`, `mut`, `Slice<`, `MutSlice<`, `Result<`, `Option<`, `ptr<`, `match`, `break`, `continue`, `::`).
  - **0** legacy tokens in any Tier 1 or positive Tier 2 `.zc` snippet; legacy tokens appear exclusively in the two explicit `E4002` negative tests (`tier2_parser_cli_stdlib_docs.py:287` and `:484`).
- **Contract §2 ABI Signatures**: Verified all `extern "C"` prototypes in `T1_A5_01..07` and `T2_A5_01..06` match `PROJECT.md § Interface Contracts §2` parameter-for-parameter and return-type-for-return-type.
- **User Follow-up Constraint (`ORIGINAL_REQUEST.md` 2026-12-15T19:43:39Z)**: Verified zero tests request or compare against historical/prior git versions of docs.

---

## 3. Blocking Defects (Must Fix Before Approval)

### Defect 1 — Working-Tree `__pycache__` Pollution in `T1_A6_06`
- **Location**: `tests/e2e_suite/tier1_cli_stdlib_docs.py:1218-1223`
- **Code**:
  ```python
  r_py = run_cmd(
      [sys.executable, "-B", "-m", "py_compile", str(bench_path)],
      cwd=REPO_ROOT,
      env=session.make_env(),
      timeout=30,
  )
  ```
- **Proof**: `python3 -B -m py_compile` ignores `-B` and `PYTHONDONTWRITEBYTECODE=1` and unconditionally writes bytecode into `<file_dir>/__pycache__/`. Running Tier 1 created `benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc` inside the repository working tree (confirmed via `find benchmarks -name '__pycache__'`).
- **Violates**: `TEST_INFRA.md §1.3` ("Zero Working-Tree Pollution"), `harness.py:6-7`, and `GEMINI.md` ("Never commit ... `__pycache__`").
- **Required Fix**: Compile into a temp file under `session.tempdir()` via `py_compile.compile(str(bench_path), cfile=str(Path(td) / "bench.pyc"), doraise=True)` (or `ast.parse`), and ensure the worker removes the already-created `benchmarks/__pycache__/`.

### Defect 2 — Semantically Broken Closure Assertion & Missing `&T` Capture in `T1_A3_04`
- **Location**: `tests/e2e_suite/tier1_core_lang.py:467-488`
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
- **Proof**: `ctr` is a by-value `StructTy("Counter")`, **NOT** a `&Counter` (`RefTy`). In ZC (`zclang/codegen_c11.py:16795,16891`, and confirmed directly in Tier 1 `task-15.log:119`), by-value locals captured by a closure are stored by value inside `ZcCloEnv_1` (`const void *zc_raw_env`) and copied into a local variable on each trampoline call (`ZcStruct_Counter zv_ctr_2 = zc_cenv.ctr;`). Consequently:
  1. `T1_A3_04` **never exercises `&T` capture emission** (`F06`), despite its title `"Closure capturing &Counter and C11-keyword locals..."`.
  2. Even after M2 fixes `F06`, `T1_A3_04` is **guaranteed to fail at runtime (`rc=1`)** because `r1 == 25`, `r2 == 35` (`!= 50`), and outer `ctr.value == 10` (`!= 50`).
- **Required Fix**: Wrap the closure inside a function taking `ctr: &Counter` (e.g., `fn run_bump(ctr: &Counter) -> (i64, i64)`) invoked as `run_bump(&ctr)` so `bump` genuinely captures `ctr: &Counter` (`RefTy`) and mutates the caller's `Counter`.

### Defect 3 — Guaranteed False-Positive Markdown Link Check on ZC Generic Calls in `T2_A7_06`
- **Location**: `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:1043-1055`
- **Code**:
  ```python
  link_re = re.compile(r"\[[^\]]+\]\(([^)#\s]+)(?:#[^)]*)?\)")
  for md in md_files:
      txt = md.read_text(encoding="utf-8")
      for m in link_re.finditer(txt):
  ```
- **Proof**: `link_re` runs over raw Markdown text **without stripping fenced code blocks or inline code spans**. Because canonical ZC generic function calls use `name[Type](arg)` (containing `[Type](arg)`), we tested `link_re` directly and confirmed:
  - ```` ```zc\nva := make_filled[i64](9)\n``` ```` -> matches `('[i64](9)', '9')` (false broken link to `9`)!
  - ``Call `identity[u64](x)` in docs.`` -> matches `('[u64](x)', 'x')` (false broken link to `x`)!
  - As soon as M5 adds generic call examples to `docs/syntax.md` or `docs/stdlib.md`, `T2_A7_06` will falsely fail.
- **Required Fix**: Strip fenced code blocks (` ```...``` `) and inline code spans (`` `...` ``) before scanning Markdown prose with `link_re`.

### Defect 4 — `extern "C"` Blocks Silently Misclassified as `FRAGMENT` in `harness.py`
- **Location**: `tests/e2e_suite/harness.py:616, 641, 665-683`
- **Code**: `extract_zc_code_blocks()` strips all quoted string contents via `_strip_zc_comments_and_strings(code)` (turning `"C"` into `" "`), and then runs:
  - `_has_fragment_ellipsis(stripped)` matching `r'extern\s+"C"\s*\{[^}]*\}'` (`harness.py:641`)
  - `_TOP_LEVEL_ITEM_RE.match(first_line)` matching `r'extern\s+"C"'` (`harness.py:616`)
- **Proof**: Independently executed `extract_zc_code_blocks()` on both:
  1. Standalone variadic `extern "C" { fn snprintf(dst: *u8, n: usize, fmt: cstr, ...) -> i32 } fn main() -> i32 { 0i32 }` -> `kind='FRAGMENT', reason='placeholder ellipsis \`...\`'`
  2. Standalone non-variadic `extern "C" { fn puts(s: cstr) -> i32 } fn main() -> i32 { 0i32 }` -> `kind='FRAGMENT', reason='non-top-level starter \`extern   {\`'`
  Both are silently skipped by `T1_A7_02` and `T2_A7_02` instead of being typechecked with `--check-only --strict-syntax`.
- **Required Fix**: Match `extern\s+"C"` against a comment-stripped (string-preserving) view or recognize `extern\s+\{` after string stripping so standalone `extern "C"` blocks (both regular and variadic) classify as `STANDALONE`.

---

## 4. Non-Blocking Strengthening Recommendations (Fix Alongside Above)

5. **`T1_A4_06` (`tests/e2e_suite/tier1_cli_stdlib_docs.py:267-368`) — Weak LSP assertions & unexercised `zc.toml` `include_dirs`**:
   - `helper.zc` is in `src/helper.zc` (same folder as `src/main.zc`), so `import "helper.zc"` resolves without reading `zc.toml` `include_dirs`. Place `helper.zc` in `lib/helper.zc` with `include_dirs = ["lib"]` and verify `publishDiagnostics` reports 0 errors.
   - For `references` (`id=3`), `rename` (`id=4`), and `signatureHelp` (`id=5`), assert meaningful non-null payloads (e.g., `>= 2` reference locations, workspace edit `"changes"` containing `"calc_val"`, non-empty `"signatures"`), not merely `"result" in resp`.
6. **`T1_A4_05` (`tests/e2e_suite/tier1_cli_stdlib_docs.py:217-256`) — Missing multiline contract indent assertion**:
   - Baseline `zc fmt` collapses `    requires(true)` to column 0 (`requires(true)`), which is idempotent (`r2.stdout == formatted1`). Explicitly assert `"    requires(true)" in formatted1` to enforce `PROJECT.md` F26's multiline contract indentation fix.
7. **`T2_A3_06` (`tests/e2e_suite/tier2_soundness_safety.py:455-464`) — Redundant 3x UBSan compilation & 60s timeout sensitivity**:
   - Compile `src` once with `timeout=120` and invoke the resulting binary 3 times with `run_args=("1",)`, `("2",)`, `("3",)` (avoids 3x redundant compilation and cold monolithic-shim UBSan timeout); consider adding case 4 for runtime signed overflow (`INT64_MAX + 1`) per `PROJECT.md` F09.
8. **Minor coverage/doc precision**:
   - `T1_A7_01` (`tier1_cli_stdlib_docs.py:1349`) uses `r"\bswitch\b"` for `"switch OR-pattern"` (doesn't check `|` in a `switch` pattern).
   - Add Tier 2 boundary tests for `F30` and `F31` (or ensure handoff/docs do not overclaim `"100% of F01–F34 in BOTH Tier 1 & Tier 2"`).

---

VERDICT: REJECT
