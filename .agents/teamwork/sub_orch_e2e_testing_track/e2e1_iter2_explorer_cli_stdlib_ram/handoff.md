# E2E-1 Iteration 2 Explorer 2 Handoff (`e2e1_iter2_explorer_cli_stdlib_ram`)

**Focus Scope**: Area A4 (CLI / Formatter / LSP / `diag_explain`), Area A5 (Zero-Malloc Stdlib), Area A6 (Peak-RAM / Benchmarks / No-Lean Guard), plus IV-01 / IV-02 remediation specifications.  
**Strict Read-Only Guarantee**: Zero repository source, test, config, or doc files modified. All live probes ran in temporary `/tmp/zc_exp2_*` directories and were unconditionally deleted (`TMP_CLEAN` verified; `PYTHONDONTWRITEBYTECODE=1 python3 -B` enforced on every invocation).

---

## Executive Summary of Verified Findings & Drop-In Specifications

| Item | Location | Defect / Hazard | Verified Drop-In Fix |
|---|---|---|---|
| **1. `T1_A6_02` (F27)** | `tests/e2e_suite/tier1_cli_stdlib_docs.py:982-1024`, `harness.py:114-122` | Combining `wrap_malloc=True` + `measure_rss=True` triggers `wrap_trap.c`'s `setvbuf(stdout, NULL, _IONBF, 0)`, masking glibc `printf`'s `+128 KiB` RSS bloat (`512 -> 384 KiB`). Live probe also proved monolithic shim (pre-M3) adds `+128 KiB`, while M1 selective IO `fwrite` achieves `384 KiB (+0 KiB)`. | Split into Run 1 unwrapped RSS (`wrap_malloc=False, measure_rss=True, rss_runs=3`) + Run 2 `--wrap=malloc` (`wrap_malloc=True, measure_rss=False`). Also split `T1_A6_05` (`L1199-1207`) & `T2_A6_06` (`tier2_soundness_safety.py:932-940`), and reject `wrap_malloc and measure_rss` in `harness.py:zc_compile_and_run`. |
| **2. `T1_A6_06` (IV-01 + F30)** | `tests/e2e_suite/tier1_cli_stdlib_docs.py:1216-1246` | `-m py_compile` ignores `-B` and writes `benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc` into repo tree (**still present on disk** — worker must delete!). Also `r"mib"` falsely matched baseline `40 MiB`/`32 MiB`. | Replace `py_compile` with in-memory `ast.parse(...)` + `compile(..., "exec")` (0 bytes written to disk). Delete `benchmarks/__pycache__/`. Tighten `MiB·s`, `wait4`, `procfs`, `SwissMap`, and C1 `memset` regexes (verified 0 false baseline hits). |
| **3. `T1_A6_01` (F15)** | `tests/e2e_suite/tier1_cli_stdlib_docs.py:965-979` | `tests/test_compiler_core.py:703-720` checks `LEAN_BIN`, `LEAN4_BIN`, and `Path.home() / ".elan/.../lean"` before `PATH`. | Set `env_nolean["HOME"] = str(td_path)`, pop `LEAN_BIN`/`LEAN4_BIN`, and strip both `lean` and `lean.exe` entries from `PATH`. |
| **4. `T1_A4_05` & `T1_A4_06` (F26)** | `tests/e2e_suite/tier1_cli_stdlib_docs.py:213-368` | `T1_A4_05` never asserted `    requires(true)` indent (live `zc fmt` currently collapses it to col 0). `T1_A4_06` placed `helper.zc` in `src/` (bypassing `zc.toml` `include_dirs`), ignored `publishDiagnostics`, and accepted `null`/`[]` for `references`, `rename`, `signatureHelp`. | `T1_A4_05`: assert `"\n    requires(true)\n" in formatted1`. `T1_A4_06`: move helper to `lib/helper.zc` with `include_dirs = ["lib"]`, verify `publishDiagnostics` has 0 errors, `references >= 2` (lines `{2,7}`), `rename` has `>= 2` edits with `newText == "calc_val"`, `signatureHelp` has non-empty `signatures` containing `"add_two"`. |
| **5. `T2_A4_05` (F22)** | `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:431-481` | Wholly exempting `E4002` skipped `E4002.fix` (`mut T[]`); not exempting `W4002` and `E5501` caused guaranteed false negatives on `W4002.cause` (`Slice<T>`) and `E5501.bad` (Rust `Vec<u8>`); `legacy_pats` also missed `fn boom<T>` (`E2008`/`E2011`) and `chan<...>` (`E3011`). | Query `./bin/zc explain <code> --diag=ai` (verified native structured JSON with keys `title`, `cause`, `bad`, `good`, `fix`) and apply exact section-aware rules (verified live across all 72 codes). |
| **6. `T1_A5_04`, `T1_A5_07`, `T1_A5_09`, `T2_A5_05` (F23/F24)** | `tier1_cli_stdlib_docs.py:606-650, 710-784, 853-885`; `tier2_parser_cli_stdlib_docs.py:754-791` | `T1_A5_04` brittle regex breaks on comments/helpers/`u8`/`usize`; `T1_A5_07` leaks `u_sock` and risks M4 `opaque` `E2004`; `T1_A5_09` passes on 50 B comment stubs; `T2_A5_05` compiles UBSan twice. | Exact drop-in specs below for all 4 tests (+ `T1_A5_03`/`T2_A5_06` `opaque` isolation, `T1_A6_05` C11 layout probe, and optional `T2_A6_07`/`T2_A6_08` to resolve IV-02 cleanly at 34/34 in both tiers). |

---

## Detailed Findings & Verified Drop-In Specifications

### 1. `T1_A6_02` — F27 Peak-RAM False Positive (`tests/e2e_suite/tier1_cli_stdlib_docs.py:982-1024`)

#### Root Cause & Live `/tmp` Verification
- In `tests/e2e_suite/tier1_cli_stdlib_docs.py:996-1004`, `T1_A6_02` passes `wrap_malloc=True, measure_rss=True` together. `harness.py:117-121` injects `__attribute__((constructor)) setvbuf(stdout, NULL, _IONBF, 0);`, which prevents glibc `printf()` from allocating its stdio buffer/arena and masks the `+128 KiB` RSS bloat (`512 KiB -> 384 KiB`).
- **Current M1 Implementation State**: `csrc/zclang_std_shim.c:612-656` ALREADY implements F27 (stack-formatted decimal buffer + `fwrite(..., stdout)`, zero `printf`).
- **Live `/tmp` C11 + `measure_peak_rss_kib` Probe Results** (3 runs each, 0 KiB variance):
  ```text
  c_noio                                 : rc=  0 med= 384 KiB samples=[384, 384, 384]
  m1_fwrite_unwrapped (SELECTIVE IO)     : rc=  0 med= 384 KiB samples=[384, 384, 384]  (delta=+0 KiB!)
  m1_fwrite_100calls_unwrapped (790 B)   : rc=  0 med= 384 KiB samples=[384, 384, 384]  (delta=+0 KiB!)
  m1_fwrite_pure_wrap (NO setvbuf)       : rc=  0 med= 384 KiB samples=[384, 384, 384]
  m1_fwrite_full_shim_unwrapped (pre-M3) : rc=  0 med= 512 KiB samples=[512, 512, 512]  (delta=+128 KiB)
  old_printf_1call_unwrapped             : rc=  0 med= 512 KiB samples=[512, 512, 512]  (delta=+128 KiB)
  old_printf_5calls_unwrapped            : rc=  0 med= 512 KiB samples=[512, 512, 512]  (delta=+128 KiB)
  posix_write_unwrapped                  : rc=  0 med= 384 KiB samples=[384, 384, 384]
  ```
- **Crucial Insight**:
  1. Unwrapped `m1_fwrite` with `-DZC_STD_SELECTIVE -DZC_STD_NEED_IO` hits **`384 KiB` (`+0 KiB` vs `noio`)**, matching raw POSIX `write(1, ...)` and passing `<= base_rss + 32` (`416 KiB`) with full margin.
  2. Unwrapped `old_printf` hits **`512 KiB` (`+128 KiB`)**, failing `<= 416 KiB` cleanly (zero false positive!).
  3. Unwrapped `m1_fwrite` linked against the monolithic non-selective `zclang_std_shim.c` (pre-M3 `driver.py`) STILL measures **`512 KiB` (`+128 KiB`)**, meaning end-to-end `./bin/zc` `std/io` Peak RSS genuinely verifies BOTH F27 (`fwrite`, M1) AND F28 (selective shim gating, M3). (Isolated F27 without M3 is already verified by `T2_A6_05`.)

#### Exact Drop-In Specification (`tier1_cli_stdlib_docs.py:995-1024`)
```python
    expected_out = (
        "ans: 42\n"
        "zero: 0\n"
        "neg: -1\n"
        "max: 9223372036854775807\n"
        "min: -9223372036854775808\n"
    )
    base_rss = session.get_baseline_noio_rss_kib()

    # 1. Unwrapped end-user binary Peak-RSS measurement (no setvbuf constructor masking!)
    cr_rss = zc_compile_and_run(
        session,
        src,
        strict=True,
        opt="O3",
        wrap_malloc=False,
        measure_rss=True,
        rss_runs=3,
    )
    assert_run_ok(cr_rss, expected_rc=0, context="F27 print_i64 unwrapped execution + RSS")
    assert cr_rss.run_res is not None
    if cr_rss.run_res.stdout != expected_out:
        raise E2EFailure(f"F27 stdout mismatch (unwrapped):\nEXPECTED:\n{expected_out!r}\nGOT:\n{cr_rss.run_res.stdout!r}")
    assert cr_rss.rss_kib is not None
    limit = base_rss + 32
    if cr_rss.rss_kib > limit:
        raise E2EFailure(
            f"F27/F28 `zc_print_i64` unwrapped Peak RSS bloat: median={cr_rss.rss_kib} KiB "
            f"(samples={cr_rss.rss_samples}) exceeds baseline zc_noio ({base_rss} KiB) + 32 KiB = {limit} KiB "
            f"(delta=+{cr_rss.rss_kib - base_rss} KiB; check glibc printf removal [F27] & selective shim gating [F28]!)"
        )

    # 2. Separate --wrap=malloc zero-heap verification
    cr_wrap = zc_compile_and_run(
        session,
        src,
        strict=True,
        opt="O3",
        wrap_malloc=True,
        measure_rss=False,
    )
    assert_run_ok(cr_wrap, expected_rc=0, context="F27 print_i64 zero-heap --wrap=malloc")
    assert cr_wrap.run_res is not None
    if cr_wrap.run_res.stdout != expected_out:
        raise E2EFailure(f"F27 stdout mismatch (--wrap=malloc):\nEXPECTED:\n{expected_out!r}\nGOT:\n{cr_wrap.run_res.stdout!r}")
```
- **Additional Hardening (Same Anti-Pattern)**:
  - `T1_A6_05` (`tier1_cli_stdlib_docs.py:1199-1207`) and `T2_A6_06` (`tier2_soundness_safety.py:932-940`) also pass `wrap_malloc=True, measure_rss=True` together. Split both into separate unwrapped RSS (`wrap_malloc=False, measure_rss=True`) + `--wrap=malloc` (`wrap_malloc=True, measure_rss=False`) runs.
  - Add a structural guard in `tests/e2e_suite/harness.py:442` (`zc_compile_and_run`):
    ```python
    if wrap_malloc and measure_rss:
        raise ValueError(
            "Do not combine `wrap_malloc=True` and `measure_rss=True`: wrap_trap.c's "
            "`setvbuf(_IONBF)` constructor alters stdio Peak RSS. Run two separate calls."
        )
    ```
  - *(Bonus for `T1_A6_05:1134-1136`)*: Replace the comment-spoofable substring check `"zc_boot_arena_carve_aligned" not in arena_hdr` with a 20-line C11 probe compiled against `csrc/zc_boot_arena.h` & `csrc/zc_vmem.h` verifying: (a) `zc_boot_arena_carve_aligned(&a, 8, 8)` twice yields pointers exactly `8` bytes apart (not 128 B), and (b) `ZcSwissMap` uses a single `ZcVmemRegion` (`m.ctrl == m.region.base && m.slots == m.region.base + m.slots_offset`, verified against `csrc/zc_vmem.h:864-874` and `csrc/zc_boot_arena.h:214-232`).

---

### 2. `T1_A6_06` — IV-01 Pollution Fix + Non-Brittle F30 Regexes (`tests/e2e_suite/tier1_cli_stdlib_docs.py:1216-1246`)

#### Current State of `benchmarks/zc_vs_c_vs_rust.py` (Verified Live)
- **Active Working-Tree Pollution Still Present**: `benchmarks/__pycache__/zc_vs_c_vs_rust.cpython-312.pyc` is currently on disk. **The Iteration 2 Worker MUST delete `benchmarks/__pycache__/`** and verify `find benchmarks tests/e2e_suite -name '__pycache__' -o -name '*.pyc'` is empty after full Tier 1 + Tier 2 execution.
- **M1 F30 Status**: `benchmarks/zc_vs_c_vs_rust.py` has NOT yet been updated by M1:
  - Line 1502 still contains `memset(a.base, 0, 2ULL * 1024ULL * 1024ULL); /* pre-fault like warm heap */`.
  - Lines 928 (`40 MiB`), 1754 (`32 MiB`), 1844 (`32 MiB`), 2142 (`32 MiB`) caused `("Memory-Time MiB*s", r"mib")` at `tier1_cli_stdlib_docs.py:1236` to false-pass on baseline!
  - All tightened patterns below were live-verified to have **0 false matches** on the unmodified baseline `benchmarks/zc_vs_c_vs_rust.py`, while avoiding coupling to any specific internal helper function name M1 might choose.

#### Exact Drop-In Specification (`tier1_cli_stdlib_docs.py:1216-1246`)
Add `import ast` at the top of `tests/e2e_suite/tier1_cli_stdlib_docs.py`, then replace `_t1_a6_06_benchmark_honest_memory_metrics_and_c1_fix`:
```python
def _t1_a6_06_benchmark_honest_memory_metrics_and_c1_fix(session: E2ESession) -> None:
    _ = session
    bench_path = REPO_ROOT / "benchmarks" / "zc_vs_c_vs_rust.py"
    if not bench_path.is_file():
        raise E2EFailure(f"F30 missing benchmark script `{bench_path}`")
    text = bench_path.read_text(encoding="utf-8")

    # 1. Pure in-memory syntax + bytecode validation (ZERO disk writes — never call `py_compile` in-place!)
    try:
        tree = ast.parse(text, filename=str(bench_path))
        compile(tree, str(bench_path), "exec")
    except SyntaxError as exc:
        raise E2EFailure(f"F30 `benchmarks/zc_vs_c_vs_rust.py` syntax error: {exc}") from exc

    # 2. C1 2 MiB over-prefault bug must be removed (whitespace/suffix-tolerant regex)
    if re.search(
        r"memset\s*\(\s*a\.base\s*,\s*0\s*,\s*2(?:ULL|UL|U|LL|L)?\s*\*\s*1024(?:ULL|UL|U|LL|L)?\s*\*\s*1024(?:ULL|UL|U|LL|L)?\s*\)",
        text,
    ):
        raise E2EFailure("F30 benchmark still contains C1 2 MiB `memset(a.base, 0, ...)` over-prefault bug!")

    # 3. Honest multi-dimensional memory metrics + wait4/procfs helper + SwissMap comparison
    low = text.lower()
    missing: list[str] = []
    for label, pat in (
        ("C wait4 measurement helper", r"\bwait4\b"),
        ("procfs memory reader (/proc/ / smaps_rollup / VmHWM)", r"/proc/|smaps_rollup|\bvmhwm\b"),
        ("ru_maxrss", r"\bru_maxrss\b"),
        ("VmHWM", r"\bvmhwm\b"),
        ("USS", r"\buss\b|private_dirty|smaps_rollup"),
        ("Memory-Time MiB·s", r"mib[·*\-._]*s\b|mib\s*[·*]\s*s\b|memory[_\-\s]*time"),
        ("geometric mean", r"geomean|geometric"),
        ("SwissMap comparison", r"swissmap|zc_swiss_map"),
    ):
        if not re.search(pat, low):
            missing.append(label)
    if missing:
        raise E2EFailure(
            f"F30 `benchmarks/zc_vs_c_vs_rust.py` missing required honest memory metrics/helpers: {missing}"
        )
```

---

### 3. `T1_A6_01` — No-Lean Guard Isolation (`tests/e2e_suite/tier1_cli_stdlib_docs.py:965-979`)

#### Root Cause (`tests/test_compiler_core.py:703-720`)
`_find_lean_bin()` checks, in order:
1. `os.environ.get("LEAN_BIN")` or `os.environ.get("LEAN4_BIN")` (`L704`)
2. `Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean[.exe]"` (`L708-719`)
3. `shutil.which("lean")` (`L720`)

`test_compiler_core.py` has zero other references to `HOME` or `Path.home()` (verified via `grep`), so pointing `HOME` to `str(td_path)` is completely safe and genuinely enforces the no-Lean path even on machines with `~/.elan` installed.

#### Exact Drop-In Specification (`tier1_cli_stdlib_docs.py:965-979`)
```python
        # (c) tests/test_compiler_core.py exits 0 when `lean` is genuinely unavailable
        #     (override HOME to hide ~/.elan, unset LEAN_BIN/LEAN4_BIN, and strip `lean` from PATH)
        env_nolean = session.make_env()
        env_nolean["HOME"] = str(td_path)
        env_nolean.pop("LEAN_BIN", None)
        env_nolean.pop("LEAN4_BIN", None)
        path_parts = [
            p
            for p in env_nolean.get("PATH", "").split(os.pathsep)
            if p and not (Path(p) / "lean").exists() and not (Path(p) / "lean.exe").exists()
        ]
        env_nolean["PATH"] = os.pathsep.join(path_parts)
        r_core = run_cmd(
            [sys.executable, "-B", str(REPO_ROOT / "tests" / "test_compiler_core.py")],
            cwd=REPO_ROOT,
            env=env_nolean,
            timeout=120,
        )
        if r_core.rc != 0:
            raise E2EFailure(
                f"F15 `tests/test_compiler_core.py` failed without `lean` (rc={r_core.rc}):\n"
                f"STDERR:\n{r_core.stderr[-1000:]}\nSTDOUT:\n{r_core.stdout[-600:]}"
            )
        if "Zero-Float AST Audit" not in r_core.stdout:
            raise E2EFailure(
                f"F15 `tests/test_compiler_core.py` did not report Zero-Float AST / Lean guard section:\n"
                f"{r_core.stdout[-600:]}"
            )
```

---

### 4. `T1_A4_05` & `T1_A4_06` — Formatter Contract Indent & LSP Strict Payloads (`tests/e2e_suite/tier1_cli_stdlib_docs.py:213-368`)

#### 4A. `T1_A4_05` (`tier1_cli_stdlib_docs.py:213-257`)
- **Live Probe Verification**: Running `./bin/zc fmt --stdout` on `T1_A4_05`'s current snippet outputs:
  - Line 4: `'requires(true)'` (collapsed to column 0 — bug in `zclang/formatter.py:1049-1084`, which handles `in_view_body` and `in_phase_header` with `extra_indent = 1` = `"    "` 4 spaces, but has no `in_fn_header` for `requires`/`ensures`!)
  - Line 9: `'    x := c ? a ? : b?'` (ternary bug corrupting `a?` into `a ?`)
- **Exact Drop-In Addition** (immediately after line 248 in `tier1_cli_stdlib_docs.py`):
  ```python
        if "\n    requires(true)\n" not in formatted1:
            raise E2EFailure(
                f"F26 formatter failed to indent multiline contract `    requires(true)` (4 spaces):\n{formatted1}"
            )
  ```
  *(Note: `formatter.py` strips all leading whitespace during `_tokenize_source` at `L285-287` and recomputes indent from scratch at `L1084`, so `requires(true)` in `unformatted` can be placed at column 0 or 4 spaces; placing `requires(true)` at column 0 in `unformatted` even better demonstrates active indentation to 4 spaces.)*

#### 4B. `T1_A4_06` (`tier1_cli_stdlib_docs.py:259-368`)
- **Verified Mechanics**:
  - `zclang/comptime.py:1488-1506` (`_find_zc_import_path`) checks `cur_dir / rel` BEFORE `include_dirs`. Placing `helper.zc` in `src/helper.zc` next to `src/main.zc` bypassed `zc.toml` completely!
  - `zclang/lsp_server.py:516-522` currently calls `expand_imports_cimports_and_comptime` with NO `include_dirs`. Moving `helper.zc` to `lib/helper.zc` with `include_dirs = ["lib"]` in `zc.toml` causes `didOpen` to emit an `E0002` error diagnostic (`severity == 1`) until M3 implements `zc.toml` loading in `lsp_server.py`.
  - Exact 0-based coordinates in `main_src`:
    ```text
    L0: import "helper.zc"
    L1:
    L2: fn compute(val: i64) -> i64 {    # `compute` is cols 3..10 -> pos (2, 4)
    L3:     add_two(val, 10)             # inside `add_two(` arg 0 -> pos (3, 13)
    L4: }
    L5:
    L6: fn main() -> i32 {
    L7:     x := compute(32)             # second reference to `compute` at L7 cols 9..16
    L8:     cold if x != 42 => return 1i32
    L9:     0i32
    L10: }
    ```
- **Exact Drop-In Specification (`tier1_cli_stdlib_docs.py:259-368`)**:
  1. Write `zc.toml` with `include_dirs = ["lib"]` (instead of `["src"]`).
  2. Create `(proj / "lib").mkdir()` and write `proj / "lib" / "helper.zc"` (NOT `src/helper.zc`). Keep `proj / "src" / "main.zc"` importing `"helper.zc"`.
  3. After `rc, responses, stderr_s = lsp_session_exchange(session, msgs, cwd=proj)`, validate:
     - **Response existence & no JSON-RPC errors** for `id in (1, 2, 3, 4, 5)` (existing check).
     - **`textDocument/publishDiagnostics` (proves `zc.toml` `include_dirs = ["lib"]` resolved `lib/helper.zc`)**:
       ```python
       pub_notifs = [
           m for m in responses
           if m.get("method") == "textDocument/publishDiagnostics"
           and (m.get("params") or {}).get("uri") == uri
       ]
       if not pub_notifs:
           raise E2EFailure(
               f"F26 LSP did not emit `textDocument/publishDiagnostics` for {uri}"
           )
       last_diags = (pub_notifs[-1].get("params") or {}).get("diagnostics") or []
       err_diags = [d for d in last_diags if isinstance(d, dict) and d.get("severity", 1) == 1]
       if err_diags:
           raise E2EFailure(
               f"F26 LSP `zc.toml` `include_dirs = [\"lib\"]` failed to resolve `lib/helper.zc`; "
               f"publishDiagnostics reported {len(err_diags)} error(s): {err_diags[:3]}"
           )
       ```
     - **`textDocument/documentSymbol` (`id=2`)**:
       ```python
       syms = by_id[2]["result"]
       if not isinstance(syms, list) or len(syms) < 2:
           raise E2EFailure(f"F26 LSP documentSymbol expected >=2 symbols (`compute`, `main`), got: {syms}")
       sym_names = {str(s.get("name", "")) for s in syms if isinstance(s, dict)}
       if not {"compute", "main"}.issubset(sym_names):
           raise E2EFailure(f"F26 LSP documentSymbol missing `compute`/`main`: got {sorted(sym_names)}")
       ```
     - **`textDocument/references` (`id=3`, cursor on `compute` at L2:4)**:
       ```python
       refs = by_id[3]["result"]
       if not isinstance(refs, list) or len(refs) < 2:
           raise E2EFailure(
               f"F26 LSP `references` for `compute` expected >=2 locations (def L2 + call L7), got: {refs}"
           )
       ref_lines = {
           int(((loc.get("range") or {}).get("start") or {}).get("line", -1))
           for loc in refs
           if isinstance(loc, dict)
       }
       if not {2, 7}.issubset(ref_lines):
           raise E2EFailure(
               f"F26 LSP `references` for `compute` missing expected lines {{2, 7}}, got lines {sorted(ref_lines)}: {refs}"
           )
       ```
     - **`textDocument/rename` (`id=4`, rename `compute` -> `calc_val`)**:
       ```python
       ren = by_id[4]["result"]
       if not isinstance(ren, dict):
           raise E2EFailure(f"F26 LSP `rename` expected WorkspaceEdit object, got: {ren!r}")
       edits: list[dict] = []
       if isinstance(ren.get("changes"), dict):
           for file_edits in ren["changes"].values():
               if isinstance(file_edits, list):
                   edits.extend(e for e in file_edits if isinstance(e, dict))
       elif isinstance(ren.get("documentChanges"), list):
           for doc_edit in ren["documentChanges"]:
               if isinstance(doc_edit, dict) and isinstance(doc_edit.get("edits"), list):
                   edits.extend(e for e in doc_edit["edits"] if isinstance(e, dict))
       if len(edits) < 2 or not all(e.get("newText") == "calc_val" for e in edits):
           raise E2EFailure(
               f"F26 LSP `rename` expected >=2 edits with `newText == 'calc_val'` in `changes`/`documentChanges`, got: {ren}"
           )
       ```
     - **`textDocument/signatureHelp` (`id=5`, cursor inside `add_two(val, 10)` at L3:13)**:
       ```python
       sig = by_id[5]["result"]
       sigs = sig.get("signatures") if isinstance(sig, dict) else None
       if not isinstance(sigs, list) or len(sigs) < 1:
           raise E2EFailure(
               f"F26 LSP `signatureHelp` inside `add_two(val, 10)` expected non-empty `signatures`, got: {sig!r}"
           )
       if not any("add_two" in str(s.get("label", "")) for s in sigs if isinstance(s, dict)):
           raise E2EFailure(
               f"F26 LSP `signatureHelp` signatures do not describe `add_two`: {sigs}"
           )
       ```
  4. **Harness Hardening (`harness.py:765`)**: Wrap `json.loads(payload)` inside `_lsp_parse_frames` with `try ... except json.JSONDecodeError as exc: raise E2EFailure(f"Malformed JSON-RPC frame from `zc lsp`: {exc}\nPAYLOAD: {payload[:400]}") from exc`.

---

### 5. `T2_A4_05` — Section-Aware `zc explain` Audit (`tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:431-481`)

#### Verified CLI & `zclang/diag_explain.py` Facts
1. `./bin/zc explain <CODE> --diag=ai` (`zclang/driver.py:3013-3014`, `zclang/diag_explain.py:750-752`) ALREADY outputs exact compact JSON with fields:
   `{"code", "title", "category", "cause", "bad", "good", "fix"}` — zero fragile human-text regex splitting required!
2. Live audit across all 72 current codes in `zclang/diag_explain.py` revealed:
   - **`E4002` (`L401-409`)**: `cause` (`L405`) and `bad` (`L406`) legitimately show legacy syntax (`let`, `Slice<T>`, `MutSlice<T>`, `Result<T, E>`, `ptr<T>`); **`fix` (`L408`) contains legacy `mut T[]`** (previously missed because all of `E4002` was skipped!).
   - **`W4002` (`L696-703`)**: `cause` (`L699`) legitimately lists `Slice<T>` (previously false-failed because `W4002` was not exempted alongside `E4002`!). `good` (`L701`) and `fix` (`L702`) must be canonical.
   - **`E5501` (`L570-577`, FFI Bridge)**: `bad` (`L574`) is genuinely **Rust** code (`pub struct BadMsg { name: String, data: Vec<u8> }`). Flagging `Vec<` on `E5501.bad`/`E5501.cause` is a guaranteed false negative even after M3 completes F22.
   - **Previously missed real F22 legacy `<T>` bugs**: `E2008.bad` (`fn boom<T>`), `E2008.good` (`fn ok<T>`), `E2011.bad` (`fn f<T: Hashable>`), `E3011.bad` (`chan<u8[8192]>`), `E3011.good` (`chan<u8[256]>`). Adding `chan<` and `fn\s+[A-Za-z_][A-Za-z0-9_]*<` catches all 5!
   - **`E5102.fix` (`L456`)**: contains phantom `#[fast_math]` — forbidden in ALL sections of ALL codes.
   - **`E5601`/`E5602`/`E5603` (`L600-625`)**: `bad`/`good` contain fake ZC code examples (`@virtual\nfn ...`, `bitpacked struct`) and `E5601.fix` recommends `bitpacked struct`. In `bad`/`good` (and all non-`E5601..E5603` codes), `@virtual` and `bitpacked struct` must ALWAYS be forbidden. In `E5601`/`E5602`/`E5603` prose (`title`/`cause`/`fix`), forbid them UNLESS explicitly qualified as `mem_budget`/`planner`/`mem-plan` AND explicitly distinguished from ZC surface syntax (`not ` / `parser` / `explicit_virtual`) — note: do **NOT** include `"json"` in the qualification predicate because baseline `E5601.fix` contains `<spec.json>`!

#### Exact Drop-In Specification (`tier2_parser_cli_stdlib_docs.py:445-481`)
```python
        phantom_always = (
            ("phantom `#[fast_math]`", re.compile(r"#\[fast_math\]")),
        )
        phantom_planner_only = (
            ("phantom `@virtual`", re.compile(r"@virtual\b")),
            ("phantom `bitpacked struct`", re.compile(r"\bbitpacked\s+struct\b")),
        )
        legacy_mut_pat = ("legacy `mut ` in slice/param", re.compile(r"\bmut\s+[A-Za-z_][A-Za-z0-9_]*\s*(?:\[|:)"))
        legacy_angle_pat = (
            "legacy `<T>` generic",
            re.compile(
                r"\b(?:Box|Wrap|Vec|Pair|Slice|MutSlice|Result|Option|VarArray|ptr|chan"
                r"|fn\s+[A-Za-z_][A-Za-z0-9_]*)<"
            ),
        )

        def _audit_code(code: str) -> list[str]:
            r_one = zc_cli(session, ["explain", code, "--diag=ai"], cwd=td)
            if r_one.rc != 0:
                return [f"{code}: exit rc={r_one.rc}"]
            obj = parse_diag_json(r_one.stdout)
            if not obj:
                return [f"{code}: `--diag=ai` returned invalid JSON: {r_one.stdout[:200]!r}"]
            found: list[str] = []
            for sec in ("title", "cause", "bad", "good", "fix"):
                txt = str(obj.get(sec, ""))
                # 1. `#[fast_math]` is phantom everywhere
                for label, pat in phantom_always:
                    if pat.search(txt):
                        found.append(f"{code}.{sec}: {label}")
                # 2. `@virtual` / `bitpacked struct`: always forbidden in `bad`/`good` and non-E5601..E5603 codes;
                #    in E5601..E5603 prose (`title`/`cause`/`fix`), only permitted if explicitly qualified as planner-only.
                for label, pat in phantom_planner_only:
                    if pat.search(txt):
                        if sec in ("bad", "good") or code not in ("E5601", "E5602", "E5603"):
                            found.append(f"{code}.{sec}: {label}")
                        else:
                            low = txt.lower()
                            is_qualified = (
                                ("mem_budget" in low or "planner" in low or "mem-plan" in low)
                                and ("not " in low or "parser" in low or "explicit_virtual" in low)
                            )
                            if not is_qualified:
                                found.append(f"{code}.{sec}: unqualified {label}")
                # 3. Legacy ZC syntax:
                #    - E4002 & W4002: exempt `cause` & `bad` (which intentionally quote legacy syntax),
                #      while STRICTLY auditing `title`, `good`, and `fix` (catches E4002.fix `mut T[]`!).
                if code in ("E4002", "W4002") and sec in ("cause", "bad"):
                    continue
                if legacy_mut_pat[1].search(txt):
                    found.append(f"{code}.{sec}: {legacy_mut_pat[0]}")
                #    - E5501 (Rust FFI bridge): exempt Rust `Vec<u8>` in `cause`/`bad`,
                #      while still auditing `good`/`fix` and all other codes.
                if not (code == "E5501" and sec in ("cause", "bad")):
                    if legacy_angle_pat[1].search(txt):
                        found.append(f"{code}.{sec}: {legacy_angle_pat[0]}")
            return found
```
- **Live Verification Result**: Ran this exact logic via `./bin/zc explain <code> --diag=ai` across all 72 codes -> caught **23/23 real baseline F22 defects** (including `E4002.fix` `mut T[]`, `E2008`/`E2011`/`E3011` `<T>`, `E5102.fix` `#[fast_math]`, `E5601.fix` `bitpacked struct`, `E5602`/`E5603` `@virtual`) with **0 false positives** on `E5501` and `W4002`!

---

### 6. Area A5 Remediation Specs (`T1_A5_04`, `T1_A5_07`, `T1_A5_09`, `T2_A5_05`)

#### 6A. `T1_A5_04` — Robust Float Formatter Discovery (`tier1_cli_stdlib_docs.py:606-650`)
Replace lines 606-634 with comment-stripped, `re.finditer`-based signature matching supporting every ZC integer width:
```python
    fmt_path = REPO_ROOT / "stdlib" / "std" / "fmt.zc"
    fmt_text = fmt_path.read_text(encoding="utf-8")
    # Strip /* ... */ and // ... comments before scanning declarations
    fmt_clean = re.sub(r"/\*.*?\*/", "", fmt_text, flags=re.S)
    fmt_clean = re.sub(r"//[^\n]*", "", fmt_clean)

    prec_literals = {
        "i8": "2i8",
        "u8": "2u8",
        "i16": "2i16",
        "u16": "2u16",
        "i32": "2i32",
        "u32": "2u32",
        "i64": "2i64",
        "u64": "2u64",
        "isize": "2isize",
        "usize": "2usize",
    }
    fn_name: str | None = None
    call_expr: str | None = None
    sig_re = re.compile(
        r"\bpub\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*->\s*([A-Za-z_][A-Za-z0-9_]*)"
    )
    for m in sig_re.finditer(fmt_clean):
        cand_name, raw_params, ret_ty = m.group(1), m.group(2), m.group(3)
        if ret_ty != "bool":
            continue
        params = [p.strip() for p in raw_params.split(",") if p.strip()]
        if len(params) not in (2, 3) or not all(":" in p for p in params):
            continue
        ty0 = re.sub(r"\s+", "", params[0].split(":", 1)[1])
        ty1 = params[1].split(":", 1)[1].strip()
        if ty0 != "&FmtBuf" or ty1 != "f64":
            continue
        if len(params) == 2:
            fn_name = cand_name
            call_expr = f"{cand_name}(&fb, 3.14159)"
            break
        ty2 = params[2].split(":", 1)[1].strip()
        if ty2 in prec_literals:
            fn_name = cand_name
            call_expr = f"{cand_name}(&fb, 3.14159, {prec_literals[ty2]})"
            break

    if fn_name is None or call_expr is None:
        raise E2EFailure(
            "F24 `stdlib/std/fmt.zc` does not define a `pub fn <name>(buf: &FmtBuf, val: f64[, prec: <int>]) -> bool` float formatter!"
        )
```

#### 6B. `T1_A5_07` — Close `u_sock` & Isolate Contract §2 From `std/net` (`tier1_cli_stdlib_docs.py:710-784`)
- **Verified Shim Contract** (`csrc/zclang_std_shim.c:41-45, 2790-2818`): `zc_std_udp_bind_ipv4`, `zc_std_tcp_listen_ipv4`, `zc_std_tcp_accept`, and `zc_std_tcp_connect_ipv4` share a unified kind-tagged socket slot pool; `zc_std_tcp_close(handle)` passes `ZC_SOCK_KIND_NONE` and closes ANY of those `int64_t` UDP or TCP handles, returning `0i32` on success (`-9` `-EBADF` on invalid/double close).
- **Exact Drop-In Split**: Split `T1_A5_07` into two isolated compiles so M4 adding `opaque` / distinct wrapper types in `stdlib/std/net.zc` can NEVER cause an `E2004: duplicate function declaration` collision against Contract §2 `extern "C"` prototypes:
  1. `src_std_net` (imports `"std/net"` and `"std/string"` ONLY — no `extern "C"` redeclarations): runs existing Part 1 (`udp_bind_loopback`, `udp_local_port`, `udp_set_recv_timeout_ms`, `udp_send_loopback`, `udp_recv`, `udp_close`) under `wrap_malloc=True`.
  2. `src_abi_net` (imports `"std/string"` ONLY — **NO `import "std/net"`**; declares the exact 9 Contract §2 `extern "C"` functions from `PROJECT.md:123-131`):
     - Part 2 (IPv4 UDP): after verifying `urn == 4`, `src_ip[0] == loopback`, `urx[0..4] == b"udp4"`, **explicitly close `u_sock`**:
       ```zc
       cold if zc_std_tcp_close(u_sock) != 0i32 => return 4i32
       ```
     - Part 3 (IPv4 TCP): check `zc_std_tcp_close(srv) == 0i32`, `zc_std_tcp_close(cli) == 0i32`, `zc_std_tcp_close(lst) == 0i32`.
     - Run under `wrap_malloc=True, run_timeout=15.0`.
- **Same Isolation Recommended For**:
  - `T1_A5_03` (`tier1_cli_stdlib_docs.py:502-565`): split `src_std_fs` (`import "std/fs"` testing 0-byte `fs_write_file`) from `src_abi_fs` (`import "std/string"` ONLY + Contract §2 `zc_std_fs_*` / `zc_std_file_*`) to eliminate any M4 `std/fs.zc` `opaque`/`E2004` hazard.
  - `T2_A5_06` (`tier2_parser_cli_stdlib_docs.py:793-838`): split `src_std_net` (`import "std/net"` UDP recv timeout) from `src_abi_net_fs` (NO `import "std/net"`, TCP accept timeout + invalid `zc_std_tcp_read`/`zc_std_file_read`/`zc_std_file_close` handles; shared `ZC_RT_CACHE_DIR` keeps the second UBSan compile fast).

#### 6C. `T1_A5_09` — Non-Vacuous `>= 2` `pub fn` Check Per M4 Module (`tier1_cli_stdlib_docs.py:853-885`)
Replace the stub-spoofable length/heap check at lines 862-885 with:
```python
    heap_re = re.compile(r"\b(?:malloc|calloc|realloc|free)\s*\(")
    pub_fn_re = re.compile(r"\bpub\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)\b")
    for mod in required:
        mod_path = stdlib_dir / f"{mod}.zc"
        text = mod_path.read_text(encoding="utf-8")
        # Strip comments and string literals so comments cannot spoof `pub fn` or trigger `malloc(`
        code_only = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
        code_only = re.sub(r"//[^\n]*", "", code_only)
        code_only = re.sub(r'[bc]?"(?:\\.|[^"\\])*"', '""', code_only)
        if len(code_only.strip()) < 40:
            raise E2EFailure(
                f"F24 module `std/{mod}.zc` appears stubbed/comment-only ({len(code_only.strip())} code B)"
            )
        pub_fns = pub_fn_re.findall(code_only)
        if len(pub_fns) < 2:
            raise E2EFailure(
                f"F24 module `std/{mod}.zc` must export >= 2 `pub fn` functions, found {len(pub_fns)}: {pub_fns}"
            )
        if heap_re.search(code_only):
            raise E2EFailure(f"F24 module `std/{mod}.zc` contains forbidden heap call")

        # Must pass `--check-only --strict-syntax` via importing it
        imp_src = f'import "std/{mod}"\n\nfn main() -> i32 {{\n    0i32\n}}\n'
        res, _ = zc_check(session, imp_src, strict=True, diag="json")
        if res.rc != 0:
            raise E2EFailure(
                f"F24 importing `std/{mod}` failed `--check-only --strict-syntax` (rc={res.rc}):\n{res.stderr[:600]}"
            )
        # Must pass `zc fmt --check`
        with session.tempdir() as td:
            rfmt = zc_cli(session, ["fmt", "--check", str(mod_path)], cwd=td)
            if rfmt.rc != 0:
                raise E2EFailure(
                    f"F24 `stdlib/std/{mod}.zc` failed `zc fmt --check` (rc={rfmt.rc})"
                )

    # Combined coexistence check: importing all 7 new M4 modules together must compile & run with 0 E2004 collisions and 0 malloc
    all_imports = "\n".join(f'import "std/{mod}"' for mod in required)
    combo_src = f"{all_imports}\n\nfn main() -> i32 {{\n    0i32\n}}\n"
    cr_all = zc_compile_and_run(session, combo_src, strict=True, wrap_malloc=True)
    assert_run_ok(cr_all, expected_rc=0, context="F24 all 7 new M4 modules combined import + --wrap=malloc")
```

#### 6D. `T2_A5_05` — Merge `src_eof` + `src_full` Into 1 UBSan+ASan Binary (`tier2_parser_cli_stdlib_docs.py:754-791`)
Uses frozen `std/env` `args_count() -> i32` (`stdlib/std/env.zc:8-10`) to dispatch mode without even importing `std/string`, halving UBSan compilation overhead:
```python
def _t2_a5_05_stdin_eof_and_line_buffer_full_ubasan(session: E2ESession) -> None:
    src = """\
import "std/env"

extern "C" {
    fn zc_std_stdin_read(buf: *u8, cap: i64) -> i64
    fn zc_std_stdin_read_line(buf: *u8, cap: i64) -> i64
}

fn main() -> i32 {
    argc := args_count()
    if argc == 1i32 {
        buf := [0u8; 16]
        cold if zc_std_stdin_read(as_mut_bytes_ptr(buf), 16) != 0 => return 1i32
        cold if zc_std_stdin_read_line(as_mut_bytes_ptr(buf), 16) != 0 => return 2i32
        return 0i32
    }
    if argc == 2i32 {
        small := [0u8; 8]
        rc := zc_std_stdin_read_line(as_mut_bytes_ptr(small), 8)
        cold if rc != -2 => return 3i32
        return 0i32
    }
    90i32
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        (td_path / "main.zc").write_text(src, encoding="utf-8")
        out_exe = td_path / "prog"
        comp = zc_cli(
            session,
            [
                "main.zc",
                "-o",
                str(out_exe),
                "--opt",
                "O2",
                "--strict-syntax",
                "--sanitize",
                "ubasan",
                "--diag",
                "json",
            ],
            cwd=td_path,
            timeout=120.0,
        )
        assert_no_python_traceback(comp, context="F23 stdin eof/full UBSan+ASan compile")
        if comp.rc != 0:
            raise E2EFailure(
                f"F23 stdin eof/full UBSan+ASan compile failed (rc={comp.rc}):\n{comp.stderr[:1200]}"
            )

        r_eof = run_cmd(
            [str(out_exe)],
            cwd=td_path,
            stdin_bytes=b"",
            env=session.make_env(),
            timeout=30.0,
        )
        if r_eof.rc != 0:
            raise E2EFailure(
                f"F23 stdin immediate EOF expected rc=0, got rc={r_eof.rc}:\nSTDERR:\n{r_eof.stderr[:800]}"
            )

        r_full = run_cmd(
            [str(out_exe), "full"],
            cwd=td_path,
            stdin_bytes=b"0123456789abcdefghijklmnopqrstuvwxyz0123456789\n",
            env=session.make_env(),
            timeout=30.0,
        )
        if r_full.rc != 0:
            raise E2EFailure(
                f"F23 stdin_read_line overlong line -> -2 expected rc=0 under UBSan+ASan, "
                f"got rc={r_full.rc}:\nSTDERR:\n{r_full.stderr[:800]}"
            )
```
*(Ensure `run_cmd` is imported in `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py` — currently lines 15-31 do not import `run_cmd`, so add `run_cmd` to the `.harness` import block!)*

---

### 7. Resolving IV-02 Cleanly (`F30` & `F31` Coverage in Tier 2)

In Iteration 1, `e2e1_iter1_auditor` issued IV-02 because Worker's `handoff.md:38` claimed `"100% of F01–F34 in BOTH Tier 1 & Tier 2"` while `F30` and `F31` were absent from Tier 2 (`32/34`).
**Recommended Action** (add 2 genuine Tier 2 boundary tests in `tests/e2e_suite/tier2_soundness_safety.py` Area A6, bringing Tier 2 to **53 tests** and **true 34/34 in BOTH Tier 1 & Tier 2**, AND programmatically verify exact counts before writing Iteration 2's handoff):
1. **`T2_A6_07_benchmark_no_fork_rss_floor_and_ast_hygiene`** (`features=("F30",)`):
   - Validates `benchmarks/zc_vs_c_vs_rust.py` via in-memory `ast.parse` + `compile` (0 disk writes).
   - Asserts `benchmarks/zc_vs_c_vs_rust.py` does **NOT** use Python `resource.getrusage(resource.RUSAGE_CHILDREN)` (which suffers from Linux's ~11.5 MiB Python `fork()` RSS floor) and instead uses a native C `wait4` helper, and asserts zero `memset(a.base, 0, 2 MiB)` over-prefault.
2. **`T2_A6_08_large_bss_early_return_reentry_and_ubasan`** (`features=("F31",)`):
   - Note: Verified live that M2 ALREADY landed F31 in `zclang/codegen_c11.py:294, 903, 2693, 3378-3399` (`_STATIC_MADVISE_THRESHOLD = 65536`, `zc_rt_release_bss_pages` with `MADV_DONTNEED`).
   - Compiles & runs a pure-ZC program with 6 sequential non-`main` helpers each declaring a `128 KiB` (`[0u8; 131072]`) local array and taking an **early `return`** path on call 1 + **re-entering** on call 2 (verifying zero-reinitialization after page release, exact arithmetic oracle, zero ASan/UBSan errors under `--sanitize=ubasan`, AND unwrapped Peak RSS `<= base_rss + 512 KiB`!).
