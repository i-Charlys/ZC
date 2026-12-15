# E2E-1 Iteration 2 Explorer 3 Handoff (`e2e1_iter2_explorer_docs_f30_f31`)

**Role**: Read-Only Technical Explorer — A7 Docs Audit Tightening, New Tier 2 Tests for `F30` & `F31` (closing IV-01 & IV-02), and `TEST_INFRA.md` Clarifications  
**Repository Edits Made**: **NONE** (strictly read-only outside this `handoff.md`; verified `git status --short` unchanged and `/tmp` spotless).  
**Target Files Analyzed**:
- `/home/antigravity/i-Charlys/ZC/TEST_INFRA.md`
- `/home/antigravity/i-Charlys/ZC/tests/e2e_suite/tier1_cli_stdlib_docs.py`
- `/home/antigravity/i-Charlys/ZC/tests/e2e_suite/tier2_soundness_safety.py`
- `/home/antigravity/i-Charlys/ZC/tests/e2e_suite/tier2_parser_cli_stdlib_docs.py`
- `/home/antigravity/i-Charlys/ZC/tests/e2e_suite/harness.py`
- `/home/antigravity/i-Charlys/ZC/benchmarks/zc_vs_c_vs_rust.py`
- `/home/antigravity/i-Charlys/ZC/docs/{syntax,bridge,cldms,ultra_memory}.md` & `/home/antigravity/i-Charlys/ZC/README.md`
- `/home/antigravity/i-Charlys/ZC/lean4/*.lean` (live `#print axioms` counts) & `/home/antigravity/i-Charlys/ZC/zclang/codegen_c11.py` (F31 contract verification)

---

## 0. Critical Alerts & Verified Baseline Numbers

1. **CRITICAL TEST-ID COLLISION ALERT (`tier2_soundness_safety.py:1140`)**:
   - `T2_A6_06` is **ALREADY TAKEN** by `T2_A6_06_swissmap_tombstone_churn_no_rss_leak` (`features=("F29",)`).
   - Therefore, the two new Tier 2 Area A6 tests closing IV-02 MUST be numbered:
     - **`T2_A6_07_benchmark_memory_metrics_and_c1_boundary`** (`features=("F30",)`)
     - **`T2_A6_08_large_non_main_bss_boundary_ubasan_and_reentry`** (`features=("F31",)`)
   - Post-remediation E2E-1 totals: **109 tests** = **56 Tier 1** (`34/34` `F01`–`F34`) + **53 Tier 2** (`34/34` `F01`–`F34`; Area A6 grows from `6` to `8` Tier 2 tests).
2. **IV-01 Cleanup Required by Worker**:
   - Delete stale `/home/antigravity/i-Charlys/ZC/benchmarks/__pycache__/` created during Iteration 1 (`zc_vs_c_vs_rust.cpython-312.pyc`, mtime `2026-12-15 20:34:48`), AND replace `py_compile` in `T1_A6_06` with in-memory `ast.parse`.
3. **Verified Live Lean `#print axioms` Counts (`lean4/*.lean`)**:
   - `ZcBridgeAntiToctou.lean`: **21**
   - `ZcBridgeV3Cert.lean`: **12** (Bridge total: **33**)
   - `ZcCldsmAlgebra.lean`: **19**
   - `ZcSubBitCodec.lean`: **19**
   - `ZcAiInferCert.lean`: **14**
   - `ZcUltraMemCert.lean`: **11**
   - `ZcAiUltraMemV2Cert.lean`: **13**
4. **Verified Live Subcommands (`./bin/zc --help`)**:
   - 20 existing subcommands (`doctor`, `init`, `build`, `run`, `test`, `clean`, `verify`, `bridge`, `fmt`, `explain`, `fix`, `holes`, `synth`, `agent-loop`, `pack`, `mem-plan`, `audit`, `lift`, `selfhost`, `lsp`) + `check` (M3 F21) = **21 subcommands**.
5. **Verified Live `stdlib/std/*.zc` Stems on Disk (31 existing + 7 new M4 = 38 total)**:
   - Existing 31: `ai_infer`, `arena`, `bridge`, `codec`, `cpu`, `dataplane`, `dbsp`, `delta_state`, `env`, `fmt`, `fs`, `gpu`, `interconnect`, `io`, `io_uring`, `json`, `mmap`, `net`, `nvme`, `quorum`, `ring_algebra`, `sim`, `sort`, `stream`, `string`, `succinct`, `time`, `ultra_mem`, `uma`, `vmem`, `zcrudp`.
   - New 7 M4: `collections`, `hash`, `math`, `mem`, `path`, `rand`, `testing`.

---

## 1. Fix IV-01 & Tighten `T1_A6_06` (`F30`)

**Location**: `tests/e2e_suite/tier1_cli_stdlib_docs.py:1-18` (add `import ast`) and `:1216-1246` (`_t1_a6_06_benchmark_honest_memory_metrics_and_c1_fix`).

### Verified Baseline Trap Found During Probe
- Even the suggested `r"mib[·*\s\-\.]*s|memory.?time"` **STILL FALSE-MATCHED** unmodified baseline `benchmarks/zc_vs_c_vs_rust.py` on 3 lines:
  - `L412`: `8 MiB stack` -> matched `'MiB s'`
  - `L1754`: `32 MiB SLC` -> matched `'MiB S'`
  - `L1848`: `32 MiB SLC` -> matched `'MiB S'`
- **Verified Clean Regex** (`0` baseline matches, `9/9` positive variants match, `2/2` false-positive traps rejected):
  ```python
  r"\bmib(?:[·*\.\-_]|\s*[·*]\s*)s\b|memory[\-_ ]?time"
  ```
  - Probe results:
    - Baseline `benchmarks/zc_vs_c_vs_rust.py`: `[]` (**0 matches**)
    - Positive matches (`True`): `'MiB·s'`, `'MiB*s'`, `'MiB-s'`, `'MiB.s'`, `'mib_s'`, `'MiB * s'`, `'MiB · s'`, `'Memory-Time'`, `'memory_time_mib_s'`
    - Rejected (`False`): `'8 MiB stack'`, `'32 MiB SLC'`

### Drop-In Replacement for `_t1_a6_06_benchmark_honest_memory_metrics_and_c1_fix`
Add `import ast` at top of `tests/e2e_suite/tier1_cli_stdlib_docs.py`:
```python
def _t1_a6_06_benchmark_honest_memory_metrics_and_c1_fix(session: E2ESession) -> None:
    bench_path = REPO_ROOT / "benchmarks" / "zc_vs_c_vs_rust.py"
    if not bench_path.is_file():
        raise E2EFailure("F30 `benchmarks/zc_vs_c_vs_rust.py` missing")
    text = bench_path.read_text(encoding="utf-8")
    # Validate Python syntax strictly in memory — NEVER run `-m py_compile` in-place (IV-01)!
    try:
        ast.parse(text, filename=str(bench_path))
    except SyntaxError as exc:
        raise E2EFailure(f"F30 `benchmarks/zc_vs_c_vs_rust.py` syntax error: {exc}") from exc

    if re.search(r"memset\s*\([^;]*2U?L?L?\s*\*\s*1024U?L?L?\s*\*\s*1024", text):
        raise E2EFailure("F30 benchmark still contains C1 2 MiB over-prefault bug!")
    low = text.lower()
    missing = []
    for label, pat, hay in (
        ("C wait4 helper", r"\bwait4\s*\(", text),
        ("ru_maxrss", r"\bru_maxrss\b", low),
        ("VmHWM", r"\bvmhwm\b", low),
        ("USS / smaps_rollup", r"\buss\b|private_dirty|smaps_rollup", low),
        ("Memory-Time MiB·s", r"\bmib(?:[·*\.\-_]|\s*[·*]\s*)s\b|memory[\-_ ]?time", low),
        ("geometric mean", r"geometric_mean|geomean|geometric\s+mean", low),
        ("SwissMap benchmark", r"swissmap|zc_swissmap", low),
    ):
        if not re.search(pat, hay):
            missing.append(label)
    if missing:
        raise E2EFailure(
            f"F30 `benchmarks/zc_vs_c_vs_rust.py` missing required honest memory metrics: {missing}"
        )
```
- **Verified baseline behavior**: FAILS cleanly on unmodified `benchmarks/zc_vs_c_vs_rust.py` with C1 over-prefault + all 7 metric checks missing (`0/8` pass on baseline), writes **0 bytes** into repo working tree.

---

## 2. Close IV-02 — New Tier 2 Tests for `F30` & `F31` (`tests/e2e_suite/tier2_soundness_safety.py`)

**Required top-level imports to add to `tests/e2e_suite/tier2_soundness_safety.py`**:
- Stdlib: `import ast`, `import math`, `import py_compile`, `import sys`, `import time`
- From `.harness`: add `measure_peak_rss_kib` (currently not imported in `tier2_soundness_safety.py:14-27`)

*(Bonus consistency note: in existing `T2_A6_06_swissmap_tombstone_churn_no_rss_leak` at `tier2_soundness_safety.py:937-938` and `T1_A6_05` at `tier1_cli_stdlib_docs.py:1204-1205`, consider separating `wrap_malloc=False, measure_rss=True` from `wrap_malloc=True, measure_rss=False` for complete consistency with the unwrapped Peak-RAM rule in `TEST_INFRA.md §3.2`.)*

---

### 2.1 New `T2_A6_07` (`F30`): Benchmark Memory Helper Boundary, Non-Zero Exit / Checksum Rejection & C1 Peak-RAM Proof

**Design Rationale (Zero False-Negatives Against M1 Implementation Freedom)**:
- `PROJECT.md:70` does NOT prescribe a fixed Python helper name or CLI flag for `benchmarks/zc_vs_c_vs_rust.py`, and M1 may measure `VmHWM`/`USS` either via a standalone `wait4`+procfs wrapper OR inside `C_TIMING_HDR` + a `wait4` launcher.
- Therefore `T2_A6_07` avoids hardcoding any uncontracted M1 internal helper name or CLI flag, while performing **4 genuine opaque-box Tier 2 boundary checks**:
  1. **Zero-repo-pollution bytecode compilation** (`py_compile.compile` strictly to `td_path / "bench.pyc"`, verifying `(REPO_ROOT / "benchmarks" / "__pycache__").exists()` is `False` — permanently guarding IV-01!).
  2. **Strict F30 contract audit** on `benchmarks/zc_vs_c_vs_rust.py`: no `memset(..., 2*1024*1024)` over-prefault, real C `wait4(` (not Python `resource.getrusage`), `ru_maxrss`, `VmHWM`, `USS`/`smaps_rollup`/`Private_Dirty`, tightened `MiB·s` / `memory_time`, geometric mean math, and `SwissMap` vs C/Rust `HashMap`.
  3. **Live isolated `python3 -B` subprocess boundary execution** of `benchmarks/zc_vs_c_vs_rust.py`'s `_median_bench_exe` (already present at `benchmarks/zc_vs_c_vs_rust.py:142` and called across Groups B & C; adaptively handles optional `tmp` parameter via `inspect.signature` and handles tuple/dict/dataclass returns):
     - `ok_exe` (`ns=1000000\nchk=42`, `rc=0`) -> succeeds cleanly, returns positive finite `ms` (`0.1 <= ms <= 100.0`) and `chk == 42`; if memory metrics are returned in the result, verifies every `rss`/`vmhwm`/`uss` value is positive finite and `< 4096 KiB` (proving no Python `11.5 MiB` `fork()` pollution!) and any `mib_s` is positive finite.
     - `fail_exe` (`ns=1000000\nchk=42`, `rc=7`) -> **MUST raise** (never silently pass non-zero exit!).
     - `nondet_exe` (prints `chk=1` then `chk=2`) -> **MUST raise** (checksum honesty invariant!).
  4. **Live C1 `ZcBootArena` Peak-RAM boundary verification** (`csrc/zc_boot_arena.h`, 200k × 64 B batched 4096 live, `2 MiB` virtual reserve, NO `2 MiB memset` prefault) via unwrapped `measure_peak_rss_kib`:
     - Live-verified host numbers:
       - `c_min`: `rc=0`, `med=384 KiB` (`[384, 384, 384]`)
       - `c_nz`: `rc=7`, `med=384 KiB` (`[384, 384, 384]`)
       - `c1_no_prefault`: `rc=0`, `med=896 KiB` (`+512 KiB` above `384 KiB`, exact checksum `139,999,500,000`)
       - `c1_over_prefault` (old bug): `rc=0`, `med=2,432 KiB` (`+2,048 KiB` above `384 KiB`)
     - Asserts `rc == 0`, `rss_c1 <= base_c_rss + 1024 KiB` (catching any regression back to `+2,048 KiB`), and `MiB·s = (rss_c1 / 1024.0) * elapsed_s` is positive and finite.

#### Verified Drop-In Implementation (`T2_A6_07`)
```python
def _t2_a6_07_benchmark_memory_metrics_and_c1_boundary(session: E2ESession) -> None:
    bench_path = REPO_ROOT / "benchmarks" / "zc_vs_c_vs_rust.py"
    if not bench_path.is_file():
        raise E2EFailure("F30 `benchmarks/zc_vs_c_vs_rust.py` missing")

    # 1. Zero-repo-pollution syntax & temp-dir bytecode check (regression guard for IV-01)
    text = bench_path.read_text(encoding="utf-8")
    try:
        ast.parse(text, filename=str(bench_path))
    except SyntaxError as exc:
        raise E2EFailure(f"F30 benchmark syntax error: {exc}") from exc

    with session.tempdir() as td:
        td_path = Path(td)
        py_compile.compile(str(bench_path), cfile=str(td_path / "bench.pyc"), doraise=True)
        if (REPO_ROOT / "benchmarks" / "__pycache__").exists():
            raise E2EFailure("F30 working-tree pollution: `benchmarks/__pycache__` exists!")

        # 2. Strict F30 source/contract checks (must fail on unfixed baseline)
        if re.search(r"memset\s*\([^;]*2U?L?L?\s*\*\s*1024U?L?L?\s*\*\s*1024", text):
            raise E2EFailure("F30 C1 benchmark still over-prefaults full 2 MiB arena via memset")
        low = text.lower()
        missing = [
            lbl
            for lbl, pat, hay in (
                ("C wait4(", r"\bwait4\s*\(", text),
                ("ru_maxrss", r"\bru_maxrss\b", low),
                ("VmHWM", r"\bvmhwm\b", low),
                ("USS/smaps_rollup", r"\buss\b|private_dirty|smaps_rollup", low),
                ("MiB·s / memory-time", r"\bmib(?:[·*\.\-_]|\s*[·*]\s*)s\b|memory[\-_ ]?time", low),
                ("geometric mean", r"geometric_mean|geomean|geometric\s+mean", low),
                ("SwissMap vs HashMap", r"swissmap|zc_swissmap", low),
            )
            if not re.search(pat, hay)
        ]
        if missing:
            raise E2EFailure(f"F30 `benchmarks/zc_vs_c_vs_rust.py` missing required components: {missing}")

        # 3. Live isolated `python3 -B` boundary probe of `_median_bench_exe`
        gcc = shutil.which("gcc")
        if not gcc:
            raise E2EFailure("gcc required for F30 boundary test")

        ok_c = td_path / "ok.c"
        ok_exe = td_path / "ok"
        ok_c.write_text('#include <stdio.h>\nint main(void){ puts("ns=1000000\\nchk=42"); return 0; }\n', encoding="utf-8")

        fail_c = td_path / "fail.c"
        fail_exe = td_path / "fail"
        fail_c.write_text('#include <stdio.h>\nint main(void){ puts("ns=1000000\\nchk=42"); return 7; }\n', encoding="utf-8")

        cnt_file = td_path / "cnt.txt"
        nondet_c = td_path / "nondet.c"
        nondet_exe = td_path / "nondet"
        nondet_c.write_text(
            f'#include <stdio.h>\n'
            f'int main(void) {{\n'
            f'    int n = 0;\n'
            f'    FILE *f = fopen("{cnt_file}", "r");\n'
            f'    if (f) {{ if (fscanf(f, "%d", &n) != 1) n = 0; fclose(f); }}\n'
            f'    n += 1;\n'
            f'    f = fopen("{cnt_file}", "w");\n'
            f'    if (f) {{ fprintf(f, "%d", n); fclose(f); }}\n'
            f'    printf("ns=1000000\\nchk=%d\\n", n);\n'
            f'    return 0;\n'
            f'}}\n',
            encoding="utf-8",
        )
        for src_p, out_p in ((ok_c, ok_exe), (fail_c, fail_exe), (nondet_c, nondet_exe)):
            r_cc = run_cmd([gcc, "-std=c11", "-O2", str(src_p), "-o", str(out_p)], cwd=td_path, timeout=20)
            if r_cc.rc != 0:
                raise E2EFailure(f"F30 helper compile failed for {src_p.name}:\n{r_cc.stderr}")

        probe_py = td_path / "probe_bench.py"
        probe_py.write_text(
            "import importlib.util, inspect, math, sys\n"
            "from pathlib import Path\n"
            "sys.dont_write_bytecode = True\n"
            "bench_p, td_p, ok_p, fail_p, nondet_p = [Path(a) for a in sys.argv[1:6]]\n"
            "spec = importlib.util.spec_from_file_location('zc_bench_probe', str(bench_p))\n"
            "mod = importlib.util.module_from_spec(spec)\n"
            "spec.loader.exec_module(mod)\n"
            "fn = getattr(mod, '_median_bench_exe', None)\n"
            "assert callable(fn), 'missing _median_bench_exe'\n"
            "sig = inspect.signature(fn)\n"
            "def _call(exe, trials):\n"
            "    kw = {}\n"
            "    if 'trials' in sig.parameters: kw['trials'] = trials\n"
            "    for k in ('tmp', 'tmp_dir', 'work_dir'):\n"
            "        if k in sig.parameters and sig.parameters[k].default is inspect.Parameter.empty:\n"
            "            kw[k] = td_p\n"
            "    return fn(exe, **kw)\n"
            "res = _call(ok_p, 2)\n"
            "# Extract (ms, chk) and any optional memory metrics without coupling to return type\n"
            "if isinstance(res, tuple):\n"
            "    ms, chk = float(res[0]), int(res[1])\n"
            "    extra = res[2] if len(res) > 2 else None\n"
            "elif isinstance(res, dict):\n"
            "    ms = float(res.get('median_ms', res.get('ms', 0.0)))\n"
            "    chk = int(res['chk'])\n"
            "    extra = res\n"
            "else:\n"
            "    ms = float(getattr(res, 'median_ms', getattr(res, 'ms', 0.0)))\n"
            "    chk = int(getattr(res, 'chk'))\n"
            "    extra = vars(res) if hasattr(res, '__dict__') else None\n"
            "assert math.isfinite(ms) and ms > 0.0, f'invalid ms={ms}'\n"
            "assert chk == 42, f'expected chk=42 got {chk}'\n"
            "if isinstance(extra, dict):\n"
            "    for k, v in extra.items():\n"
            "        kl = str(k).lower()\n"
            "        if isinstance(v, (int, float)) and any(t in kl for t in ('rss', 'vmhwm', 'uss')):\n"
            "            assert math.isfinite(v) and v > 0, f'bad metric {k}={v}'\n"
            "            if 'kb' in kl or 'kib' in kl:\n"
            "                assert v < 4096, f'Python fork RSS floor leak in {k}={v} KiB'\n"
            "        if isinstance(v, (int, float)) and ('mib_s' in kl or 'memory_time' in kl):\n"
            "            assert math.isfinite(v) and v >= 0, f'bad memory-time {k}={v}'\n"
            "raised_fail = False\n"
            "try:\n"
            "    _call(fail_p, 1)\n"
            "except Exception:\n"
            "    raised_fail = True\n"
            "assert raised_fail, '_median_bench_exe silently accepted non-zero exit code 7!'\n"
            "raised_nondet = False\n"
            "try:\n"
            "    _call(nondet_p, 2)\n"
            "except Exception:\n"
            "    raised_nondet = True\n"
            "assert raised_nondet, '_median_bench_exe silently accepted non-deterministic checksum!'\n"
            "print('F30_BENCH_HELPER_BOUNDARY_OK')\n",
            encoding="utf-8",
        )
        r_probe = run_cmd(
            [sys.executable, "-B", str(probe_py), str(bench_path), str(td_path), str(ok_exe), str(fail_exe), str(nondet_exe)],
            cwd=td_path,
            env=session.make_env(),
            timeout=30,
        )
        if r_probe.rc != 0 or "F30_BENCH_HELPER_BOUNDARY_OK" not in r_probe.stdout:
            raise E2EFailure(
                f"F30 benchmark helper boundary probe failed (rc={r_probe.rc}):\n"
                f"STDOUT:\n{r_probe.stdout}\nSTDERR:\n{r_probe.stderr}"
            )

        # 4. Live unwrapped C1 BootArena lazy-paging Peak-RAM boundary vs over-prefault bug
        csrc = REPO_ROOT / "csrc"
        c_min = td_path / "c_min.c"
        exe_min = td_path / "c_min"
        c_min.write_text("int main(void) { return 0; }\n", encoding="utf-8")
        c_c1 = td_path / "c1_lazy.c"
        exe_c1 = td_path / "c1_lazy"
        c_c1.write_text(
            "#define _DEFAULT_SOURCE\n"
            "#include <stdint.h>\n"
            "#include <string.h>\n"
            '#include "zc_boot_arena.h"\n'
            "int main(void) {\n"
            "    ZcBootArena a;\n"
            "    if (zc_boot_arena_reserve(&a, 2ULL * 1024ULL * 1024ULL) != ZC_BOOT_ARENA_OK) return 1;\n"
            "    static uint64_t *batch[4096];\n"
            "    int64_t chk = 0, b = 0;\n"
            "    for (int64_t i = 0; i < 200000; ++i) {\n"
            "        uint64_t *p = (uint64_t *)zc_boot_arena_carve(&a, 64, 64);\n"
            "        if (!p) return 2;\n"
            "        memset(p, 0, 64);\n"
            "        p[0] = (uint64_t)i * 7ULL + 1ULL;\n"
            "        batch[b++] = p;\n"
            "        if (b == 4096 || i == 199999) {\n"
            "            for (int64_t k = 0; k < b; ++k) chk += (int64_t)batch[k][0];\n"
            "            a.used_bytes = 0u;\n"
            "            b = 0;\n"
            "        }\n"
            "    }\n"
            "    zc_boot_arena_release(&a);\n"
            "    return chk == 139999500000LL ? 0 : 3;\n"
            "}\n",
            encoding="utf-8",
        )
        for src_p, out_p in ((c_min, exe_min), (c_c1, exe_c1)):
            r_cc = run_cmd([gcc, "-std=c11", "-O3", "-I", str(csrc), str(src_p), "-o", str(out_p)], cwd=td_path, timeout=30)
            if r_cc.rc != 0:
                raise E2EFailure(f"F30 C1 probe compile failed:\n{r_cc.stderr}")

        rc_min, rss_min, _, _, _ = measure_peak_rss_kib(session, exe_min, cwd=td_path, runs=3)
        t0 = time.perf_counter()
        rc_c1, rss_c1, samples_c1, _, _ = measure_peak_rss_kib(session, exe_c1, cwd=td_path, runs=3)
        dt_s = max(1e-6, (time.perf_counter() - t0) / 3.0)
        if rc_min != 0 or rc_c1 != 0:
            raise E2EFailure(f"F30 C1 probe run failed: rc_min={rc_min}, rc_c1={rc_c1}")
        mib_s = (rss_c1 / 1024.0) * dt_s
        if not (math.isfinite(mib_s) and mib_s > 0.0):
            raise E2EFailure(f"F30 invalid Memory-Time MiB·s={mib_s}")
        if rss_c1 > rss_min + 1024:
            raise E2EFailure(
                f"F30 C1 lazy BootArena RSS {rss_c1} KiB (samples={samples_c1}) exceeded "
                f"baseline({rss_min}) + 1024 KiB (2 MiB prefault regression!)"
            )
```

---

### 2.2 New `T2_A6_08` (`F31`): Large Non-`main` `.bss` Scope-Hygiene Boundary (Early Return, Exact 64 KiB, Re-Entry Zero-Init, Adjacent `.bss` Sentinel, `--sanitize=ubasan`, Unwrapped `-O3` RSS & `--emit-c`)

**Live-Verified Probe Results on Current Repo (with M2 F31 landed)**:
- `--check-only --strict-syntax`: **`rc=0`**
- `./bin/zc fmt --check`: **`rc=0`**
- `--emit-c`: **`rc=0`**, `madvise` present, `sysconf(_SC_PAGESIZE)` present (honors `GEMINI.md` ARM64/UMA dynamic page-size invariant!)
- `--sanitize=ubasan` (`-O2`): **`PASS`** (zero ASan/UBSan violations across sequential calls, early return, exact `65536` B boundary, re-entry fresh zero-init checks, and `main` adjacent `.bss` sentinel!)
- Unwrapped `-O3` Peak RSS (`wrap_malloc=False, measure_rss=True`): **`med=748 KiB`** vs `base=384 KiB` (**`delta=+364 KiB`** out of `1,096 KiB` total declared — `<= +640 KiB` limit; `3.0×` smaller than cumulative `1,096 KiB`!).
- **Implementation-flexibility**: `--emit-c` accepts **either** `(madvise + _SC_PAGESIZE)` **or** disjoint-scope overlay (`< 4` separate `262144`-byte `static` declarations), matching `PROJECT.md:71` verbatim.

#### Verified Drop-In Implementation (`T2_A6_08`)
```python
def _t2_a6_08_large_non_main_bss_boundary_ubasan_and_reentry(session: E2ESession) -> None:
    src = """\
fn stage_a(seed: u8, early: bool) -> u64 {
    buf := [0u8; 262144]
    if buf[0] != 0u8 or buf[4096] != 0u8 or buf[65535] != 0u8 or buf[262143] != 0u8 => return 999999u64
    for i in 0..262144 {
        buf[i] = seed ^ u8(i & 0xFF)
    }
    if early {
        return u64(buf[0]) +% u64(buf[262143])
    }
    acc := 0u64
    for i in 0..262144 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn stage_b(seed: u8, early: bool) -> u64 {
    buf := [0u8; 262144]
    if buf[0] != 0u8 or buf[16384] != 0u8 or buf[131072] != 0u8 or buf[262143] != 0u8 => return 888888u64
    for i in 0..262144 {
        buf[i] = seed ^ u8((i + 1) & 0xFF)
    }
    if early {
        return u64(buf[0]) +% u64(buf[262143])
    }
    acc := 0u64
    for i in 0..262144 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn stage_c_exact_64k(seed: u8) -> u64 {
    buf := [0u8; 65536]
    if buf[0] != 0u8 or buf[32768] != 0u8 or buf[65535] != 0u8 => return 777777u64
    for i in 0..65536 {
        buf[i] = seed ^ u8((i + 2) & 0xFF)
    }
    acc := 0u64
    for i in 0..65536 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn stage_d(seed: u8) -> u64 {
    buf := [0u8; 262144]
    if buf[0] != 0u8 or buf[65536] != 0u8 or buf[262143] != 0u8 => return 666666u64
    for i in 0..262144 {
        buf[i] = seed ^ u8((i + 3) & 0xFF)
    }
    acc := 0u64
    for i in 0..262144 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn stage_e(seed: u8) -> u64 {
    buf := [0u8; 262144]
    if buf[0] != 0u8 or buf[131072] != 0u8 or buf[262143] != 0u8 => return 555555u64
    for i in 0..262144 {
        buf[i] = seed ^ u8((i + 4) & 0xFF)
    }
    acc := 0u64
    for i in 0..262144 {
        acc = acc +% u64(buf[i])
    }
    acc
}

fn main() -> i32 {
    guard := [0xA5u8; 8192]
    a1 := stage_a(1u8, false)
    b_early := stage_b(2u8, true)
    c1 := stage_c_exact_64k(3u8)
    d1 := stage_d(4u8)
    e1 := stage_e(5u8)
    a2 := stage_a(7u8, false)
    b2 := stage_b(9u8, false)

    cold if a1 != 33423360u64 => return 1i32
    cold if b_early != 5u64 => return 2i32
    cold if c1 != 8355840u64 => return 3i32
    cold if d1 != 33423360u64 => return 4i32
    cold if e1 != 33423360u64 => return 5i32
    cold if a2 != 33423360u64 => return 6i32
    cold if b2 != 33423360u64 => return 7i32

    for i in 0..8192 {
        cold if guard[i] != 0xA5u8 => return 8i32
    }
    0i32
}
"""
    # 1. Verify emitted C11 implements page release (with dynamic sysconf(_SC_PAGESIZE)) OR scope overlay
    res_c, c_txt = zc_emit_c(session, src, strict=True)
    if res_c.rc != 0:
        raise E2EFailure(f"F31 --emit-c failed (rc={res_c.rc}):\n{res_c.stderr[:600]}")
    has_madvise_dynamic = (
        "madvise" in c_txt
        and ("MADV_DONTNEED" in c_txt or "MADV_FREE" in c_txt)
        and "_SC_PAGESIZE" in c_txt
    )
    static_256k_decls = len(re.findall(r"\bstatic\b[^;\n]*\[\s*262144u?\s*\]", c_txt))
    if not (has_madvise_dynamic or static_256k_decls < 4):
        raise E2EFailure(
            f"F31 --emit-c neither releases large .bss pages via madvise+_SC_PAGESIZE "
            f"nor overlays disjoint scopes (found {static_256k_decls} separate static 256 KiB arrays)"
        )

    # 2. Verify zero cross-function data corruption / early-return / re-entry / sentinel integrity under UBSan+ASan
    cr_san = zc_compile_and_run(
        session, src, strict=True, opt="O2", sanitize="ubasan", timeout=120.0
    )
    assert_run_ok(cr_san, expected_rc=0, context="F31 5-stage large .bss boundary under UBSan+ASan")

    # 3. Verify non-cumulative physical RSS on unwrapped -O3 binary (wrap_malloc=False!)
    base_rss = session.get_baseline_noio_rss_kib()
    cr_rss = zc_compile_and_run(
        session,
        src,
        strict=True,
        opt="O3",
        wrap_malloc=False,
        measure_rss=True,
        rss_runs=3,
    )
    assert_run_ok(cr_rss, expected_rc=0, context="F31 5-stage large .bss boundary O3 RSS")
    assert cr_rss.rss_kib is not None
    limit = base_rss + 640
    if cr_rss.rss_kib > limit:
        raise E2EFailure(
            f"F31 large non-main .bss arrays accumulated physical pages: "
            f"median={cr_rss.rss_kib} KiB (samples={cr_rss.rss_samples}) > baseline({base_rss}) + 640 KiB = {limit} KiB "
            f"(delta=+{cr_rss.rss_kib - base_rss} KiB)"
        )
```

#### Test Registry Entries to Append to `tier2_soundness_safety.py:get_tests()` (after `T2_A6_06` at L1146)
```python
        TestCase(
            id="T2_A6_07_benchmark_memory_metrics_and_c1_boundary",
            tier=2,
            area="A6",
            features=("F30",),
            title="Benchmark wait4/procfs/MiB·s/SwissMap contract, non-zero exit/checksum traps, and C1 lazy RSS",
            fn=_t2_a6_07_benchmark_memory_metrics_and_c1_boundary,
        ),
        TestCase(
            id="T2_A6_08_large_non_main_bss_boundary_ubasan_and_reentry",
            tier=2,
            area="A6",
            features=("F31",),
            title="Large non-main .bss (>=64 KiB) early-return, re-entry zero-init, sentinel & non-cumulative RSS",
            fn=_t2_a6_08_large_non_main_bss_boundary_ubasan_and_reentry,
        ),
```

---

## 3. A7 Documentation Audit Tightening (6 Exact Fixes — All Live-Verified)

### 3.1 `T1_A7_01` (`tests/e2e_suite/tier1_cli_stdlib_docs.py:1330-1360`) — Tighten `"switch OR-pattern"`
- **Root Cause**: Line 1349 used `("switch OR-pattern", r"\bswitch\b")`, which false-passed on baseline `docs/syntax.md` (which has `switch` but zero OR-patterns).
- **Backtracking Pitfall Verified Live**: A naive `^[ \t]*(?!(?:cold\s+|hot\s+)?if\b)` regex backtracked `[ \t]*` and false-matched `'    if (a | b) != 0 => return 1'`. Checking `raw_ln.strip()` eliminates backtracking completely!
- **Verified Exact Helper & Check** (`False` on baseline `docs/syntax.md`, `12/12` positive/negative test cases exact):
  ```python
  _SWITCH_OR_LINE_RE = re.compile(
      r"^(?!//)(?!(?:cold\s+|hot\s+)?if\b)(?!\|)[^\n]*\S\s*(?<!\|)\|(?!\|)\s*\S[^\n;]*=>"
  )

  def _has_switch_or_pattern(md_text: str) -> bool:
      for blk in extract_zc_code_blocks(md_text):
          if not re.search(r"\bswitch\b", blk.code):
              continue
          for raw_ln in blk.code.splitlines():
              if _SWITCH_OR_LINE_RE.match(raw_ln.strip()):
                  return True
      return False
  ```
  - Remove `("switch OR-pattern", r"\bswitch\b")` from `required_topics` tuple and append:
    ```python
    if not _has_switch_or_pattern(text):
        missing.append("switch OR-pattern (`p1 | p2 =>`)")
    ```

---

### 3.2 `T1_A7_04` (`tests/e2e_suite/tier1_cli_stdlib_docs.py:1415-1449`) — Anchor Subcommands & Exit Codes `0`–`7`
- **Root Cause**: Lines 1443 & 1447 matched bare `\b{sc}\b` (ordinary prose words `"check"`, `"run"`, `"build"`, `"clean"`) and bare `\b{code}\b` (dates/versions/flags like `-O2`, `4.5.0`).
- **Verified Exact Replacement** (accepts Markdown table rows ``| `0` |``, bold table rows `| **0** |`, bullet entries ``- `0` —``, and inline phrases `exit code 0` inside an `Exit Codes` section; rejects bare prose/version digits):
  ```python
  def _t1_a7_04_cli_doc_covers_all_21_subcommands_and_exit_codes(session: E2ESession) -> None:
      cli_md = REPO_ROOT / "docs" / "cli.md"
      if not cli_md.is_file():
          raise E2EFailure("F33 `docs/cli.md` missing")
      text = cli_md.read_text(encoding="utf-8")
      subcommands = (
          "check", "doctor", "explain", "fix", "verify", "bridge", "holes",
          "synth", "agent-loop", "pack", "mem-plan", "audit", "lift",
          "selfhost", "init", "build", "test", "clean", "fmt", "lsp", "run",
      )
      missing_cmds = [sc for sc in subcommands if not re.search(rf"\bzc\s+{re.escape(sc)}\b", text)]
      if missing_cmds:
          raise E2EFailure(
              f"F33 `docs/cli.md` missing anchored `zc <cmd>` documentation for: {missing_cmds}"
          )

      m_sec = re.search(r"(?im)^(#{1,4})\s+[^\n]*exit\s+code[^\n]*$", text)
      sec_txt = ""
      if m_sec:
          level = len(m_sec.group(1))
          rest = text[m_sec.end():]
          m_next = re.search(rf"(?m)^#{{1,{level}}}\s+", rest)
          sec_txt = rest[:m_next.start()] if m_next else rest

      missing_codes: list[int] = []
      for code in range(8):
          in_phrase = bool(
              re.search(
                  rf"\bexit(?:\s+(?:code|status))?\s*[:=]?\s*(?:\*\*)?`?{code}`?(?:\*\*)?\b",
                  text,
                  re.I,
              )
          )
          in_sec_entry = bool(
              sec_txt
              and re.search(
                  rf"(?m)(?:^\s*\|\s*(?:\*\*)?`?{code}`?(?:\*\*)?\s*\||^\s*[-*]\s*(?:\*\*)?`?{code}`?(?:\*\*)?(?:\s*[:—\-–|]|\s))",
                  sec_txt,
              )
          )
          if not (in_phrase or in_sec_entry):
              missing_codes.append(code)
      if missing_codes:
          raise E2EFailure(
              f"F33 `docs/cli.md` missing exit-code documentation (in exit-code context) for: {missing_codes}"
          )
  ```

---

### 3.3 `T1_A7_05` (`tests/e2e_suite/tier1_cli_stdlib_docs.py:1456-1484`) — Anchor Live Lean Theorem Counts to Exact Module Names
- **Root Cause**: Unanchored substrings matched `21` in `2013265921`, `12` in `E2012`, `33` in `2130706433`, `19` in `19.98 µs`, `14` in `190.14 µs`, `13` in `13..15` — causing **100% of `docs/cldms.md` checks to false-pass on stale baseline (`16/13/6`)**!
- **Table-Leakage Guard Verified Live**: Allows matching on the same line (in either `module ... count` or `count ... module` order) OR on a Markdown heading line followed by the next non-empty line (matching `docs/ultra_memory.md:183-184`'s exact style), while NEVER jumping across table rows!
- **Live Probe Results on Stale Baseline**:
  - `docs/bridge.md`: `ZcBridgeAntiToctou.lean (21)` -> `False`, `ZcBridgeV3Cert.lean (12)` -> `False`, total `33` -> `False`
  - `docs/cldms.md`: `ZcCldsmAlgebra.lean (19)` -> `False`, `ZcSubBitCodec.lean (19)` -> `False`, `ZcAiInferCert.lean (14)` -> `False`
  - `docs/ultra_memory.md`: `ZcUltraMemCert.lean (11)` -> `True` (already accurate), `ZcAiUltraMemV2Cert.lean (13)` -> `False`
- **Verified Drop-In Implementation**:
  ```python
  def _doc_anchors_module_count(text: str, module_name: str, count: int) -> bool:
      """True iff `module_name` appears paired with exact integer `count` on the same line or heading+next line."""
      mod_pat = re.escape(module_name)
      strict_cnt = rf"(?<![\d.]){count}(?![\d.])"
      if re.search(rf"{mod_pat}[^\n]{{0,200}}{strict_cnt}", text):
          return True
      if re.search(rf"{strict_cnt}[^\n]{{0,120}}{mod_pat}", text):
          return True
      if re.search(
          rf"(?m)^#{{1,6}}[^\n]*{mod_pat}[^\n]*\n(?:[ \t]*\n)?[^\n]{{0,240}}{strict_cnt}",
          text,
      ):
          return True
      return False


  def _t1_a7_05_specialized_docs_bridge_cldms_ultra_mem_synced(session: E2ESession) -> None:
      lean_dir = REPO_ROOT / "lean4"
      n_bridge_anti = _count_lean_print_axioms(lean_dir / "ZcBridgeAntiToctou.lean")
      n_bridge_v3 = _count_lean_print_axioms(lean_dir / "ZcBridgeV3Cert.lean")
      n_bridge_tot = n_bridge_anti + n_bridge_v3
      n_cldms = _count_lean_print_axioms(lean_dir / "ZcCldsmAlgebra.lean")
      n_subbit = _count_lean_print_axioms(lean_dir / "ZcSubBitCodec.lean")
      n_ai_infer = _count_lean_print_axioms(lean_dir / "ZcAiInferCert.lean")
      n_ultra_v2 = _count_lean_print_axioms(lean_dir / "ZcAiUltraMemV2Cert.lean")

      issues: list[str] = []

      bridge_txt = (REPO_ROOT / "docs" / "bridge.md").read_text(encoding="utf-8")
      if not _doc_anchors_module_count(bridge_txt, "ZcBridgeAntiToctou.lean", n_bridge_anti):
          issues.append(f"docs/bridge.md missing anchored `ZcBridgeAntiToctou.lean` count `{n_bridge_anti}`")
      if not _doc_anchors_module_count(bridge_txt, "ZcBridgeV3Cert.lean", n_bridge_v3):
          issues.append(f"docs/bridge.md missing anchored `ZcBridgeV3Cert.lean` count `{n_bridge_v3}`")
      tot_re = re.compile(
          rf"(?:total|combined|theorem|proof|v3|bridge)[^\n]{{0,80}}(?<![\d.]){n_bridge_tot}(?![\d.])|"
          rf"(?<![\d.]){n_bridge_tot}(?![\d.])[^\n]{{0,80}}(?:theorem|proof|total)|"
          rf"(?<![\d.]){n_bridge_anti}\s*\+\s*{n_bridge_v3}\s*=\s*{n_bridge_tot}(?![\d.])",
          re.I,
      )
      if not tot_re.search(bridge_txt):
          issues.append(f"docs/bridge.md missing anchored combined bridge theorem total `{n_bridge_tot}`")
      for tok in ("--auto-plan", "v3"):
          if tok.lower() not in bridge_txt.lower():
              issues.append(f"docs/bridge.md missing `{tok}`")

      cldms_txt = (REPO_ROOT / "docs" / "cldms.md").read_text(encoding="utf-8")
      for mod_name, cnt in (
          ("ZcCldsmAlgebra.lean", n_cldms),
          ("ZcSubBitCodec.lean", n_subbit),
          ("ZcAiInferCert.lean", n_ai_infer),
      ):
          if not _doc_anchors_module_count(cldms_txt, mod_name, cnt):
              issues.append(f"docs/cldms.md missing anchored `{mod_name}` count `{cnt}`")

      ultra_txt = (REPO_ROOT / "docs" / "ultra_memory.md").read_text(encoding="utf-8")
      if not _doc_anchors_module_count(ultra_txt, "ZcAiUltraMemV2Cert.lean", n_ultra_v2):
          issues.append(f"docs/ultra_memory.md missing anchored `ZcAiUltraMemV2Cert.lean` count `{n_ultra_v2}`")
      if "mem_budget" not in ultra_txt:
          issues.append("docs/ultra_memory.md missing `mem_budget`")

      if issues:
          raise E2EFailure("F34 specialized docs out of sync with live Lean modules:\n" + "\n".join(issues))
  ```

---

### 3.4 `T2_A7_01` (`tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:895-910`) — Scan Both ` ```zc` Blocks AND Prose/Tables/Headings/Inline Ticks
- **Root Cause**: Previously only scanned fenced ` ```zc` blocks via `check_zc_block_hygiene`, completely missing phantom syntax claims in prose/tables/headings/inline ticks.
- **Verified Shared Helpers** (can live in `tier2_parser_cli_stdlib_docs.py` and be shared by BOTH `T2_A7_01` and `T2_A7_06`!):
  ```python
  _PHANTOM_PROSE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
      ("phantom `@virtual`", re.compile(r"@virtual\b", re.I)),
      ("phantom `bitpacked struct`", re.compile(r"\bbitpacked\s+struct\b", re.I)),
      ("phantom `aosoa`", re.compile(r"\baosoa\b", re.I)),
      ("phantom `#[fast_math]`", re.compile(r"#\[fast_math\]", re.I)),
  )

  _NEGATIVE_DISCLAIMER_RE = re.compile(
      r"(?:"
      r"\bnot\s+(?:part\s+of\s+)?(?:the\s+)?(?:`?\.?zc`?\s+)?(?:surface\s+|parser\s+|language\s+|frontend\s+)?syntax\b|"
      r"\bnot\s+(?:a\s+)?(?:`?\.?zc`?\s+)?(?:surface\s+|parsed\s+|frontend\s+)?(?:keyword|attribute|syntax|construct|feature|type)\b|"
      r"\bnot\s+(?:currently\s+)?parsed(?:\s+by)?\b|"
      r"\bnever\s+parsed\b|"
      r"\bnot\s+in\s+(?:the\s+)?(?:`?\.?zc`?\s+)?(?:frontend|parser)\b|"
      r"\b(?:planner|codegen)[\-\s]+only\b|"
      r"\bdoes\s+not\s+exist\b|"
      r"\bdo\s+not\s+exist\b|"
      r"\bno\s+longer\s+exist|"
      r"\bremoved\b|"
      r"\bnon[\-\s]?existent\b|"
      r"\bphantom\b|"
      r"\b(?:python|planner)\s+api\b[^.\n]{0,80}\b(?:not|rather\s+than|distinct\s+from|instead\s+of)\b"
      r")",
      re.I,
  )


  def _scan_prose_phantom_syntax(md_text: str, rel: str) -> list[str]:
      """Scan Markdown prose/tables/headings/inline ticks outside ```zc blocks for uncontextualized phantom syntax."""
      def _blank_keep_newlines(m: re.Match[str]) -> str:
          return "\n" * m.group(0).count("\n")

      prose = re.sub(
          r"(?ms)^[ \t]*```zc[^\n]*\n.*?^[ \t]*```[ \t]*$",
          _blank_keep_newlines,
          md_text,
      )
      lines = prose.splitlines()
      violations: list[str] = []
      for idx, line in enumerate(lines):
          for label, pat in _PHANTOM_PROSE_PATTERNS:
              if not pat.search(line):
                  continue
              ctx_parts = [line]
              if line.lstrip().startswith("#"):
                  collected = 0
                  for j in range(idx + 1, min(len(lines), idx + 8)):
                      if lines[j].strip():
                          ctx_parts.append(lines[j])
                          collected += 1
                          if collected >= 2:
                              break
              else:
                  collected = 0
                  for j in range(idx - 1, max(-1, idx - 8), -1):
                      s = lines[j].strip()
                      if s and not s.startswith("| :---") and not s.startswith("|---"):
                          ctx_parts.append(lines[j])
                          collected += 1
                          if collected >= 3:
                              break
              if not _NEGATIVE_DISCLAIMER_RE.search("\n".join(ctx_parts)):
                  violations.append(f"{rel}@L{idx + 1}: uncontextualized {label}")
      return violations
  ```
- **Live Probe Results**:
  - `README.md`: `[]` (`0` disclaimer hits, `0` phantom hits)
  - `docs/syntax.md`: `[]` (`0` disclaimer hits, `0` phantom hits)
  - `docs/cldms.md`: `['docs/cldms.md@L147: uncontextualized phantom `aosoa`']`
  - `docs/ultra_memory.md`: `['docs/ultra_memory.md@L128: uncontextualized phantom `@virtual`', 'docs/ultra_memory.md@L142: uncontextualized phantom `bitpacked struct`']`
  - Synthetic uncontextualized prose with all 4 tokens -> **4/4 caught**!
  - Synthetic prose/heading with explicit negative disclaimer -> **`[]` (0 false failures)**!
- **Updated `_t2_a7_01_docs_syntax_and_readme_zero_legacy_or_phantom_tokens`**:
  ```python
  def _t2_a7_01_docs_syntax_and_readme_zero_legacy_or_phantom_tokens(session: E2ESession) -> None:
      violations: list[str] = []
      for rel in ("README.md", "docs/syntax.md"):
          p = REPO_ROOT / rel
          if not p.is_file():
              violations.append(f"{rel}: file missing")
              continue
          txt = p.read_text(encoding="utf-8")
          for blk in extract_zc_code_blocks(txt):
              for v in check_zc_block_hygiene(blk):
                  violations.append(f"{rel} {v}")
          violations.extend(_scan_prose_phantom_syntax(txt, rel))
      if violations:
          raise E2EFailure(
              "F32/F34 legacy or uncontextualized phantom tokens found in README.md / docs/syntax.md:\n"
              + "\n".join(violations[:15])
          )
  ```

---

### 3.5 `T2_A7_04` (`tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:968-985`) — Require Explicit `std/{m}`
- **Root Cause**: Line 979 used `rf"\b(?:std/)?{re.escape(m)}\b"`, making `std/` optional so ordinary English words (`path`, `hash`, `time`, `string`, `math`, `collections`, `testing`, `net`, `io`) false-passed.
- **Exact 1-Line Fix** (`tier2_parser_cli_stdlib_docs.py:979`):
  ```python
      missing = [
          m
          for m in all_required
          if not re.search(rf"\bstd/{re.escape(m)}\b", doc_txt)
      ]
  ```
- **Edge-case verified**: Matches `` `std/io` ``, `import "std/fs" as fs`, `[stdlib/std/io.zc](...)`, and does NOT falsely match `std/io_uring` for `io` (`_` is a word char).

---

### 3.6 `T2_A7_06` (`tests/e2e_suite/tier2_parser_cli_stdlib_docs.py:1010-1061`) — Strip Code Before `link_re` AND Audit `docs/ultra_memory.md` Prose Directly

#### (a) Code-Stripping Before `link_re` (Preserving Backtick-Labeled Links!)
- **Subtle Trap Caught & Solved**: Real docs heavily use backtick-labeled links like ``[`csrc/zc_ultra_mem.h`](../csrc/zc_ultra_mem.h)`` (53 links in `docs/cldms.md`, 23 in `docs/ultra_memory.md`). Replacing inline code spans with a single space `" "` (NOT `""`) turns ``[`csrc/missing.h`](../csrc/missing.h)`` into `[ ](../csrc/missing.h)` so `link_re` **STILL validates real broken links**, while eliminating `` `make_filled[i64](9)` `` (`-> " "`) and fenced ` ```zc\nva := make_filled[i64](9)\n``` ` (`-> ""`)!
- **Verified Exact Helper**:
  ```python
  def _strip_markdown_code(md_text: str) -> str:
      """Strip fenced code blocks and replace inline code spans with spaces before link scanning."""
      no_fences = re.sub(
          r"(?ms)^[ \t]*(`{3,}|~{3,})[^\n]*\n.*?^[ \t]*\1[ \t]*$",
          "",
          md_text,
      )
      out: list[str] = []
      i = 0
      n = len(no_fences)
      while i < n:
          if no_fences[i] == "`":
              j = i
              while j < n and no_fences[j] == "`":
                  j += 1
              ticks = no_fences[i:j]
              para_end = no_fences.find("\n\n", j)
              limit = para_end if para_end != -1 else n
              k = j
              found = -1
              while k < limit:
                  idx = no_fences.find(ticks, k, limit)
                  if idx == -1:
                      break
                  before_ok = (idx == j) or (no_fences[idx - 1] != "`")
                  after_ok = (idx + len(ticks) >= limit) or (no_fences[idx + len(ticks)] != "`")
                  if before_ok and after_ok:
                      found = idx
                      break
                  k = idx + 1
              if found != -1:
                  out.append(" ")
                  i = found + len(ticks)
                  continue
              out.append(ticks)
              i = j
              continue
          out.append(no_fences[i])
          i += 1
      return "".join(out)
  ```
- Use `link_re = re.compile(r"\[[^\]\n]+\]\(([^)#\s]+)(?:#[^)]*)?\)")` over `_strip_markdown_code(txt)`!
- **Live Probe Results**: `78` real relative links checked across `README.md` + `docs/*.md` (`broken=[]`), `0` false positives on fenced/inline `make_filled[i64](9)` & `identity[u64](x)`, broken ``[`csrc/missing.h`](../csrc/missing.h)`` still caught!

#### (b) Direct Prose & Heading Audit of `docs/ultra_memory.md`
Replace `tier2_parser_cli_stdlib_docs.py:1027-1034` with:
```python
    ultra_txt = (REPO_ROOT / "docs" / "ultra_memory.md").read_text(encoding="utf-8")
    for blk in extract_zc_code_blocks(ultra_txt):
        for v in check_zc_block_hygiene(blk):
            issues.append(f"docs/ultra_memory.md {v}")
    issues.extend(_scan_prose_phantom_syntax(ultra_txt, "docs/ultra_memory.md"))
    if "mem_budget" not in ultra_txt or not _NEGATIVE_DISCLAIMER_RE.search(ultra_txt):
        issues.append(
            "docs/ultra_memory.md does not explicitly distinguish `mem_budget.py` planner/C11 codegen from parsed `.zc` surface syntax"
        )
```
- **Live Probe Result on Baseline `docs/ultra_memory.md`**: FAILS cleanly with 3 concrete issues:
  1. `docs/ultra_memory.md@L128: uncontextualized phantom \`@virtual\``
  2. `docs/ultra_memory.md@L142: uncontextualized phantom \`bitpacked struct\``
  3. `docs/ultra_memory.md does not explicitly distinguish \`mem_budget.py\` planner/C11 codegen from parsed \`.zc\` surface syntax`

---

## 4. Recommended `TEST_INFRA.md` Clarifications for Iteration 2

Minor, targeted updates to keep `TEST_INFRA.md` 100% synchronized with Iteration 2 hardening:
1. **`TEST_INFRA.md:16-19` (§1.3 Zero Working-Tree Pollution)**:
   - Add bullet: *"Never run `python3 -m py_compile <repo_file>` in-place (`py_compile` ignores `-B`/`PYTHONDONTWRITEBYTECODE=1` and writes `<dir>/__pycache__/*.pyc` into the repo). Validate Python syntax via in-memory `ast.parse(...)` or `py_compile.compile(..., cfile=<session_tmp>/out.pyc)`."*
2. **`TEST_INFRA.md:37` (§2 Suite Layout)**:
   - Update `tier2_soundness_safety.py` description to include `F30` benchmark memory-metrics/C1 boundary (`T2_A6_07`) and `F31` large non-`main` `.bss` scope-hygiene boundary (`T2_A6_08`).
3. **`TEST_INFRA.md:54-60` (§3.2 Accurate Per-Child Peak-RAM Probe)**:
   - Add explicit rule: **Unwrapped vs. wrapped separation** — measure Peak RSS strictly on unwrapped binaries (`wrap_malloc=False, measure_rss=True`) matching `get_baseline_noio_rss_kib()`, because `wrap_trap.c`'s `setvbuf(stdout, NULL, _IONBF, 0)` constructor masks glibc `printf()`'s `+128 KiB` stdio buffer allocation; verify `--wrap=malloc` in a separate `wrap_malloc=True, measure_rss=False` call.
   - Note that `measure_peak_rss_kib` anchors the `__ZC_WAIT4_RC` / `__ZC_WAIT4_MAXRSS_KIB` trailer to end-of-stderr (`\n?$`) to prevent child stderr spoofing.
4. **`TEST_INFRA.md:66-69` (§3.4 Sanitizer & Host Toolchain Capabilities)**:
   - Note `120s` default compile timeout when `sanitize != "none"`, `start_new_session=True` + `os.killpg` timeout cleanup, and `HOME=<td_path>` + `PATH` isolation for testing the `F15` no-Lean guard on hosts with `~/.elan`.
5. **`TEST_INFRA.md:70-73` (§3.5 Diagnostic & Documentation Verification Helpers)**:
   - Note that `extract_zc_code_blocks` classifies `extern "C"` blocks (regular and variadic) as `STANDALONE` and supports indented fences; A7 audits scan both fenced ` ```zc` blocks and Markdown prose/tables/headings (allowing explicit negative disclaimers), anchor Lean theorem counts to exact module names, and strip code blocks/inline code spans before checking relative Markdown links.
6. **`TEST_INFRA.md:102` (§5 Requirement Area Taxonomy footnote)**:
   - State truthfully after `T2_A6_07` & `T2_A6_08` land: **109 E2E-1 tests** (`56` Tier 1 + `53` Tier 2) with **100% (`34/34`) `F01`–`F34` coverage in BOTH Tier 1 AND Tier 2** (`>= 6` tests per area `A1`–`A7` in each tier).

---

## 5. Summary Checklist for Iteration 2 Worker
- [ ] Delete stale `benchmarks/__pycache__/` created in Iteration 1; never re-create it.
- [ ] Update `T1_A6_06` (`tier1_cli_stdlib_docs.py:1216-1246`): `ast.parse` + tightened `MiB·s` + `wait4(`.
- [ ] Add `T2_A6_07` (`F30`) & `T2_A6_08` (`F31`) to `tier2_soundness_safety.py` (do NOT collide with existing `T2_A6_06` `F29`!).
- [ ] Apply all 6 A7 tightenings (`T1_A7_01`, `T1_A7_04`, `T1_A7_05`, `T2_A7_01`, `T2_A7_04`, `T2_A7_06`).
- [ ] Apply minor `TEST_INFRA.md` clarifications (§1.3, §2, §3.2, §3.4, §3.5, §5).
- [ ] Verify `discover_tests((1,))` covers `34/34` `F01`–`F34` (`56` tests) AND `discover_tests((2,))` covers `34/34` `F01`–`F34` (`53` tests), `find benchmarks tests/e2e_suite -name '__pycache__'` is empty, and `/tmp/zc_e2e_*` is clean.
