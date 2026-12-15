# Explorer 1 Handoff (`e2e1_iter2_explorer_harness_core`) — E2E-1 Iteration 2 Remediation Blueprint

**Scope**: Read-only forensic inspection & `/tmp`-verified drop-in remediation blueprint for:
- `/home/antigravity/i-Charlys/ZC/tests/e2e_suite/harness.py`
- `/home/antigravity/i-Charlys/ZC/tests/e2e_suite/tier1_core_lang.py` (`T1_A3_04`)
- `/home/antigravity/i-Charlys/ZC/tests/e2e_suite/tier2_soundness_safety.py` (`T2_A1_02`, `T2_A1_03`, `T2_A1_04`, `T2_A1_05`, `T2_A3_01`, `T2_A3_04`, `T2_A3_06`, `T2_A3_08`)

**Read-Only Hygiene**: Zero repository files created, modified, or deleted outside this `handoff.md`. All live compiler and harness probes executed inside ephemeral `mktemp -d /tmp/zc_exp1_*` directories with `PYTHONDONTWRITEBYTECODE=1` and isolated `ZC_RT_CACHE_DIR`, and were unconditionally removed (`TMP_CLEAN`, zero `__pycache__` under `tests/e2e_suite/`).

> **Concurrent Parallel M2 Disclosure**: At probe time, parallel Milestone M2 had `zclang/aara_verifier.py:86-87` and `zclang/mem_budget.py:43` importing `MAX_STACK_FRAME_BYTES` (`4 MiB`) and `MAX_STATIC_BSS_BYTES` (`256 MiB`) from `zclang/typesys.py` before M2 finished committing those two constants to `typesys.py`. All live compiler probes below ran via an ephemeral `/tmp` launcher that injected only those two constants in-memory (zero repo edits), allowing full empirical verification of M2's landed F01/F05/F06/F07/F09/F11/F13/F14 codegen and diagnostics.

---

## 0. Forensic Auditor Integrity Violations Awareness (`IV-01` & `IV-02`)

Although `IV-01` (`tier1_cli_stdlib_docs.py:1216-1225` `py_compile`) is outside this explorer's file slice, the Worker MUST resolve both Auditor binary vetoes before re-submission:
1. **`IV-01`**: Replace `py_compile` in `T1_A6_06` with in-memory `ast.parse` (or `cfile` under `session.tempdir()`) and delete `benchmarks/__pycache__/`.
2. **`IV-02`**: Never claim `"100% of F01–F34 in BOTH Tier 1 & Tier 2"` unless Tier 2 also covers `F30` and `F31`. Today Tier 1 covers `34/34`, Tier 2 covers `32/34` (`F30` and `F31` missing from Tier 2), and `Tier 1 ∪ Tier 2` covers `34/34`. Either add genuine Tier 2 boundary tests for `F30` and `F31` (e.g., `F31` non-main `>=64 KiB` local array scope-release / repeated-call boundary in `tier2_soundness_safety.py`, `F30` benchmark checker boundary in `tier2_parser_cli_stdlib_docs.py`), OR report the exact coverage truthfully (`34/34 Tier 1`, `32/34 Tier 2`, `34/34 Union`).

---

## 1. `tests/e2e_suite/harness.py` — Exact Line-by-Line Fixes

### 1.1 Required Stdlib Imports (`harness.py:16-30`)
Add two Python 3 stdlib imports (still **100% stdlib, 0 `zclang` imports**):
```python
import signal
import textwrap
```
*(Insert `import signal` after `import shutil` at `L22`, and `import textwrap` after `import tempfile` at `L26`.)*

---

### 1.2 `run_cmd` (`harness.py:253-284`, specifically `L259-276`) — Process-Group Timeout Kill (No Orphaned `gcc`)
- **Current defect**: `subprocess.run(..., timeout=timeout)` only kills the direct child (`./bin/zc`), leaving spawned `/usr/bin/gcc` workers orphaned (`ppid=462`) on timeout.
- **Probe-verified drop-in replacement (`L253-284`)**:
```python
def run_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path | str,
    stdin_bytes: bytes | None = None,
    env: Mapping[str, str] | None = None,
    timeout: float = 60.0,
) -> CmdResult:
    t0 = time.monotonic()
    proc = subprocess.Popen(
        list(cmd),
        cwd=str(cwd),
        stdin=subprocess.PIPE if stdin_bytes is not None else None,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=dict(env) if env is not None else None,
        start_new_session=True,
    )
    try:
        out_b, err_b = proc.communicate(input=stdin_bytes, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            try:
                proc.kill()
            except ProcessLookupError:
                pass
        try:
            proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            proc.wait()
        dt = time.monotonic() - t0
        raise E2EFailure(
            f"Command timed out after {timeout:.1f}s (elapsed {dt:.2f}s): {' '.join(cmd)}"
        ) from exc
    dt = time.monotonic() - t0
    return CmdResult(
        rc=proc.returncode,
        stdout=out_b.decode("utf-8", errors="replace"),
        stderr=err_b.decode("utf-8", errors="replace"),
        cmd=tuple(cmd),
        duration_s=dt,
    )
```
- **Live `/tmp` probe verification**: Tested with `sh -c "sleep 30 # <marker> &\nwait"` at `timeout=0.4s` -> caught `E2EFailure` at `0.40s`, `ps -ef` confirmed **0 surviving grandchildren** (`surviving grandchildren: []`), and verified both `stdin_bytes=b"hello\n"` (`cat`) and `stdin_bytes=None` (`echo ok`).

---

### 1.3 `measure_peak_rss_kib` (`harness.py:376-420`, specifically `L406-418`) — Anchor `wait4` Trailer Against Child Stderr Spoofing
- **Current defect**: `re.search(r"__ZC_WAIT4_RC=(-?\d+)", res.stderr)` matches the *first* occurrence in stderr, so a child writing `__ZC_WAIT4_RC=99\n__ZC_WAIT4_MAXRSS_KIB=1\n` spoofs `rc` and `ru_maxrss`.
- **Why `\Z` (not bare `$`)**: `_WAIT4_PROBE_C` (`harness.py:109`) unconditionally emits `"\n__ZC_WAIT4_RC=%d\n__ZC_WAIT4_MAXRSS_KIB=%ld\n"` at the very end of stderr. Using a single module-level compiled regex anchored with `\Z` guarantees matching ONLY the final probe trailer and never an earlier spoofed line, while `res.stderr[:m.start()]` preserves exact child stderr (whether empty, newline-terminated, or missing a trailing newline).
- **Probe-verified drop-in replacement** (add `_WAIT4_TRAILER_RE` near `L112`, replace `L406-418`):
```python
_WAIT4_TRAILER_RE = re.compile(
    r"(?:\n|\A)__ZC_WAIT4_RC=(-?\d+)\n__ZC_WAIT4_MAXRSS_KIB=(\d+)\n?\Z"
)
```
And inside `measure_peak_rss_kib` (`L406-418`):
```python
        m_trailer = _WAIT4_TRAILER_RE.search(res.stderr)
        if not m_trailer:
            raise E2EFailure(f"Malformed wait4 probe trailer:\n{res.stderr}")
        last_rc = int(m_trailer.group(1))
        samples.append(int(m_trailer.group(2)))
        last_stdout = res.stdout
        last_stderr = res.stderr[: m_trailer.start()]
```
- **Live `/tmp` probe verification** (compiled real `_WAIT4_PROBE_C` + 5 C binaries):
  - `empty`: `rc=0, rss=384, cleaned=''`
  - `nonl` (`"hello_err"`): `rc=0, rss=384, cleaned='hello_err'`
  - `withnl` (`"hello_err\n"`): `rc=0, rss=384, cleaned='hello_err\n'`
  - `spoof_nl` (`"__ZC_WAIT4_RC=99\n__ZC_WAIT4_MAXRSS_KIB=1\n"`, exit `7`): `rc=7, rss=384, cleaned='__ZC_WAIT4_RC=99\n__ZC_WAIT4_MAXRSS_KIB=1\n'`
  - `spoof_nonl` (`"pre\n__ZC_WAIT4_RC=99\n__ZC_WAIT4_MAXRSS_KIB=1"`, exit `5`): `rc=5, rss=384, cleaned='pre\n__ZC_WAIT4_RC=99\n__ZC_WAIT4_MAXRSS_KIB=1'`

---

### 1.4 `zc_compile_and_run` (`harness.py:423-500`, specifically `L440` & `L461`) — `>= 120.0s` Compile Timeout for Sanitized Builds
- **Current defect**: Default `timeout: float = 60.0` at `L440` causes cold GCC `-fsanitize=undefined,address` compilation of monolithic `csrc/zclang_std_shim.c` under load to time out at `60s`.
- **Exact drop-in fix (`L460-462`)**:
```python
        compile_timeout = max(timeout, 120.0) if (sanitize and sanitize != "none") else timeout
        compile_res = zc_cli(session, args, cwd=td_path, env_extra=env_extra, timeout=compile_timeout)
```
- Keeps `timeout=60.0` for normal non-sanitized builds, automatically bumps to `>= 120.0s` whenever `sanitize != "none"` (`ubasan`, `tsan`, etc.), and preserves any caller-provided `timeout > 120.0`.
- **Note on `wrap_malloc` + `measure_rss`**: Keep both flags independent in `zc_compile_and_run` (do NOT ban combining them in `harness.py`, because `T2_A6_06` uses both on pure-`vmem` `SwissMap` with zero stdio). The `F27` stdio-buffering fix belongs in `T1_A6_02` (`tier1_cli_stdlib_docs.py`), where RSS must be measured with `wrap_malloc=False` and zero-malloc checked in a separate `wrap_malloc=True, measure_rss=False` run.

---

### 1.5 `extract_zc_code_blocks` & `_strip_zc_comments_and_strings` (`harness.py:552-704`) — Preserve `extern "C"` & Support Indented Fences
- **Current defects**:
  1. `_strip_zc_comments_and_strings` (`L573-587`) replaces `"C"` with `" "`, turning `extern "C" { ... }` into `extern   { ... }`. As a result, BOTH `_has_fragment_ellipsis` (`L641`: `r'extern\s+"C"\s*\{[^}]*\}'`) AND `_TOP_LEVEL_ITEM_RE` (`L616`: `r'extern\s+"C"'`) fail to match, silently misclassifying every standalone `extern "C"` block (both regular and variadic) as `FRAGMENT`.
  2. `_TOP_LEVEL_DECL_RE` (`L620-623`) omits `extern\s+"C"` (so `const N := 1\nextern "C" { ... }` would miss).
  3. `extract_zc_code_blocks` (`L654`) uses `r"^```zc([^\n]*)\n(.*?)^```"`, dropping indented fences inside Markdown list items (and potentially matching ` ```zclang`).
- **Probe-verified drop-in fixes**:
  1. Update `_strip_zc_comments_and_strings` (`L552-590`) to accept `*, preserve_extern_c: bool = False`, and preserve `"C"` in $O(1)$ time ONLY when immediately preceded by `\bextern\s+$` (so strings like `"extern \"C\" { ... }"` and comments `// extern "C"` are still stripped cleanly, and `check_zc_block_hygiene` remains unchanged):
     ```python
     def _strip_zc_comments_and_strings(code: str, *, preserve_extern_c: bool = False) -> str:
         """Strip `//`, `/* */`, and quoted string/char literals while preserving newlines."""
         out: list[str] = []
         i = 0
         n = len(code)
         while i < n:
             ch = code[i]
             nxt = code[i + 1] if i + 1 < n else ""
             if ch == "/" and nxt == "/":
                 i += 2
                 while i < n and code[i] != "\n":
                     i += 1
                 continue
             if ch == "/" and nxt == "*":
                 i += 2
                 while i + 1 < n and not (code[i] == "*" and code[i + 1] == "/"):
                     if code[i] == "\n":
                         out.append("\n")
                     i += 1
                 i += 2
                 continue
             if ch in ('"', "'"):
                 if (
                     preserve_extern_c
                     and ch == '"'
                     and code[i : i + 3] == '"C"'
                     and re.search(r"\bextern\s+$", "".join(out[-64:]))
                 ):
                     out.append('"C"')
                     i += 3
                     continue
                 quote = ch
                 out.append(" ")
                 i += 1
                 while i < n:
                     if code[i] == "\\" and i + 1 < n:
                         i += 2
                         continue
                     if code[i] == quote:
                         i += 1
                         break
                     if code[i] == "\n":
                         out.append("\n")
                     i += 1
                 continue
             out.append(ch)
             i += 1
         return "".join(out)
     ```
  2. Update `_TOP_LEVEL_DECL_RE` (`L620-623`) to also include `extern\s+"C"`:
     ```python
     _TOP_LEVEL_DECL_RE = re.compile(
         r'(?m)^(?:pub\s+)?(?:fn|struct|soa\s+struct|packed\s+struct|extern\s+struct|'
         r'linear\s+struct|enum|flags|contract|table|impl|type|extern\s+"C")\b'
     )
     ```
  3. Update `extract_zc_code_blocks` (`L654-666`) to support indented fences, dedent indented code cleanly, ignore non-`zc` tags like ` ```zclang`, handle `\r\n`, and pass `preserve_extern_c=True`:
     ```python
         pattern = re.compile(
             r"^([ \t]*)```zc(?![A-Za-z0-9_])([^\n]*)\n(.*?)^[ \t]*```[ \t]*\r?$",
             flags=re.M | re.S,
         )
         for idx, match in enumerate(pattern.finditer(md_text)):
             start_line = md_text[: match.start()].count("\n") + 1
             indent = match.group(1)
             info_tag = match.group(2).strip()
             code = textwrap.dedent(match.group(3)) if indent else match.group(3)
             tag_words = set(re.findall(r"[a-zA-Z0-9_]+", info_tag.lower()))

             reason = ""
             if tag_words & _FRAGMENT_INFO_TAGS:
                 reason = f"info tag `{info_tag}`"
             else:
                 stripped = _strip_zc_comments_and_strings(code, preserve_extern_c=True)
     ```
- **Live `/tmp` probe verification**:
  - Verified all 8 synthetic blocks:
    - `extern "C" { fn snprintf(..., ...) } + fn main()` -> `STANDALONE`
    - `fn helper() + extern "C" { fn snprintf(..., ...) }` -> `STANDALONE`
    - `extern "C" { fn puts(s: cstr) -> i32 } + fn main()` -> `STANDALONE`
    - `extern "C" { ... }` (doc placeholder) -> `FRAGMENT` (`placeholder ellipsis '...'`)
    - `fn main() { s := "extern \"C\" { ... }" }` -> `STANDALONE`
    - `extern "C" { fn snprintf(..., ...) } + fn main() { ... }` -> `FRAGMENT` (`placeholder ellipsis '...'`)
    - Indented `  ```zc` inside Markdown list item -> extracted & dedented as `STANDALONE`
    - Indented `  ```zc,fragment` -> extracted as `FRAGMENT` (`info tag ',fragment'`)
    - ` ```zclang` -> ignored (not extracted)
  - Verified 100% parity against existing repo docs (`README.md`: `1/1`, `docs/syntax.md`: `17/7`, `docs/bridge.md`: `1/0`).

---

### 1.6 `_lsp_parse_frames` & `lsp_session_exchange` (`harness.py:744-795`, specifically `L755-767` & `L782`)
- **Current defects**:
  1. `L765`: `json.loads(payload)` raises `json.JSONDecodeError` (not an `AssertionError`), which `run_test_case` (`L926`) misreports as `INTERNAL_HARNESS_ERROR` if a buggy `zc lsp` server emits invalid JSON. Same for `int(...)` on a corrupt `Content-Length` header (`L756`, `ValueError`).
  2. `L782`: `lsp_session_exchange` uses `subprocess.run` instead of `Popen(..., start_new_session=True)` + `os.killpg` on timeout.
- **Probe-verified drop-in replacement (`L744-795`)**:
```python
def _lsp_parse_frames(raw: bytes) -> list[dict]:
    msgs: list[dict] = []
    pos = 0
    n = len(raw)
    while pos < n:
        sep = raw.find(b"\r\n\r\n", pos)
        if sep < 0:
            break
        hdr_text = raw[pos:sep].decode("ascii", errors="replace")
        length: int | None = None
        for line in hdr_text.splitlines():
            if line.lower().startswith("content-length:"):
                raw_len = line.split(":", 1)[1].strip()
                try:
                    length = int(raw_len)
                except ValueError as exc:
                    raise E2EFailure(
                        f"Malformed LSP Content-Length header: {line!r}"
                    ) from exc
                if length < 0:
                    raise E2EFailure(f"Negative LSP Content-Length header: {length}")
                break
        if length is None:
            break
        body_start = sep + 4
        body_end = body_start + length
        if body_end > n:
            break
        payload = raw[body_start:body_end].decode("utf-8", errors="replace")
        try:
            obj = json.loads(payload)
        except json.JSONDecodeError as exc:
            raise E2EFailure(
                f"Malformed JSON in LSP frame ({exc}): {payload[:400]!r}"
            ) from exc
        if isinstance(obj, dict):
            msgs.append(obj)
        pos = body_end
    return msgs


def lsp_session_exchange(
    session: E2ESession,
    messages: Sequence[Mapping[str, object]],
    *,
    cwd: Path | str,
    timeout: float = 20.0,
) -> tuple[int, list[dict], str]:
    """Perform a framed JSON-RPC 2.0 exchange against `./bin/zc lsp` without blocking."""
    payload = b"".join(_lsp_frame(m) for m in messages)
    proc = subprocess.Popen(
        [str(ZC_BIN), "lsp"],
        cwd=str(cwd),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=session.make_env(),
        start_new_session=True,
    )
    try:
        out_b, err_b = proc.communicate(input=payload, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            try:
                proc.kill()
            except ProcessLookupError:
                pass
        try:
            proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            proc.wait()
        raise E2EFailure(f"`zc lsp` timed out after {timeout:.1f}s") from exc
    parsed = _lsp_parse_frames(out_b)
    stderr_text = err_b.decode("utf-8", errors="replace")
    return proc.returncode, parsed, stderr_text
```
- **Live `/tmp` probe verification**: Confirmed malformed JSON, `Content-Length: NaN`, and `Content-Length: -5` all raise `E2EFailure` (`isinstance(..., AssertionError) == True`).

---

### 1.7 `assert_any_diag_code` (`harness.py:870-905`) — Cross-Check `parsed.get("exit_code") in allowed_exits`
- **Current defect**: Unlike `assert_diag_code` (`L856-859`), `assert_any_diag_code` checks `res.rc in allowed_exits` (`L888`) but never verifies `parsed.get("exit_code") in allowed_exits`.
- **Probe-verified drop-in replacement (`L870-905`)**:
```python
def assert_any_diag_code(
    res: CmdResult,
    parsed: dict | None,
    expected_codes: Iterable[str],
    *,
    expected_exits: Iterable[int] | None = None,
    context: str = "",
) -> list[dict]:
    """Assert structured JSON diagnostic matches one of `expected_codes`."""
    assert_no_python_traceback(res, context=context)
    allowed = tuple(expected_codes)
    allowed_exits = tuple(expected_exits) if expected_exits is not None else None
    prefix = f"[{context}] " if context else ""
    if res.rc == 0:
        raise E2EFailure(
            f"{prefix}Expected compile failure in {allowed}, but got rc=0!\n{res.stderr[:800]}"
        )
    if allowed_exits is not None and res.rc not in allowed_exits:
        raise E2EFailure(
            f"{prefix}Expected exit in {allowed_exits} for {allowed}, got rc={res.rc}:\n"
            f"{res.stderr[:1200]}"
        )
    if parsed is None or not isinstance(parsed.get("diagnostics"), list):
        raise E2EFailure(
            f"{prefix}Expected structured JSON diagnostic in {allowed}, got unparseable stderr (rc={res.rc}):\n"
            f"{res.stderr[:1200]}"
        )
    if allowed_exits is not None and parsed.get("exit_code") not in allowed_exits:
        raise E2EFailure(
            f"{prefix}JSON `exit_code` mismatch: expected one of {allowed_exits}, got {parsed.get('exit_code')}"
        )
    diags = parsed["diagnostics"]
    codes = [d.get("code") for d in diags if isinstance(d, dict)]
    if not any(c in allowed for c in codes):
        raise E2EFailure(
            f"{prefix}Expected one of {allowed}, got codes={codes} (rc={res.rc}):\n"
            f"{res.stderr[:1200]}"
        )
    return diags
```
- **Live `/tmp` probe verification**: Confirmed `res.rc=3` with `parsed["exit_code"]=2` raises `E2EFailure`, and all live `./bin/zc --diag json` outputs emit exact `json_exit == rc` (`2`, `3`, `4`, `6`).

---

## 2. `tests/e2e_suite/tier1_core_lang.py` (`T1_A3_04`, `L467-489`) — CRITICAL Live Discovery & Verified Fix

### 2.1 Why a Naive `run_bump(ctr: &Counter)` Mutation Assertion STILL Fails!
**CRITICAL FINDING FROM LIVE PROBE**:
- M2 **has already landed F06 (`P0-06`)** in `zclang/codegen_c11.py:17486-17680`!
- In ZC's zero-borrow-checker safety model, closures use **immutable value-snapshot environments** (`const void *zc_raw_env`) so closures cannot dangle pointers to stack frames!
- Specifically, when a closure captures a `by_ref` parameter `ctr: &Counter` (`vb.is_pointer_param == True`), F06 deref-copies the pointee by value at closure creation time (`zclang/codegen_c11.py:17676`):
  ```c
  ZcCloEnv_1 zc_cenv_5;
  zc_cenv_5.zf_ctr = (*zv_ctr);      // deref-copy of &Counter (previously broken `= zv_ctr` -> GCC E6003!)
  zc_cenv_5.zf_default = zv_default;  // zf_ escaped C11 keyword (previously broken `int64_t default;`!)
  zc_cenv_5.zf_register = zv_register;
  ```
- **Live verification proved**: Wrapping the old `bump` (`ctr.value += step + default + register`) inside `fn run_bump(ctr: &Counter) -> (i64, i64)` **compiled cleanly (`rc=0`)** on M2's finished F06 codegen, **but STILL failed at runtime (`rc=1`)** because `r1 == 25`, `r2 == 35` (`!= 50`), and caller `ctr.value == 10` (`!= 50`)! Mutating `ctr.value` inside the closure only mutates the trampoline's local copy `zv_ctr_2 = zc_cenv.zf_ctr`.

### 2.2 Probe-Verified, Semantically Sound Drop-In Replacement (`tier1_core_lang.py:467-489`)
The test below genuinely exercises **all three** F06 codegen fixes — (1) `&Counter` struct ref-param capture in a general closure, (2) `&i64` scalar ref-param capture in both a general closure AND a `ZcCloArena` fused affine closure, and (3) C11-keyword locals `default` and `register` in the closure env (`zf_default`, `zf_register`) — AND verifies snapshot-by-value semantics by mutating `ctr.value` and `bias` via `&Counter`/`&i64` after closure capture:

```python
def _t1_a3_04_closure_ref_capture_and_keyword_locals(session: E2ESession) -> None:
    src = """\
struct Counter {
    value: i64
}

fn apply_fn(f: fn(i64) -> i64, x: i64) -> i64 {
    f(x)
}

fn eval_captured(ctr: &Counter, bias: &i64) -> (i64, i64) {
    default := 3
    register := 7
    eval_gen: fn(i64) -> i64 := |step: i64| -> i64 {
        ctr.value + bias + step + default + register
    }
    eval_aff: fn(i64) -> i64 := |x: i64| -> i64 { x + bias }
    // Mutate &Counter and &i64 after closure capture to verify snapshot-by-value semantics
    ctr.value = 100
    bias = 200
    (apply_fn(eval_gen, 5), apply_fn(eval_aff, 11))
}

fn main() -> i32 {
    ctr := Counter { value: 10 }
    bias := 4
    (g, a) := eval_captured(&ctr, &bias)
    // Snapshot values: g = 10 + 4 + 5 + 3 + 7 = 29; a = 11 + 4 = 15
    cold if g != 29 or a != 15 => return 1i32
    cold if ctr.value != 100 or bias != 200 => return 2i32
    0i32
}
"""
    cr = zc_compile_and_run(session, src, strict=True, sanitize="ubasan", opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F06 closure &Counter/&i64 capture + C11 keyword locals")
```

- **Live `/tmp` probe evidence**:
  - `zc fmt --check`: **`rc=0`** (100% canonical formatting)
  - `--emit-c --strict-syntax`: **`rc=0`**, confirmed emitted C exercises BOTH paths:
    - `ZcCloEnv_1`: `ZcStruct_Counter zf_ctr; int64_t zf_bias; int64_t zf_default; int64_t zf_register;` packed via `zc_cenv_7.zf_ctr = (*zv_ctr); zc_cenv_7.zf_bias = (*zv_bias);` + `_Static_assert(sizeof(ZcCloEnv_1) <= 64u, ...)`
    - `ZcCloEnv_2` (`/* ZcCloArena fused affine closure */`): `int64_t zf_bias;` packed via `zc_cenv_9.zf_bias = (*zv_bias);`
  - `--sanitize=ubasan --opt O2`: **`BUILD rc=0`**, **`RUN rc=0`** (zero ASan/UBSan errors!)

---

## 3. `tests/e2e_suite/tier2_soundness_safety.py` — Exact Line-by-Line Fixes

### 3.1 Missing Import for `T2_A3_06` (`tier2_soundness_safety.py:14-27`)
**DO NOT FORGET**: `zc_cli` is NOT currently imported in `tier2_soundness_safety.py`! Add `zc_cli` to the `.harness` import block (`L14-27`) so `T2_A3_06` compiles cleanly without `NameError` (`INTERNAL_HARNESS_ERROR`):
```python
from .harness import (
    E2EFailure,
    E2ESession,
    TestCase,
    assert_any_diag_code,
    assert_diag_code,
    assert_no_python_traceback,
    assert_run_ok,
    measure_elf_bss_bytes,
    run_cmd,
    zc_check,
    zc_cli,
    zc_compile_and_run,
    zc_emit_c,
)
```

---

### 3.2 `T2_A1_02` (`tier2_soundness_safety.py:62-75`, specifically `L69`) — Eliminate `cold if b.val` False Positive
- **Current defect**: `cold if b.val => return 1i32` still fails with `E2001` (`expected bool, found i64`) even if `comptime.py` drops `[bool]`.
- **Exact drop-in fix (`L67-71`)**:
```zc
fn main() -> i32 {
    b := Box[bool] { val: 42 }
    _ := b
    0i32
}
```
- **Live `/tmp` probe evidence**:
  - `Box[bool] { val: 42 }` + `_ := b` -> `rc=3`, `json_exit=3`, `E2001`: ``integer literal cannot have type `bool` ``.
  - Regression simulation `Box { val: 42 }` + `_ := b` (dropping `[bool]`) -> **`rc=0`** (proves the test genuinely fails if F05 regresses!).
  - `zc fmt --check` -> `rc=0`.

---

### 3.3 `T2_A1_03` (`tier2_soundness_safety.py:77-107`, title at `L974`) — Forbid Unescaped `.default`/`.register` AND Compile+Run
- **Current defect**: Only checked `int32_t (?:default|register);` in `--emit-c`; passed on uncompilable C containing `.default = ...` or `(zv_k).default`.
- **Exact drop-in fix** (append right after `L106`):
```python
    # Normal `struct KwRec` must also escape all designated initializers & member accesses
    if re.search(r"(?:\.|->)\s*(?:default|register)\b", c_code):
        raise E2EFailure(
            "F07 normal `struct KwRec` emitted unescaped `.default`/`.register` designator or member access in C11 output"
        )
    # Compile and execute end-to-end so broken C11 output can never false-pass
    cr = zc_compile_and_run(session, src, strict=True, opt="O2")
    assert_run_ok(cr, expected_rc=0, context="F07 extern struct ABI + escaped C11 keywords compile & run")
```
*(Update `TestCase.title` at `L974` optionally to mention `"and compiles/runs cleanly"`.)*
- **Live `/tmp` probe evidence**:
  - Emitted C now has `int32_t alpha;`, `uint64_t beta;`, `int32_t zf_default;`, `int32_t zf_register;`, `.zf_default = ...`, `.zf_register = ...`, `(zv_k).zf_default`, `(zv_k).zf_register`.
  - `re.findall(r"(?:\.|->)\s*(?:default|register)\b", c_code)` -> `[]` (and catches both `.default` and `->register` in unit probe).
  - Full compile+run -> `BUILD rc=0`, `RUN rc=0`.

---

### 3.4 `T2_A1_04` (`tier2_soundness_safety.py:109-125`) — Tighten `-1usize` to Semantic Type Error (`E2001`/`E2010`, exit `3`)
- **Current defect**: Accepting `("E1003", "E1005", ...)` with `expected_exits=(2, 3)` would falsely pass if the `usize` lexer suffix regressed (`E1003` exit `2`).
- **Exact drop-in fix (`L118-124`)**:
```python
    assert_any_diag_code(
        r1,
        p1,
        ("E2001", "E2010"),
        expected_exits=(3,),
        context="F11 negative -1usize rejected with semantic type error",
    )
```
- **Live `/tmp` probe evidence**:
  - `src_neg` (`u: usize := -1usize`) -> `rc=3`, `json_exit=3`, `E2001`: ``cannot negate value as unsigned type `u64` ``.
  - `src_bad_suf` (`x := 1isize2`) -> `rc=2`, `json_exit=2`, `E1003`: ``invalid integer literal suffix `isize2` ``.

---

### 3.5 `T2_A1_05` (`tier2_soundness_safety.py:143-187`, title at `L990`) — Positive Control + Wrong Target Arity + Unconstrained `b.get()` + Non-Missing-Method Guard
- **Current defects**:
  1. `r1` (`impl[T, U] Box[T]` with empty `main`) now returns **`rc=0`** on M2's finished F13 implementation because `get()` is never instantiated!
  2. `r2` (`b.set(true)`) passed falsely BEFORE F13 existed because bare `E2001` also matched `"no method 'set' on type Box__i64"`.
- **Probe-verified drop-in replacement (`L143-187`)**:
```python
def _t2_a1_05_generic_impl_arity_and_type_mismatch_rejected(session: E2ESession) -> None:
    # 1. Positive control: valid `b.set(42)` MUST compile cleanly (prevents pre-F13 "no method 'set'" false positive)
    src_pos = """\
struct Box[T] {
    val: T
}

impl[T] Box[T] {
    fn set(&self, v: T) {
        self.val = v
    }
}

fn main() -> i32 {
    b := Box[i64] { val: 1 }
    b.set(42)
    cold if b.val != 42 => return 1i32
    0i32
}
"""
    r_pos, _ = zc_check(session, src_pos, strict=True, diag="json")
    assert_no_python_traceback(r_pos, context="F13 positive control Box[i64].set(42)")
    if r_pos.rc != 0:
        raise E2EFailure(
            f"F13 positive control `Box[i64].set(42)` failed (rc={r_pos.rc}):\n{r_pos.stderr[:800]}"
        )

    # 2. Wrong target arity on generic impl: `impl[T, U] Box[T, U]`
    src_target_arity = """\
struct Box[T] {
    val: T
}

impl[T, U] Box[T, U] {
    fn get(self) -> T {
        self.val
    }
}

fn main() -> i32 {
    0i32
}
"""
    r1a, p1a = zc_check(session, src_target_arity, strict=True, diag="json")
    assert_any_diag_code(
        r1a,
        p1a,
        ("E2001", "E2004"),
        expected_exits=(3,),
        context="F13 wrong target arity impl[T, U] Box[T, U]",
    )

    # 3. Unconstrained impl type param `U` invoked via `b.get()` on `impl[T, U] Box[T]`
    src_unconstrained = """\
struct Box[T] {
    val: T
}

impl[T, U] Box[T] {
    fn get(self) -> T {
        self.val
    }
}

fn main() -> i32 {
    b := Box[i64] { val: 1 }
    _ := b.get()
    0i32
}
"""
    r1b, p1b = zc_check(session, src_unconstrained, strict=True, diag="json")
    assert_any_diag_code(
        r1b,
        p1b,
        ("E2001", "E2004"),
        expected_exits=(3,),
        context="F13 unconstrained type param U in impl[T, U] Box[T] invoked via b.get()",
    )

    # 4. Method argument type mismatch: `b.set(true)` on `Box[i64]`
    src_call_mismatch = """\
struct Box[T] {
    val: T
}

impl[T] Box[T] {
    fn set(&self, v: T) {
        self.val = v
    }
}

fn main() -> i32 {
    b := Box[i64] { val: 1 }
    b.set(true)
    0i32
}
"""
    r2, p2 = zc_check(session, src_call_mismatch, strict=True, diag="json")
    diags2 = assert_diag_code(
        r2,
        p2,
        "E2001",
        expected_exit=3,
        context="F13 Box[i64].set(true) type mismatch",
    )
    msgs2 = " ".join(str(d.get("message", "")).lower() for d in diags2)
    if "no method" in msgs2:
        raise E2EFailure(
            f"F13 `Box[i64].set(true)` failed with missing-method error instead of argument type mismatch:\n{r2.stderr[:800]}"
        )
```
- **Live `/tmp` probe evidence** (all 4 checks verified + `zc fmt --check` `rc=0`):
  - `src_pos`: `rc=0`
  - `src_target_arity`: `rc=3`, `json_exit=3`, `E2001`: ``generic struct `Box` expects 1 generic argument(s), found 2``
  - `src_unconstrained`: `rc=3`, `json_exit=3`, `E2001`: ``cannot infer type parameter `U` for `Box::get`...`` *(do NOT assert exact `Box::get::<...>` text because F22 will canonicalize it)*
  - `src_call_mismatch`: `rc=3`, `json_exit=3`, `E2001`: ``conflicting inferred types for generic parameter `T`: `i64` vs `bool` `` (contains no `"no method"`).

---

### 3.6 `T2_A3_01` (`tier2_soundness_safety.py:300`) — Tighten Single-Line Non-Brace Regex
- **Current (`L300`)**: `if re.search(r"\bstatic\b[^;]*(?:8192|zv_tmp\b)", c_code):`
- **Exact drop-in fix (`L300`)**:
```python
    if re.search(r"\bstatic\b[^\n;{]*(?:8192|zv_tmp\b)", c_code):
```
- **Live `/tmp` probe evidence**:
  - On M2's fixed emitted C (`_Alignas(32) Zc_ARR_P_u8_8192 zv_tmp;` inside `static ZC_RT_UNUSED void zc_par_for_fn_1(...) { ... }`): returns `None` (no multiline cross-brace false match).
  - On pre-fix `static _Alignas(128) Zc_ARR_P_u8_8192 zv_tmp;`: matches cleanly.

---

### 3.7 `T2_A3_04` (`tier2_soundness_safety.py:366-389`) — Enforce `E3011`/`E5601` + Closure/Env Message
- **Current defect (`L381-389`)**: Only checks `res.rc != 0` and non-empty `diagnostics`, allowing any syntax/type error to false-pass.
- **Probe-verified drop-in replacement (`L381-389`)**:
```python
    res, parsed = zc_check(session, src, strict=True, diag="json")
    diags = assert_any_diag_code(
        res,
        parsed,
        ("E3011", "E5601"),
        expected_exits=(4, 6),
        context="F06 oversized closure env compile-time check",
    )
    msgs = " ".join(str(d.get("message", "")).lower() for d in diags)
    if not ("closure" in msgs and any(k in msgs for k in ("env", "capacity", "size", "limit", "budget"))):
        raise E2EFailure(
            f"F06 diagnostic did not describe oversized closure environment:\n{res.stderr[:800]}"
        )
```
- **Live `/tmp` probe evidence**: `rc=4`, `json_exit=4`, `E3011`: `'closure environment size (4096 B) exceeds maximum inline closure capacity (512 B)'`.

---

### 3.8 `T2_A3_06` (`tier2_soundness_safety.py:427-479`, title at `L1055`) — Single UBSan Compile (`timeout=120.0`), Mode 4 Signed Overflow, `arg_copy` Guard & Crash-Signal Rejection
- **Current defects**:
  1. Compiles identical `.zc` source 3 separate times under `--sanitize=ubasan` (~51s wasted, hit `60s` timeout under load).
  2. Omits `PROJECT.md` F09 runtime signed integer overflow (`INT64_MAX + 1`).
  3. Discards `arg_copy` `Result` (`_ := arg_copy(...)`); if `arg_copy` fails, `abuf[0] - '0'` underflows and falls through to mode 3.
  4. Only rejects `rc in (-8, 136)` (misses `SIGILL` `-4`/`132`, `SIGSEGV` `-11`/`139`, and arg-guard sentinel `99`).
- **Important live runtime observation**: M2's F09 runtime helpers call `zc_rt_trap(...)` -> `abort()`, exiting with **`rc=-6`** (`SIGABRT`, shell `134`) and `stderr='zclang runtime trap: ...\n'` with **zero** UBSan/ASan errors! So `-6`/`134` MUST be allowed as clean defined runtime trapping, while `-8`/`136` (`SIGFPE`), `-4`/`132` (`SIGILL`), `-11`/`139` (`SIGSEGV`), `99` (`arg_copy` dispatch failure), and any unexpected non-`SIGABRT` crash signal MUST be rejected.
- **Probe-verified drop-in replacement (`L427-479`)**:
```python
def _t2_a3_06_runtime_arith_ub_defined_under_ubasan(session: E2ESession) -> None:
    # Drive dynamic values from argc (`args_count()`) so GCC cannot constant-fold away the ops.
    src = """\
import "std/env"

fn run_case(mode: i32) -> i64 {
    if mode == 1i32 {
        z := i64(args_count() - 2i32)
        return 100 / z
    }
    if mode == 2i32 {
        mn := -9223372036854775807 - 1
        d := i64(args_count() - 3i32)
        return mn / d
    }
    if mode == 3i32 {
        sh := i64(args_count() + 62i32)
        return 1 << sh
    }
    mx := 9223372036854775807
    delta := i64(args_count() - 1i32)
    mx + delta
}

fn main() -> i32 {
    abuf := [0u8; 8]
    n := switch arg_copy(1i32, abuf[0..8]) {
        Ok(k) => k
        Err(_) => return 99i32
    }
    cold if n < 1u32 or abuf[0] < '1' or abuf[0] > '4' => return 99i32
    mode := i32(abuf[0] - '0')
    v := run_case(mode)
    if v == 123456789 {
        return 9i32
    }
    0i32
}
"""
    with session.tempdir() as td:
        td_path = Path(td)
        src_path = td_path / "main.zc"
        out_exe = td_path / "prog"
        src_path.write_text(src, encoding="utf-8")
        compile_res = zc_cli(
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
        assert_no_python_traceback(compile_res, context="F09 runtime UB compile under --sanitize=ubasan")
        if compile_res.rc != 0 or not out_exe.exists():
            raise E2EFailure(
                f"F09 runtime UB probe failed to compile under --sanitize=ubasan (rc={compile_res.rc}):\n"
                f"{compile_res.stderr[:800]}"
            )

        modes = (
            ("1", "x / 0"),
            ("2", "INT64_MIN / -1"),
            ("3", "1i64 << 64"),
            ("4", "INT64_MAX + 1 (signed overflow)"),
        )
        for mode_arg, label in modes:
            run_res = run_cmd(
                [str(out_exe), mode_arg],
                cwd=td_path,
                env=session.make_env(),
                timeout=30.0,
            )
            err = run_res.stderr
            if "runtime error:" in err or "UndefinedBehaviorSanitizer" in err or "AddressSanitizer" in err:
                raise E2EFailure(
                    f"F09 runtime `{label}` triggered UBSan/ASan C undefined behavior!\nSTDERR:\n{err[:1000]}"
                )
            if run_res.rc == 99:
                raise E2EFailure(
                    f"F09 runtime `{label}` hit arg_copy/mode dispatch guard failure (rc=99)!\nSTDERR:\n{err[:600]}"
                )
            if run_res.rc in (-8, 136, -4, 132, -11, 139):
                raise E2EFailure(
                    f"F09 runtime `{label}` crashed with hardware signal (rc={run_res.rc}) instead of safe defined runtime helper!"
                )
            if (run_res.rc < 0 and run_res.rc != -6) or (run_res.rc > 128 and run_res.rc != 134):
                raise E2EFailure(
                    f"F09 runtime `{label}` terminated with unexpected signal (rc={run_res.rc}):\n{err[:600]}"
                )
```
*(Also update `TestCase.title` at `tier2_soundness_safety.py:1055` to `"Runtime x/0, INT64_MIN/-1, 1i64<<64, and INT64_MAX+1 produce zero UBSan/crash signals under --sanitize=ubasan"`.)*
- **Live `/tmp` probe evidence**:
  - `zc fmt --check`: `rc=0`
  - Single UBSan+ASan compile: `rc=0` in `16.93s`
  - Mode `"1"` (`x / 0`): `rc=-6`, `err='zclang runtime trap: integer division by zero (0, 0)\n'`
  - Mode `"2"` (`INT64_MIN / -1`): `rc=-6`, `err='zclang runtime trap: signed division overflow (0, 0)\n'`
  - Mode `"3"` (`1i64 << 64`): `rc=-6`, `err='zclang runtime trap: shift count out of bounds (64, 64)\n'`
  - Mode `"4"` (`INT64_MAX + 1`): `rc=-6`, `err='zclang runtime trap: signed integer overflow (0, 0)\n'`
  - Zero UBSan/ASan messages across all 4 modes!

---

### 3.9 `T2_A3_08` (`tier2_soundness_safety.py:489-505`) — Enforce `E5601`/`E5602`/`E2010` + Static/Size/Limit/Budget Message
- **Current defect (`L497-505`)**: Only checks `res.rc != 0` and non-empty `diagnostics`, allowing any syntax/type error to false-pass.
- **Probe-verified drop-in replacement (`L497-505`)**:
```python
    res, parsed = zc_check(session, src, strict=True, diag="json")
    diags = assert_any_diag_code(
        res,
        parsed,
        ("E5601", "E5602", "E2010"),
        expected_exits=(3, 6),
        context="F14 10 TB static array compile-time check",
    )
    msgs = " ".join(str(d.get("message", "")).lower() for d in diags)
    if not any(k in msgs for k in ("static", "size", "limit", "budget")):
        raise E2EFailure(
            f"F14 diagnostic did not describe static size/limit/budget overflow:\n{res.stderr[:800]}"
        )
```
- **Live `/tmp` probe evidence**: `rc=6`, `json_exit=6`, `E5601`: ``fixed array `[u8; 9999999999999]` requires 9999999999999 B (9.09 TiB), exceeding the maximum static object size of 268435456 B (256 MiB)`` (matches `"static"` and `"size"` cleanly!).

---

### 3.10 Sanity Check on Remaining `tier1_core_lang.py` & `tier2_soundness_safety.py` Tests
- `T2_A6_06` (`tier2_soundness_safety.py:895-948`): Confirmed `wrap_malloc=True, measure_rss=True` is safe here because `T2_A6_06` imports ONLY `std/vmem` (zero stdio / zero `printf`), so `setvbuf` cannot mask any `SwissMap` `mmap` RSS leak.
- All other tests in `tier1_core_lang.py` and `tier2_soundness_safety.py` already use strict canonical ZC syntax, explicit diagnostic codes, and verified positive/negative controls.

---

## 4. Worker Checklist (For This Slice)

1. `tests/e2e_suite/harness.py`:
   - [ ] Add `import signal` and `import textwrap` (`L16-30`).
   - [ ] Replace `run_cmd` (`L253-284`) with `Popen(..., start_new_session=True)` + `os.killpg` timeout kill & reap.
   - [ ] Add `_WAIT4_TRAILER_RE` (`\Z`-anchored) and update `measure_peak_rss_kib` (`L406-418`).
   - [ ] Bump `zc_compile_and_run` compile timeout to `max(timeout, 120.0)` when `sanitize != "none"` (`L461`).
   - [ ] Update `_strip_zc_comments_and_strings` (`preserve_extern_c=True`), `_TOP_LEVEL_DECL_RE`, and `extract_zc_code_blocks` (indented fences + `textwrap.dedent`) (`L552-704`).
   - [ ] Wrap `int(...)` and `json.loads(...)` in `_lsp_parse_frames` to raise `E2EFailure` and use `start_new_session` + `os.killpg` in `lsp_session_exchange` (`L744-795`).
   - [ ] Cross-check `parsed.get("exit_code") in allowed_exits` in `assert_any_diag_code` (`L870-905`).
2. `tests/e2e_suite/tier1_core_lang.py`:
   - [ ] Replace `_t1_a3_04_closure_ref_capture_and_keyword_locals` (`L467-489`) with the snapshot-by-value `eval_captured(ctr: &Counter, bias: &i64)` implementation (general + affine closures + `default`/`register`).
3. `tests/e2e_suite/tier2_soundness_safety.py`:
   - [ ] Add `zc_cli` to `.harness` imports (`L14-27`).
   - [ ] Fix `T2_A1_02` (`L69`: `_ := b`).
   - [ ] Fix `T2_A1_03` (`L105-107`: forbid `(?:\.|->)\s*(?:default|register)\b` + `zc_compile_and_run`).
   - [ ] Fix `T2_A1_04` (`L118-124`: `("E2001", "E2010")`, `expected_exits=(3,)`).
   - [ ] Fix `T2_A1_05` (`L143-187`: positive control `b.set(42)`, wrong target arity `Box[T, U]`, unconstrained `b.get()`, `"no method"` guard on `b.set(true)`).
   - [ ] Fix `T2_A3_01` (`L300`: `[^\n;{]*`).
   - [ ] Fix `T2_A3_04` (`L381-389`: `E3011`/`E5601`, exits `(4, 6)`, closure/env message check).
   - [ ] Fix `T2_A3_06` (`L427-479` & `L1055`: single UBSan compile `timeout=120.0`, mode 4 `INT64_MAX + 1`, `arg_copy` `Result` + `'1'..'4'` guard -> `99i32`, reject `99` and crash signals while allowing `-6`/`134` `zc_rt_trap`).
   - [ ] Fix `T2_A3_08` (`L497-505`: `E5601`/`E5602`/`E2010`, exits `(3, 6)`, static/size/limit/budget message check).
