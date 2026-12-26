"""Opaque-box E2E test harness for the ZC language & toolchain.

Design invariants:
- Python 3 standard library ONLY (zero `zclang` imports, zero third-party deps).
- Every test compiles/runs inside a fresh `tempfile.TemporaryDirectory(prefix="zc_e2e_")`.
- Every subprocess inherits `PYTHONDONTWRITEBYTECODE=1` and `ZC_RT_CACHE_DIR=<session>/rt_cache`
  so zero bytes are written inside the repository working tree.
- Per-child Peak-RAM measurement uses a lazily compiled C `posix_spawn` + `wait4`
  probe (avoiding Linux Python `fork()` `~11.5 MiB` `ru_maxrss` inheritance floor).
- Uncaught non-assertion exceptions are tagged `INTERNAL_HARNESS_ERROR` so test bugs
  are never masked as product failures.
"""

from __future__ import annotations

import atexit
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import traceback
from typing import Callable, Iterable, Mapping, Sequence

from . import REPO_ROOT, ZC_BIN


class E2EFailure(AssertionError):
    """Explicit test-assertion failure (distinct from unexpected harness crashes)."""


@dataclass(frozen=True)
class TestCase:
    id: str
    tier: int
    area: str
    features: tuple[str, ...]
    title: str
    fn: Callable[["E2ESession"], None]


@dataclass
class TestResult:
    case: TestCase
    passed: bool
    duration_s: float
    detail: str = ""
    error_kind: str = ""  # "", "ASSERTION", or "INTERNAL_HARNESS_ERROR"


@dataclass(frozen=True)
class CmdResult:
    rc: int
    stdout: str
    stderr: str
    cmd: tuple[str, ...]
    duration_s: float


@dataclass(frozen=True)
class CompileRunResult:
    compile_res: CmdResult
    run_res: CmdResult | None
    diag: dict | None
    rss_kib: int | None = None
    rss_samples: tuple[int, ...] = ()


@dataclass(frozen=True)
class CodeBlock:
    index: int
    start_line: int
    info_tag: str
    code: str
    kind: str  # "STANDALONE" or "FRAGMENT"
    fragment_reason: str = ""


_WAIT4_PROBE_C = r"""#define _GNU_SOURCE
#include <spawn.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>

extern char **environ;

int main(int argc, char **argv) {
    if (argc < 2) {
        return 2;
    }
    pid_t pid = 0;
    if (posix_spawn(&pid, argv[1], NULL, NULL, &argv[1], environ) != 0) {
        return 127;
    }
    int status = 0;
    struct rusage ru;
    if (wait4(pid, &status, 0, &ru) < 0) {
        return 126;
    }
    int ec = WIFEXITED(status)
                 ? WEXITSTATUS(status)
                 : (WIFSIGNALED(status) ? 128 + WTERMSIG(status) : 1);
    fprintf(stderr, "\n__ZC_WAIT4_RC=%d\n__ZC_WAIT4_MAXRSS_KIB=%ld\n", ec, ru.ru_maxrss);
    return 0;
}
"""

_WRAP_TRAP_C = r"""#include <stdio.h>
#include <stdlib.h>

__attribute__((constructor))
static void zc_e2e_unbuf_stdio(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    setvbuf(stderr, NULL, _IONBF, 0);
}

void *__wrap_malloc(size_t n) {
    (void)n;
    abort();
}

void *__wrap_calloc(size_t nm, size_t sz) {
    (void)nm;
    (void)sz;
    abort();
}

void *__wrap_realloc(void *p, size_t n) {
    (void)p;
    (void)n;
    abort();
}

void __wrap_free(void *p) {
    if (p != NULL) {
        abort();
    }
}
"""


class E2ESession:
    """Session-scoped isolated temp root for runtime object cache & C probes."""

    def __init__(self) -> None:
        self._root: Path | None = None
        self.rt_cache: Path | None = None
        self.bin_dir: Path | None = None
        self._wait4_probe: Path | None = None
        self._wrap_trap_c: Path | None = None
        self._baseline_noio_rss_kib: int | None = None
        self._gcc_bin: str | None = shutil.which("gcc")
        self._size_bin: str | None = shutil.which("size")
        self._readelf_bin: str | None = shutil.which("readelf")
        self._nm_bin: str | None = shutil.which("nm")
        self._cleaned: bool = False

    def __enter__(self) -> "E2ESession":
        root = Path(tempfile.mkdtemp(prefix="zc_e2e_session_"))
        self._root = root
        self.rt_cache = root / "rt_cache"
        self.bin_dir = root / "bin"
        self.rt_cache.mkdir(parents=True, exist_ok=True)
        self.bin_dir.mkdir(parents=True, exist_ok=True)
        atexit.register(self._cleanup)
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        self._cleanup()

    def _cleanup(self) -> None:
        if self._cleaned:
            return
        self._cleaned = True
        if self._root is not None and self._root.exists():
            shutil.rmtree(self._root, ignore_errors=True)

    @property
    def root(self) -> Path:
        if self._root is None:
            raise RuntimeError("E2ESession must be entered with `with E2ESession() as session:`")
        return self._root

    def make_env(self, env_extra: Mapping[str, str] | None = None) -> dict[str, str]:
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["ZC_RT_CACHE_DIR"] = str(self.rt_cache)
        env.setdefault("LC_ALL", "C")
        if env_extra:
            for k, v in env_extra.items():
                if v is None:
                    env.pop(k, None)
                else:
                    env[k] = v
        return env

    def tempdir(self, prefix: str = "zc_e2e_") -> tempfile.TemporaryDirectory[str]:
        return tempfile.TemporaryDirectory(prefix=prefix)

    def ensure_wrap_trap_c(self) -> Path:
        if self._wrap_trap_c is None:
            path = self.root / "wrap_trap.c"
            path.write_text(_WRAP_TRAP_C, encoding="utf-8")
            self._wrap_trap_c = path
        return self._wrap_trap_c

    def ensure_wait4_probe(self) -> Path:
        if self._wait4_probe is not None and self._wait4_probe.exists():
            return self._wait4_probe
        if not self._gcc_bin:
            raise E2EFailure("Host `gcc` not found; cannot compile C wait4 RSS probe")
        src = self.root / "_zc_wait4_probe.c"
        exe = self.bin_dir / "_zc_wait4_probe"  # type: ignore[operator]
        src.write_text(_WAIT4_PROBE_C, encoding="utf-8")
        res = run_cmd(
            [self._gcc_bin, "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)],
            cwd=self.root,
            env=self.make_env(),
            timeout=30,
        )
        if res.rc != 0:
            raise E2EFailure(
                f"Failed to compile C wait4 RSS probe (rc={res.rc}):\n{res.stderr}"
            )
        self._wait4_probe = exe
        return exe

    def get_baseline_noio_rss_kib(self) -> int:
        """Lazily compile & measure minimal pure-ZC binary (`fn main() -> i32 { 0i32 }`)."""
        if self._baseline_noio_rss_kib is not None:
            return self._baseline_noio_rss_kib
        cr = zc_compile_and_run(
            self,
            "fn main() -> i32 {\n    0i32\n}\n",
            opt="O3",
            strict=True,
            measure_rss=True,
            rss_runs=3,
        )
        assert_run_ok(cr, expected_rc=0, context="baseline zc_noio RSS reference")
        if cr.rss_kib is None or cr.rss_kib <= 0:
            raise E2EFailure(f"Invalid baseline zc_noio RSS measurement: {cr.rss_kib}")
        self._baseline_noio_rss_kib = cr.rss_kib
        return cr.rss_kib


def run_cmd(
    cmd: Sequence[str],
    *,
    cwd: Path | str,
    stdin_bytes: bytes | None = None,
    env: Mapping[str, str] | None = None,
    timeout: float = 60.0,
) -> CmdResult:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            list(cmd),
            cwd=str(cwd),
            input=stdin_bytes,
            capture_output=True,
            env=dict(env) if env is not None else None,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        dt = time.monotonic() - t0
        raise E2EFailure(
            f"Command timed out after {timeout:.1f}s (elapsed {dt:.2f}s): {' '.join(cmd)}"
        ) from exc
    dt = time.monotonic() - t0
    return CmdResult(
        rc=proc.returncode,
        stdout=proc.stdout.decode("utf-8", errors="replace"),
        stderr=proc.stderr.decode("utf-8", errors="replace"),
        cmd=tuple(cmd),
        duration_s=dt,
    )


def zc_cli(
    session: E2ESession,
    args: Sequence[str],
    *,
    cwd: Path | str,
    stdin_bytes: bytes | None = None,
    env_extra: Mapping[str, str] | None = None,
    timeout: float = 60.0,
) -> CmdResult:
    return run_cmd(
        [str(ZC_BIN), *args],
        cwd=cwd,
        stdin_bytes=stdin_bytes,
        env=session.make_env(env_extra),
        timeout=timeout,
    )


def parse_diag_json(text: str) -> dict | None:
    stripped = text.strip()
    if not stripped:
        return None
    try:
        obj = json.loads(stripped)
        return obj if isinstance(obj, dict) else None
    except json.JSONDecodeError:
        return None


def _write_files(root: Path, filename: str, src: str, extra_files: Mapping[str, str] | None) -> Path:
    main_path = root / filename
    main_path.parent.mkdir(parents=True, exist_ok=True)
    main_path.write_text(src, encoding="utf-8")
    if extra_files:
        for rel, content in extra_files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(content, encoding="utf-8")
    return main_path


def zc_check(
    session: E2ESession,
    src: str,
    *,
    filename: str = "main.zc",
    strict: bool = True,
    diag: str = "json",
    extra_args: Sequence[str] = (),
    extra_files: Mapping[str, str] | None = None,
    timeout: float = 60.0,
) -> tuple[CmdResult, dict | None]:
    with session.tempdir() as td:
        td_path = Path(td)
        _write_files(td_path, filename, src, extra_files)
        args: list[str] = [filename, "--check-only"]
        if strict:
            args.append("--strict-syntax")
        if diag:
            args.extend(["--diag", diag])
        args.extend(extra_args)
        res = zc_cli(session, args, cwd=td_path, timeout=timeout)
        parsed = parse_diag_json(res.stderr) if diag in ("json", "ai", "sarif") else None
        return res, parsed


def zc_emit_c(
    session: E2ESession,
    src: str,
    *,
    filename: str = "main.zc",
    strict: bool = True,
    extra_args: Sequence[str] = (),
    extra_files: Mapping[str, str] | None = None,
    timeout: float = 60.0,
) -> tuple[CmdResult, str]:
    with session.tempdir() as td:
        td_path = Path(td)
        _write_files(td_path, filename, src, extra_files)
        out_c = td_path / "out.c"
        args: list[str] = [filename, "--emit-c", str(out_c), "--diag", "json"]
        if strict:
            args.append("--strict-syntax")
        args.extend(extra_args)
        res = zc_cli(session, args, cwd=td_path, timeout=timeout)
        c_text = out_c.read_text(encoding="utf-8", errors="replace") if out_c.exists() else ""
        return res, c_text


def measure_peak_rss_kib(
    session: E2ESession,
    exe_path: Path,
    args: Sequence[str] = (),
    *,
    cwd: Path | str,
    stdin_bytes: bytes | None = None,
    env_extra: Mapping[str, str] | None = None,
    runs: int = 3,
    timeout: float = 30.0,
) -> tuple[int, int, list[int], str, str]:
    """Measure per-child Linux `ru_maxrss` (KiB) via C `posix_spawn` + `wait4`."""
    probe = session.ensure_wait4_probe()
    samples: list[int] = []
    last_rc = -1
    last_stdout = ""
    last_stderr = ""
    env = session.make_env(env_extra)
    for _ in range(max(1, runs)):
        res = run_cmd(
            [str(probe), str(exe_path), *args],
            cwd=cwd,
            stdin_bytes=stdin_bytes,
            env=env,
            timeout=timeout,
        )
        if res.rc != 0:
            raise E2EFailure(
                f"wait4 RSS probe failed (probe rc={res.rc}) for {exe_path}: {res.stderr}"
            )
        m_rc = re.search(r"__ZC_WAIT4_RC=(-?\d+)", res.stderr)
        m_rss = re.search(r"__ZC_WAIT4_MAXRSS_KIB=(\d+)", res.stderr)
        if not m_rc or not m_rss:
            raise E2EFailure(f"Malformed wait4 probe trailer:\n{res.stderr}")
        last_rc = int(m_rc.group(1))
        samples.append(int(m_rss.group(1)))
        last_stdout = res.stdout
        cleaned = re.sub(
            r"\n?__ZC_WAIT4_RC=-?\d+\n__ZC_WAIT4_MAXRSS_KIB=\d+\n?$",
            "",
            res.stderr,
        )
        last_stderr = cleaned
    median_kib = int(statistics.median(samples))
    return last_rc, median_kib, samples, last_stdout, last_stderr


def zc_compile_and_run(
    session: E2ESession,
    src: str,
    *,
    filename: str = "main.zc",
    strict: bool = True,
    sanitize: str = "none",
    opt: str = "O2",
    extra_inputs: Sequence[str | Path] = (),
    extra_args: Sequence[str] = (),
    run_args: Sequence[str] = (),
    stdin_bytes: bytes | None = None,
    env_extra: Mapping[str, str] | None = None,
    extra_files: Mapping[str, str] | None = None,
    wrap_malloc: bool = False,
    measure_rss: bool = False,
    rss_runs: int = 3,
    timeout: float = 60.0,
    run_timeout: float = 30.0,
) -> CompileRunResult:
    with session.tempdir() as td:
        td_path = Path(td)
        _write_files(td_path, filename, src, extra_files)
        out_exe = td_path / "prog"
        # `./bin/zc` uses argparse `inputs [inputs ...]`, so all positional source/object
        # inputs MUST be grouped contiguously before optional flags.
        inputs: list[str] = [filename, *(str(p) for p in extra_inputs)]
        if wrap_malloc:
            inputs.append(str(session.ensure_wrap_trap_c()))
        args: list[str] = [*inputs, "-o", str(out_exe), "--opt", opt, "--diag", "json"]
        if strict:
            args.append("--strict-syntax")
        if sanitize and sanitize != "none":
            args.extend(["--sanitize", sanitize])
        if wrap_malloc:
            args.append("--cflag=-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free")
        args.extend(extra_args)

        compile_res = zc_cli(session, args, cwd=td_path, env_extra=env_extra, timeout=timeout)
        diag = parse_diag_json(compile_res.stderr)
        if compile_res.rc != 0:
            return CompileRunResult(compile_res=compile_res, run_res=None, diag=diag)

        if measure_rss:
            rc, med_kib, samples, out_s, err_s = measure_peak_rss_kib(
                session,
                out_exe,
                run_args,
                cwd=td_path,
                stdin_bytes=stdin_bytes,
                env_extra=env_extra,
                runs=rss_runs,
                timeout=run_timeout,
            )
            run_res = CmdResult(
                rc=rc,
                stdout=out_s,
                stderr=err_s,
                cmd=(str(out_exe), *run_args),
                duration_s=0.0,
            )
            return CompileRunResult(
                compile_res=compile_res,
                run_res=run_res,
                diag=diag,
                rss_kib=med_kib,
                rss_samples=tuple(samples),
            )

        run_res = run_cmd(
            [str(out_exe), *run_args],
            cwd=td_path,
            stdin_bytes=stdin_bytes,
            env=session.make_env(env_extra),
            timeout=run_timeout,
        )
        return CompileRunResult(compile_res=compile_res, run_res=run_res, diag=diag)


def readelf_bss_bytes(path: Path) -> int:
    """Sum NOBITS `.bss` / `.bss.*` section sizes via `readelf -SW`."""
    readelf_bin = shutil.which("readelf")
    if not readelf_bin:
        raise E2EFailure("Host `readelf` not found")
    res = run_cmd([readelf_bin, "-SW", str(path)], cwd=path.parent, timeout=30)
    if res.rc != 0:
        raise E2EFailure(f"`readelf -SW {path}` failed (rc={res.rc}): {res.stderr}")
    total = 0
    # Typical line: "  [26] .bss.foo          NOBITS          0000... 000... 001000 ..."
    sec_re = re.compile(
        r"^\s*\[\s*\d+\]\s+(\S+)\s+NOBITS\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+([0-9a-fA-F]+)\b"
    )
    for line in res.stdout.splitlines():
        m = sec_re.match(line)
        if not m:
            continue
        name, hex_sz = m.group(1), m.group(2)
        if name == ".bss" or name.startswith(".bss."):
            total += int(hex_sz, 16)
    return total


def measure_elf_bss_bytes(path: Path) -> int:
    """Primary `.bss` inspector using `size -B` (handles exe/.o/.so/.a) + `readelf` cross-check."""
    size_bin = shutil.which("size")
    if not size_bin:
        return readelf_bss_bytes(path)
    res = run_cmd([size_bin, "-B", str(path)], cwd=path.parent, timeout=30)
    if res.rc != 0:
        raise E2EFailure(f"`size -B {path}` failed (rc={res.rc}): {res.stderr}")
    total = 0
    rows = 0
    for line in res.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 4 and parts[0].isdigit() and parts[1].isdigit() and parts[2].isdigit():
            total += int(parts[2])
            rows += 1
    if rows == 0:
        raise E2EFailure(f"`size -B {path}` returned no numeric rows:\n{res.stdout}")
    # Cross-check with readelf -SW so -fdata-sections `.bss.*` are verified cleanly.
    if shutil.which("readelf"):
        re_bss = readelf_bss_bytes(path)
        if re_bss > total + 4096:
            raise E2EFailure(
                f"ELF .bss mismatch for {path}: size -B={total} vs readelf -SW={re_bss}"
            )
    return total


def _strip_zc_comments_and_strings(code: str) -> str:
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


_FRAGMENT_INFO_TAGS = {
    "fragment",
    "pseudo",
    "syntax",
    "ignore",
    "bad",
    "invalid",
    "error",
    "no_run",
    "nocheck",
    "legacy",
}

_HYGIENE_EXEMPT_TAGS = {"bad", "invalid", "error", "legacy"}

_TOP_LEVEL_ITEM_RE = re.compile(
    r"^(?:pub\s+)?(?:"
    r"import\b|cimport\b|csource\b|link\b|"
    r"fn\b|"
    r"(?:(?:soa|packed|extern|linear)\s+)?struct\b|"
    r"enum\b|flags\b|opaque\b|contract\b|"
    r"table\b|incremental\s+view\b|phase\b|"
    r"impl\b|type\b|"
    r'extern\s+"C"'
    r")"
)

_TOP_LEVEL_DECL_RE = re.compile(
    r"(?m)^(?:pub\s+)?(?:fn|struct|soa\s+struct|packed\s+struct|extern\s+struct|"
    r"linear\s+struct|enum|flags|contract|table|impl|type)\b"
)


def _has_fragment_ellipsis(stripped_code: str) -> bool:
    """Detect doc placeholder `...` while allowing `extern "C"` variadic `...)`."""
    # Never confuse `..` or `..=` with `...`
    if not re.search(r"(?<!\.)\.\.\.(?!\.)", stripped_code):
        return False
    # Explicit placeholder forms anywhere: `{ ... }`, `=> ...`, standalone `...` line
    if re.search(r"\{\s*\.\.\.\s*\}", stripped_code):
        return True
    if re.search(r"=>\s*\.\.\.", stripped_code):
        return True
    if re.search(r"(?m)^\s*\.\.\.\s*$", stripped_code):
        return True
    # Remove valid `extern "C" { ... fn name(..., ...) ... }` variadic param ellipses
    # If any `...` remains outside `extern "C"` blocks, classify as fragment.
    without_extern_c = re.sub(
        r'extern\s+"C"\s*\{[^}]*\}',
        "",
        stripped_code,
        flags=re.S,
    )
    if re.search(r"(?<!\.)\.\.\.(?!\.)", without_extern_c):
        return True
    return False


def extract_zc_code_blocks(md_text: str) -> list[CodeBlock]:
    """Extract & deterministically classify fenced ```zc blocks as STANDALONE vs FRAGMENT."""
    blocks: list[CodeBlock] = []
    pattern = re.compile(r"^```zc([^\n]*)\n(.*?)^```", flags=re.M | re.S)
    for idx, match in enumerate(pattern.finditer(md_text)):
        start_line = md_text[: match.start()].count("\n") + 1
        info_tag = match.group(1).strip()
        code = match.group(2)
        tag_words = set(re.findall(r"[a-zA-Z0-9_]+", info_tag.lower()))

        reason = ""
        if tag_words & _FRAGMENT_INFO_TAGS:
            reason = f"info tag `{info_tag}`"
        else:
            stripped = _strip_zc_comments_and_strings(code)
            if _has_fragment_ellipsis(stripped):
                reason = "placeholder ellipsis `...`"
            else:
                first_line = ""
                for raw_ln in stripped.splitlines():
                    ln = raw_ln.strip()
                    if not ln or ln.startswith("#["):
                        continue
                    first_line = ln
                    break
                if not first_line:
                    reason = "empty code block"
                elif _TOP_LEVEL_ITEM_RE.match(first_line):
                    pass
                elif re.match(r"^(?:pub\s+)?const\b", first_line) and _TOP_LEVEL_DECL_RE.search(stripped):
                    pass
                else:
                    reason = f"non-top-level starter `{first_line[:40]}`"

            if not reason:
                for cm in re.finditer(r'\bcimport\s+"([^"]+)"', code):
                    hdr = cm.group(1)
                    if not ((REPO_ROOT / "csrc" / hdr).exists() or (REPO_ROOT / hdr).exists()):
                        reason = f"missing cimport header `{hdr}`"
                        break

        kind = "FRAGMENT" if reason else "STANDALONE"
        blocks.append(
            CodeBlock(
                index=idx,
                start_line=start_line,
                info_tag=info_tag,
                code=code,
                kind=kind,
                fragment_reason=reason,
            )
        )
    return blocks


_LEGACY_AND_PHANTOM_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("legacy `let`", re.compile(r"\blet\b")),
    ("legacy `mut`", re.compile(r"\bmut\b")),
    ("legacy `Slice<`", re.compile(r"\bSlice<")),
    ("legacy `MutSlice<`", re.compile(r"\bMutSlice<")),
    ("legacy `Result<`", re.compile(r"\bResult<")),
    ("legacy `Option<`", re.compile(r"\bOption<")),
    ("legacy `ptr<`", re.compile(r"\bptr<")),
    ("legacy `match`", re.compile(r"\bmatch\b")),
    ("legacy `break`", re.compile(r"\bbreak\b")),
    ("legacy `continue`", re.compile(r"\bcontinue\b")),
    ("legacy `::`", re.compile(r"::")),
    ("phantom `@virtual`", re.compile(r"@virtual\b")),
    ("phantom `bitpacked struct`", re.compile(r"\bbitpacked\s+struct\b")),
    ("phantom `aosoa`", re.compile(r"\baosoa\b")),
    ("phantom `#[fast_math]`", re.compile(r"#\[fast_math\]")),
)


def check_zc_block_hygiene(block: CodeBlock) -> list[str]:
    """Return canonical lexical/phantom hygiene violations for a ```zc block."""
    tag_words = set(re.findall(r"[a-zA-Z0-9_]+", block.info_tag.lower()))
    if tag_words & _HYGIENE_EXEMPT_TAGS:
        return []
    stripped = _strip_zc_comments_and_strings(block.code)
    violations: list[str] = []
    for label, pat in _LEGACY_AND_PHANTOM_PATTERNS:
        if pat.search(stripped):
            violations.append(f"block#{block.index}@L{block.start_line}: {label}")
    return violations


def _lsp_frame(msg: Mapping[str, object]) -> bytes:
    body = json.dumps(msg, separators=(",", ":")).encode("utf-8")
    header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
    return header + body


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
                length = int(line.split(":", 1)[1].strip())
                break
        if length is None:
            break
        body_start = sep + 4
        body_end = body_start + length
        if body_end > n:
            break
        payload = raw[body_start:body_end].decode("utf-8", errors="replace")
        obj = json.loads(payload)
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
    try:
        proc = subprocess.run(
            [str(ZC_BIN), "lsp"],
            cwd=str(cwd),
            input=payload,
            capture_output=True,
            env=session.make_env(),
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        raise E2EFailure(f"`zc lsp` timed out after {timeout:.1f}s") from exc
    parsed = _lsp_parse_frames(proc.stdout)
    stderr_text = proc.stderr.decode("utf-8", errors="replace")
    return proc.returncode, parsed, stderr_text


def assert_no_python_traceback(res: CmdResult, context: str = "") -> None:
    combined = f"{res.stdout}\n{res.stderr}"
    if "Traceback (most recent call last)" in combined or "RecursionError" in combined:
        prefix = f"[{context}] " if context else ""
        raise E2EFailure(
            f"{prefix}Uncaught Python traceback / RecursionError (rc={res.rc}):\n{res.stderr[:1200]}"
        )


def assert_compile_ok(cr: CompileRunResult, context: str = "") -> None:
    assert_no_python_traceback(cr.compile_res, context=context)
    if cr.compile_res.rc != 0:
        prefix = f"[{context}] " if context else ""
        raise E2EFailure(
            f"{prefix}Expected compile success (rc=0), got rc={cr.compile_res.rc}:\n"
            f"STDERR:\n{cr.compile_res.stderr[:1200]}\nSTDOUT:\n{cr.compile_res.stdout[:400]}"
        )


def assert_run_ok(cr: CompileRunResult, *, expected_rc: int = 0, context: str = "") -> None:
    assert_compile_ok(cr, context=context)
    if cr.run_res is None:
        prefix = f"[{context}] " if context else ""
        raise E2EFailure(f"{prefix}Binary did not execute (run_res is None)")
    if cr.run_res.rc != expected_rc:
        prefix = f"[{context}] " if context else ""
        raise E2EFailure(
            f"{prefix}Expected runtime exit {expected_rc}, got rc={cr.run_res.rc}:\n"
            f"STDOUT:\n{cr.run_res.stdout[:800]}\nSTDERR:\n{cr.run_res.stderr[:800]}"
        )


def assert_diag_code(
    res: CmdResult,
    parsed: dict | None,
    expected_code: str,
    *,
    expected_exit: int | None = None,
    context: str = "",
) -> list[dict]:
    """Assert structured JSON diagnostic contains `expected_code` and expected exit code."""
    assert_no_python_traceback(res, context=context)
    prefix = f"[{context}] " if context else ""
    if expected_exit is not None and res.rc != expected_exit:
        raise E2EFailure(
            f"{prefix}Expected exit code {expected_exit} with `{expected_code}`, got rc={res.rc}:\n"
            f"{res.stderr[:1200]}"
        )
    if expected_exit is None and res.rc == 0:
        raise E2EFailure(
            f"{prefix}Expected compilation failure (`{expected_code}`), but got rc=0!\n"
            f"STDERR:\n{res.stderr[:800]}"
        )
    if parsed is None or not isinstance(parsed.get("diagnostics"), list):
        raise E2EFailure(
            f"{prefix}Expected structured JSON diagnostic (`{expected_code}`), got unparseable output (rc={res.rc}):\n"
            f"{res.stderr[:1200]}"
        )
    if expected_exit is not None and parsed.get("exit_code") != expected_exit:
        raise E2EFailure(
            f"{prefix}JSON `exit_code` mismatch: expected {expected_exit}, got {parsed.get('exit_code')}"
        )
    diags = parsed["diagnostics"]
    codes = [d.get("code") for d in diags if isinstance(d, dict)]
    if expected_code not in codes:
        raise E2EFailure(
            f"{prefix}Expected diagnostic code `{expected_code}`, got codes={codes} (rc={res.rc}):\n"
            f"{res.stderr[:1200]}"
        )
    return diags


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
    prefix = f"[{context}] " if context else ""
    if res.rc == 0:
        raise E2EFailure(
            f"{prefix}Expected compile failure in {allowed}, but got rc=0!\n{res.stderr[:800]}"
        )
    if expected_exits is not None:
        allowed_exits = tuple(expected_exits)
        if res.rc not in allowed_exits:
            raise E2EFailure(
                f"{prefix}Expected exit in {allowed_exits} for {allowed}, got rc={res.rc}:\n"
                f"{res.stderr[:1200]}"
            )
    if parsed is None or not isinstance(parsed.get("diagnostics"), list):
        raise E2EFailure(
            f"{prefix}Expected structured JSON diagnostic in {allowed}, got unparseable stderr (rc={res.rc}):\n"
            f"{res.stderr[:1200]}"
        )
    diags = parsed["diagnostics"]
    codes = [d.get("code") for d in diags if isinstance(d, dict)]
    if not any(c in allowed for c in codes):
        raise E2EFailure(
            f"{prefix}Expected one of {allowed}, got codes={codes} (rc={res.rc}):\n"
            f"{res.stderr[:1200]}"
        )
    return diags


def run_test_case(session: E2ESession, case: TestCase) -> TestResult:
    """Execute one TestCase, cleanly separating ASSERTION vs INTERNAL_HARNESS_ERROR."""
    t0 = time.monotonic()
    try:
        case.fn(session)
        return TestResult(
            case=case,
            passed=True,
            duration_s=time.monotonic() - t0,
        )
    except AssertionError as exc:
        return TestResult(
            case=case,
            passed=False,
            duration_s=time.monotonic() - t0,
            detail=str(exc) or exc.__class__.__name__,
            error_kind="ASSERTION",
        )
    except Exception as exc:  # noqa: BLE001
        tb = traceback.format_exc()
        return TestResult(
            case=case,
            passed=False,
            duration_s=time.monotonic() - t0,
            detail=f"INTERNAL_HARNESS_ERROR ({exc.__class__.__name__}: {exc})\n{tb}",
            error_kind="INTERNAL_HARNESS_ERROR",
        )
