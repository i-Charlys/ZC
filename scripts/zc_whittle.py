#!/usr/bin/env python3
"""Failure-Signature-Preserving Delta Debugger (`whittle`-style, pure Python stdlib).

Shrinks large failing files or C parser repros while strictly pinning the exact
failure signature (exit code + normalized diagnostic lines). If a reduced
candidate introduces any diagnostic line absent from the original failure,
restarts `ddmin` comparing every normalized diagnostic line to prevent drift.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Callable, List, Sequence, Set, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

_ZC_ERR_CODE_RE = re.compile(r"\berror\[E\d+\](?::[^\n]*)?")
_LINE_COL_RE = re.compile(r":\d+:\d+")
_LINE_ONLY_RE = re.compile(r":\d+\b")
_GCC_ERR_RE = re.compile(r"\berror:\s*[^\n]+")
_PY_EXC_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_.]*(?:Error|Exception)):\s*(.*)$")


@dataclass(frozen=True)
class WhittleResult:
    """Outcome of signature-preserving delta debugging."""

    original_lines: int
    minimal_lines: int
    runs: int
    restarted_for_drift: bool
    signature: Tuple[str, ...]
    minimal_text: str


def _normalize_diag_line(line: str) -> str:
    s = line.strip()
    s = _LINE_COL_RE.sub(":L:C", s)
    s = _LINE_ONLY_RE.sub(":L", s)
    return s


def _extract_diag_lines(stdout: str, stderr: str) -> Tuple[str, ...]:
    out: List[str] = []
    for raw in (stdout + "\n" + stderr).splitlines():
        s = raw.strip()
        if not s:
            continue
        if (
            "error[" in s
            or "CLiftParseError" in s
            or "error:" in s
            or _PY_EXC_RE.match(s)
        ):
            out.append(_normalize_diag_line(s))
    return tuple(out)


def extract_failure_signature(returncode: int, stdout: str, stderr: str) -> Tuple[str, ...]:
    """Extract normalized failure signature immune to shifting line/column numbers."""
    sigs: List[str] = [f"rc={returncode}"]
    combined = stdout + "\n" + stderr
    for m in _ZC_ERR_CODE_RE.finditer(combined):
        sigs.append(_normalize_diag_line(m.group(0)))
    for raw in combined.splitlines():
        s = raw.strip()
        if "CLiftParseError" in s:
            sigs.append(_normalize_diag_line(s))
            continue
        em = _PY_EXC_RE.match(s)
        if em:
            sigs.append(_normalize_diag_line(f"{em.group(1)}: {em.group(2)}"))
            continue
        gm = _GCC_ERR_RE.search(s)
        if gm:
            sigs.append(_normalize_diag_line(gm.group(0)))
    return tuple(dict.fromkeys(sigs))


def whittle_lines(
    lines: Sequence[str],
    run_oracle: Callable[[str], Tuple[int, str, str]],
    *,
    max_runs: int = 400,
) -> WhittleResult:
    """Run `ddmin` preserving exact failure signature with automatic anti-drift restart."""
    orig_list = list(lines)
    orig_text = "\n".join(orig_list)
    if orig_list and orig_text and not orig_text.endswith("\n"):
        orig_text += "\n"

    orig_rc, orig_out, orig_err = run_oracle(orig_text)
    runs = 1
    orig_sig = extract_failure_signature(orig_rc, orig_out, orig_err)
    orig_diag_lines: Set[str] = set(_extract_diag_lines(orig_out, orig_err))
    if orig_rc == 0:
        return WhittleResult(
            original_lines=len(orig_list),
            minimal_lines=len(orig_list),
            runs=runs,
            restarted_for_drift=False,
            signature=orig_sig,
            minimal_text=orig_text,
        )

    def _ddmin(strict_all_lines: bool) -> Tuple[List[str], bool]:
        nonlocal runs
        cur = list(orig_list)
        saw_drift = False
        granularity = 2
        while len(cur) > 1 and runs < max_runs:
            n = len(cur)
            chunk = max(1, n // granularity)
            reduced = False
            i = 0
            while i < n and runs < max_runs:
                cand_lines = cur[:i] + cur[i + chunk :]
                if not cand_lines:
                    i += chunk
                    continue
                cand_text = "\n".join(cand_lines) + "\n"
                rc, out, err = run_oracle(cand_text)
                runs += 1
                cand_sig = extract_failure_signature(rc, out, err)
                if rc == orig_rc and cand_sig == orig_sig:
                    cand_diags = set(_extract_diag_lines(out, err))
                    if strict_all_lines:
                        if cand_diags == orig_diag_lines:
                            cur = cand_lines
                            reduced = True
                            break
                    else:
                        if cand_diags - orig_diag_lines:
                            saw_drift = True
                        else:
                            cur = cand_lines
                            reduced = True
                            break
                i += chunk
            if reduced:
                granularity = max(2, granularity - 1)
            elif chunk == 1:
                break
            else:
                granularity = min(len(cur), granularity * 2)
        return cur, saw_drift

    best_lines, saw_drift = _ddmin(strict_all_lines=False)
    restarted = False
    # Anti-drift double-check on final candidate
    final_text = "\n".join(best_lines) + ("\n" if best_lines else "")
    if runs < max_runs:
        f_rc, f_out, f_err = run_oracle(final_text)
        runs += 1
        f_diags = set(_extract_diag_lines(f_out, f_err))
        if f_rc != orig_rc or (f_diags - orig_diag_lines) or saw_drift:
            # Restart from scratch comparing every normalized diagnostic line
            restarted = True
            best_lines, _ = _ddmin(strict_all_lines=True)
            final_text = "\n".join(best_lines) + ("\n" if best_lines else "")

    return WhittleResult(
        original_lines=len(orig_list),
        minimal_lines=len(best_lines),
        runs=runs,
        restarted_for_drift=restarted,
        signature=orig_sig,
        minimal_text=final_text,
    )


def whittle_c_parser_repro(source: str, *, max_runs: int = 300) -> WhittleResult:
    """Shrink a C source snippet failing `zclang.c_lift_parser.parse_c_source`."""
    from zclang.c_lift_parser import CLiftParseError, parse_c_source

    def _oracle(text: str) -> Tuple[int, str, str]:
        try:
            parse_c_source(text, filename="repro.c")
            return (0, "", "")
        except CLiftParseError as exc:
            # Preserve exact error class and message kind (strip line/col coordinates)
            msg = str(exc)
            msg = re.sub(r"^repro\.c:\d+:\d+:\s*", "", msg)
            return (1, "", f"CLiftParseError: {msg}\n")
        except Exception as exc:
            return (2, "", f"{type(exc).__name__}: {exc}\n")

    lines = source.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    return whittle_lines(lines, _oracle, max_runs=max_runs)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Signature-preserving delta debugger (whittle-style)")
    sub = parser.add_subparsers(dest="mode", required=True)
    p_file = sub.add_parser("file", help="Shrink a failing file against an external command")
    p_file.add_argument("path", help="Path to failing input file")
    p_file.add_argument("--max-runs", type=int, default=400)
    p_file.add_argument("cmd", nargs=argparse.REMAINDER, help="Command after `--` (`{file}` replaced with temp file)")
    ns = parser.parse_args(argv)

    cmd = list(ns.cmd)
    if cmd and cmd[0] == "--":
        cmd = cmd[1:]
    if not cmd:
        parser.error("missing command after `--`")

    src_path = Path(ns.path)
    lines = src_path.read_text(encoding="utf-8", errors="replace").splitlines()
    suffix = src_path.suffix or ".txt"

    def _cmd_oracle(text: str) -> Tuple[int, str, str]:
        fd, tmp_name = tempfile.mkstemp(prefix="zc_whittle_", suffix=suffix)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(text)
            argv_run = [part.replace("{file}", tmp_name) for part in cmd]
            proc = subprocess.run(argv_run, capture_output=True, text=True)
            return (proc.returncode, proc.stdout, proc.stderr)
        finally:
            if os.path.exists(tmp_name):
                os.unlink(tmp_name)

    res = whittle_lines(lines, _cmd_oracle, max_runs=ns.max_runs)
    sys.stderr.write(
        f"[zc_whittle] {res.original_lines} -> {res.minimal_lines} lines "
        f"({res.runs} runs, restarted_for_drift={res.restarted_for_drift})\n"
    )
    sys.stdout.write(res.minimal_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
