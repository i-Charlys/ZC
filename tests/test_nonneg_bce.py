#!/usr/bin/env python3
"""Bounds checks go away for counters that cannot be negative, and only for those."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]

HEAD = """
fn op(x: i64) -> i64 { x }
fn neg(r: &i64) { r = -5 }
"""
MAIN = "fn main() -> i32 {{ a: u32[8] := [..7u32]; s := a[0..8]; i32(fetch(s{args})) - {want} }}\n"

# name -> (body of `fetch` after the slice parameter, argument of the call)
# Each one indexes with a negative number at run time, so the check must stay.
MUST_TRAP = {
    "unchecked_param": ("pos: i64) -> u32 { i := pos; if i >= s.len { return 0u32 }; s[i] }", "-5"),
    "guard_on_wrong_side": (
        "pos: i64) -> u32 { if pos > 100 { return 0u32 }; i := pos; if i >= s.len { return 0u32 }; s[i] }",
        "-5",
    ),
    "guard_with_and": (
        "pos: i64) -> u32 { if pos < 0 && pos > -100 { return 0u32 }; i := pos; if i >= s.len { return 0u32 }; s[i] }",
        "-500",
    ),
    "use_inside_guard": ("pos: i64) -> u32 { if pos < 0 { j := pos; if j < s.len { return s[j] }; return 0u32 }; s[0] }", "-5"),
    "param_reassigned": (
        "mut pos: i64) -> u32 { if pos < 0 { return 0u32 }; pos = op(-5); i := pos; if i >= s.len { return 0u32 }; s[i] }",
        "1",
    ),
    "param_shadowed": (
        "pos: i64) -> u32 { if pos < 0 { return 0u32 }; pos := op(-5); i := pos; if i >= s.len { return 0u32 }; s[i] }",
        "1",
    ),
    "subtraction": (") -> u32 { i := op(3); i -= op(10); if i >= s.len { return 0u32 }; s[i] }", None),
    "negative_assign": (") -> u32 { i := 0; i = op(-5); if i >= s.len { return 0u32 }; s[i] }", None),
    "by_reference": (") -> u32 { i := 0; neg(i); if i >= s.len { return 0u32 }; s[i] }", None),
    "method_by_reference": (") -> u32 { i := 0; i.neg(); if i >= s.len { return 0u32 }; s[i] }", None),
    "for_from_negative": (") -> u32 { t := 0u32; for i in op(-3)..s.len { t += s[i] }; t }", None),
    "depends_on_unknown": (") -> u32 { k := op(-4); i := 0; i = k + 1; if i >= s.len { return 0u32 }; s[i] }", None),
}

# The same shapes with a counter that stays non-negative: no check may remain.
ELIDED = {
    "guarded_param": (
        "pos: i64) -> u32 { if pos < 0 { return 0u32 }; i := pos; i += 1; if i >= s.len { return 0u32 }; s[i] }",
        "2",
        7,
    ),
    "requires_param": (
        "pos: i64) -> u32 requires(pos >= 0) { i := pos; if i >= s.len { return 0u32 }; s[i] }",
        "2",
        7,
    ),
}


def build(tmp: pathlib.Path, name: str, body: str, arg: str | None, want: int = 0):
    sig = "fn fetch(s: const u32[], " if arg is not None else "fn fetch(s: const u32[]"
    call = f", op({arg})" if arg is not None else ""
    src = HEAD + sig + body + "\n" + MAIN.format(args=call, want=want)
    (tmp / f"{name}.zc").write_text(src, encoding="utf-8")
    exe = tmp / f"{name}.bin"
    res = subprocess.run(
        ZC_BIN + [f"{name}.zc", "--emit-c", f"{name}.c", "-o", str(exe)], capture_output=True, text=True, cwd=str(tmp)
    )
    return res, exe


def main() -> int:
    failures: list[str] = []
    with tempfile.TemporaryDirectory() as d:
        tmp = pathlib.Path(d)
        for name, (body, arg) in MUST_TRAP.items():
            res, exe = build(tmp, name, body, arg)
            if res.returncode != 0:
                failures.append(f"{name}: did not compile\n{res.stdout}{res.stderr}")
                continue
            ran = subprocess.run([str(exe)], capture_output=True, text=True)
            if ran.returncode == 0 or "index OOB" not in ran.stderr:
                failures.append(f"{name}: expected an index trap, got rc={ran.returncode} {ran.stderr!r}")
        for name, (body, arg, want) in ELIDED.items():
            res, exe = build(tmp, name, body, arg, want)
            if res.returncode != 0:
                failures.append(f"{name}: did not compile\n{res.stdout}{res.stderr}")
                continue
            if "zc_rt_check_idx((" in (tmp / f"{name}.c").read_text(encoding="utf-8"):
                failures.append(f"{name}: a bounds check remains")
            ran = subprocess.run([str(exe)], capture_output=True, text=True)
            if ran.returncode != 0:
                failures.append(f"{name}: rc={ran.returncode} {ran.stderr!r}")
    for failure in failures:
        print(f"FAIL {failure}")
    if not failures:
        print(f"OK {len(MUST_TRAP)} negative indexes trap, {len(ELIDED)} non-negative counters need no check")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
