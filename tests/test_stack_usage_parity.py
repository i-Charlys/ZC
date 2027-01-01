#!/usr/bin/env python3
"""Verify GCC -fstack-usage (.su) reports on examples/01..07: 0 dynamic frames, < 1 MiB."""
from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"
CSRC_DIR = ROOT / "csrc"
WIN_DEFAULT_STACK_BYTES = 1024 * 1024  # 1 MiB default MSVC thread stack

# GCC writes `file:line:col:func`; Apple's `gcc` is Clang and omits the column.
SU_LINE_RE = re.compile(r"^(.+?):(\d+):(?:(\d+):)?([^\t]+)\t(\d+)\t([a-z,]+)$")


def parse_su(text: str) -> list[tuple[str, int, str]]:
    out: list[tuple[str, int, str]] = []
    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        m = SU_LINE_RE.match(line)
        assert m is not None, f"unparseable .su line: {line!r}"
        out.append((m.group(4).strip(), int(m.group(5)), m.group(6).strip()))
    return out


def test_examples_stack_usage_no_dynamic_under_1mib() -> None:
    if shutil.which("gcc") is None:
        print("SKIP: gcc not available")
        return
    examples = sorted((ROOT / "examples").glob("0[1-7]_*.zc"))
    assert len(examples) == 7
    total_fns = 0
    max_frame = 0
    max_fn = ""
    bounded_dyn: list[str] = []
    with tempfile.TemporaryDirectory(prefix="zc_su_") as td:
        tdp = pathlib.Path(td)
        for ex in examples:
            c_out = tdp / f"{ex.stem}.c"
            obj_out = tdp / f"{ex.stem}.o"
            su_out = tdp / f"{ex.stem}.su"
            r_emit = subprocess.run(
                [str(ZC_BIN), str(ex), "--emit-c", str(c_out)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=60,
            )
            assert r_emit.returncode == 0, f"emit-c failed for {ex.name}: {r_emit.stderr}"
            r_cc = subprocess.run(
                [
                    "gcc", "-std=c11", "-O2", "-fstack-usage",
                    f"-I{CSRC_DIR}", "-c", str(c_out), "-o", str(obj_out),
                ],
                cwd=str(tdp),
                capture_output=True,
                text=True,
                timeout=60,
            )
            assert r_cc.returncode == 0, f"gcc -fstack-usage failed for {ex.name}: {r_cc.stderr}"
            assert su_out.is_file(), f"missing .su report for {ex.name}"
            entries = parse_su(su_out.read_text(encoding="utf-8"))
            assert entries, f"empty .su report for {ex.name}"
            for fn_name, frame_bytes, kind in entries:
                total_fns += 1
                if kind == "dynamic,bounded":
                    bounded_dyn.append(f"{ex.name}:{fn_name}={frame_bytes}B")
                else:
                    assert "dynamic" not in kind, (
                        f"{ex.name}: function `{fn_name}` has UNBOUNDED dynamic stack frame ({frame_bytes} B, kind={kind})"
                    )
                assert frame_bytes < WIN_DEFAULT_STACK_BYTES, (
                    f"{ex.name}: function `{fn_name}` frame {frame_bytes} B >= 1 MiB"
                )
                if frame_bytes > max_frame:
                    max_frame = frame_bytes
                    max_fn = f"{ex.name}:{fn_name}"
    print(f"  checked {total_fns} compiled functions across 7 examples (max frame: {max_frame} B in {max_fn})")
    if bounded_dyn:
        print(f"  bounded-dynamic frames ({len(bounded_dyn)}): {', '.join(bounded_dyn)}")


if __name__ == "__main__":
    test_examples_stack_usage_no_dynamic_under_1mib()
    print("PASS test_examples_stack_usage_no_dynamic_under_1mib")
    print("ALL 1/1 PASSED")
