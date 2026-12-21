#!/usr/bin/env python3
"""Regression tests for standalone examples/01..07 and README.md ingest_frame snippet."""
from __future__ import annotations

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


def test_examples_01_to_07_run_without_manual_flags() -> None:
    examples = sorted((ROOT / "examples").glob("0[1-7]_*.zc"))
    assert len(examples) == 7, f"expected 7 examples, found {len(examples)}"
    for ex in examples:
        res = subprocess.run(
            [sys.executable, "-B", str(ZC_BIN), str(ex), "--run"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert res.returncode == 0, (
            f"{ex.name} failed (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )


def test_readme_ingest_frame_snippet_compiles_with_errdefer() -> None:
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    m = re.search(r"```zc\n(.*?fn ingest_frame.*?)```", readme, re.DOTALL)
    assert m is not None, "could not locate `ingest_frame` ```zc snippet in README.md"
    snippet = m.group(1)
    assert "errdefer" in snippet and "vvec_close(vec)" in snippet, (
        "README.md `ingest_frame` snippet must close `vec` via `errdefer { vvec_close(vec) }`"
    )
    with tempfile.TemporaryDirectory() as td:
        src = pathlib.Path(td) / "readme_snippet.zc"
        src.write_text(snippet + "\nfn main() -> i64 { 0 }\n", encoding="utf-8")
        res = subprocess.run(
            [sys.executable, "-B", str(ZC_BIN), str(src), "--check"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert res.returncode == 0, (
            f"README.md ingest_frame snippet failed `zc check` (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )


if __name__ == "__main__":
    tests = [
        test_examples_01_to_07_run_without_manual_flags,
        test_readme_ingest_frame_snippet_compiles_with_errdefer,
    ]
    for t in tests:
        t()
        print(f"PASS {t.__name__}")
    print(f"ALL {len(tests)}/{len(tests)} PASSED")
