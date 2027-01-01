#!/usr/bin/env python3
"""Long operator chains must compile in linear time (a 25-term sum once took minutes)."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


def test_long_operator_chains_compile() -> None:
    n = 60  # 2**60 steps if operand typing doubles again; well under a second when linear
    body = "\n".join(
        f"    x{i} := {chain}" for i, chain in enumerate(
            [" + ".join(["a"] * n), " * ".join(["a"] * n), " - ".join(["f(a)"] * n)]
        )
    )
    src = f"fn f(v: i64) -> i64 {{ v }}\nfn main() -> i64 {{\n    a := 1\n{body}\n    return x0 + x1 + x2\n}}\n"
    with tempfile.TemporaryDirectory(prefix="zc_ctime_") as td:
        path = pathlib.Path(td) / "chains.zc"
        path.write_text(src, encoding="utf-8")
        r = subprocess.run(
            [sys.executable, str(ZC_BIN), str(path), "--emit-c", str(path.with_suffix(".c"))],
            capture_output=True, text=True, timeout=60,
        )
        assert r.returncode == 0, r.stderr


if __name__ == "__main__":
    test_long_operator_chains_compile()
    print("PASS test_long_operator_chains_compile")
    print("ALL 1/1 PASSED")
