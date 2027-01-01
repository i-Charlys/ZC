#!/usr/bin/env python3
"""`zc ask`: questions separate the code from the variants its contracts accept."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]

RING = """fn ring_advance(head: i64, cap: i64) -> i64
    requires(cap > 0)
    requires(0 <= head and head < cap)
    ensures(0 <= result and result < cap)
{
    nxt := head + 1
    if nxt == cap { 0 } else { nxt }
}

fn main() -> i32 { 0 }
"""


def run_zc(args: list[str], cwd: pathlib.Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(ZC_BIN + args, capture_output=True, text=True, cwd=str(cwd))


def test_ask() -> None:
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        src = d / "ring.zc"
        src.write_text(RING, encoding="utf-8")
        r = run_zc(["ask", "ring.zc", "ring_advance", "--answers", "a", "--save"], d)
        if sys.platform == "win32":
            assert r.returncode != 0 and "needs Linux or macOS" in r.stdout + r.stderr, r.stdout + r.stderr
            print("[PASS] zc ask says it needs Linux or macOS")
            return
        assert r.returncode == 0, r.stdout + r.stderr
        assert "6 by a contract proof" in r.stdout and "3 need an answer" in r.stdout, r.stdout
        assert "Question 1/1: ring_advance(head=0, cap=2)" in r.stdout, r.stdout
        assert "assert(ring_advance(0i64, 2i64) == 1i64)" in src.read_text(encoding="utf-8")
        assert run_zc(["ring.zc", "--check-only"], d).returncode == 0
        r = run_zc(["ask", "ring.zc", "ring_advance", "--answers", "0"], d)
        assert r.returncode == 1 and "this is a bug" in r.stdout, r.stdout + r.stderr
    print("[PASS] zc ask: one question pins down what the contract leaves open")


def main() -> int:
    test_ask()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
