#!/usr/bin/env python3
"""A contract guard is only elided when every path it covers was really checked."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]

FETCH = """
fn fetch(i: u32) -> u32
    requires(i < 64u32)
{
    a: u32[64] := [..7]
    a[i]
}
"""

# name -> (source, text expected in the runtime trap)
TRAPS = {
    "closure": (
        FETCH + "fn main() -> i32 {\n    f := |k: u32| -> u32 { fetch(k) }\n    i32(f(100000u32))\n}\n",
        "requires contract failed in fetch",
    ),
    "return_in_loop": (
        """
fn clamp_id(n: u32) -> u32
    ensures(result < 64u32)
{
    for i in 0..4 {
        if i == 2 { return n }
    }
    0u32
}
fn main() -> i32 { i32(clamp_id(500u32)) }
""",
        "ensures contract failed in clamp_id",
    ),
    "tail_recursion": (
        """
fn down(n: u32, k: u32) -> u32
    requires(k < 64u32)
{
    if n == 0u32 { return k }
    down(n - 1u32, (k * 2u32 + 1u32) ^ 0u32)
}
fn main() -> i32 { i32(down(20u32, 1u32)) }
""",
        "requires contract failed in down",
    ),
}


def run_zc(args: list[str], cwd: pathlib.Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(ZC_BIN + args, capture_output=True, text=True, cwd=str(cwd))


def test_unchecked_paths_keep_their_guard() -> None:
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        for name, (src, trap) in TRAPS.items():
            (d / f"{name}.zc").write_text(src, encoding="utf-8")
            r = run_zc([f"{name}.zc", "--run"], d)
            assert r.returncode != 0 and trap in r.stderr, f"{name}: rc={r.returncode}\n{r.stdout}{r.stderr}"

        # A violation inside a struct literal is now seen at compile time.
        (d / "lit.zc").write_text(
            FETCH + "struct S { v: u32 }\nfn main() -> i32 {\n    s := S { v: fetch(100000u32) }\n    i32(s.v)\n}\n",
            encoding="utf-8",
        )
        r = run_zc(["lit.zc", "--check-only"], d)
        assert r.returncode != 0 and "E5201" in r.stderr, r.stdout + r.stderr
    print("[PASS] contract guards: closures, struct literals, returns in loops, tail recursion")


if __name__ == "__main__":
    test_unchecked_paths_keep_their_guard()
