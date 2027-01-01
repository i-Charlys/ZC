#!/usr/bin/env python3
"""A `while` accepted without `decreases` must stop: its counter may not turn back."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name


def program(ty: str, setup: str, cond: str, body: str, arg: str) -> str:
    return (
        f"fn f(n: {ty}) -> {ty} {{\n    let mut i: {ty} = {setup}\n"
        f"    while {cond} {{\n        {body}\n    }}\n    return i\n}}\n"
        f"fn main() -> i32 {{ return f({arg}) as i32 & 127 }}\n"
    )


# name -> (source, None if it must trap, else the expected exit code)
CASES = {
    "inclusive_bound_at_max": (program("u8", "0", "i <= n", "i += 1", "255"), None),
    "stride_past_max": (program("u8", "0", "i < n", "i += 2", "255"), None),
    "countdown_past_zero": (program("u32", "n", "i >= 0", "i -= 1", "3"), None),
    "halving_stuck_at_zero": (program("i32", "n", "i >= 0", "i /= 2", "9"), None),
    "step_wraps_to_countdown": (
        "fn f(step: u32) -> u32\n    requires(step > 0)\n{\n    let mut j: u32 = 5\n"
        "    while j < 16 {\n        j += step\n    }\n    return j\n}\n"
        "fn main() -> i32 { return (f(4294967295) == 4294967295) as i32 }\n",
        1,
    ),
    "inclusive_below_max": (program("u8", "0", "i <= n", "i += 1", "100"), 101),
    "stride_with_room": (program("u64", "0", "i < n", "i += 4", "1000"), 1000 & 127),
    "countdown": (program("u32", "n", "i > 0", "i -= 1", "9"), 0),
    "halving": (program("u32", "n", "i > 0", "i /= 2", "9"), 0),
}


def main() -> int:
    for name, (src, want) in CASES.items():
        with tempfile.TemporaryDirectory(prefix="zc_wrap_") as td:
            d = Path(td)
            (d / "p.zc").write_text(src, encoding="utf-8")
            cc = subprocess.run([sys.executable, "-B", str(ZC), str(d / "p.zc"), "-o", str(d / EXE)], capture_output=True, text=True)
            assert cc.returncode == 0, f"{name}: compile failed\n{cc.stderr}"
            got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=10)
            if want is None:
                assert "loop counter progress failed" in got.stderr, f"{name}: expected a trap, got {got}"
            else:
                assert got.returncode == want, f"{name}: expected {want}, got {got.returncode} {got.stderr}"
        print(f"[PASS] {name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
