#!/usr/bin/env python3
"""Loops that may never end are reported, and a callee cannot reset a counter unseen."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name


def drain(attr: str) -> str:
    return (
        "fn main() -> i32 {\n    let mut k: u32 = 0\n    let mut n: u32 = 0\n"
        f"    {attr}while (k = n; k < 3) {{\n        n += 1\n    }}\n    return n as i32\n}}\n"
    )


RESET = "fn reset(x: &u32) {\n    x = 5\n}\n"
MAIN = "fn main() -> i32 {\n    let mut k: u32 = 5\n"

REFUSED = {
    "reset_by_a_call": RESET + MAIN + "    while k > 0 {\n        k -= 1\n        reset(&k)\n    }\n    return 0\n}\n",
    "reset_by_a_method_call": RESET + MAIN + "    while k > 0 {\n        k -= 1\n        k.reset()\n    }\n    return 0\n}\n",
    "reset_in_the_condition": (
        "fn reset(x: &u32) -> bool {\n    x = 5\n    return true\n}\n"
        + MAIN + "    while reset(&k) and k > 0 {\n        k -= 1\n    }\n    return 0\n}\n"
    ),
    "reset_before_a_recursive_call": RESET + (
        "fn down(n: u32) -> u32 {\n    if n == 0 { return 0 }\n    let mut m: u32 = n - 1\n"
        "    reset(&m)\n    let r: u32 = down(m)\n    return r +% 1\n}\n"
        "fn main() -> i32 {\n    return down(5) as i32\n}\n"
    ),
}


def compile_source(src: str, d: Path) -> subprocess.CompletedProcess:
    (d / "p.zc").write_text(src, encoding="utf-8")
    return subprocess.run([sys.executable, "-B", str(ZC), str(d / "p.zc"), "-o", str(d / EXE)], capture_output=True, text=True)


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_end_") as td:
        d = Path(td)
        cc = compile_source(drain(""), d)
        assert cc.returncode == 0 and "W5001" in cc.stderr, cc.stderr
        print("[PASS] a loop accepted without proof warns")
        cc = compile_source(drain("#[may_not_end]\n    "), d)
        assert cc.returncode == 0 and "W5001" not in cc.stderr, cc.stderr
        assert subprocess.run([str(d / EXE)], timeout=10).returncode == 3
        print("[PASS] #[may_not_end] silences it")
        for name, src in REFUSED.items():
            cc = compile_source(src, d)
            assert cc.returncode != 0 and "E5001" in cc.stderr, (name, cc.stderr)
            print(f"[PASS] {name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
