#!/usr/bin/env python3
"""`decreases(_)`: a loop without a measure traps exactly when it would never end."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name


def walk(start: int) -> str:
    return (
        "fn walk(next: &[u32; 6], start: u32) -> u32 {\n"
        "    let mut cur: u32 = start\n    let mut n: u32 = 0\n"
        "    while cur != 0 decreases(_) {\n        cur = next[cur]\n        n = n +% 1\n    }\n"
        "    return n\n}\n"
        "fn main() -> i32 {\n    nx := [0u32, 0u32, 1u32, 2u32, 5u32, 4u32]\n"
        f"    return walk(&nx, {start}) as i32\n}}\n"
    )


def walk_uncounted(start: int) -> str:
    return walk(start).replace("        n = n +% 1\n", "")


CALL = (
    "struct M { x: u32 }\nfn bump(m: &M) { m.x = m.x +% 1 }\n"
    "fn main() -> i32 {\n    m := M { x: 0 }\n    let mut i: u32 = 0\n"
    "    while m.x < 3 decreases(_) {\n        bump(&m)\n        i = i +% 1\n    }\n"
    "    return i as i32\n}\n"
)


def build_and_run(src: str) -> tuple[subprocess.CompletedProcess, subprocess.CompletedProcess | None]:
    with tempfile.TemporaryDirectory(prefix="zc_rep_") as td:
        d = Path(td)
        (d / "p.zc").write_text(src, encoding="utf-8")
        cc = subprocess.run([sys.executable, "-B", str(ZC), str(d / "p.zc"), "-o", str(d / EXE)], capture_output=True, text=True)
        if cc.returncode != 0:
            return cc, None
        return cc, subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=10)


def main() -> int:
    cc, run = build_and_run(walk(3))
    assert run is not None and run.returncode == 3, (cc.stderr, run)
    print("[PASS] a list walk that ends")
    # 4 -> 5 -> 4: the counter `n` makes every state new, so only the walk itself repeats.
    cc, run = build_and_run(walk_uncounted(4))
    assert run is not None and "loop repeats a state" in run.stderr, (cc.stderr, run)
    print("[PASS] a cyclic list traps")
    cc, run = build_and_run(CALL)
    assert run is None and "E5001" in cc.stderr and "decreases(_)" in cc.stderr, (cc.stderr, run)
    print("[PASS] a loop that writes through a call is refused")
    return 0


if __name__ == "__main__":
    sys.exit(main())
