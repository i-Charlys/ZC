#!/usr/bin/env python3
"""Run the thread version and the row version; each child's events must be identical.

usage: python3 benchmarks/waiting/posix_check.py   (Linux)
"""
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ZC = HERE.parent.parent / "bin" / "zc"


def events(binary: Path) -> list[str]:
    out = subprocess.run([str(binary)], capture_output=True, text=True, check=True, timeout=30).stdout
    return sorted(out.splitlines(), key=lambda line: int(line.split()[0]))  # stable: order per child kept


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        ref, rows = Path(td) / "threads", Path(td) / "rows"
        subprocess.run(["gcc", "-O2", "-pthread", str(HERE / "posix_threads.c"), "-o", str(ref)], check=True)
        subprocess.run([sys.executable, str(ZC), str(HERE / "posix_table.zc"), "-o", str(rows)], check=True)
        for _ in range(20):
            want, got = events(ref), events(rows)
            if want != got:
                print("\n".join(["threads:", *want, "rows:", *got]))
                return 1
    print(f"identical over 20 runs, {len(want)} events:")
    print("\n".join(want[:10] + ["..."] + [e for e in want if e.startswith("3 ")]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
