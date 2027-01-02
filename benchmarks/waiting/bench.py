#!/usr/bin/env python3
"""Build and time the schedulers; they must print the same checksum.

usage: python3 benchmarks/waiting/bench.py
"""
import os
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ZC = HERE.parent.parent / "bin" / "zc"


def run(binary: Path, n: int) -> tuple[float, int, str]:
    # A child of its own, so that ru_maxrss is this binary's and not an earlier one's.
    code = (
        "import resource,subprocess,sys,time\n"
        "best=1e9\n"
        "for _ in range(5):\n"
        "    t=time.perf_counter(); r=subprocess.run([sys.argv[1]],capture_output=True,text=True,check=True)\n"
        "    best=min(best,time.perf_counter()-t)\n"
        "print(best*1000, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, r.stdout.strip(), sep='|')\n"
    )
    out = subprocess.run([sys.executable, "-c", code, str(binary)], env={**os.environ, "ZW_N": str(n)},
                         capture_output=True, text=True, check=True).stdout.strip()
    ms, rss, result = out.split("|")
    return float(ms), int(rss), result


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        bins = {name: Path(td) / name for name in ("table", "task", "scan", "indexed", "machine", "coro")}
        subprocess.run([sys.executable, str(ZC), str(HERE / "sched_table.zc"), "--opt", "O2", "-o", str(bins["table"])], check=True)
        subprocess.run([sys.executable, str(ZC), str(HERE / "task.zc"), "--opt", "O2", "-o", str(bins["task"])], check=True)
        subprocess.run(["gcc", "-O2", str(HERE / "scan.c"), "-o", str(bins["scan"])], check=True)
        subprocess.run(["gcc", "-O2", str(HERE / "rows_indexed.c"), "-o", str(bins["indexed"])], check=True)
        subprocess.run(["gcc", "-O2", str(HERE / "sched.c"), "-o", str(bins["machine"])], check=True)
        subprocess.run(["gcc", "-O2", "-DCORO", str(HERE / "sched.c"), "-o", str(bins["coro"])], check=True)
        print(f"{'tasks':>6} {'version':8} {'best of 5':>12} {'peak RSS':>12}")
        for n in (100, 1000, 10000, 16000):
            seen = set()
            for name, path in bins.items():
                ms, rss, result = run(path, n)
                seen.add(" ".join(result.split()[:2]))  # scan.c also counts its visits
                print(f"{n:>6} {name:8} {ms:9.2f} ms {rss:8} KiB")
            if len(seen) != 1:
                raise SystemExit(f"results differ for {n} tasks: {seen}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
