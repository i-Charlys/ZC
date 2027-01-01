#!/usr/bin/env python3
"""How many values to take at once, from low load to overload. Linux only.

usage: python3 benchmarks/walls/batching.py
"take all" takes what is there. "adaptive" (W_QUIET=8) goes on waiting while
more values keep arriving, and stops at the first pause. Go and Tokio, written
as deltas, batch the way their channels do.
"""
import os
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOADS = [(0, 1_000_000, 4), (100, 1_000_000, 4), (300, 1_000_000, 2), (1_000, 1_000_000, 2), (10_000, 100_000, 1)]
REPS = 9


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        zc, c, go, rs = td / "zc", td / "c", td / "go", td / "tokio"
        subprocess.run([sys.executable, str(HERE.parent.parent / "bin" / "zc"), str(HERE / "per_source.zc"),
                        "--opt", "O2", "-o", str(zc)], check=True)
        subprocess.run(["gcc", "-O2", "-pthread", str(HERE / "walls.c"), "-o", str(c)], check=True)
        subprocess.run(["go", "build", "-o", str(go), "."], cwd=HERE / "go", check=True)
        subprocess.run(["cargo", "build", "--release", "--quiet"], cwd=HERE / "tokio",
                       env={**os.environ, "CARGO_TARGET_DIR": str(rs)}, check=True)
        runs = [
            ("ZC rewritten, take all", [zc], "0"), ("ZC rewritten, adaptive", [zc], "8"),
            ("C deltas, take all", [c, "delta"], "0"), ("C deltas, adaptive", [c, "delta"], "8"),
            ("Go deltas", [go, "delta"], "0"), ("Tokio deltas", [rs / "release" / "walls", "delta"], "0"),
        ]
        for interval, sources, each in LOADS:
            pace = f"one value every {interval} ns" if interval else "full speed"
            print(f"\n{sources * each} values, {pace} ({REPS} interleaved runs, median)")
            print(f"{'':24}{'total':>9}{'median':>11}{'p99':>11}")
            results, checksums = {name: [] for name, _, _ in runs}, set()
            for _ in range(REPS):
                for name, cmd, quiet in runs:
                    env = {**os.environ, "GOMAXPROCS": "2", "W_SOURCES": str(sources), "W_EACH": str(each),
                           "W_INTERVAL": str(interval), "W_QUIET": quiet}
                    out = subprocess.run(["taskset", "-c", "0,1", *map(str, cmd)], env=env, capture_output=True,
                                         text=True, check=True, timeout=120).stdout.split()
                    checksums.add(out[0])
                    results[name].append([float(x) for x in out[1:4]])
            for name, _, _ in runs:
                ms, med, p99 = (statistics.median(col) for col in zip(*results[name]))
                print(f"{name:24}{ms:6.0f} ms{med / 1000:8.2f} us{p99 / 1000:8.1f} us", flush=True)
            if len(checksums) != 1:
                raise SystemExit(f"results differ: {checksums}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
