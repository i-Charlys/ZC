#!/usr/bin/env python3
"""Build and run the four schedulers with the same work on two cores. Linux only.

usage: python3 benchmarks/ready_rows/run.py     (needs gcc, go, cargo)
"""
import os
import statistics
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOADS = [(0, 4_000_000), (1_000, 1_000_000), (10_000, 100_000), (100_000, 20_000)]
REPS = 3


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        c, go, rs = Path(td) / "c", Path(td) / "go", Path(td) / "tokio"
        subprocess.run(["gcc", "-O2", "-pthread", str(HERE / "ready.c"), "-o", str(c)], check=True)
        subprocess.run(["go", "build", "-o", str(go), "."], cwd=HERE / "go", check=True)
        subprocess.run(["cargo", "build", "--release", "--quiet"], cwd=HERE / "tokio",
                       env={**os.environ, "CARGO_TARGET_DIR": str(rs)}, check=True)
        runs = [(v, c) for v in ("queue", "view", "bitmap", "bitmap-proc")]
        runs += [("go", go), ("tokio", rs / "release" / "ready")]
        for tasks in (10_000, 1_000_000):
            for interval, events in LOADS:
                print(f"\n{tasks} tasks, one event every {interval} ns" if interval else f"\n{tasks} tasks, writer at full speed")
                print(f"{'':12}{'wall/event':>12}{'CPU/event':>12}{'median':>11}{'p99':>11}{'peak RSS':>12}")
                for name, exe in runs:
                    got = []
                    for _ in range(REPS):
                        out = subprocess.run(["taskset", "-c", "0,1", str(exe), name, str(tasks), str(interval), str(events)],
                                             env={**os.environ, "GOMAXPROCS": "2"}, capture_output=True, text=True,
                                             check=True, timeout=120).stdout.split()
                        got.append([float(x) for x in out])
                    wall, cpu, med, p99, rss = (statistics.median(col) for col in zip(*got))
                    print(f"{name:12}{wall:9.0f} ns{cpu:9.0f} ns{med / 1000:8.1f} us{p99 / 1000:8.1f} us{rss / 1024:8.0f} MiB", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
