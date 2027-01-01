#!/usr/bin/env python3
"""Build and time "deltas between walls" in ZC, C, Go and Tokio. Linux only.

usage: python3 benchmarks/walls/run.py     (needs gcc, go, cargo; two cores)
Every run of one size must print the same checksum, or this script fails.
"""
import os
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPS = 15
CASES = [  # sources, values per source, ns between values (0: full speed)
    (10_000, 400, 0), (1_000_000, 4, 0), (10_000, 100, 1_000), (1_000_000, 2, 1_000),
]


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        zc, zcs, c, go, rs = td / "zc", td / "zc_per_source", td / "c", td / "go", td / "tokio"
        for source, out in ((HERE / "walls.zc", zc), (HERE / "per_source.zc", zcs)):
            subprocess.run([sys.executable, str(HERE.parent.parent / "bin" / "zc"), str(source),
                            "--opt", "O2", "-o", str(out)], check=True)
        subprocess.run(["gcc", "-O2", "-pthread", str(HERE / "walls.c"), "-o", str(c)], check=True)
        subprocess.run(["go", "build", "-o", str(go), "."], cwd=HERE / "go", check=True)
        subprocess.run(["cargo", "build", "--release", "--quiet"], cwd=HERE / "tokio",
                       env={**os.environ, "CARGO_TARGET_DIR": str(rs)}, check=True)
        tokio = rs / "release" / "walls"
        runs = [
            ("ZC deltas", [zc]), ("C deltas", [c, "delta"]), ("Go deltas", [go, "delta"]), ("Tokio deltas", [tokio, "delta"]),
            ("ZC per source", [zcs]), ("C per source", [c, "classic"]), ("Go per source", [go, "classic"]), ("Tokio per source", [tokio, "classic"]),
        ]
        for sources, each, interval in CASES:
            pace = f"one value every {interval} ns" if interval else "full speed"
            print(f"\n{sources} sources x {each} values, {pace} ({REPS} runs, median)")
            print(f"{'':18}{'total':>11}{'p10..p90':>17}{'median':>11}{'p99':>11}{'peak RSS':>11}{'batches':>11}{'sleeps':>10}")
            checksums = set()
            results = {name: [] for name, _ in runs}
            # One run of each per round, so that a change of the machine hits all alike.
            for _ in range(REPS):
                for name, cmd in runs:
                    env = {**os.environ, "GOMAXPROCS": "2", "W_SOURCES": str(sources), "W_EACH": str(each),
                           "W_INTERVAL": str(interval)}
                    out = subprocess.run(["taskset", "-c", "0,1", *map(str, cmd)], env=env, capture_output=True,
                                         text=True, check=True, timeout=120).stdout.split()
                    checksums.add(out[0])
                    results[name].append([float(x) for x in out[1:]])
            for name, _ in runs:
                cols = list(zip(*results[name]))
                ms, med, p99, rss = (statistics.median(col) for col in cols[:4])
                extra = "".join(f"{statistics.median(col):>11.0f}" if i == 0 else f"{statistics.median(col):>10.0f}"
                                for i, col in enumerate(cols[4:]))
                print(f"{name:18}{ms:8.0f} ms{statistics.quantiles(cols[0], n=10)[0]:8.0f}..{statistics.quantiles(cols[0], n=10)[-1]:<5.0f}{med / 1000:10.1f} us{p99 / 1000:8.1f} us"
                      f"{rss / 1024:7.0f} MiB{extra}", flush=True)
            if len(checksums) != 1:
                raise SystemExit(f"results differ: {checksums}")
            print(f"same result in all {len(runs) * REPS} runs: checksum {checksums.pop()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
