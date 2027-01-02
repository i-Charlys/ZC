#!/usr/bin/env python3
"""How long the program waits, with and without `ahead`.

usage: ZC=path/to/zc python3 mesure.py [runs]
Writes a 1 GiB data file and a 256 MiB work file, then times both ways with a
guess that holds and with one that fails. DATA is dropped from the page cache
before each run, so the exact answer waits for the disk.
"""
import os
import random
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ZC = os.environ.get("ZC", str(HERE.parent.parent / "bin" / "zc"))
DATA_BYTES, WORK_BYTES = 1 << 30, 1 << 28


def write(path: Path, size: int) -> int:
    """Random bytes; returns how many are at or below 76."""
    low = 0
    rng = random.Random(8)
    with open(path, "wb") as f:
        for _ in range(size >> 20):
            block = rng.randbytes(1 << 20)
            low += sum(block.count(v) for v in range(77))
            f.write(block)
        f.flush()
        os.fsync(f.fileno())
    return low


def drop(path: Path) -> None:
    fd = os.open(path, os.O_RDONLY)
    os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
    os.close(fd)


def once(binary: Path, mode: int, data: Path, work: Path, s: int, seed: int) -> dict:
    drop(data)
    out = subprocess.run([binary, str(mode), data, work, str(s), str(seed)],
                         check=True, capture_output=True, text=True).stdout
    return {k: int(v) for k, v in (line.split(": ") for line in out.splitlines())}


def main() -> None:
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as tmp:
        d = Path(tmp)
        data, work, binary = d / "data", d / "work", d / "avance"
        low = write(data, DATA_BYTES)
        write(work, WORK_BYTES)
        subprocess.run([ZC, HERE / "avance.zc", "-o", binary, "--march", "native"],
                       check=True)
        # a guess that fails: S just above the truth, and a sample that says yes
        wrong = next(seed for seed in range(1, 200)
                     if once(binary, 0, data, work, low + 1, seed)["guess"] == 1)
        cases = [("right, yes", low * 95 // 100, 1), ("right, no", low * 105 // 100, 1),
                 ("wrong", low + 1, wrong)]
        print("ms: exact answer / final result (wait after the exact answer)")
        for name, s, seed in cases:
            seen = {0: [], 1: []}
            for _ in range(runs):
                for mode in (0, 1):
                    seen[mode].append(once(binary, mode, data, work, s, seed))
            assert len({v["result"] for m in seen.values() for v in m}) == 1, name
            cells = []
            for mode in (0, 1):
                exact = statistics.median(v["exact_us"] for v in seen[mode]) / 1000
                done = statistics.median(v["done_us"] for v in seen[mode]) / 1000
                cells.append(f"{exact:6.0f} / {done:6.0f} ({done - exact:4.0f})")
            guesses = {v["guess"] for v in seen[1]}
            print(f"{name:11} guess {sorted(guesses)}  one after the other {cells[0]}"
                  f"   ahead {cells[1]}")


if __name__ == "__main__":
    main()
