#!/usr/bin/env python3
"""Same programs, same sources: kernel pipes against one fused process.

usage: python3 benchmarks/pipeline/run.py   (Linux)
Output bytes and every stage's exit status must be equal; then both are timed.
"""
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAMES = ("gen", "grep", "sort", "head")


def build(td: Path) -> None:
    flags = ["gcc", "-O2", "-D_GNU_SOURCE"]
    for name in NAMES:
        subprocess.run([*flags, str(HERE / f"{name}.c"), "-o", str(td / name)], check=True)
        # The system headers come first, so that only the program's own calls are renamed.
        shim = td / f"{name}_shim.c"
        shim.write_text(
            "#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include <unistd.h>\n"
            "ssize_t zw_read(int, void *, size_t);\nssize_t zw_write(int, const void *, size_t);\nvoid zw_exit(int);\n"
            f"#define main {name}_main\n#define read zw_read\n#define write zw_write\n#define exit zw_exit\n"
            f'#include "{HERE / f"{name}.c"}"\n')
        subprocess.run([*flags, "-c", str(shim), "-o", str(td / f"{name}.o")], check=True)
    subprocess.run([*flags, str(HERE / "fused.c"), *[str(td / f"{n}.o") for n in NAMES], "-o", str(td / "fused")], check=True)


def kernel(td: Path, stages: list[list[str]]) -> tuple[bytes, str]:
    line = " | ".join(" ".join([str(td / s[0]), *s[1:]]) for s in stages)
    r = subprocess.run(["bash", "-c", line + '; echo -n "${PIPESTATUS[*]} " >&2'], capture_output=True)
    return r.stdout, r.stderr.decode().strip()


def fused(td: Path, stages: list[list[str]]) -> tuple[bytes, str]:
    args: list[str] = []
    for s in stages:
        args += [*s, ":"]
    r = subprocess.run([str(td / "fused"), *args[:-1]], capture_output=True)
    return r.stdout, r.stderr.decode().strip()


def best(fn) -> float:
    times = []
    for _ in range(5):
        t = time.perf_counter()
        fn()
        times.append(time.perf_counter() - t)
    return min(times) * 1000


def main() -> int:
    cases = {
        "gen|grep|sort, 100 lines": [["gen", "100"], ["grep", "item-7"], ["sort"]],
        "gen|grep|sort, 1M lines": [["gen", "1000000"], ["grep", "item-7"], ["sort"]],
        "gen|grep|sort, 10M lines": [["gen", "10000000"], ["grep", "item-7"], ["sort"]],
        "gen|grep, 1M lines, 64-byte writes": [["gen", "1000000", "64"], ["grep", "item"]],
        "gen|head (SIGPIPE)": [["gen", "1000000"], ["head", "3"]],
        "gen|grep, no match": [["gen", "1000"], ["grep", "absent"]],
    }
    with tempfile.TemporaryDirectory() as name:
        td = Path(name)
        build(td)
        print(f"{os.cpu_count()} cores; best of 5")
        print(f"{'case':36} {'statuses':10} {'kernel pipes':>13} {'one process':>12}")
        for label, stages in cases.items():
            want, got = kernel(td, stages), fused(td, stages)
            if want != got:
                print(f"DIFFERENT for {label}: statuses {want[1]} / {got[1]}, bytes {len(want[0])} / {len(got[0])}")
                return 1
            print(f"{label:36} {want[1]:10} {best(lambda: kernel(td, stages)):10.1f} ms {best(lambda: fused(td, stages)):9.1f} ms")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
