#!/usr/bin/env python3
"""A checked `par reduce(+)` over i64 sums blocks without tests when every term is
small. Totals and traps must stay those of the checked sum: lengths around the block
size, terms on both sides of 2**52, and sums that leave i64."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]
HI = 2**63 - 1
EDGE = 2**52

PROGRAM = """import "std/io"
import "std/time"

fn total(a: const i64[]) -> i64 {
    par reduce(+) i in 0..a.len {
        a[i]
    }
}

fn main() -> i64 {
    zero := if now_ns() > 0 { 0 } else { 1 }
    a: i64[5000] := [0; 5000]
    for i in 0..5000 {
        a[i] = __FILL__ + zero
    }
__BODY__
    0
}
"""

# (fill expression, its model, edits, lengths); every case gives the same result for any
# split of the range among threads: either no partial sum can leave i64, or the total does
CASES = [
    ("i * 3 - 7000", lambda i: i * 3 - 7000, {}, (0, 1, 1023, 1024, 1025, 5000)),
    ("7", lambda i: 7, {1500: EDGE - 1, 2500: -EDGE}, (5000,)),
    ("7", lambda i: 7, {1500: EDGE, 2500: -EDGE - 1}, (5000,)),
    ("7", lambda i: 7, {0: 2**62, 4999: -(2**62)}, (5000,)),
    ("7", lambda i: 7, {10: HI - 100000}, (5000,)),
    ("7", lambda i: 7, {10: HI - 100}, (5000,)),
    ("0", lambda i: 0, {10: 2**62, 11: 2**62}, (5000,)),
    ("4503599627370495", lambda i: EDGE - 1, {}, (2047, 5000)),
    ("0 - 4503599627370496", lambda i: -EDGE, {}, (2048, 5000)),
]


def main() -> int:
    failed, runs, traps = [], 0, 0
    compilers = [c for c in ("gcc", "clang") if shutil.which(c)]
    with tempfile.TemporaryDirectory() as d:
        for n, (fill, model, edits, lengths) in enumerate(CASES):
            values = [edits.get(i, model(i)) for i in range(5000)]
            for length in lengths:
                want = sum(values[:length])
                trap = not -(2**63) <= want <= HI
                traps += trap
                body = [f"    a[{i}] = {v if v >= 0 else f'(0 - {-v})'}" for i, v in edits.items()]
                body.append(f'    print_i64(c"sum", total(a[0..{length}]))')
                src = Path(d, f"c{n}_{length}.zc")
                src.write_text(PROGRAM.replace("__FILL__", fill).replace("__BODY__", "\n".join(body)))
                for cc in compilers:
                    out = Path(d, f"c{n}_{length}_{cc}")
                    built = subprocess.run(
                        ZC + [str(src), "--cc", cc, "-o", str(out)], cwd=ROOT, capture_output=True, text=True
                    )
                    runs += 1
                    if built.returncode != 0:
                        failed.append(f"case {n} len {length} {cc}: build failed\n{built.stderr[-900:]}")
                        continue
                    run = subprocess.run([str(out)], capture_output=True, text=True)
                    got = [int(line.split(":")[1]) for line in run.stdout.split("\n") if ":" in line]
                    if trap and run.returncode == 0:
                        failed.append(f"case {n} len {length} {cc}: expected a trap, got {got}")
                    elif not trap and (run.returncode != 0 or got != [want]):
                        failed.append(f"case {n} len {length} {cc}: want {want}, got {got} (exit {run.returncode})")
    for f in failed[:5]:
        print("FAIL", f)
    print(f"{runs - len(failed)}/{runs} runs match the model; {traps} trapping cases")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
