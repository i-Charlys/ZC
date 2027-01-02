#!/usr/bin/env python3
"""A function that calls itself twice is inlined into itself two levels. Results,
the order of effects and the traps must be those of the plain recursion, at depths
that end inside each level, with every C compiler present."""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]

PROGRAM = """import "std/io"
import "std/time"

// prints on the way down and on the way up, so a lost or moved call shows
fn walk(d: i64, id: i64, seed: i64) -> i64 {
    if d <= 0 {
        return id + seed
    }
    print_i64(c"down", id)
    l := walk(d - 1, id * 2, seed)
    r := walk(d - 1, id * 2 + 1, seed)
    print_i64(c"up", id)
    l * 3 + r
}

// the counter lives in the caller: every level must see the others' writes
fn fill(out: i64[], used: &i64, d: i64) {
    if d <= 0 {
        return
    }
    out[used] = d
    used = used + 1
    fill(out, used, d - 1)
    fill(out, used, d - 2)
}

// overflows only at the leaf that gets the largest value
fn grow(d: i64, x: i64, step: i64) -> i64 {
    if d <= 0 {
        return x + step
    }
    grow(d - 1, x, step) +% grow(d - 1, x + step, step)
}

fn main() -> i64 {
    zero := if now_ns() > 0 { 0 } else { 1 }
    __BODY__
    0
}
"""


def walk(d, ident, seed, log):
    if d <= 0:
        return ident + seed
    log.append(f"down: {ident}")
    left = walk(d - 1, ident * 2, seed, log)
    right = walk(d - 1, ident * 2 + 1, seed, log)
    log.append(f"up: {ident}")
    return left * 3 + right


def fill(out, d):
    if d <= 0:
        return
    out.append(d)
    fill(out, d - 1)
    fill(out, d - 2)


def grow(d, x, step):
    if d <= 0:
        if x + step >= 2**63:
            raise OverflowError
        return x + step
    return (grow(d - 1, x, step) + grow(d - 1, x + step, step) + 2**63) % 2**64 - 2**63


def main() -> int:
    body, want = [], []
    for d in range(8):
        body.append(f'print_i64(c"walk", walk({d} + zero, 1, 5))')
        log = []
        result = walk(d, 1, 5, log)
        want += log + [f"walk: {result}"]
    body.append("out: i64[2000] := [0; 2000]\n    n := 0")
    for d in range(12):
        body.append(f'n = 0\n    fill(out[0..2000], &n, {d} + zero)\n    print_i64(c"n", n)')
        out = []
        fill(out, d)
        want.append(f"n: {len(out)}")
        if out:
            body.append(f'print_i64(c"last", out[{len(out) - 1}])')
            want.append(f"last: {out[-1]}")
    big = 2**61
    for d in range(3):
        body.append(f'print_i64(c"grow", grow({d} + zero, 5, {big}))')
        want.append(f"grow: {grow(d, 5, big)}")

    failed = []
    traps = {
        # at depth 3 one leaf computes 4 * 2**61, one past the largest i64
        "overflow": f'print_i64(c"grow", grow(3 + zero, 5, {big}))',
        "bounds": 'out: i64[3] := [0; 3]\n    n := 0\n    fill(out[0..3], &n, 6 + zero)',
    }
    with tempfile.TemporaryDirectory() as d:
        src = Path(d, "ok.zc")
        src.write_text(PROGRAM.replace("__BODY__", "\n    ".join(body)))
        cfile = Path(d, "ok.c")
        subprocess.run(ZC + [str(src), "--emit-c", str(cfile)], cwd=ROOT, capture_output=True, check=True)
        text = cfile.read_text()
        # `fill` has its last call turned into a loop, which leaves one: it stays as it is
        for name in ("walk", "grow"):
            if f"zc_fn_{name}__u2(" not in text:
                failed.append(f"{name} was not unrolled")
        for cc in [c for c in ("gcc", "clang") if shutil.which(c)]:
            for label, program in [("ok", None)] + list(traps.items()):
                if program is not None:
                    src = Path(d, f"{label}.zc")
                    src.write_text(PROGRAM.replace("__BODY__", program))
                else:
                    src = Path(d, "ok.zc")
                out = Path(d, f"{label}_{cc}")
                built = subprocess.run(
                    ZC + [str(src), "--cc", cc, "-o", str(out)], cwd=ROOT, capture_output=True, text=True
                )
                if built.returncode != 0:
                    failed.append(f"{label} {cc}: build failed\n{built.stderr[-900:]}")
                    continue
                run = subprocess.run([str(out)], capture_output=True, text=True)
                got = [line for line in run.stdout.split("\n") if ":" in line]
                if program is not None:
                    if run.returncode == 0:
                        failed.append(f"{label} {cc}: no trap, got {got}")
                elif run.returncode != 0 or got != want:
                    at = next((i for i, (x, y) in enumerate(zip(got, want)) if x != y), min(len(got), len(want)))
                    failed.append(f"{label} {cc}: differs at line {at}: {got[at:at+3]} != {want[at:at+3]}")
    for f in failed[:5]:
        print("FAIL", f)
    print("OK" if not failed else f"{len(failed)} failures")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
