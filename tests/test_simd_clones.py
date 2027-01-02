#!/usr/bin/env python3
"""A function that walks an array gets a second, AVX2 copy used for long loops.
Both copies must give what Python gives, at lengths on both sides of the
threshold, and must trap on the same inputs. Functions whose loops cannot use
wider registers keep a single copy."""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]
N = 200
LENGTHS = (0, 1, 31, 32, 33, 64, 199, 200)

PROGRAM = """import "std/io"

fn dot(a: const i64[], b: const i64[]) -> i64 {
    s := 0
    for i in 0..a.len {
        s = s + a[i] * b[i]
    }
    s
}

fn scale(out: i64[], a: const i64[], n: i64) {
    for i in 0..n {
        out[i] = a[i] * 3 + 1
    }
}

fn mix(keys: const u32[]) -> u32 {
    h := 0u32
    for i in 0..keys.len {
        h = h +% keys[i] *% 2654435761u32
    }
    h
}

fn helper(x: i64) -> i64 {
    x + 1
}

fn calls(a: const i64[]) -> i64 {
    s := 0
    for i in 0..a.len {
        s = s + helper(a[i])
    }
    s
}

fn first(a: const i64[], v: i64) -> i64 {
    at := 0 - 1
    for i in 0..a.len {
        if a[i] == v {
            at = i
            break
        }
    }
    at
}

fn main() -> i64 {
    a: i64[200] := [0; 200]
    b: i64[200] := [0; 200]
    o: i64[200] := [0; 200]
    k: u32[200] := [0u32; 200]
    for i in 0..200 {
        a[i] = i * 7 - 300
        b[i] = 1000 - i * 3
        k[i] = u32(i) *% 12345u32
    }
    __BODY__
    0
}
"""


def run(d, name, body):
    src, out, cfile = Path(d, f"{name}.zc"), Path(d, name), Path(d, f"{name}.c")
    src.write_text(PROGRAM.replace("__BODY__", body))
    built = subprocess.run(ZC + [str(src), "-o", str(out)], cwd=ROOT, capture_output=True, text=True)
    assert built.returncode == 0, built.stderr[-900:]
    subprocess.run(ZC + [str(src), "--emit-c", str(cfile)], cwd=ROOT, capture_output=True, check=True)
    return subprocess.run([str(out)], capture_output=True, text=True), cfile.read_text()


def main() -> int:
    a = [i * 7 - 300 for i in range(N)]
    b = [1000 - i * 3 for i in range(N)]
    k = [(i * 12345) % 2**32 for i in range(N)]
    body, want = [], []
    for n in LENGTHS:
        body.append(f'print_i64(c"dot", dot(a[0..{n}], b[0..{n}]))')
        want.append(sum(x * y for x, y in zip(a[:n], b[:n])))
        body.append(f'print_i64(c"mix", i64(mix(k[0..{n}])))')
        want.append(sum(x * 2654435761 for x in k[:n]) % 2**32)
        body.append(f"scale(o[0..200], a[0..200], {n})")
        body.append('print_i64(c"scale", dot(o[0..200], b[0..200]))')
        o = [x * 3 + 1 if i < n else 0 for i, x in enumerate(a)]
        # `o` keeps what earlier, shorter calls wrote; lengths only grow
        want.append(sum(x * y for x, y in zip(o, b)))
    body.append('print_i64(c"calls", calls(a[0..200]))')
    want.append(sum(x + 1 for x in a))
    body.append('print_i64(c"first", first(a[0..200], 400))')
    want.append(a.index(400))

    failed = []
    with tempfile.TemporaryDirectory() as d:
        done, c_text = run(d, "ok", "\n    ".join(body))
        got = [int(line.split(":")[1]) for line in done.stdout.split("\n") if ":" in line]
        if done.returncode != 0 or got != want:
            failed.append(f"results differ (exit {done.returncode}): {got} != {want}")
        for name, cloned in (("dot", True), ("scale", True), ("mix", True), ("calls", False), ("first", False)):
            if (f"zc_fn_{name}__avx2(" in c_text) != cloned:
                failed.append(f"{name}: expected {'two copies' if cloned else 'one copy'}")
        # overflow in the last element, and an index past the end, on both paths
        for n in (31, 200):
            for label, trap_body in (
                ("overflow", f'a[{n - 1}] = 4611686018427387904\n    b[{n - 1}] = 4\n    '
                             f'print_i64(c"dot", dot(a[0..{n}], b[0..{n}]))'),
                ("bounds", f'scale(o[0..{n}], a[0..200], {n + 1})'),
            ):
                done, _ = run(d, f"{label}{n}", trap_body)
                if done.returncode == 0:
                    failed.append(f"{label} at length {n}: no trap, got {done.stdout!r}")
    for f in failed:
        print("FAIL", f)
    print("OK" if not failed else f"{len(failed)} failures")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
