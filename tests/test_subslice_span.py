#!/usr/bin/env python3
"""`a[x..x + n]` is checked by one test in place of the overflow check of `x + n` and
the two bound checks. It must stop on exactly the same inputs and give the same slice
otherwise, for signed and unsigned 64-bit bounds. Narrower bounds keep their own
overflow check."""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]
LEN = 10
HI = 2**63 - 1

PROGRAM = """import "std/io"
import "std/string"

fn sum(s: const u8[]) -> i64 {
    acc := 0
    for i in 0..s.len { acc = acc *% 31 +% i64(s[i]) }
    acc *% 31 +% s.len
}

fn signed(const text: u8[], x: i64, n: i64) -> i64 { sum(text[x..x + n]) }
fn unsigned(const text: u8[], x: u64, n: u64) -> i64 { sum(text[x..x + n]) }
fn narrow(const text: u8[], x: u8, n: u8) -> i64 { sum(text[x..x + n]) }

// -1 stands for the largest u64, -2 for the one before
fn wide(v: i64) -> u64 {
    if v == -1 { 18446744073709551615u64 } else if v == -2 { 18446744073709551614u64 } else { u64(v) }
}

fn run() -> i32 ! i32 {
    buf := [0u8; 128]
    got := i64(stdin_read(buf)?)
    nums := [0; 3]
    count := 0
    start := 0
    for i in 0..got {
        if buf[i] == ' ' && count < 3 {
            nums[count] = str_parse_i64(buf[start..i])?
            count += 1
            start = i + 1
        }
    }
    text := b"abcdefghij"
    out := if nums[0] == 0 { signed(text, nums[1], nums[2]) }
           else if nums[0] == 1 { unsigned(text, wide(nums[1]), wide(nums[2])) }
           else { narrow(text, u8(nums[1]), u8(nums[2])) }
    print_i64(c"out", out)
    Ok(0i32)
}

fn main() -> i64 { switch run() { Ok(_) => 0, Err(_) => 2, } }
"""


def model(data: bytes) -> int:
    acc = 0
    for byte in data:
        acc = (acc * 31 + byte) % 2**64
    acc = (acc * 31 + len(data)) % 2**64
    return acc - 2**64 if acc >= 2**63 else acc


def main() -> int:
    text = b"abcdefghij"
    signed = (-HI - 1, -HI, -LEN, -1, 0, 1, LEN - 1, LEN, LEN + 1, 2**32, HI - 1, HI)
    unsigned = (-1, -2, 0, 1, LEN - 1, LEN, LEN + 1, 2**32, HI)
    cases = [(0, x, n) for x in signed for n in signed]
    cases += [(1, x, n) for x in unsigned for n in unsigned]
    cases += [(2, x, n) for x in (0, 5, 10, 200, 255) for n in (0, 5, 10, 60, 255)]
    failed, traps = [], 0
    with tempfile.TemporaryDirectory() as d:
        source = Path(d) / "s.zc"
        source.write_text(PROGRAM)
        c_file = Path(d) / "s.c"
        subprocess.run(ZC + [str(source), "--emit-c", str(c_file), "-o", str(Path(d) / "x")],
                       cwd=ROOT, capture_output=True, check=True)
        emitted = c_file.read_text()
        for name, merged in (("signed", True), ("unsigned", True), ("narrow", False)):
            # the definition, which some builds name `..__body`
            start = re.search(rf"zc_fn_{name}(__body)?\([^;\n]*\{{\n", emitted).start()
            body = emitted[start:emitted.index("\n}\n", start)]
            if ("zc_rt_check_span(" in body) != merged:
                failed.append(f"{name}: expected {'one test' if merged else 'the separate checks'}")
        for cc in [c for c in ("gcc", "clang") if shutil.which(c)]:
            exe = str(Path(d) / f"s_{cc}")
            build = subprocess.run(ZC + [str(source), "--cc", cc, "-o", exe], cwd=ROOT,
                                   capture_output=True, text=True)
            if build.returncode != 0:
                failed.append(f"{cc}: build: {build.stdout}{build.stderr}")
                continue
            for mode, x, n in cases:
                a, b = x, n
                if mode == 1:
                    a, b = (v % 2**64 if v < 0 else v for v in (x, n))
                ok = 0 <= a and 0 <= b and a + b <= LEN
                run = subprocess.run([exe], input=f"{mode} {x} {n} ", capture_output=True,
                                     text=True, timeout=60)
                want = f"out: {model(text[a:a + b])}\n" if ok else None
                traps += not ok
                if ok and (run.returncode != 0 or run.stdout != want):
                    failed.append(f"{cc} {mode} {x} {n}: rc={run.returncode} {run.stdout!r} != {want!r} {run.stderr[:200]}")
                if not ok and (run.returncode in (0, 2) or "trap" not in run.stderr or run.stdout):
                    failed.append(f"{cc} {mode} {x} {n}: did not trap: rc={run.returncode} {run.stdout!r} {run.stderr[:200]}")
    if failed:
        print("\n".join(failed[:20]))
        print(f"{len(failed)} failures")
        return 1
    print(f"OK ({len(cases)} cases, {traps} traps over both compilers)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
