"""A named function can be passed where a `fn(..)` is expected."""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

RUNS = """struct P { x: i64, y: i64 }
fn lt(a: i64, b: i64) -> bool { a < b }
fn pick(a: i64, b: i64, f: fn(i64, i64) -> bool) -> i64 { if f(a, b) { a } else { b } }
fn twice(x: i64) -> i64 { x * 2 }
fn apply(f: fn(i64) -> i64, v: i64) -> i64 { f(v) }
fn seven() -> i64 { 7 }
fn call0(f: fn() -> i64) -> i64 { f() }
fn sum(p: P) -> i64 { p.x + p.y }
fn onp(f: fn(P) -> i64) -> i64 { f(P { x: 1, y: 2 }) }
fn first(s: const u8[]) -> u8 { s[0] }
fn onb(f: fn(const u8[]) -> u8, s: const u8[]) -> u8 { f(s) }
fn nothing(x: i64) { _y := x }
fn run(f: fn(i64) -> unit) { f(1) }
fn main() -> i64 {
    if pick(2, 1, lt) != 1 { return 1 }
    if apply(twice, 21) != 42 { return 2 }
    g: fn(i64) -> i64 := twice
    if g(4) != 8 { return 3 }
    twice := 5
    if apply(g, twice) != 10 { return 4 }
    if call0(seven) != 7 { return 5 }
    if onp(sum) != 3 { return 6 }
    b := [9u8, 8u8]
    if onb(first, b[0..2]) != 9u8 { return 7 }
    run(nothing)
    0
}
"""

# A function reached through its name is still a call of it: no way round the
# termination check, and `&` parameters do not fit a `fn(..)` type.
REFUSED = {
    "E5001": """fn apply(f: fn(i64) -> i64, v: i64) -> i64 { f(v) }
fn r(n: i64) -> i64 { apply(r, n + 1) }
fn main() -> i64 { r(0) }
""",
    "E2001": """fn bump(x: &i64) { x += 1 }
fn apply(f: fn(i64) -> unit) { f(1) }
fn main() -> i64 { apply(bump) ; 0 }
""",
}


def zc(source: str, work: Path):
    (work / "p.zc").write_text(source)
    return subprocess.run(
        [sys.executable, "-B", "-m", "zclang", str(work / "p.zc"), "-o", str(work / "p")],
        cwd=ROOT, capture_output=True, text=True,
    )


def test_fn_as_value():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        built = zc(RUNS, work)
        assert built.returncode == 0, built.stderr
        assert subprocess.run([str(work / "p")]).returncode == 0
        for code, source in REFUSED.items():
            built = zc(source, work)
            assert built.returncode != 0 and code in built.stderr, (code, built.stderr)


if __name__ == "__main__":
    test_fn_as_value()
    print("ok test_fn_as_value")
