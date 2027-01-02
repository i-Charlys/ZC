"""A loop that compares two spans element by element: one `memcmp` when they are
equal, and the loop as written, traps included, when they are not."""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

SRC = """fn same(a: const u8[], b: const u8[]) -> bool {
    if a.len != b.len { return false }
    for i in 0..a.len {
        if a[i] != b[i] { return false }
    }
    true
}
fn first_diff(a: const i64[], b: const i64[], p: i64, q: i64, n: i64) -> i64 {
    at := 100
    for i in 0..n {
        if a[p + i] != b[i + q] { at = i; break }
    }
    at
}
fn main() -> i64 {
    s := [97u8, 98u8, 99u8, 97u8, 98u8, 100u8]
    if !same(s[0..2], s[3..5]) { return 1 }
    if same(s[0..3], s[3..6]) { return 2 }
    if !same(s[0..0], s[6..6]) { return 3 }
    a := [5, 6, 7, 8]
    b := [6, 7, 9, 8]
    if first_diff(a[0..4], b[0..4], 1, 0, 2) != 100 { return 4 }
    if first_diff(a[0..4], b[0..4], 1, 0, 3) != 2 { return 5 }
    if first_diff(a[0..4], b[0..4], 3, 3, 1) != 100 { return 6 }
    if first_diff(a[0..4], b[0..4], 9, 9, 0) != 100 { return 7 }
    0
}
"""

# Out of the slice: the loop as written stops where it did.
TRAPS = [
    "first_diff(a[0..4], b[0..4], 1, 0, 4)",
    "first_diff(a[0..4], b[0..4], 0 - 1, 0 - 1, 1)",
    "first_diff(a[0..4], b[0..2], 1, 0, 3)",
]
BUILDS = [[], ["--opt", "O0"]] + ([] if sys.platform == "win32" else [["--sanitize", "ubasan"]])


def build(source: str, work: Path, flags: list) -> Path:
    (work / "p.zc").write_text(source)
    built = subprocess.run(
        [sys.executable, "-B", "-m", "zclang", str(work / "p.zc"), "-o", str(work / "p"), *flags],
        cwd=ROOT, capture_output=True, text=True,
    )
    assert built.returncode == 0, built.stderr
    return work / "p"


def test_span_compare():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for flags in BUILDS:
            binary = build(SRC, work, flags)
            assert subprocess.run([str(binary)]).returncode == 0, flags
        for call in TRAPS:
            source = SRC[: SRC.index("fn main")] + (
                "fn main() -> i64 {\n    a := [5, 6, 7, 8]\n    b := [6, 7, 8, 9]\n"
                f"    _x := {call}\n    0\n}}\n"
            )
            run = subprocess.run([str(build(source, work, []))], capture_output=True, text=True)
            assert run.returncode != 0 and "trap" in run.stderr, (call, run.returncode, run.stderr)
        emitted = work / "e.c"
        build(SRC, work, ["--emit-c", str(emitted)])
        assert emitted.read_text().count("if (!zc_rt_spans_equal(") == 2


if __name__ == "__main__":
    test_span_compare()
    print("ok test_span_compare")
