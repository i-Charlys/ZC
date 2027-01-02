"""An inner `while` that is sure to run moves the outer loop forward: the usual
way to split a text into words ends, and the loops that might not stay refused."""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

PROGRAM = """fn words(s: u8[], t: const u8[]) -> i64 {
    n := 0
    i := 0
    while i < s.len {
        GUARD
        BETWEEN
        while INNER {
            BODY
        }
        n += 1
    }
    n
}
fn main() -> i64 {
    a := [97u8, 32u8, 32u8, 98u8, 99u8, 32u8]
    b := [1u8, 32u8, 3u8, 4u8, 5u8, 6u8]
    if words(a[0..6], b[0..6]) != 2 { return 1 }
    0
}
"""

SPACE = "if s[i] == ' ' { i += 1 ; continue }"
WORD = "i < s.len && s[i] != ' '"
STEP = "i += 1"
# (guard, statements between, inner condition, inner body)
ENDS = [
    (SPACE, "", WORD, STEP),
    ("if s[i] == ' ' || s[i] == 0u8 { i += 1 ; continue }", "start := i", WORD, STEP),
    ("if i >= s.len { break }\n" + SPACE, "", WORD, STEP),
]
# Each of these can leave `i` where it was, for ever.
MAY_NOT_END = [
    ("", "", WORD, STEP),
    (SPACE, "i += 0", WORD, STEP),
    (SPACE, "s[i] = 32u8", WORD, STEP),
    ("if t[i] == ' ' { i += 1 ; continue }", "", WORD, STEP),
    ("if s[i] == ' ' { i += 1 }", "", WORD, STEP),
    ("if s[i] == ' ' && t[i] == ' ' { i += 1 ; continue }", "", WORD, STEP),
    (SPACE, "i := 3", WORD, STEP),
    (SPACE, "", WORD + " && t[i] != 1u8", STEP),
    (SPACE, "", WORD, "if s[i] == 98u8 { break }\n" + STEP),
    (SPACE, "", WORD, "if s[i] == 98u8 { continue }\n" + STEP),
    (SPACE, "", WORD, "if s[i] == 97u8 { i += 1 }"),
]


def zc(parts: tuple, work: Path):
    source = PROGRAM
    for mark, text in zip(("GUARD", "BETWEEN", "INNER", "BODY"), parts):
        source = source.replace(mark, text)
    (work / "p.zc").write_text(source)
    return subprocess.run(
        [sys.executable, "-B", "-m", "zclang", str(work / "p.zc"), "-o", str(work / "p")],
        cwd=ROOT, capture_output=True, text=True,
    )


def test_inner_loop_progress():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for parts in ENDS:
            built = zc(parts, work)
            assert built.returncode == 0, (parts, built.stderr)
            assert subprocess.run([str(work / "p")], timeout=10).returncode == 0, parts
        for parts in MAY_NOT_END:
            built = zc(parts, work)
            assert built.returncode != 0 and "E5001" in built.stderr, (parts, built.stderr)


if __name__ == "__main__":
    test_inner_loop_progress()
    print("ok test_inner_loop_progress")
