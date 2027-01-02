"""A `flow_read` loop that only adds up runs in the threads that read: same totals as the
loop as written, same errors; a loop that does not fit stays as it was and says why."""
from __future__ import annotations

import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]

PROGRAM = r"""import "std/flow"
import "std/fs"
import "std/io"
import "std/span"

fn weight(s: const u8[]) -> u64 {
    sum := 0u64
    for i in 0..len(s) { sum += u64(s[i]) }
    sum
}

table Seen [cap 64] {
    state Live { n: u64 }
}

// `#[caps()]` and the check of `par` let this through: the rewrite must not
#[caps()]
fn note(x: u64) -> u64 {
    _h := Seen.spawn_Live(x)
    x
}

fn run(out: u64[]) -> u32 ! i32 {
    mem := span_new(65536u64)?
    assert(span_widen(mem, 65536u64), "buffer")
    buf := span_bytes(mem)
    small := [0u8; 4096]
    f := flow_open("PATH")?
    BEFORE
    bytes := 0u64
    lines := 0u64
    sum := 0u64
    for _k in 0..BOUND {
        n := flow_read(f, buf)?
        if n == 0i64 => stop
        bytes += u64(n)
        for i in 0..n {
            if buf[i] == '\n' => lines += 1u64
        }
        sum = sum +% weight(buf[0..n])
        BODY
    }
    AFTER
    flow_close(f)
    span_close(mem)
    out[0] = bytes
    out[1] = lines
    out[2] = sum
    Ok(0u32)
}

#[caps(fs, ffi, stdout)]
fn main() -> i32 {
    out := [0u64; 4]
    code := match run(out) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    print_i64(c"bytes", i64(out[0]))
    print_i64(c"lines", i64(out[1]))
    print_i64(c"sum", i64(out[2]))
    print_i64(c"code", i64(code))
    0
}
"""


def run(d: pathlib.Path, path: str, before: str = "", body: str = "", after: str = "",
        bound: int = 100000000, buffer: str = "span_bytes(mem)") -> tuple[list[int], str, bool]:
    """(bytes, lines, sum, code), the compiler's messages, whether the loop moved."""
    source = (PROGRAM.replace("PATH", path).replace("BEFORE", before).replace("BODY", body)
              .replace("AFTER", after).replace("BOUND", str(bound)).replace("span_bytes(mem)", buffer))
    (d / "t.zc").write_text(source)
    built = subprocess.run(ZC_BIN + ["t.zc", "-o", "t", "--emit-c", "t.c"], capture_output=True, text=True, cwd=str(d))
    assert built.returncode == 0, built.stdout + built.stderr
    ran = subprocess.run([str(d / "t")], capture_output=True, text=True, cwd=str(d), timeout=120)
    assert ran.returncode == 0, (ran.returncode, ran.stdout, ran.stderr)
    said = built.stdout + built.stderr
    return [int(line.split()[-1]) for line in ran.stdout.splitlines()][-4:], said, "= zc_flow_sum(" in (d / "t.c").read_text()


def totals(data: bytes) -> list[int]:
    return [len(data), data.count(b"\n"), sum(data), 0]


def test_flow_loops() -> None:
    if not sys.platform.startswith("linux"):
        return
    rng = random.Random(2)
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)

        def lines(size: int) -> bytes:
            out, total = [], 0
            while total < size:
                line = bytes([rng.randrange(32, 127)]) * rng.choice([0, 1, 7, 80, 80, 3000]) + b"\n"
                out.append(line)
                total += len(line)
            return b"".join(out)

        one = lines(40_000_000) + b"no newline"  # many slots, cut anywhere
        (d / "one").write_bytes(one)
        got, said, moved = run(d, "one")
        assert moved and got == totals(one), (moved, got, totals(one), said)

        (d / "many").mkdir()
        want = []
        for i in range(600):
            part = lines(rng.choice([1, 100, 4000, 30000])) if i != 300 else lines(9_000_000)
            if i % 97 == 0:
                part = b""
            if i % 11 == 0:
                part += b"tail"
            (d / "many" / f"f{i:04d}").write_bytes(part)
            want.append(part if not part or part.endswith(b"\n") else part + b"\n")
        got, said, moved = run(d, "many")
        assert moved and got == totals(b"".join(want)), (got, said)

        # a buffer that is an array, and a `stop` that only leaves a loop of the body
        inner = "for i in 0..n {\n            if buf[i] == '\\n' => stop\n            sum = sum +% 0u64\n        }"
        got, said, moved = run(d, "many", body=inner, buffer="[0u8; 65536]")
        assert moved and got == totals(b"".join(want)), (got, said)

        # lines already taken by flow_read before the loop: the loop gets the rest
        got, said, moved = run(d, "one", before="first := flow_read(f, small)?\n    assert(first > 0i64, \"head\")")
        head = one[: one.rfind(b"\n", 0, 4096) + 1]
        assert moved and got == totals(one[len(head):]), (got, totals(one[len(head):]), said)

        # the same errors: a line longer than the buffer, a file changed after the opening
        (d / "long").write_bytes(b"a\n" * 100 + b"z" * 70_000 + b"\n" + b"a\n" * 2_000_000)
        got, said, moved = run(d, "long")
        assert moved and got[3] == -90, got
        (d / "edit").write_bytes(b"y\n" * 100_000)
        got, said, moved = run(d, "edit", before='assert(fs_write_file("edit", "new\\n")? > 0i64, "spoil")')
        assert moved and got[3] in (-116, -61), got

        # loops that must stay as written, and still give the totals
        (d / "few").write_bytes(lines(300_000))
        plain = totals((d / "few").read_bytes())
        refused = {
            "a total is read inside the loop": dict(body="if lines > 5u64 => sum = sum +% 0u64"),
            "lives outside the loop": dict(before="seen := [0u64; 2]", body="seen[0] += 1u64"),
            "can leave the loop": dict(body="if bytes > 99999999u64 => stop"),
            "from outside the loop": dict(before="step := 0u64", body="bytes = bytes +% step"),
            "capability": dict(body='print_i64(c"piece", n)'),
            "declared in this function as `u64`": dict(before="odd := 0u32", body="odd += 1u32", after="assert(odd > 0u32, \"x\")"),
            "could end it before": dict(bound=100000),
            "also used outside": dict(after="assert(buf[0] >= 0u8, \"x\")"),
            "reaches the table `Seen`": dict(body="sum = sum +% note(1u64) *% 0u64"),
        }
        for why, change in refused.items():
            got, said, moved = run(d, "few", **change)
            assert not moved and got == plain, (why, moved, got, plain)
            assert "W5002" in said and why in said, (why, said)

        # a rule written by hand runs on several threads too
        (d / "hand.zc").write_text(
            PROGRAM.split("fn run(")[0]
            + """#[caps()]
fn counts(lines: const u8[], totals: u64[]) {
    totals[0] += note(u64(len(lines)))
}

fn main() -> i32 ! i32 {
    f := flow_open("x")?
    t := [0u64; 1]
    b := [0u8; 64]
    _ := flow_sum(f, counts, t, b)
    flow_close(f)
    0
}
"""
        )
        built = subprocess.run(ZC_BIN + ["hand.zc", "-o", "hand", "--emit-c", "hand.c"], capture_output=True, text=True, cwd=str(d))
        assert built.returncode != 0 and "cannot use the table `Seen`" in built.stdout + built.stderr, built


if __name__ == "__main__":
    test_flow_loops()
    print("PASS test_flow_loops")
