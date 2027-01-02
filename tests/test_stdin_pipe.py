#!/usr/bin/env python3
"""Standard input behind a slow pipe.

`stdin_read` fills its buffer: it must wait for the pieces and short only at the end,
as a program that calls it once relies on. `stdin_read_some` and `stdin_next_line`
give back what has arrived while the input is still open. The two kinds of call taken
in turn must still see every byte once, in order."""
import os
import select
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]

# one call, for the whole input
ONCE = """import "std/io"

fn run() -> i32 ! i32 {
    buf := [0u8; 4096]
    got := i64(stdin_read(buf)?)
    stdout_write(buf[0..got])?
    Ok(0i32)
}

fn main() -> i64 { switch run() { Ok(_) => 0, Err(_) => 1, } }
"""

# each line back as soon as it is whole, between brackets
LINES = """import "std/io"
import "std/lines"

fn run() -> i32 ! i32 {
    buf := [0u8; 64]
    r := line_reader()
    for _n in 0..1000000000 {
        line := stdin_next_line(&r, buf)?
        if line.len < 0 { stop }
        stdout_write(b"[")?
        stdout_write(buf[line.at..line.at + line.len])?
        stdout_write(b"]")?
    }
    stdout_write(b"end")?
    Ok(0i32)
}

fn main() -> i64 { switch run() { Ok(_) => 0, Err(_) => 1, } }
"""

# one byte, seven, then a large buffer, with both calls
MIXED = """import "std/io"

fn run() -> i32 ! i32 {
    one := [0u8; 1]
    big := [0u8; 131072]
    for _turn in 0..1000000000 {
        a := i64(stdin_read_some(one)?)
        if a == 0 { stop }
        stdout_write(one[0..a])?
        b := i64(stdin_read(big[0..7])?)
        stdout_write(big[0..b])?
        c := i64(stdin_read_some(big)?)
        stdout_write(big[0..c])?
        d := i64(stdin_read(big[0..100000])?)
        stdout_write(big[0..d])?
    }
    Ok(0i32)
}

fn main() -> i64 { switch run() { Ok(_) => 0, Err(_) => 1, } }
"""


def build(d: Path, name: str, program: str) -> Path:
    source = d / f"{name}.zc"
    source.write_text(program)
    exe = d / name
    done = subprocess.run(ZC + [str(source), "-o", str(exe)], cwd=ROOT, capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f"{name} did not build:\n{done.stdout}{done.stderr}")
    return exe


def start(exe: Path):
    return subprocess.Popen([str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0)


def take(p, want: int) -> bytes:
    got = b""
    while len(got) < want and select.select([p.stdout], [], [], 20)[0]:
        part = os.read(p.stdout.fileno(), 1 << 16)
        if not part:
            break
        got += part
    return got


def main() -> int:
    if os.name == "nt":
        print("SKIP: Windows keeps the buffered read")
        return 0
    failed = []
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)

        p = start(build(d, "once", ONCE))
        pieces = (b"un\n", b"deux\n", b"trois\n")
        for piece in pieces:
            p.stdin.write(piece)
            time.sleep(0.3)
        p.stdin.close()
        got = p.stdout.read()
        p.wait(timeout=20)
        if got != b"".join(pieces):
            failed.append(f"one stdin_read behind a slow pipe gave {got!r}")

        p = start(build(d, "lines", LINES))
        steps = (
            (b"un\n", b"[un]"),
            (b"de", b""),
            (b"ux\n\ntro", b"[deux][]"),
            (b"is\n" + b"x" * 63 + b"\n", b"[trois][" + b"x" * 63 + b"]"),
            (b"fin", b""),
        )
        for sent, want in steps:
            p.stdin.write(sent)
            got = take(p, len(want))
            if got != want:
                failed.append(f"lines: sent {sent!r}, got {got!r}, want {want!r} with the input open")
                p.kill()
                break
            time.sleep(0.05)
        else:
            p.stdin.close()
            got = p.stdout.read()
            if got != b"[fin]end":
                failed.append(f"lines: at the end got {got!r}")
        p.wait(timeout=20)
        long_line = subprocess.run([str(d / "lines")], input=b"y" * 64 + b"\n", capture_output=True, timeout=20)
        if long_line.returncode != 1:
            failed.append(f"lines: a line longer than the buffer gave rc {long_line.returncode}")

        exe = build(d, "mixed", MIXED)
        data = bytes((i * 131 + i // 997) % 256 for i in range(1_000_000))
        done = subprocess.run([str(exe)], input=data, capture_output=True, timeout=60)
        if done.returncode or done.stdout != data:
            failed.append(f"mixed calls: rc {done.returncode}, {len(done.stdout)} bytes of {len(data)}")
    for line in failed:
        print("FAIL", line)
    print("FAILED" if failed else "OK")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
