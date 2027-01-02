#!/usr/bin/env python3
"""`stdin_read` gives back what has arrived without waiting to fill its buffer, so the
last command of a pipe answers while its source is still open. One-byte and large reads
taken in turn must still see every byte once, in order."""
import os
import select
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]

PROGRAM = """import "std/io"

fn run() -> i32 ! i32 {
    one := [0u8; 1]
    big := [0u8; 131072]
    for _turn in 0..1000000000 {
        a := i64(stdin_read(one)?)
        if a == 0 { stop }
        stdout_write(one[0..a])?
        b := i64(stdin_read(big[0..7])?)
        stdout_write(big[0..b])?
        c := i64(stdin_read(big)?)
        stdout_write(big[0..c])?
    }
    Ok(0i32)
}

fn main() -> i64 { switch run() { Ok(_) => 0, Err(_) => 1, } }
"""


def take(out: int, want: int) -> bytes:
    got = b""
    while len(got) < want and select.select([out], [], [], 20)[0]:
        part = os.read(out, 1 << 16)
        if not part:
            break
        got += part
    return got


def main() -> int:
    if os.name == "nt":
        print("SKIP: Windows keeps the buffered read")
        return 0
    failed = []
    with tempfile.TemporaryDirectory() as d:
        source = Path(d) / "echo.zc"
        source.write_text(PROGRAM)
        exe = Path(d) / "echo"
        subprocess.run(ZC + [str(source), "-o", str(exe)], cwd=ROOT, capture_output=True, check=True)
        p = subprocess.Popen([str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, bufsize=0)
        # each piece must come back while the input stays open
        for piece in (b"a\n", b"bonjour\n", b"x" * 40 + b"\n"):
            p.stdin.write(piece)
            got = take(p.stdout.fileno(), len(piece))
            if got != piece:
                failed.append(f"sent {piece!r}, got {got!r} before the input closed")
                break
        p.stdin.close()
        p.kill() if failed else None
        p.wait(timeout=20)
        data = bytes((i * 131 + i // 997) % 256 for i in range(1_000_000))
        done = subprocess.run([str(exe)], input=data, capture_output=True, timeout=60)
        if done.returncode or done.stdout != data:
            failed.append(f"large input: rc {done.returncode}, {len(done.stdout)} bytes of {len(data)}")
    for line in failed:
        print("FAIL", line)
    print("FAILED" if failed else "OK")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
