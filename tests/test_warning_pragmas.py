#!/usr/bin/env python3
"""A correct program must compile: gcc may not turn a value-range warning on a
loop copy that never runs into an error, with or without a precompiled header."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# gcc 13 reports `array subscript [2147483649, ...] is outside array bounds`
SRC = '''
import "std/io"
import "std/env"

// a value gcc knows nothing about
fn arg() -> i64 {
    buf := [0u8; 32]
    switch arg_copy(1, buf[0..32]) { Ok(_) => {}, Err(_) => { return 0 } }
    v := 0i64
    for i in 0..32 {
        if buf[i] == 0u8 { break }
        v = v * 10 + i64(buf[i] - 48u8)
    }
    v
}

fn matching(s: u8[], t: u8[], q: i64) -> i64 {
    n := q
    for k in 0..q {
        if s[q + k] != t[0 + k] {
            break
        }
        n += 1
    }
    n
}

fn main() -> i64 {
    s := [0u8; 128]
    t := [0u8; 128]
    q := arg()
    print_i64("n", matching(s[0..128], t[0..128], q))
    0
}
'''


def main() -> int:
    failed = 0
    with tempfile.TemporaryDirectory() as d:
        src = Path(d) / "w.zc"
        src.write_text(SRC)
        for name, env in (("no precompiled header", {"ZC_NO_PCH": "1"}), ("precompiled header", {})):
            full = dict(os.environ, ZC_RT_CACHE_DIR=str(Path(d) / "cache"), **env)
            exe = Path(d) / "w"
            p = subprocess.run(
                [sys.executable, "-B", "-m", "zclang", str(src), "-o", str(exe), "--march", "native", "--cc", "gcc"],
                cwd=ROOT, env=full, capture_output=True, text=True,
            )
            ok = p.returncode == 0
            if ok:
                out = subprocess.run([str(exe), "4"], capture_output=True, text=True).stdout
                ok = out.strip() == "n: 8"
            print(f"[{'PASS' if ok else 'FAIL'}] {name}")
            if not ok:
                print((p.stderr + p.stdout)[-800:])
                failed += 1
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
