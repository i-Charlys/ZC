#!/usr/bin/env python3
"""Scalar pipes keep every value in order, at capacities on both sides of each
choice the generator makes: one message per 64 B line up to 1024, four above,
the buffer on the stack, static or in the region."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STREAM = """
fn pass(n: i64) -> i64 {
    ch := pipe i64[CAP]
    let (_sent, bad): (i64, i64) = parallel(
        {
            for i in 0..n {
                ch.send(i * 3 + 1)
            }
            n
        },
        {
            wrong := 0
            for i in 0..n {
                switch ch.recv() {
                    Some(x) => {
                        if x != i * 3 + 1 { wrong += 1 }
                    }
                    None => {
                        wrong += 1
                    }
                }
            }
            wrong
        },
        (),
    )
    bad
}

fn full_and_empty() -> i64 {
    ch := pipe i64[CAP]
    switch ch.try_recv() {
        Some(_) => return 1
        None => {}
    }
    sent := 0
    for i in 0..100000 {
        if !try_send(ch, i) { stop }
        sent += 1
    }
    if sent != HOLDS => return 2
    got := 0
    for i in 0..100000 {
        switch ch.try_recv() {
            Some(x) => {
                if x != i { return 3 }
                got += 1
            }
            None => {
                stop
            }
        }
    }
    if got != sent => return 4
    0
}

fn main() -> i64 {
    if pass(200000) != 0 => return 10
    full_and_empty()
}
"""


def _run(src: str, sanitize: str) -> None:
    with tempfile.TemporaryDirectory(prefix="zc_pipe_") as td:
        path = Path(td) / "p.zc"
        out = Path(td) / ("p.exe" if sys.platform == "win32" else "p")
        path.write_text(src, encoding="utf-8")
        flags = [] if sys.platform == "win32" or not sanitize else ["--sanitize", sanitize]
        cc = subprocess.run(
            [sys.executable, "-B", str(ROOT / "bin" / "zc"), str(path), "-o", str(out), *flags],
            capture_output=True, text=True, timeout=300,
        )
        assert cc.returncode == 0, cc.stderr
        got = subprocess.run([str(out)], capture_output=True, text=True, timeout=120)
        assert got.returncode == 0, (got.returncode, got.stderr)


def test_scalar_pipes_keep_order_at_every_size() -> None:
    for cap in (1, 2, 256, 1024, 2048, 65536):
        # A pipe holds a power of two, at least two.
        _run(STREAM.replace("CAP", str(cap)).replace("HOLDS", str(max(cap, 2))), "ubsan")
        print(f"[PASS] pipe i64[{cap}]")


if __name__ == "__main__":
    test_scalar_pipes_keep_order_at_every_size()
