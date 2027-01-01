#!/usr/bin/env python3
"""std/span: lists on reserved virtual memory (growable, file-backed, computed on first read)."""

from __future__ import annotations

import pathlib
import signal
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]

LISTS = r"""import "std/span"

#[caps()]
fn double_rule(out: u8[], at: u64, src: const u8[]) {
    for i in 0..len(out) {
        out[i] = src[((at + i as u64) % (len(src) as u64)) as u32] +% 1u8
    }
}

fn check() -> i32 ! i32 {
    // many growable lists side by side: a slice taken early stays good
    a := span_new(1073741824u64)?
    b := span_new(1073741824u64)?
    assert(span_push(a, "hello "), "push a")
    early := span_bytes(a)
    for i in 0..200000 {
        assert(span_push(b, "0123456789"), "push b")
        assert(span_push(a, "x"), "push a")
    }
    assert(span_len(a) == 200006u64, "len a")
    assert(span_len(b) == 2000000u64, "len b")
    assert(len(early) == 6, "early len")
    assert(early[0] == 104u8, "early still there")

    // a computed list of 1 GiB: only what is read is computed
    c := span_computed(1073741824u64, double_rule, span_bytes(b))
    assert(span_ok(c), "computed")
    cv := span_bytes(c)
    assert(cv[0] == 49u8, "first")
    assert(cv[1000000001] == 50u8, "far")
    // computed from a computed list: faults nest
    d := span_computed(1048576u64, double_rule, span_bytes(c))
    assert(span_bytes(d)[700000] == 50u8, "nested")

    // the file is the start of the list; the disk is not touched
    f := span_file("file.txt", 100000u64)?
    assert(span_len(f) == 10u64, "file len")
    assert(span_push(f, "tail"), "append")
    fb := span_bytes(f)
    assert(fb[0] == 97u8 && fb[10] == 116u8, "file then tail")
    fb[0] = 65u8

    small := span_new(8u64)?
    assert(!span_push(small, "123456789"), "no room")
    assert(span_push(small, "12345678"), "exact room")

    span_close(small)
    span_close(f)
    span_close(d)
    span_close(c)
    span_close(b)
    assert(span_len(b) == 0u64, "closed")
    span_close(b)
    span_close(a)
    Ok(0)
}

pub fn main() -> i32 {
    match check() {
        Ok(v) => { v }
        Err(e) => { e }
    }
}
"""

WRITE_TO_COMPUTED = r"""import "std/span"

#[caps()]
fn same(out: u8[], at: u64, src: const u8[]) {
    for i in 0..len(out) {
        out[i] = src[(at + i as u64) % (len(src) as u64)]
    }
}

pub fn main() -> i32 {
    match span_new(16u64) {
        Ok(a) => {
            assert(span_push(a, "ab"), "push")
            c := span_computed(1000000u64, same, span_bytes(a))
            v := span_bytes(c)
            assert(v[5] == 98u8, "read")
            v[5] = 1u8
            return 7
        }
        Err(e) => { return e }
    }
}
"""

USE_AFTER_CLOSE = r"""import "std/span"

pub fn main() -> i32 {
    match span_new(16u64) {
        Ok(a) => {
            assert(span_push(a, "ab"), "push")
            v := span_bytes(a)
            span_close(a)
            return v[0] as i32
        }
        Err(e) => { return e }
    }
}
"""

RULE_WITHOUT_CAPS = r"""import "std/span"

fn loud(out: u8[], at: u64, src: const u8[]) {
    out[0] = src[0]
}

pub fn main() -> i32 {
    match span_new(16u64) {
        Ok(a) => {
            c := span_computed(10u64, loud, span_bytes(a))
            span_close(c)
            return 0
        }
        Err(e) => { return e }
    }
}
"""


def build(d: pathlib.Path, name: str, text: str) -> subprocess.CompletedProcess[str]:
    (d / f"{name}.zc").write_text(text, encoding="utf-8")
    return subprocess.run(ZC_BIN + [f"{name}.zc", "-o", name], capture_output=True, text=True, cwd=str(d))


def test_std_span() -> None:
    if not sys.platform.startswith("linux"):
        return
    with tempfile.TemporaryDirectory() as td:
        d = pathlib.Path(td)
        (d / "file.txt").write_text("abcdefghij", encoding="utf-8")
        for name, text, want in (
            ("lists", LISTS, 0),
            ("write", WRITE_TO_COMPUTED, -signal.SIGSEGV),
            ("closed", USE_AFTER_CLOSE, -signal.SIGSEGV),
        ):
            built = build(d, name, text)
            assert built.returncode == 0, built.stdout + built.stderr
            ran = subprocess.run([str(d / name)], capture_output=True, text=True, cwd=str(d), timeout=60)
            assert ran.returncode == want, (name, ran.returncode, ran.stderr)
        assert (d / "file.txt").read_text(encoding="utf-8") == "abcdefghij", "the disk is not touched"
        refused = build(d, "nocaps", RULE_WITHOUT_CAPS)
        assert refused.returncode != 0 and "span_computed" in refused.stderr, refused.stderr


if __name__ == "__main__":
    test_std_span()
    print("PASS tests/test_std_span.py")
