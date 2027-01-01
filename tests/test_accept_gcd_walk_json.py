#!/usr/bin/env python3
"""Three correct programs ZC used to refuse: Euclid's `while`, a walk over a
tree stored in a slice, and a JSON document of more than 512 tokens. Their
look-alikes that may not end stay refused, and a walk over a pool that loops
stops on a check."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name
# MinGW ships no libasan.
SAN = [] if sys.platform == "win32" else ["--sanitize", "ubasan"]

LOOP = """fn f(x: i64, y: i64, z: i64) -> i64 {{
    a := x
    b := y
    while b != 0 {{
{body}
    }}
    a + z
}}
fn main() -> i32 {{
    if f(1071, 462, 0) != 21 {{ return 1 }}
    0
}}
"""
GCD = """        t := a % b
        a = b
        b = t"""
# None of these is sure to end: the divisor is not what shrinks the counter.
NOT_EUCLID = {
    "a second write": GCD + "\n        b += 1",
    "not a remainder by b": "        t := a % x\n        a = b\n        b = t",
    "skipped by next": "        if a > 0 { a -= 1\n            next }\n" + GCD,
    "only on one path": "        if a > 0 { b = a % b }\n        a -= 1",
    "remainder plus one": "        t := a % b\n        a = b\n        b = t + 1",
}

NODE = """struct Node {
    l: i32
    r: i32
    v: i64
}
"""
TREE = NODE + """fn total(pool: const Node[], n: i32) -> i64 {
    if n < 0i32 { return 0 }
    node := pool[i64(n)]
    node.v + total(pool, node.l) + total(pool, node.r)
}
fn main() -> i32 {
    pool: Node[3] := [Node { l: -1i32, r: -1i32, v: 2 }; 3]
    pool[0] = Node { l: 1i32, r: 2i32, v: 1 }
    %s
    if total(pool[0..3], 0i32) != 5 { return 1 }
    0
}
"""
NOT_A_WALK = {
    "depth grows too": "fn f(s: const Node[], n: i32, d: i64) -> i64 {\n if n < 0i32 or d > 100 { return 0 }\n f(s, s[i64(n)].l, d + 1)\n}\n",
    "counter by reference": "fn f(s: const Node[], n: i32, seen: &i64) {\n if n < 0i32 or seen > 3 { return }\n seen += 1\n f(s, s[i64(n)].l, &seen)\n}\n",
    "writes the slice": "fn f(s: Node[], n: i32) {\n if n < 0i32 { return }\n after := s[i64(n)].l\n s[i64(n)].l = -1i32\n f(s, after)\n}\n",
    "nothing read": "fn f(s: const Node[], n: i64) -> i64 {\n if n > 10 { return 0 }\n f(s, n + 1)\n}\n",
    "read on one path": "fn f(s: const Node[], n: i32) -> i64 {\n if n > 9i32 { return 0 }\n x := if n > 0i32 { s[i64(n)].v } else { 0 }\n x + f(s, n + 2i32)\n}\n",
    "same arguments again": "fn f(s: const Node[], n: i32) -> i64 {\n if n < 0i32 { return 0 }\n x := s[i64(n)].l\n f(s, x) + f(s, n)\n}\n",
    "a RAM budget": "#[ram_budget(100000)]\nfn f(s: const Node[], n: i32) -> i64 {\n if n < 0i32 { return 0 }\n f(s, s[i64(n)].l)\n}\n",
}

# A `let` inside a `decreases(_)` loop used to crash the compiler.
REPEAT = """fn main() -> i32 {
    n := 27
    while n != 1 decreases(_) {
        half := n / 2
        n = if n % 2 == 0 { half } else { 3 * n + 1 }
    }
    0
}
"""

JSON = """import "std/json"

fn main() -> i32 {
    doc: u8[4096] := [' '; 4096]
    head := b"{\\"v\\":["
    for i in 0..head.len { doc[i] = head[i] }
    at := head.len
    for _k in 0..1999 {
        doc[at] = '1'
        doc[at + 1] = ','
        at += 2
    }
    tail := b"1],\\"w\\":7}"
    for i in 0..tail.len { doc[at + i] = tail[i] }
    text := doc[0..at + tail.len]

    // The 512-token tape still says so instead of writing past its end.
    small := json_tape_new()
    r := switch json_parse_tape(text, &small) {
        Ok(_) => 0,
        Err(_) => 1,
    }
    if r != 1 { return 1 }

    tokens: JsonToken[4096] := [JsonToken { kind: JsonKind.Null, start: 0u32, len: 0u32, jump: 0i32 }; 4096]
    count := 0
    err := 0
    n := switch json_parse_into(text, tokens[0..4096], &count, &err) {
        Ok(v) => v,
        Err(_) => 0,
    }
    if n != 2007 || count != 2007 { return 2 }
    w := json_find_key_in(text, tokens[0..4096], count, 0, b"w")
    if w < 0 { return 3 }
    if text[i64(tokens[w].start)] != '7' { return 4 }
    0
}
"""


def zc(d: Path, src: str, *args: str) -> subprocess.CompletedProcess[str]:
    (d / "p.zc").write_text(src, encoding="utf-8")
    return subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), *args], capture_output=True, text=True, timeout=300
    )


def run(d: Path, src: str) -> subprocess.CompletedProcess[str]:
    cc = zc(d, src, "-o", str(d / EXE), *SAN)
    assert cc.returncode == 0, cc.stderr
    got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=30)
    assert "runtime error:" not in got.stderr and "Sanitizer" not in got.stderr, got.stderr
    return got


def refused(d: Path, src: str, *args: str) -> None:
    cc = zc(d, src, "--check-only", *args)
    assert cc.returncode != 0 and "E5001" in cc.stderr, (src, cc.stdout, cc.stderr)


def test_euclid(d: Path) -> None:
    assert run(d, LOOP.format(body=GCD)).returncode == 0
    outer = "    r := 0\n    while b != 0 {"  # the remainder held by a variable from outside
    held = LOOP.format(body="        r = a % b\n        a = b\n        b = r").replace("    while b != 0 {", outer)
    assert run(d, held).returncode == 0
    for body in NOT_EUCLID.values():
        refused(d, LOOP.format(body=body))


def test_walk(d: Path) -> None:
    assert run(d, TREE % "").returncode == 0
    looping = run(d, TREE % "pool[2].l = 0i32")
    assert looping.returncode != 0 and "comes back to an index" in looping.stderr, looping.stderr
    refused(d, TREE % "", "--ram-budget", "100000000")
    for fn in NOT_A_WALK.values():
        refused(d, NODE + fn + "fn main() -> i32 { 0 }\n")


def test_let_in_repeat_loop(d: Path) -> None:
    assert run(d, REPEAT).returncode == 0


def test_large_json(d: Path) -> None:
    got = run(d, JSON)
    assert got.returncode == 0, got.returncode


def main() -> None:
    for test in (test_euclid, test_walk, test_let_in_repeat_loop, test_large_json):
        with tempfile.TemporaryDirectory(prefix="zc_accept_") as td:
            test(Path(td))
        print(f"ok {test.__name__}")


if __name__ == "__main__":
    main()
