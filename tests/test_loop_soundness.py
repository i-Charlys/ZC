#!/usr/bin/env python3
"""A false contract must be rejected at compile time or trap at run time.

Each program once compiled with its contract reported as proved (or with a
RUNTIME_CHECKED clause that had no check) and then ran to exit 0, read out of
bounds, or wrote the wrong variable."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = ROOT / "bin" / "zc"

FALSE_CONTRACTS = {
    "shadowed_local": """\
fn f() -> i64
    ensures(result == 5)
{
    x := 1
    if x == 1 {
        x := 5
        _ := x
    }
    x
}

fn main() -> i32 { if f() == 5 { 1 } else { 0 } }
""",
    "shadowed_for_var": """\
fn f() -> i64
    ensures(result == 3)
{
    i := 7
    s := 0
    for i in 0..3 invariant(0 <= i and i <= 3) {
        s = s + 1
    }
    i
}

fn main() -> i32 { if f() == 3 { 1 } else { 0 } }
""",
    "shadowed_param": """\
fn f(n: i64) -> i64
    requires(n == 7)
    ensures(result == n)
{
    if n == 7 {
        n := 0
        return n
    }
    n
}

fn main() -> i32 { if f(7) == 7 { 1 } else { 0 } }
""",
    "destructuring_redeclare": """\
fn two() -> (i64, i64) { (7, 7) }

fn f() -> i64
    ensures(result == 1)
{
    x := 1
    if x == 1 {
        (x, y) := two()
        return x
    }
    x
}

fn main() -> i32 { if f() == 1 { 1 } else { 0 } }
""",
    "symbol_reused_by_loop": """\
fn f(mut n: i64) -> i64
    requires(0 <= n)
    requires(n <= 10)
    ensures(result == 1)
{
    m := n
    i := 0
    while i < 3 invariant(0 <= i and i <= 3) {
        n = n + 1
        i += 1
    }
    if m == n { 1 } else { 0 }
}

fn main() -> i32 { if f(2) == 1 { 1 } else { 0 } }
""",
    "two_loops": """\
fn f() -> i64
    ensures(result == 1)
{
    n := 0
    i := 0
    while i < 3 invariant(0 <= i and i <= 3) {
        n = n + 1
        i += 1
    }
    m := n
    j := 0
    while j < 3 invariant(0 <= j and j <= 3) {
        n = n + 1
        j += 1
    }
    if m == n { 1 } else { 0 }
}

fn main() -> i32 { if f() == 1 { 1 } else { 0 } }
""",
    "callee_changes_its_parameter": """\
fn low(mut n: i64) -> i64
    requires(n >= 0)
    requires(n <= 100)
    ensures(result == n)
{
    n = 0
    n
}

fn use_it(x: i64) -> i64
    requires(x == 5)
    ensures(result == 5)
{
    low(x)
}

fn main() -> i32 { if use_it(5) == 5 { 1 } else { 0 } }
""",
    "slice_repointed": """\
fn need(a: Slice<i32>) -> i32
    requires(a.len >= 4)
{
    a[3]
}

fn f(mut a: Slice<i32>, b: Slice<i32>) -> i32
    requires(a.len >= 4)
{
    a = b
    need(a)
}

fn main() -> i32 {
    x: [i32; 8] := [0; 8]
    y: [i32; 1] := [0; 1]
    f(x[0..8], y[0..1])
}
""",
    "condition_writes_through_ref": """\
fn step(x: &i64) -> bool {
    x = x + 10
    true
}

fn f() -> i64
    ensures(result <= 5)
{
    k := 0
    i := 0
    while step(&k) and i < 3 invariant(k <= 5) {
        k = 0
        i += 1
    }
    k
}

fn main() -> i32 { if f() <= 5 { 1 } else { 0 } }
""",
    "other_operand_writes_first": """\
fn step(x: &i64) -> i64 {
    x = x + 10
    1
}

fn need_zero(v: i64) -> i64
    requires(v == 0)
{ v }

fn f() -> i64 {
    k := 0
    z := step(&k) + need_zero(k)
    z
}

fn main() -> i32 { if f() == 1 { 1 } else { 0 } }
""",
    "argument_writes_first": """\
fn step(x: &i64) -> i64 {
    x = x + 10
    1
}

fn second(a: i64, b: i64) -> i64
    ensures(result == b)
{ b }

fn f() -> i64
    ensures(result == 0)
{
    k := 0
    y := second(step(&k), k)
    y
}

fn main() -> i32 { if f() == 0 { 1 } else { 0 } }
""",
    "loop_inside_value_block": """\
fn f() -> i64
    ensures(result == 0)
{
    k := 0
    y := if k == 0 {
        i := 0
        while i < 3 {
            k = k + 1
            i += 1
        }
        k
    } else { 0 }
    y
}

fn main() -> i32 { if f() == 0 { 1 } else { 0 } }
""",
    "defer_in_loop_body": """\
fn f() -> i64
    ensures(result <= 1)
{
    x := 0
    i := 0
    while i < 1 invariant(x <= 1) invariant(0 <= i and i <= 1) {
        defer { x = 5 }
        x = 1
        i += 1
    }
    x
}

fn main() -> i32 { if f() <= 1 { 1 } else { 0 } }
""",
    "unproved_invariant_trusted_by_ensures": """\
fn sq(x: i64) -> i64 { x * x }

fn pick(n: i64) -> i64
    requires(n >= 0)
    requires(n <= 100)
    ensures(0 <= result and result < 4)
{
    i := 0
    k := 0
    while i < n invariant(0 <= k and sq(k) < 4 and k < 4) {
        k = i
        i += 1
    }
    k
}

fn main() -> i32 { if pick(20) < 4 { 1 } else { 0 } }
""",
    "unproved_for_invariant": """\
fn sq(x: i64) -> i64 { x * x }

fn f() -> i64 {
    k := 0
    for i in 0..5 invariant(sq(k) < 4) {
        k = i
    }
    k
}

fn main() -> i32 { if f() == 4 { 0 } else { 1 } }
""",
    "unproved_decreases": """\
fn hold(x: i64) -> i64 { x }

fn f() -> i64 {
    i := 0
    while i < 3 decreases(hold(5)) {
        i += 1
    }
    i
}

fn main() -> i32 { if f() == 3 { 0 } else { 1 } }
""",
    "invariant_broken_only_by_the_last_step": """\
fn sq(x: i64) -> i64 { x * x }

fn f() -> i64 {
    k := 0
    for i in 0..3 invariant(sq(k) < 4) {
        k = i
    }
    k
}

fn main() -> i32 { if f() == 2 { 0 } else { 1 } }
""",
    "invariant_broken_only_by_the_last_inclusive_step": """\
fn sq(x: i64) -> i64 { x * x }

fn f() -> i64 {
    k := 0
    for i in 0..=2 invariant(sq(k) < 4) {
        k = i
    }
    k
}

fn main() -> i32 { if f() == 2 { 0 } else { 1 } }
""",
}

# C calls `fetch` with whatever it likes: no call in ZC can vouch for its `requires`.
EXPORTED = """\
pub extern "C" fn fetch(i: u64) -> i32
    requires(i < 4)
{
    t: [i32; 4] := [10, 20, 30, 40]
    t[i]
}
"""

HOST_C = """#include <stdint.h>
int32_t fetch(uint64_t);
int main(void) { return fetch(100000000u) != 0; }
"""

# A value the verifier cannot know, from C. A libc function would not do: MinGW
# headers declare theirs `dllimport`, which the emitted prototype then contradicts.
OPAQUE_C = """#include <stdint.h>
int32_t opaque(int32_t v) { return v; }
"""

# `pick` can return 9. Its invariant is not proved, so with `--contracts=debug` and
# `NDEBUG` nothing checks it, and the bounds check that relies on it must stay.
DEBUG_RELEASE = """\
extern "C" {
    fn opaque(v: i32) -> i32
}

fn pick() -> i32
    ensures(0 <= result and result < 8)
{
    j: i32 := 0
    i := 0
    while i < 1 invariant(0 <= j and j < 8) {
        j = opaque(9)
        i += 1
    }
    j
}

fn main() -> i32 {
    t: [i32; 8] := [0; 8]
    t[pick()]
}
"""

# The `defer` was written before the inner `j`, so it writes the outer one.
DEFER_NAMES = """\
fn f() -> i64 {
    j := 0
    i := 0
    while i < 4 {
        i += 1
        defer { j = 2 }
        if i == 1 {
            j := 7
            _ := j
            break
        }
    }
    j
}

fn main() -> i32 { if f() == 2 { 0 } else { 1 } }
"""


EXE = ".exe" if sys.platform == "win32" else ""


def zc(*args: str) -> subprocess.CompletedProcess[str]:
    # Through the interpreter: Windows cannot execute `bin/zc` itself.
    return subprocess.run([sys.executable, "-B", str(ZC), *args], capture_output=True, text=True, timeout=180)


def run(binary: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run([str(binary)], capture_output=True, text=True, timeout=30)


def trapped(got: subprocess.CompletedProcess[str]) -> bool:
    """The program stopped on a ZC check, not on a crash. The exit status of `abort` differs by system."""
    return got.returncode != 0 and ("zclang assertion failed" in got.stderr or "zclang runtime trap" in got.stderr)


def build_and_run(src: str, d: Path) -> subprocess.CompletedProcess[str] | None:
    """What the program did, or None if the compiler rejected it."""
    (d / "p.zc").write_text(src, encoding="utf-8")
    cc = zc(str(d / "p.zc"), "-o", str(d / f"p{EXE}"))
    if cc.returncode != 0:
        assert "E5" in cc.stderr, cc.stderr
        return None
    return run(d / f"p{EXE}")


def exported_precondition(d: Path) -> subprocess.CompletedProcess[str]:
    (d / "e.zc").write_text(EXPORTED, encoding="utf-8")
    (d / "h.c").write_text(HOST_C, encoding="utf-8")
    cc = zc(str(d / "e.zc"), str(d / "h.c"), "-o", str(d / f"e{EXE}"))
    assert cc.returncode == 0, cc.stderr
    return run(d / f"e{EXE}")


def debug_release(d: Path) -> subprocess.CompletedProcess[str]:
    (d / "d.zc").write_text(DEBUG_RELEASE, encoding="utf-8")
    (d / "o.c").write_text(OPAQUE_C, encoding="utf-8")
    cc = zc(str(d / "d.zc"), str(d / "o.c"), "--contracts", "debug", "--cflag=-DNDEBUG", "-o", str(d / f"d{EXE}"))
    assert cc.returncode == 0, cc.stderr
    return run(d / f"d{EXE}")


def main() -> int:
    failed = []
    with tempfile.TemporaryDirectory(prefix="zc_loop_snd_") as td:
        d = Path(td)
        for name, src in FALSE_CONTRACTS.items():
            got = build_and_run(src, d)
            # Rejected, or stopped by a check. Anything else means the false contract went unnoticed.
            if got is not None and not trapped(got):
                failed.append(f"{name}: exit {got.returncode}")
        got = exported_precondition(d)
        if not trapped(got):
            failed.append(f"exported_precondition: exit {got.returncode}")
        got = debug_release(d)
        if not (trapped(got) and "OOB" in got.stderr):
            failed.append(f"debug_release_bounds_check: {got.stderr.strip()[-200:] or 'no trap'}")
        got = build_and_run(DEFER_NAMES, d)
        if got is None or got.returncode != 0:
            failed.append("defer_captures_inner_name")
    for line in failed:
        print("[FAIL]", line)
    if not failed:
        print(
            f"[PASS] {len(FALSE_CONTRACTS)} false contracts rejected or trapped, exported and "
            "debug-release guards kept, defer names kept"
        )
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
