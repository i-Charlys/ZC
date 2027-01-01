#!/usr/bin/env python3
"""Runtime checks must not creep back into the generated C.

Counts the overflow, index and slice checks the compiler emits for `examples/`
and the programs below, and compares them with `check_budget.json`. The count
does not depend on the C compiler or the machine, unlike a timing.

More checks than recorded: either a proof stopped working (a speed bug) or a
check was added for safety. In the second case, and after removing checks,
record the new counts with `python3 tests/test_check_budget.py --update`.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUDGET = ROOT / "tests" / "check_budget.json"

CHECK_CALL = re.compile(
    r"\bzc_rt_(?:check_(?:idx|slice|subslice)|idx_[a-z0-9_]+|[iu](?:8|16|32|64|size)_[a-z]+_chk|trap)\s*\("
)

# Loop shapes whose checks the compiler removes today.
PROBES = {
    "counted_loop_over_array": """
fn main() -> i32 {
    a: i64[64] := [0i64; 64]
    for i in 0..64 { a[i] = i as i64 }
    s := 0i64
    for i in 0..64 { s = s +% a[i] }
    return (s % 2) as i32
}
""",
    "counter_from_zero_over_slice": """
fn count(const xs: u8[]) -> i64 {
    n := 0i64
    for i in 0..xs.len {
        if xs[i] == 10u8 { n += 1 }
    }
    return n
}
fn main() -> i32 {
    a := [10u8; 32]
    return count(a[0..32]) as i32
}
""",
    "index_from_guarded_parameter": """
fn fetch(s: const u32[], pos: i64) -> u32 {
    if pos < 0 { return 0u32 }
    i := pos
    i += 1
    if i >= s.len { return 0u32 }
    s[i]
}
fn main() -> i32 {
    a: u32[8] := [..7u32]
    return i32(fetch(a[0..8], 2))
}
""",
    "index_bounded_by_refinement": """
const CAP: u32 = 16
type Slot = u32 where self < CAP
fn read(a: &i64[16], s: Slot) -> i64 {
    return a[s]
}
fn main() -> i32 {
    a: i64[16] := [7i64; 16]
    return read(&a, Slot(3)) as i32
}
""",
}


def count_checks(source: Path, work: Path) -> int:
    out = work / "out.c"
    proc = subprocess.run(
        [sys.executable, str(ROOT / "bin" / "zc"), str(source), "--emit-c", str(out)],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise AssertionError(f"{source.name} no longer compiles:\n{proc.stdout}{proc.stderr}")
    text = out.read_text(encoding="utf-8")
    # Keep the program only: the prologue before the runtime include is not generated code.
    return len(CHECK_CALL.findall(text.split('#include "zclang_rt.h"', 1)[-1]))


def measure(work: Path) -> dict:
    counts = {}
    for name, src in PROBES.items():
        path = work / f"{name}.zc"
        path.write_text(src, encoding="utf-8")
        counts[f"probe/{name}"] = count_checks(path, work)
    for path in sorted((ROOT / "examples").glob("*.zc")):
        counts[f"examples/{path.name}"] = count_checks(path, work)
    return counts


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_budget_") as tmp:
        counts = measure(Path(tmp))
    if "--update" in sys.argv[1:]:
        BUDGET.write_text(json.dumps(counts, indent=1, sort_keys=True) + "\n", encoding="utf-8")
        print(f"recorded {len(counts)} programs, {sum(counts.values())} checks")
        return 0
    budget = json.loads(BUDGET.read_text(encoding="utf-8"))
    # A new example has no recorded count yet; only known programs can regress.
    worse = {k: (budget[k], v) for k, v in counts.items() if k in budget and v > budget[k]}
    if worse:
        for name, (old, new) in sorted(worse.items()):
            print(f"FAIL {name}: {new} runtime checks, budget {old}")
        print("If these checks are needed for safety: python3 tests/test_check_budget.py --update")
        return 1
    better = sum(budget[k] - v for k, v in counts.items() if k in budget)
    note = f", {better} fewer than recorded (run --update to keep the gain)" if better else ""
    print(f"OK {len(counts)} programs, {sum(counts.values())} runtime checks{note}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
