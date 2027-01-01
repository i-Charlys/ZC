#!/usr/bin/env python3
"""`type X = Base where self ...`: no value outside the condition gets through."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]

HEAD = """
const CAP: u32 := 64u32
type Slot = u32 where self < CAP
fn use_it(s: Slot) -> u32 { s }
fn opaque(x: u32) -> u32 { x }
"""

# name -> (body, trap text expected when the program runs)
TRAPS = {
    "modulo_too_large": ("fn main() -> i32 { i32(use_it(Slot(opaque(99u32) % 100u32))) }", "in Slot"),
    "shift_too_small": ("fn main() -> i32 { i32(use_it(Slot(opaque(4294967295u32) >> 25u32))) }", "in Slot"),
    "reassigned": ("fn main() -> i32 { s: Slot := 1u32; s = opaque(70u32); i32(use_it(s)) }", "in Slot"),
    "compound_assign": ("fn main() -> i32 { s: Slot := 60u32; s += opaque(10u32); i32(use_it(s)) }", "in Slot"),
    "assigned_in_loop": (
        "fn main() -> i32 { s: Slot := 0u32; for i in 0..100 { s += 1u32 }; i32(use_it(s)) }",
        "in Slot",
    ),
    "unknown_loop_end": (
        "fn main() -> i32 { t := 0u32; for i in 0..opaque(100u32) { t += use_it(i) }; i32(t) }",
        "in use_it",
    ),
    "loop_bound_changes": (
        "fn main() -> i32 { n := 10u32; t := 0u32; for i in 0..n { n = 1u32; t += use_it(i * 10u32) }; i32(t) }",
        "in use_it",
    ),
    "returned_from_loop": (
        "fn bad(x: u32) -> Slot { for i in 0..3 { return x }; 0u32 }\n"
        "fn main() -> i32 { i32(bad(opaque(64u32))) }",
        "ensures contract failed in bad",
    ),
    # facts taken from `ensures` are dropped once the variable changes
    "mutated_after_ensures": (
        "struct T { a: u32[64] }\nfn small(x: u32) -> u32 ensures(result < 64u32) { x % 64u32 }\n"
        "fn poke(r: &u32) { r = 100u32 }\n"
        "fn main() -> i32 { t := T { a: [1u32; 64] }; y := small(opaque(3u32)); a := t.a[y]; poke(y); i32(a + t.a[y]) }",
        "fixed array index OOB",
    ),
}

# name -> (whole program, error code expected from the compiler)
REJECTED = {
    "literal_out_of_range": (HEAD + "fn main() -> i32 { i32(use_it(Slot(64u32))) }", "E5201"),
    "local_out_of_range": (HEAD + "fn main() -> i32 { s: Slot := 70u32; i32(use_it(s)) }", "E5201"),
    "local_shadows_const": (HEAD + "fn main() -> i32 { CAP := 100u32; i32(use_it(Slot(70u32)) + CAP) }", "E5201"),
    "by_ref": (
        HEAD + "fn z(r: &u32) { r = 100u32 }\nfn main() -> i32 { s: Slot := 1u32; z(s); 0 }",
        "cannot be passed by reference",
    ),
    "by_ref_method": (
        HEAD + "fn bump(x: &u32) { x = 100u32 }\nfn main() -> i32 { s: Slot := 1u32; s.bump(); 0 }",
        "cannot be passed by reference",
    ),
    "address_of": (HEAD + "fn main() -> i32 { s: Slot := 1u32; p := &s; 0 }", "cannot be passed by reference"),
    "struct_field": (HEAD + "struct S { a: Slot }\nfn main() -> i32 { 0 }", "only supported for parameters"),
    "array_element": (HEAD + "fn f(x: Slot[4]) { }\nfn main() -> i32 { 0 }", "only supported for parameters"),
    "optional": (HEAD + "fn f(x: ?Slot) { }\nfn main() -> i32 { 0 }", "only supported for parameters"),
    "extern_param": (HEAD + 'extern "C" { fn q(s: Slot) }\nfn main() -> i32 { 0 }', "only supported for parameters"),
    "uninit": (HEAD + "fn main() -> i32 { s: Slot := uninit; 0 }", "needs an initial value"),
    "call_in_condition": (
        "type A = u32 where self < other(3u32)\nfn main() -> i32 { 0 }",
        "can only use operators",
    ),
    "variable_in_condition": ("type A = u32 where self < n\nfn main() -> i32 { 0 }", "only read `self` and constants"),
    "bool_base": ("type A = bool where self\nfn main() -> i32 { 0 }", "integer or float base type"),
}

# Every conversion below is proved, so no run-time check may remain.
PROVED = """
extern "C" { fn rand() -> i32 }
struct Table { a: u32[64] }
const CAP: u32 := 64u32
type Slot = u32 where self < CAP
type Percent = u64 where self <= 100u64
fn read(t: &Table, s: Slot) -> u32 { t.a[s] }
fn half(p: Percent) -> Percent { p / 2u64 }
fn below_cap(x: u32) -> u32 requires(x < CAP) { x }
fn main() -> i32 {
    t := Table { a: [1u32; 64] }
    r := u32(rand())
    x: Slot := r % CAP
    y: Slot := r >> 26u32
    sum := read(&t, x) + read(&t, Slot(r & 63u32)) + read(&t, Slot(min(r, 63u32))) + t.a[x] + t.a[y]
    if r < CAP { sum += read(&t, Slot(r)) }
    for i in 0..CAP {
        x = (x + 1u32) % CAP
        sum += read(&t, i) + t.a[x]
    }
    sum += below_cap(3u32)
    sum += u32(half(half(100u64)))
    i32(sum % 1u32)
}
"""


def run_zc(args: list[str], cwd: pathlib.Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(ZC_BIN + args, capture_output=True, text=True, cwd=str(cwd))


def build(tmp: pathlib.Path, name: str, src: str) -> tuple[subprocess.CompletedProcess[str], pathlib.Path]:
    (tmp / f"{name}.zc").write_text(src, encoding="utf-8")
    exe = tmp / f"{name}.bin"
    res = run_zc([f"{name}.zc", "--emit-c", f"{name}.c", "-o", str(exe)], tmp)
    return res, exe


def main() -> int:
    failures: list[str] = []
    with tempfile.TemporaryDirectory() as d:
        tmp = pathlib.Path(d)
        for name, (body, want) in TRAPS.items():
            res, exe = build(tmp, name, HEAD + body + "\n")
            if res.returncode != 0:
                failures.append(f"{name}: did not compile\n{res.stdout}{res.stderr}")
                continue
            ran = subprocess.run([str(exe)], capture_output=True, text=True)
            if ran.returncode == 0 or want not in ran.stderr:
                failures.append(f"{name}: expected a trap {want!r}, got rc={ran.returncode} {ran.stderr!r}")

        for name, (src, want) in REJECTED.items():
            res, _ = build(tmp, name, src + "\n")
            if res.returncode == 0 or want not in res.stdout + res.stderr:
                failures.append(f"{name}: expected a compile error {want!r}\n{res.stdout}{res.stderr}")

        res, exe = build(tmp, "proved", PROVED)
        if res.returncode != 0 or "W5205" in res.stdout + res.stderr:
            failures.append(f"proved: expected every condition proved\n{res.stdout}{res.stderr}")
        else:
            code = (tmp / "proved.c").read_text(encoding="utf-8")
            for check in ("zc_rt_check_idx((", 'contract failed in'):
                if check in code:
                    failures.append(f"proved: a run-time check remains ({check})")
            ran = subprocess.run([str(exe)], capture_output=True, text=True)
            if ran.returncode != 0:
                failures.append(f"proved: rc={ran.returncode} {ran.stderr!r}")

    for failure in failures:
        print(f"FAIL {failure}")
    if not failures:
        print(f"OK refinement types: {len(TRAPS)} traps, {len(REJECTED)} rejections, no check left when proved")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
