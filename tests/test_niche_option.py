"""Tests for 1-byte niche-packed OptionTy (`?bool` and `?UnitEnum` with <= 254 variants)."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = str(ROOT / "bin" / "zc")


def test_niche_bool_and_enum_options() -> None:
    src = """
enum Color : u8 {
    Red
    Green
    Blue
}

fn unwrap_or_flip(b: ?bool) -> ?bool {
    v := b?
    return Some(!v)
}

fn color_code(c: ?Color) -> i32 {
    switch c {
        Some(Color.Red) => return 10
        Some(Color.Green) => return 20
        Some(Color.Blue) => return 30
        None => return -1
    }
}

fn main() -> i32 {
    a: ?bool := Some(true)
    b: ?bool := Some(false)
    n: ?bool := None
    if !(a ?? false) { return 1 }
    if b ?? true { return 2 }
    if n ?? false { return 3 }

    switch unwrap_or_flip(Some(false)) {
        Some(v) => { if !v { return 4 } }
        None => { return 5 }
    }
    switch unwrap_or_flip(None) {
        Some(_) => { return 6 }
        None => {}
    }

    if color_code(Some(Color.Red)) != 10 { return 7 }
    if color_code(Some(Color.Green)) != 20 { return 8 }
    if color_code(Some(Color.Blue)) != 30 { return 9 }
    if color_code(None) != -1 { return 10 }

    // Non-niche ?i64 still works
    oi: ?i64 := Some(42)
    if (oi ?? 0) != 42 { return 11 }
    return 0
}
"""
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        p = d / "niche.zc"
        c = d / "niche.c"
        exe = d / "niche.exe"
        p.write_text(src, encoding="utf-8")
        r = subprocess.run(
            [sys.executable, ZC, str(p), "--opt", "O3", "--emit-c", str(c), "-o", str(exe), "--strict-syntax"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        assert r.returncode == 0, f"compile failed:\n{r.stderr}\n{r.stdout}"
        c_txt = c.read_text(encoding="utf-8")
        assert c_txt.count("niche-packed Option") >= 2, "expected niche-packed typedefs for ?bool and ?Color"
        assert "typedef struct {\n    bool is_some;\n    int64_t val;\n}" in c_txt
        rr = subprocess.run([str(exe)], capture_output=True, text=True)
        assert rr.returncode == 0, f"run failed rc={rr.returncode}"
    print("  PASS niche_bool_and_enum_options")


if __name__ == "__main__":
    test_niche_bool_and_enum_options()
    print("ALL NICHE OPTION TESTS PASSED")
