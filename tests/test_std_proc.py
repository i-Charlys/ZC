"""Tests for cross-platform `std/proc` (`csrc/zc_proc.h`) and multi-OS startup linker flags."""

from __future__ import annotations

import platform
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = str(ROOT / "bin" / "zc")


def test_fmt_and_strict_syntax() -> None:
    r = subprocess.run([sys.executable, ZC, "fmt", "--check", "stdlib/std/proc.zc"], cwd=ROOT, capture_output=True, text=True)
    assert r.returncode == 0, f"fmt --check failed:\n{r.stderr}\n{r.stdout}"
    print("  PASS fmt_and_strict_syntax")


def test_linux_startup_flags() -> None:
    if platform.system() != "Linux":
        return
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        p = d / "m.zc"
        b = d / "m.exe"
        p.write_text("fn main() -> i32 { return 0 }\n", encoding="utf-8")
        r = subprocess.run([sys.executable, ZC, str(p), "--opt", "O3", "-o", str(b), "--print-cc-cmd"], cwd=ROOT, capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        assert "-fno-plt" in r.stdout
        assert "-Wl,--as-needed" in r.stdout
    print("  PASS linux_startup_flags")


def test_std_proc_spawn_and_batch() -> None:
    worker_src = "fn main() -> i32 { return 0 }\n"
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        w = d / "w.zc"
        wb = d / "w.exe"
        w.write_text(worker_src, encoding="utf-8")
        rw = subprocess.run([sys.executable, ZC, str(w), "--opt", "O3", "-o", str(wb), "--strict-syntax"], cwd=ROOT, capture_output=True, text=True)
        assert rw.returncode == 0, f"worker build failed:\n{rw.stderr}"

        test_self_src = """
import "std/proc"

fn main() -> i32 {
    buf: u8[1024] := [0u8; 1024]
    n := self_exe(buf[0..1024])
    if n <= 0 {
        return 1
    }
    return 0
}
"""
        ts = d / "ts.zc"
        tsb = d / "ts.exe"
        ts.write_text(test_self_src, encoding="utf-8")
        rts = subprocess.run([sys.executable, ZC, str(ts), "--opt", "O3", "-o", str(tsb), "--strict-syntax"], cwd=ROOT, capture_output=True, text=True)
        assert rts.returncode == 0, rts.stderr
        r_ts = subprocess.run([str(tsb)], capture_output=True, text=True)
        assert r_ts.returncode == 0, f"self_exe failed rc={r_ts.returncode}"

        # Now spawn wb (w.exe) 32 times from a ZC program using a string literal path
        wb_esc = str(wb).replace("\\", "\\\\")
        sp_src = f'''
import "std/proc"
import "std/time"
import "std/io"

fn main() -> i32 {{
    exe: cstr := "{wb_esc}"
    rc1 := spawn_wait(exe, "", "")
    if rc1 != 0 {{
        return 2
    }}
    t0 := now_ns()
    rc2 := spawn_batch(exe, "", 64)
    dt := elapsed_us(t0)
    if rc2 != 0 {{
        return 3
    }}
    print_i64("batch_64_us", dt as i64)
    return 0
}}
'''
        sp = d / "sp.zc"
        spb = d / "sp.exe"
        sp.write_text(sp_src, encoding="utf-8")
        rsp = subprocess.run([sys.executable, ZC, str(sp), "--opt", "O3", "-o", str(spb), "--strict-syntax"], cwd=ROOT, capture_output=True, text=True)
        assert rsp.returncode == 0, f"sp build failed:\n{rsp.stderr}"
        r_sp = subprocess.run([str(spb)], capture_output=True, text=True)
        assert r_sp.returncode == 0, f"sp run failed rc={r_sp.returncode}: {r_sp.stdout} {r_sp.stderr}"
        print(f"  PASS std_proc_spawn_and_batch ({r_sp.stdout.strip()})")


if __name__ == "__main__":
    test_fmt_and_strict_syntax()
    test_linux_startup_flags()
    test_std_proc_spawn_and_batch()
    print("ALL STD_PROC TESTS PASSED")
