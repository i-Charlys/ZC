from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZCLANG = [sys.executable, "-m", "zclang"]

CANONICAL_SRC = """
enum Color : u8 {
    Red
    Green
    Blue
}

soa struct Particle {
    x: f32
    v: f32
}

fn step_soa(ps: &Particle[16], dt: f32) -> f32 {
    for i in 0..16 {
        ps[i].x += ps[i].v * dt
    }
    return ps[0].x
}

fn pick_color(flag: bool) -> ?Color {
    if flag {
        return Some(Color.Green)
    }
    return None
}

fn main() -> i32 {
    ps: Particle[16] := uninit
    for i in 0..16 {
        ps[i].x = 1.0
        ps[i].v = 2.0
    }
    res := step_soa(&ps, 0.5)
    c := pick_color(res > 1.5)
    switch c {
        Some(col) => {
            switch col {
                Color.Green => return 0
                _ => return 2
            }
        }
        None => return 1
    }
}
"""


def test_explain_opt_emit_c_and_binary() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        zc_file = tmp_path / "opt_demo.zc"
        zc_file.write_text(CANONICAL_SRC, encoding="utf-8")

        # 1. --emit-c --explain-opt
        out_c = tmp_path / "opt_demo.c"
        p_emit = subprocess.run(
            [*ZCLANG, "--strict-syntax", "--emit-c", str(out_c), "--explain-opt", str(zc_file)],
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p_emit.returncode == 0, f"emit-c failed: {p_emit.stderr}"
        assert "[zc explain-opt] ZC -> C11 optimization markers:" in p_emit.stderr
        assert "Niche Options (1B):" in p_emit.stderr
        assert "Farkas BCE elided:" in p_emit.stderr

        # 2. Full compile with -O3 --explain-opt
        out_bin = tmp_path / "opt_demo"
        p_bin = subprocess.run(
            [*ZCLANG, "--strict-syntax", "--opt", "O3", "--explain-opt", str(zc_file), "-o", str(out_bin)],
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p_bin.returncode == 0, f"compile failed: {p_bin.stderr}"
        assert "[zc explain-opt] ZC -> C11 optimization markers:" in p_bin.stderr
        assert "Niche Options (1B): 0" not in p_bin.stderr

        p_run = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert p_run.returncode == 0, f"binary returned {p_run.returncode}"
    print("PASS test_explain_opt_emit_c_and_binary")


if __name__ == "__main__":
    test_explain_opt_emit_c_and_binary()
    print("ALL EXPLAIN OPT TESTS PASSED")
