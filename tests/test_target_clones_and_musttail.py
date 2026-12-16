from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZCLANG = [sys.executable, "-m", "zclang"]

SRC = """
soa struct Vec2 {
    x: f32
    y: f32
}

fn step_vec(vs: &Vec2[64], dt: f32) -> f32 {
    for i in 0..64 {
        vs[i].x += vs[i].y * dt
    }
    return vs[0].x
}

fn dispatch_c(x: i64) -> i64 {
    return x * 2
}

fn dispatch_b(x: i64) -> i64 {
    if x < 0 {
        return 0
    }
    return dispatch_c(x + 3)
}

fn dispatch_a(x: i64) -> i64 {
    if x == 0 {
        return 1
    }
    return dispatch_b(x + 1)
}

fn main() -> i32 {
    vs: Vec2[64] := uninit
    for i in 0..64 {
        vs[i].x = 1.0
        vs[i].y = 2.0
    }
    res := step_vec(&vs, 0.5)
    if res < 1.9 {
        return 1
    }
    if dispatch_a(5) != 18 {
        return 2
    }
    return 0
}
"""


def test_target_clones_and_musttail() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        zc_file = d / "tc_mt.zc"
        c_file = d / "tc_mt.c"
        zc_file.write_text(SRC, encoding="utf-8")

        p_emit = subprocess.run(
            [*ZCLANG, "--strict-syntax", "--emit-c", str(c_file), "--explain-opt", str(zc_file)],
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p_emit.returncode == 0, f"emit-c failed: {p_emit.stderr}"
        c_text = c_file.read_text(encoding="utf-8")
        assert "ZC_TARGET_CLONES_SIMD ZC_MAYBE_UNUSED static" in c_text
        assert "ZC_MUSTTAIL return zc_fn_dispatch_b(" in c_text
        assert "ZC_MUSTTAIL return zc_fn_dispatch_c(" in c_text
        assert "Target Clones (SIMD dispatch): 1" in p_emit.stderr
        assert "Guaranteed Tail Calls (musttail): 2" in p_emit.stderr

        for cc in ["gcc", "clang"]:
            if shutil.which(cc) is None:
                continue
            out_bin = d / f"tc_mt_{cc}"
            p_bin = subprocess.run(
                [*ZCLANG, "--strict-syntax", "--cc", cc, "--opt", "O3", str(zc_file), "-o", str(out_bin)],
                cwd=str(ROOT),
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            assert p_bin.returncode == 0, f"{cc} build failed: {p_bin.stderr}"
            p_run = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            assert p_run.returncode == 0, f"{cc} run failed rc={p_run.returncode}"
    print("PASS test_target_clones_and_musttail")


if __name__ == "__main__":
    test_target_clones_and_musttail()
    print("ALL TARGET CLONES & MUSTTAIL TESTS PASSED")
