from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZCLANG = [sys.executable, "-m", "zclang"]

SRC = """
fn fwht_f32(buf: &f32[16]) -> f32 {
    for stage in 0..4 {
        h := 1 << stage
        step := h << 1
        blocks := 16 >> (stage + 1)
        for blk in 0..blocks {
            i := blk * step
            for j in 0..h {
                u := buf[i + j]
                v := buf[i + j + h]
                buf[i + j] = u + v
                buf[i + j + h] = u - v
            }
        }
    }
    return buf[0]
}

fn fwht_i64_wrap(buf: &i64[16]) -> i64 {
    for stage in 0..4 {
        h := 1 << stage
        step := h * 2
        blocks := 16 >> (stage + 1)
        for blk in 0..blocks {
            i := blk * step
            for j in 0..h {
                u := buf[i + j]
                v := buf[i + j + h]
                buf[i + j] = u +% v
                buf[i + j + h] = u -% v
            }
        }
    }
    return buf[0] + buf[1]
}

fn main() -> i32 {
    f: f32[16] := uninit
    w: i64[16] := uninit
    for k in 0..16 {
        f[k] = 1.0
        w[k] = 2
    }
    s := fwht_f32(&f)
    if s < 15.9 || s > 16.1 {
        return 1
    }
    if f[1] < -0.01 || f[1] > 0.01 {
        return 2
    }
    wi := fwht_i64_wrap(&w)
    if wi != 32 {
        return 3
    }
    return 0
}
"""


def test_butterfly_radix8_pass() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        zc_file = d / "bf.zc"
        c_file = d / "bf.c"
        out_bin = d / "bf"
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
        assert c_text.count("/* [ZC BUTTERFLY RADIX-8 REGISTER-TILE]") == 2
        assert "Butterfly Radix-8 Register-Tile: 2" in p_emit.stderr

        p_bin = subprocess.run(
            [*ZCLANG, "--strict-syntax", "--opt", "O3", str(zc_file), "-o", str(out_bin)],
            cwd=str(ROOT),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p_bin.returncode == 0, f"compile failed: {p_bin.stderr}"
        p_run = subprocess.run([str(out_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert p_run.returncode == 0, f"run failed rc={p_run.returncode}"
    print("PASS test_butterfly_radix8_pass")


if __name__ == "__main__":
    test_butterfly_radix8_pass()
    print("ALL BUTTERFLY TILING TESTS PASSED")
