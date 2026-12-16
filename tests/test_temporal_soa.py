"""Tests for Temporal Register-Blocking on `soa struct` time loops and large array pointer params."""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = str(ROOT / "bin" / "zc")


def _compile_and_run(src: str, name: str) -> tuple[str, str]:
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        p = d / f"{name}.zc"
        c = d / f"{name}.c"
        b = d / f"{name}.exe"
        p.write_text(src, encoding="utf-8")
        r_c = subprocess.run([sys.executable, ZC, str(p), "--emit-c", str(c), "--strict-syntax"], capture_output=True, text=True)
        assert r_c.returncode == 0, f"emit-c failed:\n{r_c.stderr}\n{r_c.stdout}"
        r_b = subprocess.run([sys.executable, ZC, str(p), "--opt", "O3", "--march", "native", "-o", str(b), "--strict-syntax"], capture_output=True, text=True)
        assert r_b.returncode == 0, f"build failed:\n{r_b.stderr}\n{r_b.stdout}"
        r_run = subprocess.run([str(b)], capture_output=True, text=True)
        assert r_run.returncode == 0, f"run failed rc={r_run.returncode}:\n{r_run.stderr}"
        return c.read_text(encoding="utf-8"), r_run.stdout.strip()


def test_temporal_soa_call_and_odd_n() -> None:
    src = """
soa struct Body {
    x: f32
    y: f32
    z: f32
    vx: f32
    vy: f32
    vz: f32
}

fn step_bodies(bodies: &Body[19], ax: f32, ay: f32, az: f32, dt: f32) {
    for i in 0..19 {
        bodies[i].vx += ax * dt
        bodies[i].vy += ay * dt
        bodies[i].vz += az * dt
        bodies[i].x += bodies[i].vx * dt
        bodies[i].y += bodies[i].vy * dt
        bodies[i].z += bodies[i].vz * dt
    }
}

fn main() -> i32 {
    bodies := [Body { x: 0.1f32, y: 0.2f32, z: 0.3f32, vx: 0.25f32, vy: -0.125f32, vz: 0.0625f32 }; 19]
    for it in 0..50 {
        ax := if (it & 1) == 0 { 0.01f32 } else { -0.005f32 }
        step_bodies(bodies, ax, -0.003f32, 0.002f32, 0.016f32)
    }
    // Check 0-trip outer loop leaves bodies untouched
    for it in 0..0 {
        step_bodies(bodies, 100.0f32, 100.0f32, 100.0f32, 1.0f32)
    }
    // Verify element 0 (SIMD lane) and element 18 (scalar epilogue) match
    diff := bodies[0].x - bodies[18].x
    if diff < -0.0001f32 || diff > 0.0001f32 {
        return 1
    }
    if bodies[0].x < 0.29f32 || bodies[0].x > 0.31f32 {
        return 2
    }
    return 0
}
"""
    c_txt, _ = _compile_and_run(src, "temporal_odd")
    assert "Temporal Register-Blocked SoA Loop" in c_txt
    print("  PASS temporal_soa_call_and_odd_n")


def test_temporal_soa_direct_nested() -> None:
    src = """
soa struct Pt {
    x: f32
    vx: f32
}

fn main() -> i32 {
    pts := [Pt { x: 1.0f32, vx: 0.5f32 }; 64]
    for it in 0..100 {
        a := if (it & 1) == 0 { 0.25f32 } else { -0.25f32 }
        for i in 0..64 {
            pts[i].vx += a * 0.1f32
            pts[i].x += pts[i].vx * 0.1f32
        }
    }
    if pts[63].x < 6.0f32 || pts[63].x > 6.2f32 {
        return 1
    }
    return 0
}
"""
    c_txt, _ = _compile_and_run(src, "temporal_direct")
    assert "Temporal Register-Blocked SoA Loop" in c_txt
    print("  PASS temporal_soa_direct_nested")


def test_large_soa_param_no_e5601_and_out_of_cache() -> None:
    src = """
soa struct Body {
    x: f32
    y: f32
    z: f32
    vx: f32
    vy: f32
    vz: f32
}

fn step_big(bodies: &Body[2000000], ax: f32, ay: f32, az: f32, dt: f32) {
    for i in 0..2000000 {
        bodies[i].vx += ax * dt
        bodies[i].vy += ay * dt
        bodies[i].vz += az * dt
        bodies[i].x += bodies[i].vx * dt
        bodies[i].y += bodies[i].vy * dt
        bodies[i].z += bodies[i].vz * dt
    }
}

fn main() -> i32 {
    bodies := [Body { x: 0.1f32, y: 0.2f32, z: 0.3f32, vx: 0.25f32, vy: -0.125f32, vz: 0.0625f32 }; 2000000]
    for it in 0..40 {
        ax := if (it & 1) == 0 { 0.01f32 } else { -0.005f32 }
        step_big(bodies, ax, -0.003f32, 0.002f32, 0.016f32)
    }
    if bodies[1999999].x < 0.25f32 || bodies[1999999].x > 0.27f32 {
        return 1
    }
    return 0
}
"""
    c_txt, _ = _compile_and_run(src, "temporal_big")
    assert "Temporal Register-Blocked SoA Loop" in c_txt
    print("  PASS large_soa_param_no_e5601_and_out_of_cache")


def test_negative_cross_index_not_interchanged() -> None:
    src = """
soa struct Pt {
    x: f32
    vx: f32
}

fn main() -> i32 {
    pts := [Pt { x: 1.0f32, vx: 0.5f32 }; 16]
    for it in 0..4 {
        for i in 0..15 {
            pts[i].x += pts[i + 1].vx * 0.1f32
        }
    }
    return 0
}
"""
    c_txt, _ = _compile_and_run(src, "temporal_neg")
    assert "Temporal Register-Blocked SoA Loop" not in c_txt
    print("  PASS negative_cross_index_not_interchanged")


def test_temporal_soa_2x8_1x8_scalar_and_bounce() -> None:
    src = """
soa struct Pt {
    x: f32
    vx: f32
}

fn main() -> i32 {
    pts := [Pt { x: 0.0f32, vx: 0.5f32 }; 27]
    for it in 0..40 {
        for i in 0..27 {
            pts[i].x += pts[i].vx * 0.25f32
            if pts[i].x > 1.0f32 {
                pts[i].x = 2.0f32 - pts[i].x
                pts[i].vx = -pts[i].vx
            }
        }
    }
    // Check 2x8 lane (0), 1x8 lane (18), and scalar epilogue (26) all match
    d1 := pts[0].x - pts[18].x
    d2 := pts[0].x - pts[26].x
    if d1 < -0.0001f32 || d1 > 0.0001f32 || d2 < -0.0001f32 || d2 > 0.0001f32 {
        return 1
    }
    return 0
}
"""
    c_txt, _ = _compile_and_run(src, "temporal_bounce")
    assert "Temporal Register-Blocked SoA Loop" in c_txt
    assert "zc_rt_f32x8_select" in c_txt
    assert "tsvend16" in c_txt
    print("  PASS temporal_soa_2x8_1x8_scalar_and_bounce")


if __name__ == "__main__":
    test_temporal_soa_call_and_odd_n()
    test_temporal_soa_direct_nested()
    test_large_soa_param_no_e5601_and_out_of_cache()
    test_negative_cross_index_not_interchanged()
    test_temporal_soa_2x8_1x8_scalar_and_bounce()
    print("ALL TEMPORAL SOA TESTS PASSED")
