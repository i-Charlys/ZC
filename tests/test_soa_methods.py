#!/usr/bin/env python3
"""Regression test for `soa struct` + `&self` method calls (`ps[i].step(dt)`):
materializes SoA columns into a local struct, invokes `&self`, commits fields back,
and preserves OOB traps."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

PROG_OK = """import "std/io"

soa struct Particle {
    x: f64
    y: f64
    vx: f64
    vy: f64
}

impl Particle {
    fn step(&self, dt: f64) {
        self.x += self.vx * dt
        self.y += self.vy * dt
    }
}

struct World {
    ps: Particle[4]
}

fn main() -> i32 {
    ps: Particle[8] := uninit
    for i in 0..8 {
        ps[i].x = (i as f64) * 1.0
        ps[i].y = (i as f64) * 2.0
        ps[i].vx = 0.5
        ps[i].vy = -0.25
    }
    for _s in 0..10 {
        for i in 0..8 {
            ps[i].step(1.0)
        }
    }
    w: World := uninit
    for i in 0..4 {
        w.ps[i].x = 1.0
        w.ps[i].y = 2.0
        w.ps[i].vx = 2.0
        w.ps[i].vy = 3.0
        w.ps[i].step(0.5)
    }
    print_i64("p7x", ps[7].x as i64)
    print_i64("wx", w.ps[2].x as i64)
    print_i64("wy", w.ps[2].y as i64)
    0
}
"""

PROG_OOB = """soa struct Particle {
    x: f64
    y: f64
}

impl Particle {
    fn bump(&self) {
        self.x += 1.0
    }
}

fn main() -> i32 {
    ps: Particle[4] := uninit
    for k in 0..4 {
        ps[k].x = 0.0
        ps[k].y = 0.0
    }
    i: i64 := 5
    ps[i].bump()
    0
}
"""

PROG_SCALARIZE = """soa struct Particle {
    x: f32
    y: f32
    vx: f32
    vy: f32
}

impl Particle {
    fn step(&self, dt: f32) {
        self.x += self.vx * dt
        self.y += self.vy * dt
    }
}

fn sim(ps: &Particle[1024], dt: f32) {
    for _t in 0..16 {
        for i in 0..1024 {
            ps[i].step(dt)
        }
    }
}

fn main() -> i32 {
    ps: Particle[1024] := uninit
    for i in 0..1024 {
        ps[i].x = 0.0f32
        ps[i].y = 0.0f32
        ps[i].vx = 1.0f32
        ps[i].vy = 2.0f32
    }
    sim(&ps, 0.5f32)
    if ps[10].x == 8.0f32 && ps[10].y == 16.0f32 { 0 } else { 1 }
}
"""


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        p_ok = td / "ok.zc"
        p_ok.write_text(PROG_OK, encoding="utf-8")
        exe_ok = td / ("ok.exe" if sys.platform == "win32" else "ok")
        c = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_ok), "-o", str(exe_ok)], capture_output=True, text=True)
        assert c.returncode == 0, c.stderr
        r = subprocess.run([str(exe_ok)], capture_output=True, text=True)
        assert r.returncode == 0, r.stderr
        assert r.stdout.strip().splitlines() == ["p7x: 12", "wx: 2", "wy: 3"], r.stdout
        print("PASS soa_methods_ok")

        p_oob = td / "oob.zc"
        p_oob.write_text(PROG_OOB, encoding="utf-8")
        exe_oob = td / ("oob.exe" if sys.platform == "win32" else "oob")
        c2 = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_oob), "-o", str(exe_oob)], capture_output=True, text=True)
        assert c2.returncode == 0, c2.stderr
        r2 = subprocess.run([str(exe_oob)], capture_output=True, text=True)
        assert r2.returncode != 0 and "trap" in r2.stderr, f"expected OOB trap, rc={r2.returncode}"
        print("PASS soa_methods_oob")

        p_sc = td / "sc.zc"
        p_sc.write_text(PROG_SCALARIZE, encoding="utf-8")
        c_sc = td / "sc.c"
        exe_sc = td / ("sc.exe" if sys.platform == "win32" else "sc")
        c3 = subprocess.run(
            [sys.executable, ZC, "--strict-syntax", "--opt", "O3", "--emit-c", str(c_sc), "--explain-opt", str(p_sc), "-o", str(exe_sc)],
            capture_output=True,
            text=True,
        )
        assert c3.returncode == 0, c3.stderr
        assert "Temporal Register-Blocked SoA: 1" in c3.stderr, c3.stderr
        assert "Conflict-Free SoA SIMD: 1" in c3.stderr, c3.stderr
        sim_body = c_sc.read_text(encoding="utf-8").split("sim(")[2].split("\n}")[0]
        assert "Particle__step" not in sim_body, "Expected Particle__step to be scalarized"
        r3 = subprocess.run([str(exe_sc)], capture_output=True, text=True)
        assert r3.returncode == 0, r3.stderr
        print("PASS soa_methods_scalarized_simd")
    print("ALL SOA METHOD TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
