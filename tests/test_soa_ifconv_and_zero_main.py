#!/usr/bin/env python3
"""Tests for:
  1. Zero-overhead `int main(void)` startup (elide 1 MiB zc_rs_buf + rstack + zero AARA
     when unused, while preserving full rstack when `region {}` / VarArray IS used).
  2. Branchless `soa struct` `if`-conversion (`_try_emit_branchless_soa_if`) + exact
     non-trapping IEEE-754 vectorization (`-fno-trapping-math -fno-math-errno`),
     including sequential RAW semantics, division guard non-speculation, and
     float->int cast non-speculation under UBSan.
"""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]


def run_zc(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(ZC_BIN + args, capture_output=True, text=True, cwd=str(ROOT))


def test_zero_overhead_main_elision_and_preservation() -> None:
    with tempfile.TemporaryDirectory() as td:
        td_p = pathlib.Path(td)

        # Case A: Lightweight program (no region, no VarArray) -> 0 rstack, 0 dead AARA calls
        exe_suf = ".exe" if sys.platform == "win32" else ".bin"
        light_zc = td_p / "light.zc"
        light_c = td_p / "light.c"
        light_bin = td_p / f"light{exe_suf}"
        light_zc.write_text(
            """
fn add(a: i64, b: i64) -> i64 {
    return a + b
}

fn main() -> i64 {
    return add(20, 22) - 42
}
""",
            encoding="utf-8",
        )
        r = run_zc([str(light_zc), "--strict-syntax", "--emit-c", str(light_c)])
        assert r.returncode == 0, r.stderr
        ctxt = light_c.read_text(encoding="utf-8")
        main_src = ctxt[ctxt.index("int main(") :]
        assert "zc_rs_buf" not in main_src, f"unexpected zc_rs_buf in lightweight main:\n{main_src}"
        assert "zc_rstack_init" not in main_src, f"unexpected zc_rstack_init in lightweight main:\n{main_src}"
        assert "zc_aara_poly_reserve_bytes" not in main_src, (
            f"unexpected dead 0-byte AARA check in lightweight main:\n{main_src}"
        )
        r2 = run_zc([str(light_zc), "--strict-syntax", "-o", str(light_bin)])
        assert r2.returncode == 0, r2.stderr
        ex = subprocess.run([str(light_bin)], capture_output=True, text=True)
        assert ex.returncode == 0, f"expected exit 0, got {ex.returncode}"

        # Case B: Program WITH `region {}` -> MUST still emit zc_rs_buf + zc_rstack_init/push/pop
        reg_zc = td_p / "with_reg.zc"
        reg_c = td_p / "with_reg.c"
        reg_bin = td_p / f"with_reg{exe_suf}"
        reg_zc.write_text(
            """
fn main() -> i64 {
    x := region {
        v := 42
        v
    }
    return x - 42
}
""",
            encoding="utf-8",
        )
        r3 = run_zc([str(reg_zc), "--strict-syntax", "--emit-c", str(reg_c)])
        assert r3.returncode == 0, r3.stderr
        rtxt = reg_c.read_text(encoding="utf-8")
        rmain = rtxt[rtxt.index("int main(") :]
        assert "zc_rs_buf" in rmain and "zc_rstack_init" in rmain and "zc_rstack_pop" in rmain, (
            f"region program missing rstack init/pop:\n{rmain}"
        )
        r4 = run_zc([str(reg_zc), "--strict-syntax", "-o", str(reg_bin)])
        assert r4.returncode == 0, r4.stderr
        ex2 = subprocess.run([str(reg_bin)], capture_output=True, text=True)
        assert ex2.returncode == 0, f"expected exit 0, got {ex2.returncode}"
    print("[PASS] 1. Zero-overhead main() startup elision (0 rstack/AARA when unused, preserved for region{})")


def test_soa_branchless_ifconv_semantics_and_safety() -> None:
    with tempfile.TemporaryDirectory() as td:
        td_p = pathlib.Path(td)
        exe_suf = ".exe" if sys.platform == "win32" else ".bin"
        src_zc = td_p / "soa_ifconv.zc"
        src_c = td_p / "soa_ifconv.c"
        src_bin = td_p / f"soa_ifconv{exe_suf}"
        src_ubsan = td_p / f"soa_ifconv_ubsan{exe_suf}"

        # Tests:
        #  (1) Particle bounce if-conversion (2 fields updated)
        #  (2) Read-after-write ordering inside branchless if (`y = 2.0; x = y * 3.0`)
        #  (3) Division guard (`if y != 0.0 { x = 1.0 / y }`) MUST NOT speculate (y==0 safe)
        #  (4) Float->int cast guard (`if y >= 0.0 && y < 1000.0 { tag = i64(y) }`) MUST NOT
        #      speculate on huge float (1e30 -> would trip UBSan float-cast-overflow if speculated!)
        src_zc.write_text(
            """
soa struct Item {
    x: f64
    y: f64
    vy: f64
    tag: i64
}

fn step_bounce(items: &Item[64], dt: f64) {
    for i in 0..64 {
        items[i].vy = items[i].vy - 9.81 * dt
        items[i].x = items[i].x + 1.0 * dt
        items[i].y = items[i].y + items[i].vy * dt
        if items[i].y < 0.0 {
            items[i].y = 0.0
            items[i].vy = -items[i].vy * 0.8
        }
    }
}

fn step_raw_order(items: &Item[64]) {
    for i in 0..64 {
        if items[i].y < 5.0 {
            items[i].y = 2.0
            items[i].x = items[i].y * 3.0
        }
    }
}

fn step_guarded_div_and_cast(items: &Item[64]) {
    for i in 0..64 {
        if items[i].y != 0.0 {
            items[i].x = 10.0 / items[i].y
        }
        if items[i].y >= 0.0 {
            if items[i].y < 1000.0 {
                items[i].tag = i64(items[i].y)
            }
        }
    }
}

fn main() -> i64 {
    items := [Item { x: 0.0, y: 0.0, vy: 0.0, tag: 0 }; 64]
    for i in 0..64 {
        items[i].x = f64(i)
        items[i].y = 1.0 + f64(i) * 0.1
        items[i].vy = -5.0
        items[i].tag = 7
    }
    for t in 0..20 {
        step_bounce(items, 0.1)
    }
    // Every particle y must be >= 0.0 after bounce clamping
    for i in 0..64 {
        if items[i].y < 0.0 {
            return 1
        }
    }

    // Check sequential RAW order inside branchless if
    for i in 0..64 {
        items[i].x = 99.0
        items[i].y = i < 32 ? 1.0 : 10.0
    }
    step_raw_order(items)
    if i64(items[0].y) != 2 || i64(items[0].x) != 6 {
        return 2
    }
    if i64(items[40].y) != 10 || i64(items[40].x) != 99 {
        return 3
    }

    // Check guarded div-by-zero & float->int cast overflow do NOT speculate!
    items[0].y = 0.0
    items[0].x = 42.0
    items[1].y = 1.0e30
    items[1].tag = 55
    items[2].y = 5.0
    items[2].tag = 0
    step_guarded_div_and_cast(items)
    if i64(items[0].x) != 42 {
        return 4
    }
    if items[1].tag != 55 {
        return 5
    }
    if i64(items[2].x) != 2 || items[2].tag != 5 {
        return 6
    }
    return 0
}
""",
            encoding="utf-8",
        )
        r = run_zc([str(src_zc), "--strict-syntax", "--emit-c", str(src_c)])
        assert r.returncode == 0, r.stderr
        ctxt = src_c.read_text(encoding="utf-8")
        # Confirm step_bounce & step_raw_order actually lowered to branchless `zc_ifc_` select
        def _fn_body(sig: str) -> str:
            idx = ctxt.index(sig)
            idx = ctxt.index(sig, idx + 1)
            end = ctxt.index("\n}\n", idx)
            return ctxt[idx:end]

        fn_bounce = _fn_body("void zc_fn_step_bounce(")
        assert "zc_ifc_" in fn_bounce, f"expected branchless if-conv in step_bounce:\n{fn_bounce}"
        assert "if (" not in fn_bounce, f"unexpected branch left in step_bounce:\n{fn_bounce}"

        # Confirm step_guarded_div_and_cast kept real `if (` guards (NO speculation!)
        fn_guard = _fn_body("void zc_fn_step_guarded_div_and_cast(")
        assert "if (" in fn_guard, f"guarded div/cast MUST retain real if guard:\n{fn_guard}"

        # Compile & run at -O3
        r2 = run_zc([str(src_zc), "--strict-syntax", "--opt", "O3", "-o", str(src_bin)])
        assert r2.returncode == 0, r2.stderr
        ex = subprocess.run([str(src_bin)], capture_output=True, text=True)
        assert ex.returncode == 0, f"-O3 run failed with exit {ex.returncode}: {ex.stderr}"

        # Compile & run with UBSan (Linux/macOS when supported)
        r3 = run_zc([str(src_zc), "--strict-syntax", "--opt", "O2", "--sanitize", "ubsan", "-o", str(src_ubsan)])
        if r3.returncode == 0:
            ex_ub = subprocess.run([str(src_ubsan)], capture_output=True, text=True)
            assert ex_ub.returncode == 0, f"UBSan run failed with exit {ex_ub.returncode}: {ex_ub.stderr}"
    print("[PASS] 2. SoA branchless if-conversion (RAW order, div/float-cast non-speculation, -O3 + UBSan)")


if __name__ == "__main__":
    test_zero_overhead_main_elision_and_preservation()
    test_soa_branchless_ifconv_semantics_and_safety()
    print("\nALL SOA IF-CONVERSION & ZERO-OVERHEAD MAIN TESTS PASSED (2/2)!")
