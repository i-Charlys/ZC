#!/usr/bin/env python3
"""Tests for ZC 0.01% Holographic Lazy Semigroup Evaluator attributes & stdlib."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ZC_ROOT = Path(__file__).resolve().parent.parent
if str(ZC_ROOT) not in sys.path:
    sys.path.insert(0, str(ZC_ROOT))

ZC_BIN = ZC_ROOT / "bin" / "zc"


class TestHolographicEval(unittest.TestCase):
    def test_typechecker_validates_holographic_attrs(self) -> None:
        from zclang.errors import ZcError
        from zclang.parser import parse_source
        from zclang.typecheck import TypeChecker

        ok_src = """
#[holographic_law(regime = "semigroup")]
fn evo(x: i64) -> i64 {
    return x
}

#[holographic_law(regime = "lightcone", c_sim = 2)]
fn chaos_step(x: i64) -> i64 {
    return x
}

#[entropy_event]
fn player_input(x: i64) -> i64 {
    return x
}

#[holographic_observer]
fn render_probe(x: i64) -> i64 {
    return evo(player_input(chaos_step(x)))
}

fn main() -> i32 {
    return i32(render_probe(0i64))
}
"""
        prog = parse_source(ok_src, "holo_ok.zc")
        typed = TypeChecker(prog).check()
        hl = typed.typed_program.holographic_laws
        self.assertEqual(hl["evo"]["regime"], "semigroup")
        self.assertEqual(hl["chaos_step"]["regime"], "lightcone")
        self.assertEqual(hl["chaos_step"]["c_sim"], 2)
        self.assertEqual(hl["player_input"]["role"], "entropy_event")
        self.assertEqual(hl["render_probe"]["role"], "holographic_observer")

        bad_cases = [
            '#[holographic_law(regime = "warp")]\nfn f() -> i64 { return 0i64 }\n',
            '#[holographic_law(c_sim = 1)]\nfn f() -> i64 { return 0i64 }\n',
            '#[entropy_event(foo = 1)]\nfn f() -> i64 { return 0i64 }\n',
            '#[holographic_observer]\n#[entropy_event]\nfn f() -> i64 { return 0i64 }\n',
            '#[holographic_law(regime = "abelian", bogus = 1)]\nfn f() -> i64 { return 0i64 }\n',
            '#[holographic_law(regime = "lightcone", c_sim = "two")]\nfn f() -> i64 { return 0i64 }\n',
        ]
        for idx, bad_src in enumerate(bad_cases):
            with self.assertRaises(ZcError, msg=f"bad_case[{idx}]") as cm:
                TypeChecker(parse_source(bad_src, f"bad_{idx}.zc")).check()
            self.assertIn("E5406", str(cm.exception))

    def test_stdlib_holographic_compiles_strict_and_matches_eager(self) -> None:
        zc_src = """
import "std/holographic"

#[holographic_law(regime = "semigroup")]
fn affine_law(x: u64, a: u64, b: u64, dt: u64, m: u64) -> u64 {
    return holo_affine_jump_mod(x, a, b, dt, m)
}

#[entropy_event]
fn inject_delta(base: i64, d1: i64, d2: i64) -> i64 {
    return holo_abelian_merge(base, d1, d2)
}

#[holographic_observer]
fn check_all() -> i32 {
    m: u64 := 1000000007u64
    a: u64 := 1664525u64
    b: u64 := 1013904223u64
    eager: u64 := 42u64
    for _t in 0..5000 {
        eager = holo_add_mod(holo_mul_mod(a, eager, m), b, m)
    }
    lazy: u64 := affine_law(42u64, a, b, 5000u64, m)
    if lazy != eager {
        return 1i32
    }
    if holo_pow_mod(5u64, 100u64, m) != holo_mul_mod(holo_pow_mod(5u64, 40u64, m), holo_pow_mod(5u64, 60u64, m), m) {
        return 2i32
    }
    v: i64 := inject_delta(10i64, 99i64, -15i64)
    if holo_abelian_retract(v, 99i64) != -5i64 {
        return 3i32
    }
    if !holo_in_past_lightcone(10i64, 100u64, 20i64, 95u64, 2u64) {
        return 4i32
    }
    if holo_in_past_lightcone(10i64, 100u64, 21i64, 95u64, 2u64) {
        return 5i32
    }
    if !holo_causal_rank_lt(10u64, 2u32, 10u64, 5u32) {
        return 6i32
    }
    return 0i32
}

fn main() -> i32 {
    return check_all()
}
"""
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            zf = tdp / "holo_e2e.zc"
            exe = tdp / "holo_e2e"
            zf.write_text(zc_src, encoding="utf-8")
            fmt = subprocess.run([str(ZC_BIN), "fmt", "--check", str(ZC_ROOT / "stdlib" / "std" / "holographic.zc")], capture_output=True, text=True)
            self.assertEqual(fmt.returncode, 0, fmt.stdout + fmt.stderr)
            chk = subprocess.run([str(ZC_BIN), "--strict-syntax", "--check-only", str(zf)], capture_output=True, text=True)
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)
            bld = subprocess.run([str(ZC_BIN), "--strict-syntax", "--cc", "gcc", "--opt", "O2", "-o", str(exe), str(zf)], capture_output=True, text=True)
            self.assertEqual(bld.returncode, 0, bld.stdout + bld.stderr)
            run = subprocess.run([str(exe)], capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
