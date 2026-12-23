#!/usr/bin/env python3
"""Tests for `swarm interact (a >< b)`, `swarm wire`, `par(swarm)`, and `std/swarm`."""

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


class TestInteractionSwarm(unittest.TestCase):
    def test_parser_and_typechecker_swarm_syntax(self) -> None:
        from zclang.ast import ParForStmt, SwarmInteractDef, SwarmWireDef
        from zclang.errors import ZcError
        from zclang.parser import parse_source
        from zclang.typecheck import TypeChecker

        src = """
pub swarm wire k_wire(payload: u64, escrow: i64, mode: "capsule_1way")

pub swarm interact collide(a: u64 >< b: u64) -> u64 {
    return (a *% 131u64) ^ (b +% 17u64)
}

fn main() -> i32 {
    xs: u64[8] := [1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64]
    out: u64[4] := [0u64; 4]
    par(swarm, gravity = 4) for i in 0..4 {
        out[i] = collide(xs[2 * i], xs[2 * i + 1])
    }
    return i32(out[0] - out[0])
}
"""
        prog = parse_source(src, "swarm_parse.zc")
        self.assertTrue(any(isinstance(it, SwarmWireDef) and it.mode == "capsule_1way" for it in prog.items))
        self.assertTrue(any(isinstance(it, SwarmInteractDef) and it.name == "collide" for it in prog.items))
        main_fn = next(it for it in prog.items if getattr(it, "name", "") == "main")
        pf = next(st for st in main_fn.body.stmts if isinstance(st, ParForStmt))
        self.assertEqual(pf.exec_space, "swarm")
        self.assertIsNotNone(pf.gravity)

        typed = TypeChecker(prog).check()
        self.assertIn("collide", typed.typed_program.swarm_rules)
        self.assertEqual(typed.typed_program.swarm_wires["k_wire"]["mode"], "capsule_1way")
        self.assertEqual(typed.typed_program.swarm_wires["k_wire"]["mode_id"], 1)

        bad_wire = 'swarm wire bad_w(payload: u64, escrow: i64, mode: "telepathy")\n'
        with self.assertRaises(ZcError) as cm:
            TypeChecker(parse_source(bad_wire, "bad_wire.zc")).check()
        self.assertIn("E5407", str(cm.exception))

    def test_stdlib_swarm_fmt_strict_and_exec(self) -> None:
        zc_src = """
import "std/swarm"

swarm wire app_wire(payload: u64, escrow: i64, mode: "page_flip")

swarm interact pair_step(a: u64 >< b: u64) -> u64 {
    return swarm_pair_mix(a, b)
}

fn main() -> i32 {
    if swarm_next_gen(65535u32) != 1u32 || swarm_next_gen(0u32) != 1u32 {
        return 1i32
    }
    held: i64 := swarm_escrow_begin(1000i64, 250i64)
    if held != 750i64 || swarm_escrow_abort(held, 250i64) != 1000i64 {
        return 2i32
    }
    if !swarm_gravity_improves(5u64, 50u64) || swarm_gravity_improves(50u64, 5u64) {
        return 3i32
    }
    out: u64[4] := [0u64; 4]
    par(swarm, gravity = 2) for i in 0..4 {
        out[i] = pair_step(i as u64 + 1u64, (i as u64 + 10u64))
    }
    if out[0] != swarm_pair_mix(1u64, 10u64) || out[3] != swarm_pair_mix(4u64, 13u64) {
        return 4i32
    }
    return 0i32
}
"""
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            zf = tdp / "swarm_e2e.zc"
            exe = tdp / "swarm_e2e"
            zf.write_text(zc_src, encoding="utf-8")
            fmt_std = subprocess.run([str(ZC_BIN), "fmt", "--check", str(ZC_ROOT / "stdlib" / "std" / "swarm.zc")], capture_output=True, text=True)
            self.assertEqual(fmt_std.returncode, 0, fmt_std.stdout + fmt_std.stderr)
            chk = subprocess.run([str(ZC_BIN), "--strict-syntax", "--check-only", str(zf)], capture_output=True, text=True)
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)
            bld = subprocess.run([str(ZC_BIN), "--strict-syntax", "--cc", "gcc", "--opt", "O2", "-o", str(exe), str(zf)], capture_output=True, text=True)
            self.assertEqual(bld.returncode, 0, bld.stdout + bld.stderr)
            run = subprocess.run([str(exe)], capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
