#!/usr/bin/env python3
"""Unified End-to-End Tests for Previously Isolated `stdlib` & `zclang` Modules.

Part A: Compiles & executes real ZC programs (`--strict-syntax` + GCC `-Werror`)
        importing ALL 8 previously untested `stdlib/std/*.zc` modules:
          `std/dsu`, `std/codec`, `std/cpu`, `std/gpu`, `std/interconnect`,
          `std/quorum`, `std/ring_algebra`, `std/ultra_mem`.
Part B: Exercises ALL 9 previously untested `zclang/*.py` modules + the new
        unification bridges (`loop_pair_simplifier.simplify_ir_term_fixpoint`,
        `self_superoptimizer` sharing `auto_law_discovery` matrices with 0 floats,
        `coupled_pair_blackbox` package import, `capsule_border` v2->v3 bridge,
        `rust_lift` -> `tap_rust_mir` v3 bridge, `c_lift_lattice`, `dbsp_compiler`,
        `dyn_lattice`, `pkg_manager`).
"""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ZC_ROOT = Path(__file__).resolve().parent.parent
if str(ZC_ROOT) not in sys.path:
    sys.path.insert(0, str(ZC_ROOT))

ZC_BIN = ZC_ROOT / "bin" / "zc"


class TestIsolatedModulesUnified(unittest.TestCase):
    def test_all_eight_stdlib_modules_compile_strict_and_run(self) -> None:
        zc_src = """
import "std/dsu"
import "std/codec"
import "std/cpu"
import "std/gpu"
import "std/interconnect"
import "std/quorum"
import "std/ring_algebra"
import "std/ultra_mem"

fn main() -> i32 {
    // 1. std/dsu (fast path-halving + rollback undo trail)
    parent: u32[8] := [0u32; 8]
    size: u32[8] := [0u32; 8]
    dsu_init(parent[0..8], size[0..8], 8u32)
    _ := dsu_union(parent[0..8], size[0..8], 0u32, 1u32)
    _ := dsu_union(parent[0..8], size[0..8], 1u32, 2u32)
    if !dsu_same(parent[0..8], 0u32, 2u32) {
        return 1i32
    }
    if dsu_same(parent[0..8], 0u32, 5u32) {
        return 2i32
    }
    if dsu_component_size(parent[0..8], size[0..8], 2u32) != 3u32 {
        return 3i32
    }
    rpar: u32[6] := [0u32; 6]
    rrk: u32[6] := [0u32; 6]
    tidx: u32[16] := [0u32; 16]
    tp: u32[16] := [0u32; 16]
    tr: u32[16] := [0u32; 16]
    rdsu_init(rpar[0..6], rrk[0..6], 6u32)
    t0: u32 := rdsu_union(rpar[0..6], rrk[0..6], tidx[0..16], tp[0..16], tr[0..16], 0u32, 0u32, 1u32)
    t1: u32 := rdsu_union(rpar[0..6], rrk[0..6], tidx[0..16], tp[0..16], tr[0..16], t0, 1u32, 2u32)
    if !rdsu_same(rpar[0..6], 0u32, 2u32) {
        return 4i32
    }
    _ := rdsu_rollback(rpar[0..6], rrk[0..6], tidx[0..16], tp[0..16], tr[0..16], t1, t0)
    if rdsu_same(rpar[0..6], 0u32, 2u32) || !rdsu_same(rpar[0..6], 0u32, 1u32) {
        return 5i32
    }

    // 2. std/codec
    if subbit_popcnt64(0xF0F00F0Fu64) != subbit_popcnt64_swar(0xF0F00F0Fu64) {
        return 6i32
    }
    if bitnet158_row_bytes(10u32) != 2u32 {
        return 7i32
    }

    // 3. std/cpu
    if cacheline_bytes() == 0u32 || effective_cpus() == 0u32 || page_size_bytes() == 0u32 {
        return 8i32
    }

    // 4. std/gpu
    if (gpu_sram_odd_stride(32u64) & 1u64) != 1u64 {
        return 9i32
    }
    if gpu_sram_padded_slots(64u64, 2u64) < 68u64 {
        return 10i32
    }

    // 5. std/interconnect
    if bitnet_trop_col_bytes(5u32) == 0u32 || bitnet_trop_weight_bytes(5u32, 4u32) == 0u64 || bitnet_trop_state_u64s() == 0u64 {
        return 11i32
    }

    // 6. std/quorum
    m0: u16 := quorum11_mask(0u64)
    m1: u16 := quorum11_mask(1u64)
    if !quorum11_intersects(m0, m1) || quorum11_overlap(m0, m1) == 0u16 {
        return 12i32
    }

    // 7. std/ring_algebra
    if (3u32 *% odd_inv_u32(3u32)) != 1u32 || (7u64 *% odd_inv_u64(7u64)) != 1u64 {
        return 13i32
    }

    // 8. std/ultra_mem
    if umem_popcount64(0xB5B5u64) != umem_popcount64_swar(0xB5B5u64) {
        return 14i32
    }
    if umem_select1_u64(0x14u64, 1u32) != 4u32 || umem_bit_width_u32(255u32) != 8u8 {
        return 15i32
    }
    return 0i32
}
"""
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            zf = tdp / "all_stdlib.zc"
            exe = tdp / "all_stdlib"
            zf.write_text(zc_src, encoding="utf-8")
            chk = subprocess.run([str(ZC_BIN), "--strict-syntax", "--check-only", str(zf)], capture_output=True, text=True)
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)
            bld = subprocess.run([str(ZC_BIN), "--strict-syntax", "--cc", "gcc", "--opt", "O2", "-o", str(exe), str(zf)], capture_output=True, text=True)
            self.assertEqual(bld.returncode, 0, bld.stdout + bld.stderr)
            run = subprocess.run([str(exe)], capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def test_auto_law_discovery_and_self_superoptimizer_unified_zero_float(self) -> None:
        from zclang import auto_law_discovery as ald
        from zclang import self_superoptimizer as sso

        # Shared matrix primitives (zero duplicate implementation)
        self.assertIs(sso.mat_mul, ald.mat_mul)
        self.assertIs(sso.mat_id, ald.mat_id)
        self.assertIs(sso.is_scalar_id, ald.is_scalar_multiple_of_id)
        self.assertEqual(ald.MOD_P, sso.MOD_P)

        # Strictly zero floats in both modules
        for mod_name in ("auto_law_discovery.py", "self_superoptimizer.py"):
            src = (ZC_ROOT / "zclang" / mod_name).read_text(encoding="utf-8")
            tree = ast.parse(src)
            floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
            self.assertEqual(floats, [], f"unexpected float literal in {mod_name}")

        m_rot = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
        self.assertEqual(ald.mat_pow(m_rot, 3), ald.mat_id(3))
        ord_info = sso.discover_projective_order(m_rot)
        self.assertIsNotNone(ord_info)
        assert ord_info is not None
        self.assertEqual(ord_info[0], 3)

    def test_loop_pair_simplifier_coupled_blackbox_and_cli(self) -> None:
        from zclang import coupled_pair_blackbox as cpb
        from zclang import egraph_opt as eg
        from zclang import loop_pair_simplifier as lps

        # Bridge into egraph_opt.IRTerm
        t = eg.ir_neg(eg.ir_neg(eg.ir_var("x")))
        simp_t = lps.simplify_ir_term_fixpoint(t)
        self.assertEqual(simp_t, eg.ir_var("x"))

        # Coupled pipeline helpers
        scale, core = cpb.extract_outer_scale(lps.op("mul", 5, lps.var("f")))
        self.assertEqual(scale, 5)
        self.assertEqual(core, lps.var("f"))
        self.assertEqual(cpb.exact_fib_mod(10, cpb.MOD_NTT), 55)
        self.assertEqual(cpb.exact_ising_sum(1, cpb.MOD_NTT), 3)

        # CLI `bin/zc capsule simplify --demo`
        cli = subprocess.run([str(ZC_BIN), "capsule", "simplify", "--demo"], capture_output=True, text=True)
        self.assertEqual(cli.returncode, 0, cli.stdout + cli.stderr)
        rep = json.loads(cli.stdout)
        self.assertTrue(rep["ok"], rep)
        self.assertTrue(rep["mat_pow_fib_match"], rep)

    def test_c_lift_lattice_dbsp_compiler_and_dyn_lattice(self) -> None:
        from zclang.c_lift_lattice import BitSetLattice, IntIntervalLattice, LatticeCell, Propagator, PropagatorSolver
        from zclang.dbsp_compiler import analyze_dbsp_views
        from zclang.dyn_lattice import check_program_dyn_lattice, format_tagmask, is_disjoint
        from zclang.parser import parse_source
        from zclang.typecheck import TypeChecker

        # 1. c_lift_lattice monotone convergence
        bl = BitSetLattice(("a", "b", "c"))
        ca = LatticeCell(bl, init=bl.top, name="a")
        cb = LatticeCell(bl, init=bl.top, name="b")
        solver = PropagatorSolver()
        solver.add(Propagator((ca,), (cb,), lambda: cb.merge(ca.value & bl.mask_of("a"))))
        ca.merge(bl.mask_of("a", "b"))
        self.assertTrue(solver.solve())
        self.assertEqual(cb.value, bl.mask_of("a"))

        iv = IntIntervalLattice()
        self.assertIsNotNone(iv.meet((0, 10), (5, 20)))

        # 2. dbsp_compiler & dyn_lattice on parsed+typechecked ZC program
        zc_src = """
fn main() -> i32 {
    x: i64 := 7i64
    return i32(x - 7i64)
}
"""
        prog = parse_source(zc_src, "dbsp_dyn_probe.zc")
        tc = TypeChecker(prog)
        typed = tc.check()
        dbsp_rep = analyze_dbsp_views(prog, typed)
        self.assertIsNotNone(dbsp_rep)
        dyn_rep = check_program_dyn_lattice(prog, typed)
        self.assertIsNotNone(dyn_rep)
        self.assertTrue(is_disjoint(1, 2))
        self.assertFalse(is_disjoint(3, 2))
        self.assertTrue(isinstance(format_tagmask(1), str))

    def test_pkg_manager_local_install_discover_remove(self) -> None:
        from zclang.pkg_manager import discover_package_include_dirs, install_package, remove_package

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            pkg_src = tdp / "mini_c_pkg"
            (pkg_src / "include").mkdir(parents=True)
            (pkg_src / "include" / "mini.h").write_text("int mini_add(int a, int b);\n", encoding="utf-8")
            (pkg_src / "mini.c").write_text("int mini_add(int a, int b) { return a + b; }\n", encoding="utf-8")

            proj = tdp / "my_proj"
            proj.mkdir()
            (proj / "zc.toml").write_text('[package]\nname = "my_proj"\nversion = "0.1.0"\n', encoding="utf-8")

            info = install_package(proj, str(pkg_src), name="mini_c_pkg", lang="c")
            self.assertEqual(info["name"], "mini_c_pkg")
            inc_dirs = discover_package_include_dirs(proj)
            self.assertTrue(any("mini_c_pkg" in d for d in inc_dirs), inc_dirs)
            self.assertTrue(remove_package(proj, "mini_c_pkg"))
            self.assertFalse(remove_package(proj, "mini_c_pkg"))

    def test_rust_lift_and_capsule_border_v3_bridges(self) -> None:
        from zclang.binary_tap import eval_capsule_v3
        from zclang.capsule_border import pack_capsule_v3_from_border_python
        from zclang.capsule_v3 import decode_capsule_v3
        from zclang.rust_lift import lift_rust_source, lift_rust_to_capsule_v3

        rs_src = (
            "pub fn rs_mix(x: i64, y: i64) -> i64 {\n"
            "    let t = x.wrapping_mul(3).wrapping_add(y);\n"
            "    t.wrapping_sub(1)\n"
            "}\n"
        )
        lres = lift_rust_source(rs_src, filename="rs_mix.rs")
        self.assertEqual(lres.report.functions, 1)
        with tempfile.TemporaryDirectory() as td:
            zf = Path(td) / "rs_mix.zc"
            zf.write_text(lres.zc_source, encoding="utf-8")
            chk = subprocess.run([str(ZC_BIN), "--strict-syntax", "--check-only", str(zf)], capture_output=True, text=True)
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)

        tap_res = lift_rust_to_capsule_v3(rs_src, "rs_mix")
        dec_rs = decode_capsule_v3(tap_res.capsule_bytes)  # type: ignore[attr-defined]
        self.assertEqual(eval_capsule_v3(dec_rs, (5, 7)), 21)

        py_src = "def py_k(x, y):\n    return (x * 4) + (y - 3)\n"
        blob_v3 = pack_capsule_v3_from_border_python(py_src, "py_k")
        dec_py = decode_capsule_v3(blob_v3)
        self.assertEqual(eval_capsule_v3(dec_py, (6, 10)), 31)

    def test_monomorphize_program_instantiates_generic_fn(self) -> None:
        from zclang.ast import FnDef
        from zclang.monomorphize import monomorphize_program
        from zclang.parser import parse_source

        zc_src = """
fn pick<T>(x: T) -> T {
    return x
}

fn main() -> i32 {
    return pick(0i32)
}
"""
        prog = parse_source(zc_src, "mono_probe.zc")
        mono = monomorphize_program(prog)
        fn_names = [it.name for it in mono.items if isinstance(it, FnDef)]
        self.assertTrue(any("pick" in n for n in fn_names), fn_names)
        self.assertIn("main", fn_names)

    def test_zc_zcm_cli_roundtrip_and_capsule_optimize_and_audit_tiers(self) -> None:
        # 1. `zc zcm` real CLI round-trip: emit -> verify -> cache (miss then hit) -> opt --demo
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            zf = tdp / "mod_demo.zc"
            zcm_out = tdp / "mod_demo.zcm"
            cache_dir = tdp / "zcm_cache"
            zf.write_text("struct Pair { a: i32, b: i32 }\nfn add_one(x: i32) -> i32 { return x + 1i32 }\n", encoding="utf-8")

            em = subprocess.run([str(ZC_BIN), "zcm", "emit", str(zf), "-o", str(zcm_out), "--closed-world"], capture_output=True, text=True)
            self.assertEqual(em.returncode, 0, em.stdout + em.stderr)
            em_j = json.loads(em.stdout)
            self.assertTrue(em_j["ok"])
            self.assertEqual(em_j["symbol_count"], 2)

            ver = subprocess.run([str(ZC_BIN), "zcm", "verify", str(zcm_out)], capture_output=True, text=True)
            self.assertEqual(ver.returncode, 0, ver.stdout + ver.stderr)
            ver_j = json.loads(ver.stdout)
            self.assertTrue(ver_j["ok"])
            self.assertEqual(sorted(ver_j["symbols"]), ["Pair", "add_one"])

            c1 = subprocess.run([str(ZC_BIN), "zcm", "cache", str(zf), "--cache-dir", str(cache_dir)], capture_output=True, text=True)
            self.assertEqual(c1.returncode, 0, c1.stdout + c1.stderr)
            self.assertFalse(json.loads(c1.stdout)["cache_hit"])

            c2 = subprocess.run([str(ZC_BIN), "zcm", "cache", str(zf), "--cache-dir", str(cache_dir)], capture_output=True, text=True)
            self.assertEqual(c2.returncode, 0, c2.stdout + c2.stderr)
            self.assertTrue(json.loads(c2.stdout)["cache_hit"])

            opt = subprocess.run([str(ZC_BIN), "zcm", "opt", "--demo"], capture_output=True, text=True)
            self.assertEqual(opt.returncode, 0, opt.stdout + opt.stderr)
            opt_j = json.loads(opt.stdout)
            self.assertTrue(opt_j["ok"])
            self.assertEqual(opt_j["devirtualized_count"], 1)

        # 2. `zc capsule optimize --demo` exercises google_harvest_opt + silicon_dialect
        copt = subprocess.run([str(ZC_BIN), "capsule", "optimize", "--demo"], capture_output=True, text=True)
        self.assertEqual(copt.returncode, 0, copt.stdout + copt.stderr)
        copt_j = json.loads(copt.stdout)
        self.assertTrue(copt_j["ok"])
        self.assertIn("mul_pow2_to_shl", copt_j["souper"]["rules_applied"])
        self.assertGreater(copt_j["silicon_dialects"]["silicon_op_count"], 0)

        # 3. `zc capsule audit` reports honest module_tiers
        aud = subprocess.run([str(ZC_BIN), "capsule", "audit"], capture_output=True, text=True)
        aud_j = json.loads(aud.stdout)
        self.assertIn("module_tiers", aud_j)
        for tier in ("core_compiler", "cli_wired", "experimental_standalone"):
            self.assertIn(tier, aud_j["module_tiers"])
        self.assertIn("cangjie_chir_opt", aud_j["module_tiers"]["cli_wired"])

        # 4. Dummy audit-gaming `_ = (load_default_dialects, ...)` line removed from driver.py
        driver_src = (ZC_ROOT / "zclang" / "driver.py").read_text(encoding="utf-8")
        self.assertNotIn("_ = (load_default_dialects, souper_optimize, netkat_optimize, highway_select_target)", driver_src)


if __name__ == "__main__":
    unittest.main()
