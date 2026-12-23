#!/usr/bin/env python3
"""E2E Multi-Language Unification Suite for `ZcCapsule v3` (RVSDG) + Semantic Taps.

Proves:
  1. Zero-float & zero-`ast.Div` audit of `capsule_v3.py`, `tap_clang_ast.py`, `tap_rust_mir.py`.
  2. Clang AST Tap preserves GNU C (`__section__`, `SYSCALL_DEFINE`-style `__typeof(__builtin_choose_expr(...))`,
     `restrict`, inline asm barriers, unknown `opaque_asm` honesty, e-graph certification, affine collapse).
  3. Rust MIR Tap preserves `&mut [i64]`/`&[i64]` borrow-checker exclusivity (`LAW_EXCLUSIVE` +
     `FLAG_RUST_MIR_PROVEN`), branches (`OP_GAMMA`), affine collapse, and e-graph certification.
  4. ZERO-FFI CROSS-LANGUAGE UNIFICATION: identical algorithm compiled from GNU C (Clang AST Tap),
     Rust (Rust MIR Tap), and Python (`capsule_v3.py`) executes directly on the SAME persistent
     64-bit `RegionID`-partitioned `ZcLivingFiber` pages with bit-exact identical outputs under
     both `-std=c11 -O3 -Wall -Wextra -Werror` and UBSan `-Wpedantic`.
  5. Bidirectional Syntax Lens (Inversion 4): renders binary `.zcv3` back to canonical `.zc` passing
     `bin/zc --strict-syntax --check-only` and `bin/zc fmt --check`.
"""

from __future__ import annotations

import ast
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ZC_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ZC_ROOT))

from zclang.capsule_v3 import (
    EFF_BARRIER,
    EFF_OPAQUE_ASM,
    FLAG_CLANG_AST_RESTRICT,
    FLAG_EGRAPH_VERIFIED,
    FLAG_RUST_MIR_PROVEN,
    LAW_EXCLUSIVE,
    OP_GAMMA,
    OP_LOOP_AFFINE_CLOSED,
    OP_SILICON_OP,
    decode_capsule_v3,
    pack_capsule_v3_from_python_fn,
    render_capsule_v3_as_zc,
)
from zclang.tap_clang_ast import tap_clang_ast_to_capsule_v3
from zclang.tap_rust_mir import tap_rust_mir_to_capsule_v3

# Shared kernel algorithm across GNU C, Rust, and Python (with redundant algebra for e-graph!)
GNU_C_KERNEL = r"""
typedef __typeof(__builtin_choose_expr(
    (__builtin_types_compatible_p(typeof((char *)0), typeof(0LL)) ||
     __builtin_types_compatible_p(typeof((char *)0), typeof(0ULL))),
    0LL, 0L)) kern_i64_t;

__attribute__((section(".init.text")))
long long sovereign_kernel(
    long long x,
    long long n,
    long long * restrict dst,
    const long long * restrict src
) {
    kern_i64_t acc = ((x * 8) + 0) ^ x ^ x;
    for (long long i = 0; i < n; ++i) {
        acc = acc * 3 + 7;
    }
    __asm__ __volatile__("" ::: "memory");
    if (n > 0) {
        dst[0] = acc + src[0];
        return acc;
    } else {
        return acc + 1;
    }
}
"""

GNU_C_OPAQUE_ASM = r"""
long long opaque_probe(long long x) {
    __asm__ __volatile__("foobar_secret %0" :: "r"(x) : "memory");
    return x + 1;
}
"""

RUST_KERNEL = r"""
pub fn sovereign_kernel(x: i64, n: i64, dst: &mut [i64], src: &[i64]) -> i64 {
    let mut acc: i64 = ((x.wrapping_mul(8)).wrapping_add(0)) ^ x ^ x;
    let mut i: i64 = 0;
    while i < n {
        acc = acc.wrapping_mul(3).wrapping_add(7);
        i = i.wrapping_add(1);
    }
    if n > 0 {
        dst[0] = acc.wrapping_add(src[0]);
        acc
    } else {
        acc.wrapping_add(1)
    }
}
"""

PY_KERNEL = r"""
def sovereign_kernel(x, n, dst, src):
    acc = ((x * 8) + 0) ^ x ^ x
    for i in range(n):
        acc = acc * 3 + 7
    if n > 0:
        dst[0] = acc + src[0]
        return acc
    else:
        return acc + 1
"""

GNU_C_MULTIFN_SLICE = r"""
static long long mix_key(long long k) {
    return (k * 5) ^ 19;
}

__attribute__((section(".sched.text")))
long long slice_pipeline(
    long long x,
    long long n,
    long long * restrict dst,
    const long long * restrict src
) {
    long long seed = mix_key(x);
    long long acc = seed;
    for (long long i = 0; i < n; ++i) {
        long long v = src[i] * 3 + seed;
        dst[i] = v;
        acc = acc ^ v;
    }
    if (__builtin_expect(n > 0, 1)) {
        return acc;
    } else {
        return seed + 1;
    }
}
"""

RUST_MULTIFN_SLICE = r"""
fn mix_key(k: i64) -> i64 {
    k.wrapping_mul(5) ^ 19
}

pub fn slice_pipeline(x: i64, n: i64, dst: &mut [i64], src: &[i64]) -> i64 {
    let seed: i64 = mix_key(x);
    let mut acc: i64 = seed;
    let mut i: i64 = 0;
    while i < n {
        let v: i64 = src[i as usize].wrapping_mul(3).wrapping_add(seed);
        dst[i as usize] = v;
        acc = acc ^ v;
        i = i.wrapping_add(1);
    }
    if n > 0 {
        acc
    } else {
        seed.wrapping_add(1)
    }
}
"""

C_UNIFIED_RUNNER = r"""
#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif
#include "zc_capsule_v3_native.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint8_t *load_file(const char *path, size_t *len_out) {
    FILE *f = fopen(path, "rb");
    assert(f != NULL);
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    assert(sz > 0);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    assert(buf != NULL);
    assert(fread(buf, 1u, (size_t)sz, f) == (size_t)sz);
    fclose(f);
    *len_out = (size_t)sz;
    return buf;
}

int main(int argc, char **argv) {
    assert(argc == 3 || argc == 4);
    if (strcmp(argv[1], "check_opaque") == 0) {
        size_t clen = 0u;
        uint8_t *cbuf = load_file(argv[2], &clen);
        uint32_t perms = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_FIBER | ZCVID_CAP3_PERM_SILICON_OP;
        int rc = zcvid_capsule_v3_validate(cbuf, clen, perms, ZCVID_CAP3_EFF_BARRIER, NULL);
        free(cbuf);
        printf("OPAQUE_RC:%d\n", rc);
        return (rc == 8) ? 0 : 1;
    }

    if (strcmp(argv[1], "native_slice") == 0) {
        size_t clen = 0u;
        uint8_t *cbuf = load_file(argv[2], &clen);
        int64_t x = strtoll(argv[3], NULL, 10);
        int64_t n = 16;
        const char *p_dst = "/tmp/zc_unify_nat_dst.zclf";
        const char *p_src = "/tmp/zc_unify_nat_src.zclf";
        remove(p_dst);
        remove(p_src);
        ZcLivingFiber f_dst, f_src;
        assert(zc_living_open_region(&f_dst, p_dst, 64u, 8u, 34u));
        assert(zc_living_open_region(&f_src, p_src, 64u, 8u, 35u));
        int64_t *dst_p = NULL, *src_p = NULL;
        size_t dst_l = 0u, src_l = 0u;
        assert(zc_living_i64_view(&f_dst, &dst_p, &dst_l));
        assert(zc_living_i64_view(&f_src, &src_p, &src_l));
        for (int64_t i = 0; i < n; ++i) {
            int64_t sv = i * 7 + 3;
            memcpy((uint8_t *)(void *)src_p + (size_t)i * 8u, &sv, 8u);
        }
        uint32_t perms = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_FIBER |
                         ZCVID_CAP3_PERM_POW_ASSOC | ZCVID_CAP3_PERM_DUALMAP_RX |
                         ZCVID_CAP3_PERM_LOOP_THETA | ZCVID_CAP3_PERM_BRANCH_GAMMA |
                         ZCVID_CAP3_PERM_MEM_REGION | ZCVID_CAP3_PERM_SILICON_OP |
                         ZCVID_CAP3_PERM_EGRAPH_CERT;
        ZcDualCodeArena dual;
        assert(zc_dual_arena_init(&dual, zc_sov_page_size()));
        ZcCap3NativeFn nfn = NULL;
        assert(zc_cap3_compile_native(cbuf, clen, perms, ZCVID_CAP3_EFF_BARRIER, &dual, &nfn, NULL) == 0);
        ZcCap3EvalCtx ctx;
        zc_cap3_ctx_init(&ctx, perms, ZCVID_CAP3_EFF_BARRIER);
        ctx.params[0] = x;
        ctx.params[1] = n;
        ctx.regions[0] = zc_cap3_mem_from_living(&f_dst, true, NULL);
        ctx.regions[1] = zc_cap3_mem_from_living(&f_src, false, NULL);
        ctx.region_count = 2u;
        int64_t r_ev = 0, r_nat = 0;
        assert(zc_cap3_eval(cbuf, clen, &ctx, &r_ev) == 0);
        int64_t d_ev = 0, d_nat = 0;
        memcpy(&d_ev, (uint8_t *)(void *)dst_p + 15u * 8u, 8u);
        memset(dst_p, 0, (size_t)n * 8u);
        assert(zc_cap3_exec_native(nfn, cbuf, clen, &ctx, &r_nat) == 0);
        memcpy(&d_nat, (uint8_t *)(void *)dst_p + 15u * 8u, 8u);
        assert(r_ev == r_nat && d_ev == d_nat);
        printf("NAT_RET:%lld:DST15:%lld\n", (long long)r_nat, (long long)d_nat);
        zc_dual_arena_free(&dual);
        zc_living_close(&f_dst);
        zc_living_close(&f_src);
        remove(p_dst);
        remove(p_src);
        free(cbuf);
        return 0;
    }

    size_t clen = 0u;
    uint8_t *cbuf = load_file(argv[1], &clen);
    int64_t x = strtoll(argv[2], NULL, 10);
    int64_t n = strtoll(argv[3], NULL, 10);

    const char *p_dst = "/tmp/zc_unify_dst.zclf";
    const char *p_src = "/tmp/zc_unify_src.zclf";
    remove(p_dst);
    remove(p_src);

    ZcLivingFiber f_dst, f_src;
    assert(zc_living_open_region(&f_dst, p_dst, 256u, 16u, 30u));
    assert(zc_living_open_region(&f_src, p_src, 256u, 16u, 31u));
    int64_t *dst_p = NULL, *src_p = NULL;
    size_t dst_l = 0u, src_l = 0u;
    assert(zc_living_i64_view(&f_dst, &dst_p, &dst_l));
    assert(zc_living_i64_view(&f_src, &src_p, &src_l));
    int64_t src_v = 1000;
    memcpy(src_p, &src_v, sizeof(src_v));

    uint32_t perms = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_FIBER |
                     ZCVID_CAP3_PERM_POW_ASSOC | ZCVID_CAP3_PERM_LOOP_THETA |
                     ZCVID_CAP3_PERM_BRANCH_GAMMA | ZCVID_CAP3_PERM_MEM_REGION |
                     ZCVID_CAP3_PERM_SILICON_OP | ZCVID_CAP3_PERM_EGRAPH_CERT;
    ZcCap3EvalCtx ctx;
    zc_cap3_ctx_init(&ctx, perms, ZCVID_CAP3_EFF_BARRIER);
    ctx.params[0] = x;
    ctx.params[1] = n;
    ctx.regions[0] = zc_cap3_mem_from_living(&f_dst, true, NULL);
    ctx.regions[1] = zc_cap3_mem_from_living(&f_src, false, NULL);
    ctx.region_count = 2u;

    int64_t ret = 0;
    int rc = zc_cap3_eval(cbuf, clen, &ctx, &ret);
    if (rc != 0) {
        fprintf(stderr, "eval failed rc=%d\n", rc);
        zc_living_close(&f_dst);
        zc_living_close(&f_src);
        free(cbuf);
        return 2;
    }
    int64_t dst_v = 0;
    memcpy(&dst_v, dst_p, sizeof(dst_v));
    printf("RET:%lld:DST:%lld:R1CYC:%llu:INT2CYC:%llu\n",
           (long long)ret, (long long)dst_v,
           (unsigned long long)ctx.alias_tier_counts[ZC_ALIAS_REGION_ID_1CYCLE],
           (unsigned long long)ctx.alias_tier_counts[ZC_ALIAS_INTERVAL_2CYCLE]);

    zc_living_close(&f_dst);
    zc_living_close(&f_src);
    remove(p_dst);
    remove(p_src);
    free(cbuf);
    return 0;
}
"""


def _expected_kernel(x: int, n: int, src0: int = 1000) -> tuple[int, int]:
    acc = ((x * 8) + 0) ^ x ^ x
    for _ in range(n):
        acc = (acc * 3 + 7) & ((1 << 64) - 1)
    if acc >= (1 << 63):
        acc -= 1 << 64
    if n > 0:
        return acc, acc + src0
    return acc + 1, 0


class TestCapsuleV3Taps(unittest.TestCase):
    def test_zero_float_and_div_audit(self) -> None:
        for rel in ("zclang/capsule_v3.py", "zclang/tap_clang_ast.py", "zclang/tap_rust_mir.py"):
            path = ZC_ROOT.joinpath(rel)
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"float literal {node.value!r} found in {rel}")
                if isinstance(node, ast.Div):
                    self.fail(f"ast.Div found in {rel}:{getattr(node, 'lineno', '?')}")

    def test_clang_ast_tap_gnu_semantics_and_opaque_gate(self) -> None:
        res = tap_clang_ast_to_capsule_v3(GNU_C_KERNEL, "sovereign_kernel")
        self.assertEqual(res.link_section, ".init.text")
        self.assertEqual(res.restrict_params, ("dst", "src"))
        self.assertEqual(res.rw_regions, ("dst",))
        self.assertEqual(res.ro_regions, ("src",))
        self.assertTrue(res.affine_collapsed)
        self.assertGreater(res.egraph_steps, 0)
        self.assertNotEqual(res.egraph_cert_hash, 0)
        self.assertEqual(res.silicon_effect_mask, EFF_BARRIER)

        dec = decode_capsule_v3(res.capsule_bytes)
        self.assertEqual(dec.link_section, ".init.text")
        self.assertTrue(dec.flags & FLAG_CLANG_AST_RESTRICT)
        self.assertTrue(dec.flags & FLAG_EGRAPH_VERIFIED)
        self.assertTrue(dec.law_mask & LAW_EXCLUSIVE)
        ops = [nd[0] for nd in dec.nodes]
        self.assertIn(OP_LOOP_AFFINE_CLOSED, ops)
        self.assertIn(OP_GAMMA, ops)
        self.assertIn(OP_SILICON_OP, ops)

        # Negative honesty test: unknown asm must stay EFF_OPAQUE_ASM and be rejected
        bad = tap_clang_ast_to_capsule_v3(GNU_C_OPAQUE_ASM, "opaque_probe")
        self.assertTrue(bad.silicon_effect_mask & EFF_OPAQUE_ASM)
        with tempfile.TemporaryDirectory() as td:
            c_src = Path(td).joinpath("runner.c")
            exe = Path(td).joinpath("runner")
            cap = Path(td).joinpath("opaque.zcv3")
            c_src.write_text(C_UNIFIED_RUNNER, encoding="utf-8")
            cap.write_bytes(bad.capsule_bytes)
            comp = subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", f"-I{ZC_ROOT.joinpath('csrc')}", str(c_src), "-o", str(exe)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(comp.returncode, 0, comp.stderr)
            run = subprocess.run([str(exe), "check_opaque", str(cap)], capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertEqual(run.stdout.strip(), "OPAQUE_RC:8")

    def test_rust_mir_tap_exclusivity_and_collapse(self) -> None:
        res = tap_rust_mir_to_capsule_v3(RUST_KERNEL, "sovereign_kernel")
        self.assertEqual(res.rw_regions, ("dst",))
        self.assertEqual(res.ro_regions, ("src",))
        self.assertTrue(res.affine_collapsed)
        self.assertGreater(res.egraph_steps, 0)
        self.assertNotEqual(res.egraph_cert_hash, 0)

        dec = decode_capsule_v3(res.capsule_bytes)
        self.assertTrue(dec.flags & FLAG_RUST_MIR_PROVEN)
        self.assertTrue(dec.flags & FLAG_EGRAPH_VERIFIED)
        self.assertTrue(dec.law_mask & LAW_EXCLUSIVE)
        self.assertEqual(dec.regions[0][6], 1)  # mem_rw_mask = bit 0 (`dst`)
        self.assertEqual(dec.regions[0][7], 2)  # mem_ro_mask = bit 1 (`src`)
        ops = [nd[0] for nd in dec.nodes]
        self.assertIn(OP_LOOP_AFFINE_CLOSED, ops)
        self.assertIn(OP_GAMMA, ops)

    def test_zero_ffi_cross_language_unification_and_ubsan(self) -> None:
        c_cap = tap_clang_ast_to_capsule_v3(GNU_C_KERNEL, "sovereign_kernel").capsule_bytes
        r_cap = tap_rust_mir_to_capsule_v3(RUST_KERNEL, "sovereign_kernel").capsule_bytes
        p_cap = pack_capsule_v3_from_python_fn(
            PY_KERNEL, mem_params={"dst": (0, True), "src": (1, False)}, link_section=".init.text"
        )

        with tempfile.TemporaryDirectory() as td:
            c_src = Path(td).joinpath("runner.c")
            c_src.write_text(C_UNIFIED_RUNNER, encoding="utf-8")
            exe_o3 = Path(td).joinpath("runner_o3")
            exe_ub = Path(td).joinpath("runner_ub")
            for exe, extra in (
                (exe_o3, ["-O3"]),
                (exe_ub, ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-Wpedantic"]),
            ):
                comp = subprocess.run(
                    ["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", *extra, f"-I{ZC_ROOT.joinpath('csrc')}", str(c_src), "-o", str(exe)],
                    capture_output=True, text=True, check=False,
                )
                self.assertEqual(comp.returncode, 0, comp.stderr)

            caps = {"clang_c": c_cap, "rust_mir": r_cap, "python": p_cap}
            for x_val, n_val in ((5, 10), (7, 0), (13, 25)):
                exp_ret, exp_dst = _expected_kernel(x_val, n_val, 1000)
                for exe in (exe_o3, exe_ub):
                    results = {}
                    for label, blob in caps.items():
                        cf = Path(td).joinpath(f"{label}.zcv3")
                        cf.write_bytes(blob)
                        run = subprocess.run(
                            [str(exe), str(cf), str(x_val), str(n_val)],
                            capture_output=True, text=True, check=False,
                        )
                        self.assertEqual(run.returncode, 0, f"{label}: {run.stderr}")
                        parts = run.stdout.strip().split(":")
                        got_ret = int(parts[1])
                        got_dst = int(parts[3])
                        r1c = int(parts[5])
                        i2c = int(parts[7])
                        self.assertEqual(got_ret, exp_ret, (label, x_val, n_val))
                        self.assertEqual(got_dst, exp_dst, (label, x_val, n_val))
                        self.assertEqual(r1c + i2c, 1)
                        results[label] = (got_ret, got_dst)
                    self.assertEqual(results["clang_c"], results["rust_mir"])
                    self.assertEqual(results["rust_mir"], results["python"])

    def test_bidirectional_lens_to_canonical_zc(self) -> None:
        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        c_blob = tap_clang_ast_to_capsule_v3(GNU_C_KERNEL, "sovereign_kernel").capsule_bytes
        r_blob = tap_rust_mir_to_capsule_v3(RUST_KERNEL, "sovereign_kernel").capsule_bytes
        with tempfile.TemporaryDirectory() as td:
            for label, blob in (("clang_lens", c_blob), ("rust_lens", r_blob)):
                rendered = render_capsule_v3_as_zc(blob, fn_name=label)
                out_zc = Path(td).joinpath(f"{label}.zc")
                out_zc.write_text(rendered, encoding="utf-8")
                chk = subprocess.run(
                    [zc_bin, "--strict-syntax", "--check-only", str(out_zc)],
                    capture_output=True, text=True, check=False,
                )
                self.assertEqual(chk.returncode, 0, f"{label}:\n{rendered}\n{chk.stdout}{chk.stderr}")
                fmt = subprocess.run(
                    [zc_bin, "fmt", "--check", str(out_zc)],
                    capture_output=True, text=True, check=False,
                )
                self.assertEqual(fmt.returncode, 0, f"{label} fmt:\n{rendered}\n{fmt.stdout}{fmt.stderr}")

    def test_multifn_slice_loop_native_dualmap_and_lens(self) -> None:
        c_res = tap_clang_ast_to_capsule_v3(GNU_C_MULTIFN_SLICE, "slice_pipeline")
        r_res = tap_rust_mir_to_capsule_v3(RUST_MULTIFN_SLICE, "slice_pipeline")
        self.assertEqual(c_res.link_section, ".sched.text")
        self.assertEqual(r_res.rw_regions, ("dst",))
        self.assertEqual(r_res.ro_regions, ("src",))

        seed = (11 * 5) ^ 19
        exp_acc = seed
        exp_d15 = 0
        for i in range(16):
            v = (i * 7 + 3) * 3 + seed
            exp_d15 = v
            exp_acc ^= v

        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        with tempfile.TemporaryDirectory() as td:
            c_src = Path(td).joinpath("runner.c")
            c_src.write_text(C_UNIFIED_RUNNER, encoding="utf-8")
            exe_o3 = Path(td).joinpath("runner_o3")
            exe_ub = Path(td).joinpath("runner_ub")
            for exe, extra in (
                (exe_o3, ["-O3"]),
                (exe_ub, ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-Wpedantic"]),
            ):
                comp = subprocess.run(
                    ["gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", *extra, f"-I{ZC_ROOT.joinpath('csrc')}", str(c_src), "-o", str(exe)],
                    capture_output=True, text=True, check=False,
                )
                self.assertEqual(comp.returncode, 0, comp.stderr)

            for label, blob in (("clang_slice", c_res.capsule_bytes), ("rust_slice", r_res.capsule_bytes)):
                cf = Path(td).joinpath(f"{label}.zcv3")
                cf.write_bytes(blob)
                for exe in (exe_o3, exe_ub):
                    run = subprocess.run(
                        [str(exe), "native_slice", str(cf), "11"],
                        capture_output=True, text=True, check=False,
                    )
                    self.assertEqual(run.returncode, 0, f"{label}: {run.stdout}{run.stderr}")
                    self.assertEqual(run.stdout.strip(), f"NAT_RET:{exp_acc}:DST15:{exp_d15}", label)
                rendered = render_capsule_v3_as_zc(blob, fn_name=label)
                out_zc = Path(td).joinpath(f"{label}.zc")
                out_zc.write_text(rendered, encoding="utf-8")
                chk = subprocess.run(
                    [zc_bin, "--strict-syntax", "--check-only", str(out_zc)],
                    capture_output=True, text=True, check=False,
                )
                self.assertEqual(chk.returncode, 0, f"{label}:\n{rendered}\n{chk.stdout}{chk.stderr}")
                fmt = subprocess.run(
                    [zc_bin, "fmt", "--check", str(out_zc)],
                    capture_output=True, text=True, check=False,
                )
                self.assertEqual(fmt.returncode, 0, f"{label} fmt:\n{rendered}\n{fmt.stdout}{fmt.stderr}")

    def test_cli_4lang_pullback_atlas_and_sovereign_audit(self) -> None:
        import json

        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        zc_src = (
            "fn mix_key(k: i64) -> i64 {\n"
            "    return (k * 5i64) ^ 19i64\n"
            "}\n\n"
            '#[link_section(section = ".sched.text")]\n'
            "fn slice_pipeline(x: i64, n: i64, dst: i64[], src: i64[]) -> i64 {\n"
            "    seed: i64 := mix_key(x)\n"
            "    acc: i64 := seed\n"
            "    i: i64 := 0i64\n"
            "    while i < n {\n"
            "        v: i64 := src[i] * 3i64 + seed\n"
            "        dst[i] = v\n"
            "        acc = acc ^ v\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    if n > 0i64 {\n"
            "        return acc\n"
            "    } else {\n"
            "        return seed + 1i64\n"
            "    }\n"
            "}\n"
        )
        # 1. Sovereign codebase audit gate via CLI
        aud = subprocess.run([zc_bin, "capsule", "audit"], capture_output=True, text=True, check=False)
        self.assertEqual(aud.returncode, 0, aud.stdout + aud.stderr)
        aud_j = json.loads(aud.stdout)
        self.assertTrue(aud_j["ok"], aud_j)
        self.assertEqual(aud_j["sovereign_orphans"], [])
        self.assertEqual(aud_j["sovereign_float_or_div_violations"], {})
        self.assertIn("module_tiers", aud_j)
        self.assertEqual(
            aud_j["core_compiler_count"]
            + aud_j["cli_wired_count"]
            + aud_j["experimental_standalone_count"],
            aud_j["zclang_module_count"],
        )
        self.assertEqual(
            aud_j["driver_reachable_count"],
            aud_j["core_compiler_count"] + aud_j["cli_wired_count"],
        )
        self.assertTrue(aud_j["core_compile_reaches_sovereign"], aud_j)
        self.assertEqual(aud_j["csrc_unregistered_headers"], [])
        self.assertEqual(aud_j["csrc_stale_catalog_entries"], [])
        self.assertEqual(aud_j["csrc_registered_count"], aud_j["csrc_header_count"])
        self.assertTrue(aud_j["csrc_sovereign_stack_wired"], aud_j)

        # 2. Ingest ALL 4 languages (.zc, .c, .rs, .py) via `bin/zc capsule ingest`
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            f_zc = tdp.joinpath("k.zc")
            f_c = tdp.joinpath("k.c")
            f_rs = tdp.joinpath("k.rs")
            f_py = tdp.joinpath("k.py")
            f_zc.write_text(zc_src, encoding="utf-8")
            f_c.write_text(GNU_C_KERNEL, encoding="utf-8")
            f_rs.write_text(RUST_KERNEL, encoding="utf-8")
            f_py.write_text(PY_KERNEL, encoding="utf-8")

            c_zc = tdp.joinpath("k_zc.zcv3")
            c_c = tdp.joinpath("k_c.zcv3")
            c_rs = tdp.joinpath("k_rs.zcv3")
            c_py = tdp.joinpath("k_py.zcv3")
            for cmd in (
                [zc_bin, "capsule", "ingest", str(f_zc), "--fn", "slice_pipeline", "-o", str(c_zc)],
                [zc_bin, "capsule", "ingest", str(f_c), "--fn", "sovereign_kernel", "-o", str(c_c)],
                [zc_bin, "capsule", "ingest", str(f_rs), "--fn", "sovereign_kernel", "-o", str(c_rs)],
                [zc_bin, "capsule", "ingest", str(f_py), "--fn", "sovereign_kernel", "--mem", "dst:rw,src:ro", "-o", str(c_py)],
            ):
                p = subprocess.run(cmd, capture_output=True, text=True, check=False)
                self.assertEqual(p.returncode, 0, f"{cmd}\n{p.stdout}{p.stderr}")

            # 3. Inspect metadata + lens projection check
            ins = subprocess.run([zc_bin, "capsule", "inspect", str(c_zc)], capture_output=True, text=True, check=False)
            self.assertEqual(ins.returncode, 0, ins.stderr)
            ins_j = json.loads(ins.stdout)
            self.assertEqual(ins_j["version"], 3)
            self.assertEqual(ins_j["link_section"], ".sched.text")

            lens_out = tdp.joinpath("lens_zc.zc")
            ln_p = subprocess.run(
                [zc_bin, "capsule", "lens", str(c_zc), "--fn", "proj_entry", "-o", str(lens_out)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(ln_p.returncode, 0, ln_p.stderr)
            self.assertEqual(subprocess.run([zc_bin, "--strict-syntax", "--check-only", str(lens_out)], capture_output=True).returncode, 0)
            self.assertEqual(subprocess.run([zc_bin, "fmt", "--check", str(lens_out)], capture_output=True).returncode, 0)

            # 4. Run `.zc` slice capsule natively via Dual-Map RW->RX (with Chordal RegAlloc + Farkas hoist!)
            runner_c = tdp.joinpath("runner.c")
            runner_c.write_text(C_UNIFIED_RUNNER, encoding="utf-8")
            exe = tdp.joinpath("runner_o3")
            comp = subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", f"-I{ZC_ROOT.joinpath('csrc')}", str(runner_c), "-o", str(exe)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(comp.returncode, 0, comp.stderr)
            seed = (11 * 5) ^ 19
            exp_acc = seed
            exp_d15 = 0
            for i in range(16):
                v = (i * 7 + 3) * 3 + seed
                exp_d15 = v
                exp_acc ^= v
            r_zc = subprocess.run([str(exe), "native_slice", str(c_zc), "11"], capture_output=True, text=True, check=False)
            self.assertEqual(r_zc.returncode, 0, r_zc.stdout + r_zc.stderr)
            self.assertEqual(r_zc.stdout.strip(), f"NAT_RET:{exp_acc}:DST15:{exp_d15}")

            # 5. Cross-language 3-way parity on `.c`, `.rs`, `.py` capsules ingested through CLI
            exp_ret, exp_dst = _expected_kernel(13, 25, 1000)
            for cap_f in (c_c, c_rs, c_py):
                rr = subprocess.run([str(exe), str(cap_f), "13", "25"], capture_output=True, text=True, check=False)
                self.assertEqual(rr.returncode, 0, rr.stdout + rr.stderr)
                parts = rr.stdout.strip().split(":")
                self.assertEqual((int(parts[1]), int(parts[3])), (exp_ret, exp_dst))

    def test_cli_capsule_simplify_tournament_and_v2_ingest(self) -> None:
        import json

        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))

        # 1. `bin/zc capsule simplify --demo`
        sp = subprocess.run([zc_bin, "capsule", "simplify", "--demo"], capture_output=True, text=True, check=False)
        self.assertEqual(sp.returncode, 0, sp.stdout + sp.stderr)
        sp_j = json.loads(sp.stdout)
        self.assertTrue(sp_j["ok"], sp_j)
        self.assertEqual(sp_j["simplified"], "mul(5, abs(x))")
        self.assertEqual(sp_j["outer_scale"], 5)
        self.assertTrue(sp_j["mat_pow_fib_match"])
        self.assertNotIn("ald_identity_scalar", sp_j)
        self.assertNotIn("sso_identity_scalar", sp_j)

        # 2. `bin/zc capsule tournament --check`
        tr = subprocess.run([zc_bin, "capsule", "tournament", "--check"], capture_output=True, text=True, check=False)
        self.assertEqual(tr.returncode, 0, tr.stdout + tr.stderr)
        tr_j = json.loads(tr.stdout)
        self.assertTrue(tr_j["ok"], tr_j)
        self.assertGreaterEqual(tr_j["backend_count"], 1)
        self.assertGreaterEqual(len(tr_j["kept_indices"]), 1)

        # 3. `bin/zc capsule ingest --v2 <py> --fn <name> -o <out.zcc>`
        py_v2 = "def f(x: int, y: int) -> int:\n    return (x + y) * 3 + x\n"
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            f_py = tdp.joinpath("v2.py")
            out_zcc = tdp.joinpath("v2.zcc")
            f_py.write_text(py_v2, encoding="utf-8")
            ig = subprocess.run(
                [zc_bin, "capsule", "ingest", str(f_py), "--v2", "--fn", "f", "-o", str(out_zcc)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(ig.returncode, 0, ig.stdout + ig.stderr)
            ig_j = json.loads(ig.stdout)
            self.assertTrue(ig_j["ok"], ig_j)
            self.assertEqual(ig_j["version"], 2)
            self.assertEqual(ig_j["lifted_fn_name"], "f")
            self.assertGreater(ig_j["bytes"], 0)
            self.assertTrue(out_zcc.is_file())

    def test_sovereign_attr_core_zc_compile_and_run(self) -> None:
        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        sov_stdlib = ZC_ROOT.joinpath("stdlib", "std", "sovereign.zc")
        self.assertEqual(
            subprocess.run([zc_bin, "--strict-syntax", "--check-only", str(sov_stdlib)], capture_output=True).returncode,
            0,
        )
        self.assertEqual(
            subprocess.run([zc_bin, "fmt", "--check", str(sov_stdlib)], capture_output=True).returncode,
            0,
        )

        zc_src = (
            'import "std/sovereign"\n'
            'import "std/io"\n\n'
            "fn mix_key(k: i64) -> i64 {\n"
            "    return (k * 5i64) ^ 19i64\n"
            "}\n\n"
            "#[sovereign]\n"
            "fn sov_affine(x: i64, n: i64) -> i64 {\n"
            "    acc: i64 := mix_key(x)\n"
            "    i: i64 := 0i64\n"
            "    while i < n {\n"
            "        acc = acc * 3i64 + 7i64\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    if n > 0i64 {\n"
            "        return acc + 11i64\n"
            "    } else {\n"
            "        return acc + 1i64\n"
            "    }\n"
            "}\n\n"
            "#[sovereign]\n"
            "fn sov_slice(x: i64, n: i64, dst: i64[], src: const i64[]) -> i64 {\n"
            "    seed: i64 := mix_key(x)\n"
            "    acc: i64 := seed\n"
            "    i: i64 := 0i64\n"
            "    while i < n {\n"
            "        v: i64 := src[i] * 3i64 + seed\n"
            "        dst[i] = v\n"
            "        acc = acc ^ v\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    return acc\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    ns: [i64; 6] := [-3i64, 0i64, 5i64, 31i64, 32i64, 100i64]\n"
            "    k: i64 := 0i64\n"
            "    sum: i64 := 0i64\n"
            "    while k < 6i64 {\n"
            "        sum = sum ^ sov_affine(7i64, ns[k])\n"
            "        k = k + 1i64\n"
            "    }\n"
            "    src_buf: [i64; 16] := [0i64; 16]\n"
            "    dst_buf: [i64; 16] := [0i64; 16]\n"
            "    i: i64 := 0i64\n"
            "    while i < 16i64 {\n"
            "        src_buf[i] = i * 7i64 + 3i64\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    sret: i64 := sov_slice(11i64, 16i64, dst_buf, src_buf)\n"
            "    disj: bool := region_disjoint_1cycle(0x1000000000u64, 0x2000000000u64)\n"
            "    if disj {\n"
            '        print_i64("sum", sum)\n'
            '        print_i64("sret", sret)\n'
            '        print_i64("d15", dst_buf[15i64])\n'
            "    }\n"
            "    return 0i32\n"
            "}\n"
        )
        bad_src = "#[sovereign]\nfn bad(x: f64) -> f64 {\n    return x\n}\n"

        def _exp_aff(x: int, n: int) -> int:
            acc = ((x * 5) ^ 19) & ((1 << 64) - 1)
            for _ in range(max(0, n)):
                acc = (acc * 3 + 7) & ((1 << 64) - 1)
            acc = (acc + (11 if n > 0 else 1)) & ((1 << 64) - 1)
            return acc - (1 << 64) if acc >= (1 << 63) else acc

        exp_sum = 0
        for nv in (-3, 0, 5, 31, 32, 100):
            exp_sum ^= _exp_aff(7, nv)
        seed = (11 * 5) ^ 19
        exp_sret = seed
        exp_d15 = 0
        for iv in range(16):
            vv = (iv * 7 + 3) * 3 + seed
            exp_d15 = vv
            exp_sret ^= vv

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            f_bad = tdp.joinpath("bad_sov.zc")
            f_bad.write_text(bad_src, encoding="utf-8")
            p_bad = subprocess.run([zc_bin, "--check-only", str(f_bad)], capture_output=True, text=True, check=False)
            self.assertNotEqual(p_bad.returncode, 0)
            self.assertIn("E5405", p_bad.stdout + p_bad.stderr)

            f_ok = tdp.joinpath("ok_sov.zc")
            f_ok.write_text(zc_src, encoding="utf-8")
            f_c = tdp.joinpath("ok_sov.c")
            f_exe = tdp.joinpath("ok_sov")
            self.assertEqual(
                subprocess.run([zc_bin, "--strict-syntax", "--check-only", str(f_ok)], capture_output=True).returncode,
                0,
            )
            em = subprocess.run(
                [zc_bin, "--emit-c", str(f_c), str(f_ok)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(em.returncode, 0, em.stdout + em.stderr)
            c_txt = f_c.read_text(encoding="utf-8")
            self.assertIn('#include "zc_cold_cage.h"', c_txt)
            self.assertIn("zc_sov_blob_", c_txt)
            self.assertIn("zc_cap3_compile_native", c_txt)
            comp = subprocess.run(
                [zc_bin, "--cc", "gcc", "--opt", "O3", "-o", str(f_exe), str(f_ok)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(comp.returncode, 0, comp.stdout + comp.stderr)
            run = subprocess.run([str(f_exe)], capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            out_lines = [ln.strip() for ln in run.stdout.splitlines() if ln.strip()]
            self.assertEqual(
                out_lines,
                [f"sum: {exp_sum}", f"sret: {exp_sret}", f"d15: {exp_d15}"],
            )

    def test_selfhosted_zc1_sovereign_and_link_section_attrs(self) -> None:
        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        zc1_src = str(ZC_ROOT.joinpath("compiler_zc", "zc1.zc"))
        sample = (
            "#[sovereign]\n"
            '#[link_section(section = ".sched.text")]\n'
            "fn sov_k(x: i64) -> i64 {\n"
            "    return (x * 3i64) + 7i64\n"
            "}\n\n"
            '#[silicon_op(effects = "barrier")]\n'
            "fn bar_k(x: i64) -> i64 {\n"
            "    return x ^ 19i64\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    v: i64 := bar_k(sov_k(11i64))\n"
            '    print_i64("v", v)\n'
            "    return 0i32\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            zc1_bin = tdp.joinpath("zc1")
            b = subprocess.run(
                [zc_bin, "--cc", "gcc", "--opt", "O2", "-o", str(zc1_bin), zc1_src],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(b.returncode, 0, b.stdout + b.stderr)
            in_zc = tdp.joinpath("attrs.zc")
            out_c = tdp.joinpath("attrs.c")
            out_exe = tdp.joinpath("attrs")
            in_zc.write_text(sample, encoding="utf-8")
            c1 = subprocess.run([str(zc1_bin), str(in_zc), str(out_c)], capture_output=True, text=True, check=False)
            self.assertEqual(c1.returncode, 0, c1.stdout + c1.stderr)
            c_txt = out_c.read_text(encoding="utf-8")
            self.assertIn('ZC1_LINK_SECTION(".sched.text")', c_txt)
            self.assertIn("/* [ZC1 #[sovereign]] */", c_txt)
            self.assertIn("zc1_sov_blob_sov_k", c_txt)
            self.assertIn("/* [ZC1 #[silicon_op]] */", c_txt)
            gc = subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", str(out_c), "-o", str(out_exe)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(gc.returncode, 0, gc.stderr)
            run = subprocess.run([str(out_exe)], capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertEqual(run.stdout.strip(), f"v: {((11 * 3) + 7) ^ 19}")

    def test_selfhosted_zc1_sovereign_binary_capsule_dualmap_parity(self) -> None:
        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        zc1_src = str(ZC_ROOT.joinpath("compiler_zc", "zc1.zc"))
        csrc_inc = str(ZC_ROOT.joinpath("csrc"))
        zc_src = (
            'import "std/io"\n\n'
            "#[sovereign]\n"
            "fn sov_affine(x: i64, n: i64) -> i64 {\n"
            "    acc: i64 := (x * 5i64) ^ 19i64\n"
            "    i: i64 := 0i64\n"
            "    while i < n {\n"
            "        acc = acc * 3i64 + 7i64\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    if n > 0i64 {\n"
            "        return acc + 11i64\n"
            "    } else {\n"
            "        return acc + 1i64\n"
            "    }\n"
            "}\n\n"
            "#[sovereign]\n"
            "fn sov_slice(x: i64, n: i64, dst: i64[], src: const i64[]) -> i64 {\n"
            "    seed: i64 := (x * 5i64) ^ 19i64\n"
            "    acc: i64 := seed\n"
            "    i: i64 := 0i64\n"
            "    while i < n {\n"
            "        v: i64 := src[i] * 3i64 + seed\n"
            "        dst[i] = v\n"
            "        acc = acc ^ v\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    return acc\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    ns: i64[6] := [-3i64, 0i64, 5i64, 31i64, 32i64, 100i64]\n"
            "    k: i64 := 0i64\n"
            "    sum: i64 := 0i64\n"
            "    while k < 6i64 {\n"
            "        sum = sum ^ sov_affine(7i64, ns[k])\n"
            "        k = k + 1i64\n"
            "    }\n"
            "    src_buf: i64[16] := [0i64; 16]\n"
            "    dst_buf: i64[16] := [0i64; 16]\n"
            "    i: i64 := 0i64\n"
            "    while i < 16i64 {\n"
            "        src_buf[i] = i * 7i64 + 3i64\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    sret: i64 := sov_slice(11i64, 16i64, dst_buf, src_buf)\n"
            '    print_i64("sum", sum)\n'
            '    print_i64("sret", sret)\n'
            '    print_i64("d15", dst_buf[15i64])\n'
            "    return 0i32\n"
            "}\n"
        )

        def _exp_aff(x: int, n: int) -> int:
            acc = ((x * 5) ^ 19) & ((1 << 64) - 1)
            for _ in range(max(0, n)):
                acc = (acc * 3 + 7) & ((1 << 64) - 1)
            acc = (acc + (11 if n > 0 else 1)) & ((1 << 64) - 1)
            return acc - (1 << 64) if acc >= (1 << 63) else acc

        exp_sum = 0
        for nv in (-3, 0, 5, 31, 32, 100):
            exp_sum ^= _exp_aff(7, nv)
        seed = (11 * 5) ^ 19
        exp_sret = seed
        exp_d15 = 0
        for iv in range(16):
            vv = (iv * 7 + 3) * 3 + seed
            exp_d15 = vv
            exp_sret ^= vv
        expected_lines = [f"sum: {exp_sum}", f"sret: {exp_sret}", f"d15: {exp_d15}"]

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            in_zc = tdp.joinpath("parity.zc")
            in_zc.write_text(zc_src, encoding="utf-8")

            # 1. Python `zclang` compile & run
            py_exe = tdp.joinpath("parity_py")
            chk = subprocess.run([zc_bin, "--strict-syntax", "--check-only", str(in_zc)], capture_output=True, text=True, check=False)
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)
            py_b = subprocess.run([zc_bin, "--cc", "gcc", "--opt", "O3", "-o", str(py_exe), str(in_zc)], capture_output=True, text=True, check=False)
            self.assertEqual(py_b.returncode, 0, py_b.stdout + py_b.stderr)
            py_r = subprocess.run([str(py_exe)], capture_output=True, text=True, check=False)
            self.assertEqual(py_r.returncode, 0, py_r.stdout + py_r.stderr)
            py_lines = [ln.strip() for ln in py_r.stdout.splitlines() if ln.strip()]
            self.assertEqual(py_lines, expected_lines)

            # 2. Self-hosted native `zc1` emit binary ZcCapsule v3 + strict Dual-Map RW->RX
            zc1_bin = tdp.joinpath("zc1")
            b1 = subprocess.run([zc_bin, "--cc", "gcc", "--opt", "O2", "-o", str(zc1_bin), zc1_src], capture_output=True, text=True, check=False)
            self.assertEqual(b1.returncode, 0, b1.stdout + b1.stderr)
            out_c = tdp.joinpath("parity_zc1.c")
            c1 = subprocess.run([str(zc1_bin), str(in_zc), str(out_c)], capture_output=True, text=True, check=False)
            self.assertEqual(c1.returncode, 0, c1.stdout + c1.stderr)
            c_txt = out_c.read_text(encoding="utf-8")
            self.assertIn('#include "zc_cold_cage.h"', c_txt)
            self.assertIn("zc1_sov_blob_sov_affine", c_txt)
            self.assertIn("zc1_sov_blob_sov_slice", c_txt)
            self.assertIn("zc_cap3_compile_native", c_txt)

            # Strict GCC -O3 -Werror -Wpedantic + ZC1_SOVEREIGN_STRICT=1 (no C fallback allowed!)
            exe_o3 = tdp.joinpath("parity_zc1_o3")
            g3 = subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-DZC1_SOVEREIGN_STRICT=1", "-I", csrc_inc, str(out_c), "-o", str(exe_o3)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(g3.returncode, 0, g3.stderr)
            r3 = subprocess.run([str(exe_o3)], capture_output=True, text=True, check=False)
            self.assertEqual(r3.returncode, 0, r3.stdout + r3.stderr)
            self.assertEqual([ln.strip() for ln in r3.stdout.splitlines() if ln.strip()], py_lines)

            # Strict UBSan + ZC1_SOVEREIGN_STRICT=1
            exe_ub = tdp.joinpath("parity_zc1_ub")
            gu = subprocess.run(
                ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-DZC1_SOVEREIGN_STRICT=1", "-I", csrc_inc, str(out_c), "-o", str(exe_ub)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(gu.returncode, 0, gu.stderr)
            ru = subprocess.run([str(exe_ub)], capture_output=True, text=True, check=False)
            self.assertEqual(ru.returncode, 0, ru.stdout + ru.stderr)
            self.assertEqual([ln.strip() for ln in ru.stdout.splitlines() if ln.strip()], py_lines)

    def test_selfhosted_zc1_lambda_call_silicon_op_and_egraph_cert(self) -> None:
        import re

        from zclang.capsule_v3 import (
            EFF_BARRIER,
            FLAG_EGRAPH_VERIFIED,
            OP_GAMMA,
            OP_LAMBDA_CALL,
            OP_LOOP_AFFINE_CLOSED,
            OP_SILICON_OP,
            decode_capsule_v3,
        )

        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        zc1_src = str(ZC_ROOT.joinpath("compiler_zc", "zc1.zc"))
        csrc_inc = str(ZC_ROOT.joinpath("csrc"))
        zc_src = (
            'import "std/io"\n\n'
            "fn mix_key(k: i64) -> i64 {\n"
            "    return (k * 5i64) ^ 19i64\n"
            "}\n\n"
            '#[silicon_op(effects = "barrier")]\n'
            "fn hw_fence(v: i64) -> i64 {\n"
            "    return v\n"
            "}\n\n"
            "#[sovereign]\n"
            "fn sov_full(x: i64, n: i64) -> i64 {\n"
            "    acc: i64 := hw_fence(mix_key(x))\n"
            "    acc = ((acc + 0i64) * 1i64) ^ (x ^ x) + (x * 4i64) - (x * 4i64)\n"
            "    i: i64 := 0i64\n"
            "    while i < n {\n"
            "        acc = acc * 3i64 + 7i64\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    if n > 0i64 {\n"
            "        return acc + 11i64\n"
            "    } else {\n"
            "        return acc + 1i64\n"
            "    }\n"
            "}\n\n"
            "#[sovereign]\n"
            "fn sov_slice_full(x: i64, n: i64, dst: i64[], src: const i64[]) -> i64 {\n"
            "    seed: i64 := hw_fence(mix_key(x)) + 0i64\n"
            "    acc: i64 := seed * 1i64\n"
            "    i: i64 := 0i64\n"
            "    while i < n {\n"
            "        v: i64 := src[i] * 3i64 + seed\n"
            "        dst[i] = v\n"
            "        acc = acc ^ v\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    return acc\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            "    ns: i64[6] := [-3i64, 0i64, 5i64, 31i64, 32i64, 100i64]\n"
            "    k: i64 := 0i64\n"
            "    sum: i64 := 0i64\n"
            "    while k < 6i64 {\n"
            "        sum = sum ^ sov_full(7i64, ns[k])\n"
            "        k = k + 1i64\n"
            "    }\n"
            "    src_buf: i64[16] := [0i64; 16]\n"
            "    dst_buf: i64[16] := [0i64; 16]\n"
            "    i: i64 := 0i64\n"
            "    while i < 16i64 {\n"
            "        src_buf[i] = i * 7i64 + 3i64\n"
            "        i = i + 1i64\n"
            "    }\n"
            "    sret: i64 := sov_slice_full(11i64, 16i64, dst_buf, src_buf)\n"
            '    print_i64("sum", sum)\n'
            '    print_i64("sret", sret)\n'
            '    print_i64("d15", dst_buf[15i64])\n'
            "    return 0i32\n"
            "}\n"
        )

        def _exp_aff(x: int, n: int) -> int:
            acc = ((x * 5) ^ 19) & ((1 << 64) - 1)
            for _ in range(max(0, n)):
                acc = (acc * 3 + 7) & ((1 << 64) - 1)
            acc = (acc + (11 if n > 0 else 1)) & ((1 << 64) - 1)
            return acc - (1 << 64) if acc >= (1 << 63) else acc

        exp_sum = 0
        for nv in (-3, 0, 5, 31, 32, 100):
            exp_sum ^= _exp_aff(7, nv)
        seed = (11 * 5) ^ 19
        exp_sret = seed
        exp_d15 = 0
        for iv in range(16):
            vv = (iv * 7 + 3) * 3 + seed
            exp_d15 = vv
            exp_sret ^= vv
        expected_lines = [f"sum: {exp_sum}", f"sret: {exp_sret}", f"d15: {exp_d15}"]

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            in_zc = tdp.joinpath("full_v3.zc")
            in_zc.write_text(zc_src, encoding="utf-8")

            # 1. Python `zclang` compile & run
            py_exe = tdp.joinpath("full_v3_py")
            py_b = subprocess.run([zc_bin, "--cc", "gcc", "--opt", "O3", "-o", str(py_exe), str(in_zc)], capture_output=True, text=True, check=False)
            self.assertEqual(py_b.returncode, 0, py_b.stdout + py_b.stderr)
            py_r = subprocess.run([str(py_exe)], capture_output=True, text=True, check=False)
            self.assertEqual(py_r.returncode, 0, py_r.stdout + py_r.stderr)
            py_lines = [ln.strip() for ln in py_r.stdout.splitlines() if ln.strip()]
            self.assertEqual(py_lines, expected_lines)

            # 2. Self-hosted native `zc1` emit binary ZcCapsule v3 with lambda_call + silicon_op + egraph cert
            zc1_bin = tdp.joinpath("zc1")
            b1 = subprocess.run([zc_bin, "--cc", "gcc", "--opt", "O2", "-o", str(zc1_bin), zc1_src], capture_output=True, text=True, check=False)
            self.assertEqual(b1.returncode, 0, b1.stdout + b1.stderr)
            out_c = tdp.joinpath("full_v3_zc1.c")
            c1 = subprocess.run([str(zc1_bin), str(in_zc), str(out_c)], capture_output=True, text=True, check=False)
            self.assertEqual(c1.returncode, 0, c1.stdout + c1.stderr)
            c_txt = out_c.read_text(encoding="utf-8")
            self.assertIn("zc1_sov_blob_sov_full", c_txt)
            self.assertIn("zc1_sov_blob_sov_slice_full", c_txt)

            # Extract & decode zc1's raw binary blob for `sov_full`
            m = re.search(r"zc1_sov_blob_sov_full\[\d+u\]\s*=\s*\{([^}]+)\};", c_txt)
            self.assertIsNotNone(m, "missing zc1_sov_blob_sov_full byte array")
            assert m is not None
            blob = bytes(int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]+", m.group(1)))
            dec = decode_capsule_v3(blob)
            self.assertNotEqual(dec.flags & FLAG_EGRAPH_VERIFIED, 0, dec)
            self.assertNotEqual(dec.egraph_cert_hash, 0, dec)
            self.assertEqual(dec.silicon_effect_mask, EFF_BARRIER, dec)
            self.assertGreater(dec.entry_region, 0, dec)
            ops = {n[0] for n in dec.nodes}
            for req_op in (OP_LAMBDA_CALL, OP_SILICON_OP, OP_LOOP_AFFINE_CLOSED, OP_GAMMA):
                self.assertIn(req_op, ops, ops)

            # Strict GCC -O3 -Werror -Wpedantic + ZC1_SOVEREIGN_STRICT=1
            exe_o3 = tdp.joinpath("full_v3_zc1_o3")
            g3 = subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-DZC1_SOVEREIGN_STRICT=1", "-I", csrc_inc, str(out_c), "-o", str(exe_o3)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(g3.returncode, 0, g3.stderr)
            r3 = subprocess.run([str(exe_o3)], capture_output=True, text=True, check=False)
            self.assertEqual(r3.returncode, 0, r3.stdout + r3.stderr)
            self.assertEqual([ln.strip() for ln in r3.stdout.splitlines() if ln.strip()], py_lines)

            # Strict UBSan + ZC1_SOVEREIGN_STRICT=1
            exe_ub = tdp.joinpath("full_v3_zc1_ub")
            gu = subprocess.run(
                ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-DZC1_SOVEREIGN_STRICT=1", "-I", csrc_inc, str(out_c), "-o", str(exe_ub)],
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(gu.returncode, 0, gu.stderr)
            ru = subprocess.run([str(exe_ub)], capture_output=True, text=True, check=False)
            self.assertEqual(ru.returncode, 0, ru.stdout + ru.stderr)
            self.assertEqual([ln.strip() for ln in ru.stdout.splitlines() if ln.strip()], py_lines)

    def test_two_arg_helper_lambda_call_all_taps_and_x64_zero_spill(self) -> None:
        """End-to-end 2-arg pure helper (`OP_LAMBDA_CALL` with `node_flags & 1`):
        Clang AST tap, Rust MIR tap, ZC Python tap, ZC lens, self-hosted `zc1`,
        ARM64 Dual-Map RX, AND x86-64 Dual-Map RX + zero-spill regalloc in QEMU!"""
        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        zc1_src = str(ZC_ROOT.joinpath("compiler_zc", "zc1.zc"))
        csrc_inc = str(ZC_ROOT.joinpath("csrc"))

        c_src = (
            "#include <stdint.h>\n"
            "int64_t combine(int64_t a, int64_t b) { return (a * 3 + b) ^ (a + 7); }\n"
            "int64_t entry2(int64_t x, int64_t y) {\n"
            "    int64_t t1 = combine(x, y);\n"
            "    int64_t t2 = combine(t1, x);\n"
            "    return t2 + y;\n"
            "}\n"
        )
        rust_src = (
            "pub fn combine(a: i64, b: i64) -> i64 { (a.wrapping_mul(3).wrapping_add(b)) ^ (a.wrapping_add(7)) }\n"
            "pub fn entry2(x: i64, y: i64) -> i64 {\n"
            "    let t1 = combine(x, y);\n"
            "    let t2 = combine(t1, x);\n"
            "    t2.wrapping_add(y)\n"
            "}\n"
        )
        zc_src = (
            'import "std/io"\n\n'
            "fn combine(a: i64, b: i64) -> i64 {\n"
            "    return (a * 3i64 + b) ^ (a + 7i64)\n"
            "}\n\n"
            "#[sovereign]\n"
            "fn entry2(x: i64, y: i64) -> i64 {\n"
            "    t1: i64 := combine(x, y)\n"
            "    t2: i64 := combine(t1, x)\n"
            "    return t2 + y\n"
            "}\n\n"
            "fn main() -> i32 {\n"
            '    print_i64("r", entry2(5i64, 11i64))\n'
            "    return 0i32\n"
            "}\n"
        )

        def ref_entry2(x: int, y: int) -> int:
            def comb(a: int, b: int) -> int:
                return ((a * 3 + b) ^ (a + 7))
            return comb(comb(x, y), x) + y

        want = ref_entry2(5, 11)
        from zclang.capsule_v3 import OP_LAMBDA_CALL, pack_capsule_v3_from_zc_fn, render_capsule_v3_as_zc
        clang_blob = tap_clang_ast_to_capsule_v3(c_src, "entry2").capsule_bytes
        rust_blob = tap_rust_mir_to_capsule_v3(rust_src, "entry2").capsule_bytes
        zc_blob = pack_capsule_v3_from_zc_fn(zc_src, "entry2")

        for label, blob in (("clang", clang_blob), ("rust", rust_blob), ("zc_py", zc_blob)):
            dec = decode_capsule_v3(blob)
            lcalls = [n for n in dec.nodes if n[0] == OP_LAMBDA_CALL]
            self.assertEqual(len(lcalls), 2, f"{label}: expected 2 OP_LAMBDA_CALL")
            for lc in lcalls:
                self.assertEqual(lc[7] & 1, 1, f"{label}: expected 2-arg flag on {lc}")
            from zclang.binary_tap import eval_capsule_v3
            self.assertEqual(eval_capsule_v3(dec, (5, 11)), want, label)
            self.assertEqual(eval_capsule_v3(dec, (-3, 9)), ref_entry2(-3, 9), label)

        # Verify ZC lens roundtrip formatting & strict syntax
        lens = render_capsule_v3_as_zc(zc_blob, fn_name="entry2_lens")
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            lp = tdp.joinpath("entry2_lens.zc")
            lp.write_text(lens, encoding="utf-8")
            self.assertEqual(
                subprocess.run([zc_bin, "--strict-syntax", "--check-only", str(lp)], capture_output=True, text=True).returncode,
                0,
            )

            # Verify self-hosted zc1 emits valid 2-arg OP_LAMBDA_CALL binary capsule
            in_zc = tdp.joinpath("two_arg.zc")
            in_zc.write_text(zc_src, encoding="utf-8")
            zc1_bin = tdp.joinpath("zc1")
            subprocess.run([zc_bin, "--cc", "gcc", "--opt", "O2", "-o", str(zc1_bin), zc1_src], check=True)
            out_c = tdp.joinpath("two_arg.c")
            subprocess.run([str(zc1_bin), str(in_zc), str(out_c)], check=True)
            exe = tdp.joinpath("two_arg_exe")
            subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-DZC1_SOVEREIGN_STRICT=1", "-I", csrc_inc, str(out_c), "-o", str(exe)],
                check=True,
            )
            r_exe = subprocess.run([str(exe)], capture_output=True, text=True, check=True)
            self.assertIn(str(want), r_exe.stdout)

            # Native Dual-Map RX test (ARM64 host + x86-64 QEMU zero-spill check)
            hex_rows = "\n".join(
                "    " + ", ".join(f"0x{b:02x}u" for b in zc_blob[off : off + 16]) + ","
                for off in range(0, len(zc_blob), 16)
            )
            nat_c = f"""#define _GNU_SOURCE 1
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include "zc_cold_cage.h"
static const uint8_t k_blob[{len(zc_blob)}u] = {{
{hex_rows}
}};
int main(void) {{
    ZcDualCodeArena arena;
    assert(zc_dual_arena_init(&arena, zc_sov_page_size() * 4u));
    const uint32_t perms = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_FIBER | ZCVID_CAP3_PERM_DUALMAP_RX | ZCVID_CAP3_PERM_EGRAPH_CERT;
    ZcCap3NativeFn fn = NULL;
    ZcCap3NativeStats st;
    assert(zc_cap3_compile_native_ex(k_blob, sizeof(k_blob), perms, 0u, &arena, &fn, &st) == 0);
    int64_t p0[2] = {{ 5, 11 }};
    int64_t p1[2] = {{ -3, 9 }};
    assert(fn(p0, NULL, NULL) == INT64_C({want}));
    assert(fn(p1, NULL, NULL) == INT64_C({ref_entry2(-3, 9)}));
    printf("SPILLED=%u LEAF=%u INLINE=%u\\n", st.spilled_nodes, st.leaf_frame_elided, st.inline_reg_helpers);
    assert(st.spilled_nodes == 0u);
    assert(st.leaf_frame_elided == 1u);
    assert(st.inline_reg_helpers == 2u);
    return 0;
}}
"""
            nc_p = tdp.joinpath("nat2.c")
            nc_p.write_text(nat_c, encoding="utf-8")
            n_arm = tdp.joinpath("nat2_arm")
            subprocess.run(["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-I", csrc_inc, str(nc_p), "-o", str(n_arm)], check=True)
            subprocess.run([str(n_arm)], check=True)
            n_x64 = tdp.joinpath("nat2_x64")
            subprocess.run(["zig", "cc", "-target", "x86_64-linux-musl", "-static", "-std=c11", "-O3", "-UNDEBUG", "-Wall", "-Wextra", "-Werror", "-I", csrc_inc, str(nc_p), "-o", str(n_x64)], check=True)
            subprocess.run(["qemu-x86_64-static", str(n_x64)], check=True)


if __name__ == "__main__":
    unittest.main()
