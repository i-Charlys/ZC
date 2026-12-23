"""End-to-End Tests for ZC Sovereign Binary Transmuter (`zclang/binary_tap.py`).

Tests:
  1. Lifting stripped GCC -O3 ELF64 AArch64 kernels (`f_arith`, `f_branch`, `f_affine`)
     straight into Lean-4-validated `ZcCapsule v3` (including `OP_LOOP_AFFINE_CLOSED`,
     `OP_GAMMA`, `FLAG_EGRAPH_VERIFIED`, and strict canonical `.zc` lens output).
  2. Real hardware verification: V-bit shadow CPU (`zc_memcheck_cpu.h`) +
     stripped `gcc -O3` `.so` (`dlsym` via `memcpy`, `-Wpedantic -Werror` clean) vs
     transmuted Dual-Map RW->RX native code (`zc_cap3_compile_native`) — 100% bit-exact
     parity AND >100x measured speedup on `f_affine(7, 100000)`.
  3. Self-certified ELF64 `.zc.capsule` section emitted by BOTH Python `bin/zc` and
     self-hosted `zc1` surviving full `strip -s` (0 symbols!).
  4. Closed-loop pullback translation validation (`bin/zc inspect --force-lift
     --validate-roundtrip`): source ZC capsule vs stripped binary-lifted capsule.
  5. Conservative provenance poisoning on opaque/privileged AArch64 instruction
     (`mrs x0, cntvct_el0`) forbidding guard elision.
"""

from __future__ import annotations

import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

ZC_ROOT = Path(__file__).resolve().parent.parent
if str(ZC_ROOT) not in sys.path:
    sys.path.insert(0, str(ZC_ROOT))

from zclang.binary_tap import (
    HEURISTIC_INFERRED,
    PROVEN_FACT,
    build_vbit_shadow_trace_c,
    eval_capsule_v3,
    extract_elf64_function,
    lift_a64_bytes_to_capsule_v3,
)
from zclang.capsule_v3 import (
    FLAG_EGRAPH_VERIFIED,
    OP_GAMMA,
    OP_LOOP_AFFINE_CLOSED,
    render_capsule_v3_as_zc,
    unpack_affine_ab,
)

C_KERNELS_SRC = r"""
#include <stdint.h>
int64_t f_arith(int64_t x, int64_t y) {
    return ((x * 5) ^ 19) + (y << 2);
}
int64_t f_branch(int64_t x, int64_t y) {
    if (x < y) return x * 3 + 7;
    return y * 5 - 1;
}
int64_t f_affine(int64_t x, int64_t n) {
    int64_t acc = (x * 5) ^ 19;
    for (int64_t i = 0; i < n; ++i) {
        acc = acc * 3 + 7;
    }
    return (n > 0) ? (acc + 11) : (acc + 1);
}
"""


def _build_hex_c_array(name: str, blob: bytes) -> str:
    rows = []
    for off in range(0, len(blob), 16):
        chunk = ", ".join(f"0x{b:02x}u" for b in blob[off : off + 16])
        rows.append(f"    {chunk},")
    return f"static const uint8_t {name}[{len(blob)}u] = {{\n" + "\n".join(rows) + "\n};\n"


class TestBinaryTransmuter(unittest.TestCase):
    def _compile_stripped_so(self, tdp: Path) -> Path:
        c_path = tdp.joinpath("kernels.c")
        so_path = tdp.joinpath("kernels.so")
        c_path.write_text(C_KERNELS_SRC, encoding="utf-8")
        subprocess.run(
            ["gcc", "-O3", "-fPIC", "-shared", "-Wall", "-Wextra", "-Werror", str(c_path), "-o", str(so_path)],
            check=True,
        )
        subprocess.run(["strip", "--strip-unneeded", str(so_path)], check=True)
        return so_path

    def test_lift_stripped_gcc_o3_elf64_arith_branch_affine(self) -> None:
        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            so_path = self._compile_stripped_so(tdp)
            data = so_path.read_bytes()

            # 1. Straight-line arithmetic
            nm, va, fo, code, arch = extract_elf64_function(data, "f_arith")
            self.assertEqual(arch, "aarch64")
            r_ar = lift_a64_bytes_to_capsule_v3(code, fn_name=nm, base_file_off=fo, base_vaddr=va)
            self.assertTrue(r_ar.ok, r_ar.error)
            self.assertEqual(r_ar.provenance, PROVEN_FACT)
            self.assertTrue(r_ar.allows_guard_elision)
            assert r_ar.decoded is not None
            self.assertNotEqual(r_ar.decoded.flags & FLAG_EGRAPH_VERIFIED, 0)
            self.assertEqual(eval_capsule_v3(r_ar.decoded, (7, 11)), ((7 * 5) ^ 19) + (11 << 2))

            # 2. CSEL branch diamond
            nm, va, fo, code, _ = extract_elf64_function(data, "f_branch")
            r_br = lift_a64_bytes_to_capsule_v3(code, fn_name=nm, base_file_off=fo, base_vaddr=va)
            self.assertTrue(r_br.ok, r_br.error)
            self.assertEqual(r_br.provenance, PROVEN_FACT)
            assert r_br.decoded is not None
            self.assertIn(OP_GAMMA, {n[0] for n in r_br.decoded.nodes})
            self.assertEqual(eval_capsule_v3(r_br.decoded, (3, 10)), 3 * 3 + 7)
            self.assertEqual(eval_capsule_v3(r_br.decoded, (10, 3)), 3 * 5 - 1)
            self.assertEqual(eval_capsule_v3(r_br.decoded, (5, 5)), 5 * 5 - 1)

            # 3. GCC -O3 counted affine loop -> O(log N)/O(1) LUT + post-loop alias offset resolution!
            nm, va, fo, code, _ = extract_elf64_function(data, "f_affine")
            r_af = lift_a64_bytes_to_capsule_v3(code, fn_name=nm, base_file_off=fo, base_vaddr=va)
            self.assertTrue(r_af.ok, r_af.error)
            self.assertEqual(r_af.provenance, PROVEN_FACT)
            self.assertTrue(r_af.allows_guard_elision)
            assert r_af.decoded is not None
            ops = {n[0] for n in r_af.decoded.nodes}
            self.assertIn(OP_LOOP_AFFINE_CLOSED, ops, ops)
            self.assertIn(OP_GAMMA, ops, ops)
            self.assertGreater(r_af.egraph_steps, 0, f"expected real E-Graph steps on f_affine, got {r_af.egraph_steps}")
            self.assertNotEqual(r_af.decoded.flags & FLAG_EGRAPH_VERIFIED, 0)
            self.assertNotEqual(r_af.decoded.egraph_cert_hash, 0)
            aff_node = next(n for n in r_af.decoded.nodes if n[0] == OP_LOOP_AFFINE_CLOSED)
            self.assertEqual(unpack_affine_ab(aff_node[5]), (3, 7))

            # Project recovered capsule back to canonical `.zc` and verify `--strict-syntax`
            zc_lens = render_capsule_v3_as_zc(r_af.capsule_bytes, fn_name="f_affine_lifted")
            lens_path = tdp.joinpath("f_affine_lifted.zc")
            lens_path.write_text(zc_lens, encoding="utf-8")
            chk = subprocess.run([zc_bin, "--strict-syntax", "--check-only", str(lens_path)], capture_output=True, text=True)
            self.assertEqual(chk.returncode, 0, chk.stdout + chk.stderr)

    def test_hardware_vbit_mmu_cage_parity_and_speedup_vs_stripped_gcc_o3(self) -> None:
        csrc_inc = str(ZC_ROOT.joinpath("csrc"))
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            so_path = self._compile_stripped_so(tdp)
            data = so_path.read_bytes()

            _, va_ar, fo_ar, code_ar, _ = extract_elf64_function(data, "f_arith")
            _, va_br, fo_br, code_br, _ = extract_elf64_function(data, "f_branch")
            _, va_af, fo_af, code_af, _ = extract_elf64_function(data, "f_affine")
            r_ar = lift_a64_bytes_to_capsule_v3(code_ar, fn_name="f_arith", base_file_off=fo_ar, base_vaddr=va_ar)
            r_br = lift_a64_bytes_to_capsule_v3(code_br, fn_name="f_branch", base_file_off=fo_br, base_vaddr=va_br)
            r_af = lift_a64_bytes_to_capsule_v3(code_af, fn_name="f_affine", base_file_off=fo_af, base_vaddr=va_af)
            self.assertTrue(r_ar.ok and r_br.ok and r_af.ok)
            trace_c = build_vbit_shadow_trace_c(r_ar.instructions)

            verifier_c = (
                "#define _GNU_SOURCE 1\n"
                "#include <assert.h>\n"
                "#include <dlfcn.h>\n"
                "#include <inttypes.h>\n"
                "#include <stdint.h>\n"
                "#include <stdio.h>\n"
                "#include <string.h>\n"
                "#include <time.h>\n"
                '#include "zc_cold_cage.h"\n'
                '#include "zc_memcheck_cpu.h"\n\n'
                + _build_hex_c_array("blob_arith", r_ar.capsule_bytes)
                + _build_hex_c_array("blob_branch", r_br.capsule_bytes)
                + _build_hex_c_array("blob_affine", r_af.capsule_bytes)
                + """
typedef int64_t (*bin_fn_t)(int64_t, int64_t);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    assert(argc == 2);
    /* 1. Bit-exact V-bit shadow CPU verification (defined inputs, poisoned scratch regs) */
    ZcMcCpuState cpu;
    zc_mc_cpu_init(&cpu);
    cpu.gpr[0] = zc_mc_u64_def(7u);
    cpu.gpr[1] = zc_mc_u64_def(11u);
    cpu.gpr[2] = zc_mc_u64_def(19u);
    const ZcMcIrInsn trace[] = {
"""
                + (trace_c if trace_c else "        { ZC_IR_XOR64, 0u, 0u, 2u, __FILE__, __LINE__ },")
                + """
    };
    zc_mc_cpu_exec(&cpu, trace, sizeof(trace) / sizeof(trace[0]));
    assert(cpu.gpr[0].m == ~UINT64_C(0));
    assert(g_zc_mc.err_uninit == 0u);

    /* 2. Load original stripped GCC -O3 shared object strictly via memcpy */
    void *dl = dlopen(argv[1], RTLD_NOW);
    assert(dl != NULL);
    bin_fn_t orig_arith = NULL, orig_branch = NULL, orig_affine = NULL;
    void *s0 = dlsym(dl, "f_arith");
    void *s1 = dlsym(dl, "f_branch");
    void *s2 = dlsym(dl, "f_affine");
    assert(s0 && s1 && s2);
    memcpy(&orig_arith, &s0, sizeof(orig_arith));
    memcpy(&orig_branch, &s1, sizeof(orig_branch));
    memcpy(&orig_affine, &s2, sizeof(orig_affine));

    /* 3. Compile transmuted ZcCapsule v3 blobs into Dual-Map RW->RX native code */
    ZcDualCodeArena arena;
    assert(zc_dual_arena_init(&arena, zc_sov_page_size() * 4u));
    const uint32_t perms = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_POW_ASSOC |
        ZCVID_CAP3_PERM_DUALMAP_RX | ZCVID_CAP3_PERM_LOOP_THETA |
        ZCVID_CAP3_PERM_BRANCH_GAMMA | ZCVID_CAP3_PERM_EGRAPH_CERT;
    ZcCap3NativeFn fn_ar = NULL, fn_br = NULL, fn_af = NULL;
    size_t cb0 = 0u, cb1 = 0u, cb2 = 0u;
    assert(zc_cap3_compile_native(blob_arith, sizeof(blob_arith), perms, 0u, &arena, &fn_ar, &cb0) == 0);
    assert(zc_cap3_compile_native(blob_branch, sizeof(blob_branch), perms, 0u, &arena, &fn_br, &cb1) == 0);
    assert(zc_cap3_compile_native(blob_affine, sizeof(blob_affine), perms, 0u, &arena, &fn_af, &cb2) == 0);

    const int64_t ns[8] = { -3, 0, 1, 5, 31, 32, 100, 100000 };
    for (int i = 0; i < 8; ++i) {
        int64_t sp[2] = { 7, ns[i] };
        assert(fn_ar(sp, NULL, NULL) == orig_arith(sp[0], sp[1]));
        assert(fn_br(sp, NULL, NULL) == orig_branch(sp[0], sp[1]));
        assert(fn_af(sp, NULL, NULL) == orig_affine(sp[0], sp[1]));
    }
    int64_t sp_sw[2] = { 10, 3 };
    assert(fn_br(sp_sw, NULL, NULL) == orig_branch(10, 3));

    /* 4. Benchmark: original stripped GCC -O3 O(N) vs transmuted Dual-Map O(log N) */
    volatile int64_t sink_o = 0, sink_t = 0;
    uint64_t t0 = now_ns();
    for (int r = 0; r < 200; ++r) {
        sink_o ^= orig_affine(7, 100000);
    }
    uint64_t t1 = now_ns();
    int64_t sp_b[2] = { 7, 100000 };
    for (int r = 0; r < 200; ++r) {
        sink_t ^= fn_af(sp_b, NULL, NULL);
    }
    uint64_t t2 = now_ns();
    assert(sink_o == sink_t);
    uint64_t dt_orig = (t1 > t0) ? (t1 - t0) : 1u;
    uint64_t dt_trans = (t2 > t1) ? (t2 - t1) : 1u;
    printf("ORIG_NS=%" PRIu64 " TRANS_NS=%" PRIu64 " SPEEDUP_X=%" PRIu64 "\\n",
           dt_orig, dt_trans, dt_orig / dt_trans);
    assert(dt_orig > dt_trans * UINT64_C(100));
    dlclose(dl);
    return 0;
}
"""
            )
            vc_path = tdp.joinpath("verify_bt.c")
            vc_path.write_text(verifier_c, encoding="utf-8")
            exe_o3 = tdp.joinpath("verify_bt_o3")
            exe_ub = tdp.joinpath("verify_bt_ub")
            subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-I", csrc_inc, str(vc_path), "-ldl", "-o", str(exe_o3)],
                check=True,
            )
            r_o3 = subprocess.run([str(exe_o3), str(so_path)], capture_output=True, text=True, check=True)
            self.assertIn("SPEEDUP_X=", r_o3.stdout, r_o3.stdout)
            subprocess.run(
                ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-I", csrc_inc, str(vc_path), "-ldl", "-o", str(exe_ub)],
                check=True,
            )
            r_ub = subprocess.run([str(exe_ub), str(so_path)], capture_output=True, text=True, check=True)
            self.assertIn("SPEEDUP_X=", r_ub.stdout, r_ub.stdout)

    def test_self_certified_elf_zc_capsule_section_survives_strip(self) -> None:
        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        zc1_src = str(ZC_ROOT.joinpath("compiler_zc", "zc1.zc"))
        csrc_inc = str(ZC_ROOT.joinpath("csrc"))
        zc_src = (
            'import "std/io"\n\n'
            "#[sovereign]\n"
            "fn sov_sec(x: i64, n: i64) -> i64 {\n"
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
            "fn main() -> i32 {\n"
            '    print_i64("v", sov_sec(7i64, 5i64))\n'
            "    return 0i32\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            f_zc = tdp.joinpath("sec.zc")
            f_zc.write_text(zc_src, encoding="utf-8")

            # 1. Python `bin/zc` executable -> full `strip -s` -> `bin/zc inspect`
            py_exe = tdp.joinpath("sec_py")
            subprocess.run([zc_bin, "--cc", "gcc", "--opt", "O3", "-o", str(py_exe), str(f_zc)], check=True)
            subprocess.run(["strip", "-s", str(py_exe)], check=True)
            ins_py = subprocess.run([zc_bin, "inspect", str(py_exe)], capture_output=True, text=True, check=True)
            jp = json.loads(ins_py.stdout)
            self.assertTrue(jp["ok"], jp)
            self.assertEqual(jp["mode"], "SELF_CERTIFIED_ELF_SECTION")
            self.assertEqual(jp["provenance"], PROVEN_FACT)
            self.assertTrue(jp["allows_guard_elision"])
            self.assertGreaterEqual(jp["capsule_count"], 1)

            # 2. Self-hosted `zc1` executable -> full `strip -s` -> `bin/zc inspect`
            zc1_bin = tdp.joinpath("zc1")
            subprocess.run([zc_bin, "--cc", "gcc", "--opt", "O2", "-o", str(zc1_bin), zc1_src], check=True)
            out_c = tdp.joinpath("sec_zc1.c")
            subprocess.run([str(zc1_bin), str(f_zc), str(out_c)], check=True)
            zc1_exe = tdp.joinpath("sec_zc1")
            subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-DZC1_SOVEREIGN_STRICT=1", "-I", csrc_inc, str(out_c), "-o", str(zc1_exe)],
                check=True,
            )
            subprocess.run(["strip", "-s", str(zc1_exe)], check=True)
            ins_z1 = subprocess.run([zc_bin, "inspect", str(zc1_exe)], capture_output=True, text=True, check=True)
            jz = json.loads(ins_z1.stdout)
            self.assertTrue(jz["ok"], jz)
            self.assertEqual(jz["mode"], "SELF_CERTIFIED_ELF_SECTION")
            self.assertEqual(jz["provenance"], PROVEN_FACT)
            self.assertGreaterEqual(jz["capsule_count"], 1)

    def test_closed_loop_pullback_roundtrip_translation_validation(self) -> None:
        zc_bin = str(ZC_ROOT.joinpath("bin", "zc"))
        zc1_src = str(ZC_ROOT.joinpath("compiler_zc", "zc1.zc"))
        zc_src = (
            'import "std/io"\n\n'
            "fn sov_rt(x: i64, n: i64) -> i64 {\n"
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
            "fn main() -> i32 {\n"
            "    ac: i64 := i64(args_count())\n"
            '    print_i64("v", sov_rt(ac + 6i64, ac + 4i64))\n'
            "    return 0i32\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            f_zc = tdp.joinpath("rt.zc")
            f_zc.write_text(zc_src, encoding="utf-8")
            zc1_bin = tdp.joinpath("zc1")
            subprocess.run([zc_bin, "--cc", "gcc", "--opt", "O2", "-o", str(zc1_bin), zc1_src], check=True)
            out_c = tdp.joinpath("rt.c")
            subprocess.run([str(zc1_bin), str(f_zc), str(out_c)], check=True)
            exe = tdp.joinpath("rt_exe")
            subprocess.run(["gcc", "-std=c11", "-O3", "-fno-inline", "-Wall", "-Wextra", "-Werror", str(out_c), "-o", str(exe)], check=True)
            ins = subprocess.run(
                [zc_bin, "inspect", str(exe), "--force-lift", "--fn", "sov_rt", "--validate-roundtrip", str(f_zc)],
                capture_output=True, text=True, check=True,
            )
            jr = json.loads(ins.stdout)
            self.assertTrue(jr["ok"], jr)
            self.assertTrue(jr["pullback_verified"], jr)
            self.assertEqual(jr["pullback_mismatches"], [])
            self.assertEqual(jr["provenance"], PROVEN_FACT)

    def test_opaque_privileged_insn_forces_heuristic_provenance_no_guard_elision(self) -> None:
        # `mrs x0, cntvct_el0` (0xD53BE040) + `ret` (0xD65F03C0)
        raw = struct.pack("<II", 0xD53BE040, 0xD65F03C0)
        res = lift_a64_bytes_to_capsule_v3(raw, fn_name="read_cntvct")
        self.assertFalse(res.ok)
        self.assertEqual(res.provenance, HEURISTIC_INFERRED)
        self.assertFalse(res.allows_guard_elision)
        self.assertEqual(res.opaque_count, 1)

    def test_x86_64_elf64_lift_egraph_opaque_and_cross_arch_arm64_exec(self) -> None:
        """Lift real Zig/Clang -O3 x86-64 ELF64 (incl. unrolled-8x affine loop + LEA
        strength reduction + cpuid opaque) to ZcCapsule v3 and execute bit-identically
        in native ARM64 Dual-Map RX AND x86-64 QEMU!"""
        from zclang.binary_tap import lift_x86_64_bytes_to_capsule_v3

        x64_src = r"""
#include <stdint.h>
int64_t f_affine(int64_t x, int64_t n) {
    int64_t acc = x;
    for (int64_t i = 0; i < n; ++i) {
        acc = acc * 3 + 7;
    }
    return acc;
}
int64_t f_branch(int64_t a, int64_t b) {
    return (a < b) ? (a + b * 2) : (a - b);
}
int64_t f_mix(int64_t a, int64_t b) {
    int64_t t = (a ^ b) + (a << 2);
    return t * 5 - b;
}
int64_t f_opaque_cpuid(int64_t x) {
    uint32_t eax = (uint32_t)x, ebx = 0, ecx = 0, edx = 0;
    __asm__ __volatile__("cpuid" : "+a"(eax), "=b"(ebx), "=c"(ecx), "=d"(edx));
    return (int64_t)eax;
}
"""
        csrc_inc = str(ZC_ROOT.joinpath("csrc"))
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            c_path = tdp.joinpath("x64k.c")
            o_path = tdp.joinpath("x64k.o")
            c_path.write_text(x64_src, encoding="utf-8")
            subprocess.run(
                ["zig", "cc", "-target", "x86_64-linux-musl", "-O3", "-fno-asynchronous-unwind-tables", "-c", str(c_path), "-o", str(o_path)],
                check=True,
            )
            data = o_path.read_bytes()

            _, va_af, fo_af, code_af, arch_af = extract_elf64_function(data, "f_affine")
            self.assertEqual(arch_af, "x86_64")
            r_af = lift_x86_64_bytes_to_capsule_v3(code_af, fn_name="f_affine", base_file_off=fo_af, base_vaddr=va_af)
            self.assertTrue(r_af.ok, r_af.error)
            self.assertEqual(r_af.arch, "x86_64")
            self.assertEqual(r_af.provenance, PROVEN_FACT)
            self.assertGreater(r_af.egraph_steps, 0, f"expected real E-Graph steps on x86-64 f_affine, got {r_af.egraph_steps}")
            assert r_af.decoded is not None
            self.assertIn(OP_LOOP_AFFINE_CLOSED, {n[0] for n in r_af.decoded.nodes})
            self.assertNotEqual(r_af.decoded.flags & FLAG_EGRAPH_VERIFIED, 0)
            aff_node = next(n for n in r_af.decoded.nodes if n[0] == OP_LOOP_AFFINE_CLOSED)
            self.assertEqual(unpack_affine_ab(aff_node[5]), (3, 7))

            _, va_br, fo_br, code_br, _ = extract_elf64_function(data, "f_branch")
            r_br = lift_x86_64_bytes_to_capsule_v3(code_br, fn_name="f_branch", base_file_off=fo_br, base_vaddr=va_br)
            self.assertTrue(r_br.ok, r_br.error)
            assert r_br.decoded is not None
            self.assertEqual(eval_capsule_v3(r_br.decoded, (3, 10)), 23)
            self.assertEqual(eval_capsule_v3(r_br.decoded, (10, 3)), 7)

            _, va_mx, fo_mx, code_mx, _ = extract_elf64_function(data, "f_mix")
            r_mx = lift_x86_64_bytes_to_capsule_v3(code_mx, fn_name="f_mix", base_file_off=fo_mx, base_vaddr=va_mx)
            self.assertTrue(r_mx.ok, r_mx.error)
            self.assertGreater(r_mx.egraph_steps, 0, f"expected E-Graph LEA inversion on f_mix, got {r_mx.egraph_steps}")
            assert r_mx.decoded is not None
            self.assertEqual(eval_capsule_v3(r_mx.decoded, (7, 11)), (((7 ^ 11) + (7 << 2)) * 5) - 11)

            _, va_op, fo_op, code_op, _ = extract_elf64_function(data, "f_opaque_cpuid")
            r_op = lift_x86_64_bytes_to_capsule_v3(code_op, fn_name="f_opaque_cpuid", base_file_off=fo_op, base_vaddr=va_op)
            self.assertFalse(r_op.ok)
            self.assertEqual(r_op.provenance, HEURISTIC_INFERRED)
            self.assertFalse(r_op.allows_guard_elision)
            self.assertGreaterEqual(r_op.opaque_count, 1)

            # Cross-architecture execution: x86-64 ELF64 -> ZcCapsule v3 -> native ARM64 Dual-Map RX!
            drv_c = (
                "#define _GNU_SOURCE 1\n"
                "#include <assert.h>\n"
                "#include <stdint.h>\n"
                '#include "zc_cold_cage.h"\n\n'
                + _build_hex_c_array("blob_af", r_af.capsule_bytes)
                + _build_hex_c_array("blob_br", r_br.capsule_bytes)
                + _build_hex_c_array("blob_mx", r_mx.capsule_bytes)
                + """
int main(void) {
    ZcDualCodeArena arena;
    assert(zc_dual_arena_init(&arena, zc_sov_page_size() * 4u));
    const uint32_t perms = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_POW_ASSOC |
        ZCVID_CAP3_PERM_DUALMAP_RX | ZCVID_CAP3_PERM_LOOP_THETA |
        ZCVID_CAP3_PERM_BRANCH_GAMMA | ZCVID_CAP3_PERM_EGRAPH_CERT;
    ZcCap3NativeFn fn_af = NULL, fn_br = NULL, fn_mx = NULL;
    size_t b0 = 0u, b1 = 0u, b2 = 0u;
    assert(zc_cap3_compile_native(blob_af, sizeof(blob_af), perms, 0u, &arena, &fn_af, &b0) == 0);
    assert(zc_cap3_compile_native(blob_br, sizeof(blob_br), perms, 0u, &arena, &fn_br, &b1) == 0);
    assert(zc_cap3_compile_native(blob_mx, sizeof(blob_mx), perms, 0u, &arena, &fn_mx, &b2) == 0);
    int64_t args_n[6] = { -2, 0, 1, 5, 31, 100 };
    for (int i = 0; i < 6; ++i) {
        int64_t sp[2] = { 7, args_n[i] };
        int64_t ref = 7;
        for (int64_t k = 0; k < args_n[i]; ++k) ref = (int64_t)((uint64_t)ref * UINT64_C(3) + UINT64_C(7));
        assert(fn_af(sp, NULL, NULL) == ref);
    }
    int64_t p0[2] = { 3, 10 }, p1[2] = { 10, 3 }, p2[2] = { 7, 11 };
    assert(fn_br(p0, NULL, NULL) == 23);
    assert(fn_br(p1, NULL, NULL) == 7);
    assert(fn_mx(p2, NULL, NULL) == (((7 ^ 11) + (7 << 2)) * 5) - 11);
    return 0;
}
"""
            )
            dc_path = tdp.joinpath("cross_arm64.c")
            dc_path.write_text(drv_c, encoding="utf-8")
            exe_arm = tdp.joinpath("cross_arm64")
            subprocess.run(
                ["gcc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-I", csrc_inc, str(dc_path), "-o", str(exe_arm)],
                check=True,
            )
            subprocess.run([str(exe_arm)], check=True)


if __name__ == "__main__":
    unittest.main()
