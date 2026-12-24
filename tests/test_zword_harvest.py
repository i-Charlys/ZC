"""End-to-end tests for harvested binary analysis engines (`zclang/zword_harvest.py`)."""

from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.binary_tap import (  # noqa: E402
    A64Insn,
    X64Insn,
    decode_a64_stream,
    decode_x86_64_stream,
    extract_elf64_function,
)
from zclang.zword_harvest import (  # noqa: E402
    EFF_PURE,
    EFF_VOID_RET,
    EFF_WRITES_MEM,
    analyze_callee_effects,
    diff_elf64_binaries,
    emulate_fn_concrete,
    index_strings_and_sigs,
    recover_jump_tables,
    sweep_elf64_provenance,
)

MARKER_STR = "ZWORD_HARVEST_RODATA_MARKER_2026"

C_SRC_V1 = f"""
#include <stdint.h>

const char *g_marker = "{MARKER_STR}";

__attribute__((noinline))
uint64_t pure_add_mul(uint64_t a, uint64_t b) {{
    return (a + b) * 7ULL;
}}

__attribute__((noinline))
uint64_t pure_loop_sum(uint64_t n) {{
    uint64_t acc = 0;
    for (uint64_t i = 0; i < n; ++i) {{
        acc += i;
    }}
    return acc;
}}

__attribute__((noinline))
uint64_t branch_max(uint64_t a, uint64_t b) {{
    return (a > b) ? a : b;
}}

__attribute__((noinline))
void store_val(uint64_t *p, uint64_t v) {{
    *p = v;
}}

__attribute__((noinline))
uint64_t call_store_wrapper(uint64_t *p, uint64_t v) {{
    store_val(p, v);
    return v;
}}

__attribute__((noinline))
uint64_t changed_fn(uint64_t x) {{
    return x + 11ULL;
}}

__attribute__((noinline))
uint64_t v1_only_fn(uint64_t x) {{
    return x ^ 0x55ULL;
}}

int main(void) {{
    volatile uint64_t sink = 0;
    uint64_t slot = 0;
    sink += pure_add_mul(3, 5);
    sink += pure_loop_sum(6);
    sink += branch_max(9, 4);
    sink += call_store_wrapper(&slot, 42);
    sink += changed_fn(10);
    sink += v1_only_fn(7);
    sink += (uint64_t)(g_marker[0]);
    return (int)(sink & 1ULL);
}}
"""

C_SRC_V2 = f"""
#include <stdint.h>

const char *g_marker = "{MARKER_STR}";

__attribute__((noinline))
uint64_t pure_add_mul(uint64_t a, uint64_t b) {{
    return (a + b) * 7ULL;
}}

__attribute__((noinline))
uint64_t pure_loop_sum(uint64_t n) {{
    uint64_t acc = 0;
    for (uint64_t i = 0; i < n; ++i) {{
        acc += i;
    }}
    return acc;
}}

__attribute__((noinline))
uint64_t branch_max(uint64_t a, uint64_t b) {{
    return (a > b) ? a : b;
}}

__attribute__((noinline))
void store_val(uint64_t *p, uint64_t v) {{
    *p = v;
}}

__attribute__((noinline))
uint64_t call_store_wrapper(uint64_t *p, uint64_t v) {{
    store_val(p, v);
    return v;
}}

__attribute__((noinline))
uint64_t changed_fn(uint64_t x) {{
    return (x + 99ULL) * 3ULL;
}}

__attribute__((noinline))
uint64_t v2_only_fn(uint64_t x) {{
    return x + 1234ULL;
}}

int main(void) {{
    volatile uint64_t sink = 0;
    uint64_t slot = 0;
    sink += pure_add_mul(3, 5);
    sink += pure_loop_sum(6);
    sink += branch_max(9, 4);
    sink += call_store_wrapper(&slot, 42);
    sink += changed_fn(10);
    sink += v2_only_fn(7);
    sink += (uint64_t)(g_marker[0]);
    return (int)(sink & 1ULL);
}}
"""


class TestZwordHarvestAstHygiene(unittest.TestCase):
    def test_zero_floats_and_zero_div(self) -> None:
        src = (REPO_ROOT / "zclang" / "zword_harvest.py").read_text(encoding="utf-8")
        tree = ast.parse(src, filename="zword_harvest.py")
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"float constant found at line {node.lineno}: {node.value!r}")
            if isinstance(node, ast.Div):
                self.fail(f"ast.Div (`/`) found at line {node.lineno}")
            if isinstance(node, ast.Name) and node.id == "float":
                self.fail(f"`float` name reference found at line {node.lineno}")


class TestZwordHarvestJumpTables(unittest.TestCase):
    def test_recover_jump_table_aarch64_synthetic(self) -> None:
        insns = [
            A64Insn(0, 0x1000, 0, "sub_imm", rd=31, rn=0, imm=5, set_flags=True),
            A64Insn(4, 0x1004, 0, "b.cond", cond="hi", target_vaddr=0x1040),
            A64Insn(8, 0x1008, 0, "adr", rd=1, imm=0x20, target_vaddr=0x1028),
            A64Insn(12, 0x100C, 0, "ldr_imm", rd=2, rn=1, imm=0),
            A64Insn(16, 0x1010, 0, "br", rn=2),
        ]
        tables = recover_jump_tables(insns, "aarch64")
        self.assertEqual(len(tables), 1)
        jt = tables[0]
        self.assertEqual(jt["case_count"], 6)
        self.assertEqual(jt["bound_imm"], 5)
        self.assertEqual(jt["default_target"], 0x1040)
        self.assertEqual(jt["branch_vaddr"], 0x1010)
        self.assertEqual(jt["index_reg"], "x0")
        self.assertEqual(jt["evidence"], "INFERRED")

    def test_recover_jump_table_x86_64_synthetic(self) -> None:
        insns = [
            X64Insn(0, 0x2000, 0, 4, "cmp", "PROVEN_FACT", dst=7, imm=3, has_imm=True),
            X64Insn(4, 0x2004, 0, 2, "jcc", "PROVEN_FACT", cond="a", target_vaddr=0x2080),
            X64Insn(6, 0x2006, 0, 7, "lea", "PROVEN_FACT", dst=0, base=2, index=7, scale=3),
            X64Insn(13, 0x200D, 0, 2, "jmp", "PROVEN_FACT", target_vaddr=-1),
        ]
        tables = recover_jump_tables(insns, "x86_64")
        self.assertEqual(len(tables), 1)
        jt = tables[0]
        self.assertEqual(jt["case_count"], 4)
        self.assertEqual(jt["bound_imm"], 3)
        self.assertEqual(jt["default_target"], 0x2080)
        self.assertEqual(jt["evidence"], "INFERRED")

    def test_emulate_x86_64_synthetic(self) -> None:
        # mov rax, rdi; add rax, rsi; shl rax, 1; ret
        code = bytes([
            0x48, 0x89, 0xF8,       # mov rax, rdi
            0x48, 0x01, 0xF0,       # add rax, rsi
            0x48, 0xC1, 0xE0, 0x01, # shl rax, 1
            0xC3,                   # ret
        ])
        insns = decode_x86_64_stream(code, base_file_off=0, base_vaddr=0x4000)
        res = emulate_fn_concrete(insns, "x86_64", [10, 15])
        self.assertEqual(res["halted_reason"], "RET")
        self.assertEqual(res["result"], 50)


@unittest.skipUnless(shutil.which("gcc") is not None, "gcc not available")
class TestZwordHarvestEndToEnd(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp = tempfile.TemporaryDirectory(prefix="zc_zword_test_")
        tmp = Path(cls._tmp.name)
        cls.c_v1 = tmp / "v1.c"
        cls.c_v2 = tmp / "v2.c"
        cls.bin_v1 = tmp / "v1.elf"
        cls.bin_v2 = tmp / "v2.elf"
        cls.c_v1.write_text(C_SRC_V1, encoding="utf-8")
        cls.c_v2.write_text(C_SRC_V2, encoding="utf-8")
        subprocess.run(["gcc", "-O2", "-o", str(cls.bin_v1), str(cls.c_v1)], check=True)
        subprocess.run(["gcc", "-O2", "-o", str(cls.bin_v2), str(cls.c_v2)], check=True)
        cls.data_v1 = cls.bin_v1.read_bytes()
        cls.data_v2 = cls.bin_v2.read_bytes()

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmp.cleanup()

    def test_engine1_sweep_elf64_provenance(self) -> None:
        sweep = sweep_elf64_provenance(self.data_v1)
        by_name = {f["name"]: f for f in sweep["functions"]}
        self.assertIn("pure_add_mul", by_name)
        self.assertIn("store_val", by_name)
        self.assertIn("call_store_wrapper", by_name)

        fn = by_name["pure_add_mul"]
        raw = self.data_v1[fn["file_off"] : fn["file_off"] + fn["size_bytes"]]
        self.assertEqual(fn["raw_bytes_sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(fn["status"], "COMPLETE")
        self.assertEqual(fn["evidence"], "DIRECT_READ")
        self.assertGreater(fn["insn_count"], 0)
        self.assertTrue(fn["sig_hash64"].startswith("0x"))

    def test_engine2_analyze_callee_effects(self) -> None:
        sweep = sweep_elf64_provenance(self.data_v1)
        eff_report = analyze_callee_effects(sweep)
        self.assertTrue(eff_report["converged"])
        effects = eff_report["effects"]

        self.assertEqual(effects["pure_add_mul"]["bitmask"], EFF_PURE)
        self.assertEqual(effects["pure_add_mul"]["flags"], ["PURE"])
        self.assertEqual(effects["pure_add_mul"]["evidence"], "INFERRED")

        self.assertTrue(effects["store_val"]["bitmask"] & EFF_WRITES_MEM)
        self.assertTrue(effects["store_val"]["bitmask"] & EFF_VOID_RET)
        self.assertIn("WRITES_MEM", effects["store_val"]["flags"])
        self.assertIn("VOID_RET", effects["store_val"]["flags"])

        # Call-graph propagation: wrapper calls store_val -> WRITES_MEM
        self.assertTrue(effects["call_store_wrapper"]["bitmask"] & EFF_WRITES_MEM)

    def test_engine4_diff_elf64_binaries(self) -> None:
        diff = diff_elf64_binaries(self.data_v1, self.data_v2)
        by_name = {e["name"]: e for e in diff["functions"]}

        self.assertEqual(by_name["pure_add_mul"]["status"], "UNCHANGED")
        self.assertEqual(by_name["changed_fn"]["status"], "MODIFIED")
        self.assertEqual(by_name["v1_only_fn"]["status"], "REMOVED")
        self.assertEqual(by_name["v2_only_fn"]["status"], "ADDED")
        self.assertGreaterEqual(diff["counts"]["UNCHANGED"], 1)
        self.assertGreaterEqual(diff["counts"]["MODIFIED"], 1)
        self.assertEqual(diff["counts"]["REMOVED"], 1)
        self.assertEqual(diff["counts"]["ADDED"], 1)

    def test_engine5_emulate_fn_concrete_matches_c(self) -> None:
        for fn_name, cases in [
            ("pure_add_mul", [((3, 5), 56), ((0, 0), 0), ((10, 20), 210)]),
            ("pure_loop_sum", [((0,), 0), ((1,), 0), ((6,), 15), ((10,), 45)]),
            ("branch_max", [((9, 4), 9), ((4, 9), 9), ((7, 7), 7)]),
        ]:
            _, vaddr, foff, raw, arch = extract_elf64_function(self.data_v1, fn_name)
            insns = (
                decode_a64_stream(raw, base_file_off=foff, base_vaddr=vaddr)
                if arch == "aarch64"
                else decode_x86_64_stream(raw, base_file_off=foff, base_vaddr=vaddr)
            )
            for args, expected in cases:
                res = emulate_fn_concrete(insns, arch, args)
                self.assertEqual(res["halted_reason"], "RET", f"{fn_name}{args} -> {res}")
                self.assertEqual(res["result"], expected, f"{fn_name}{args} mismatch: {res}")

    def test_engine6_index_strings_and_sigs(self) -> None:
        idx = index_strings_and_sigs(self.data_v1, min_len=4)
        matches = [s for s in idx["strings"] if s["value"] == MARKER_STR]
        self.assertEqual(len(matches), 1)
        m = matches[0]
        raw_bytes = self.data_v1[m["file_off"] : m["file_off"] + m["length"]]
        self.assertEqual(raw_bytes, MARKER_STR.encode("ascii"))

        sweep = sweep_elf64_provenance(self.data_v1)
        sig_by_name = {s["name"]: s["sig_hash64"] for s in idx["sigs"]}
        sweep_sig_by_name = {f["name"]: f["sig_hash64"] for f in sweep["functions"]}
        self.assertEqual(sig_by_name["pure_add_mul"], sweep_sig_by_name["pure_add_mul"])

    def test_cli_zword_subcommands(self) -> None:
        zc = [sys.executable, str(REPO_ROOT / "bin" / "zc")]

        p_inspect = subprocess.run(zc + ["zword", "inspect", str(self.bin_v1)], capture_output=True, text=True, check=True)
        d_inspect = json.loads(p_inspect.stdout)
        self.assertIn("sweep", d_inspect)
        self.assertIn("effects", d_inspect)
        self.assertIn("jump_tables", d_inspect)

        p_diff = subprocess.run(zc + ["zword", "diff", str(self.bin_v1), str(self.bin_v2)], capture_output=True, text=True, check=True)
        d_diff = json.loads(p_diff.stdout)
        self.assertEqual(d_diff["counts"]["ADDED"], 1)
        self.assertEqual(d_diff["counts"]["REMOVED"], 1)

        p_emu = subprocess.run(
            zc + ["zword", "emulate", str(self.bin_v1), "pure_add_mul", "12", "8"],
            capture_output=True,
            text=True,
            check=True,
        )
        d_emu = json.loads(p_emu.stdout)
        self.assertEqual(d_emu["halted_reason"], "RET")
        self.assertEqual(d_emu["result"], 140)

        p_sigs = subprocess.run(zc + ["zword", "sigs", str(self.bin_v1)], capture_output=True, text=True, check=True)
        d_sigs = json.loads(p_sigs.stdout)
        self.assertTrue(any(s["value"] == MARKER_STR for s in d_sigs["strings"]))


if __name__ == "__main__":
    unittest.main()
