"""Unit tests for zclang/google_harvest_opt.py (Souper, NetKAT, Highway)."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.google_harvest_opt import (
    ARCH_AARCH64,
    ARCH_UNKNOWN,
    ARCH_X86_64,
    ARM_CRC,
    ARM_DOTPROD,
    ARM_NEON,
    ARM_SVE2,
    BvBinary,
    BvConst,
    BvUnary,
    BvVar,
    Drop,
    Filter,
    HIGHWAY_AARCH64_TABLE,
    HIGHWAY_X86_64_TABLE,
    IsaCapability,
    Modify,
    Pass,
    Seq,
    Union,
    X86_AVX2,
    X86_AVX512BW,
    X86_AVX512F,
    X86_AVX512VNNI,
    X86_FMA,
    X86_SSE42,
    XDP_DROP,
    XDP_PASS,
    XDP_REDIRECT,
    XDP_TX,
    XdpAction,
    af_xdp_eval_table,
    bv_eval,
    bv_mask,
    highway_detect_host_capability,
    highway_dispatch_fallback_chain,
    highway_dispatch_index,
    highway_select_target,
    netkat_eval,
    netkat_lower_to_af_xdp,
    netkat_optimize,
    souper_check_equiv,
    souper_optimize,
    souper_recognize_idiom,
)


class TestZeroFloatZeroDivGuard(unittest.TestCase):
    def test_ast_has_no_floats_and_no_true_div(self) -> None:
        src_path = REPO_ROOT / "zclang" / "google_harvest_opt.py"
        tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
        for node in ast.walk(tree):
            self.assertNotIsInstance(
                node,
                ast.Div,
                msg=f"Forbidden true division (/) at line {getattr(node, 'lineno', '?')}",
            )
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(
                    f"Forbidden float literal {node.value!r} at line {getattr(node, 'lineno', '?')}"
                )
            if isinstance(node, ast.Name) and node.id == "float":
                self.fail(f"Forbidden float reference at line {getattr(node, 'lineno', '?')}")


class TestSouperBitExact(unittest.TestCase):
    def _assert_rewrites_sound(self, expr, expected_rule: str | None = None, width: int = 4):
        opt, rules = souper_optimize(expr)
        if expected_rule is not None:
            self.assertIn(expected_rule, rules, msg=f"rules={rules} for {expr} -> {opt}")
        ok, cex = souper_check_equiv(expr, opt, width=width)
        self.assertTrue(ok, msg=f"unsound rewrite {expr} -> {opt}, cex={cex}")
        return opt

    def test_identity_and_annihilator_rules(self) -> None:
        x = BvVar("x", 4)
        y = BvVar("y", 4)
        ones = BvConst(bv_mask(4), 4)
        zero = BvConst(0, 4)
        one = BvConst(1, 4)

        self.assertEqual(self._assert_rewrites_sound(BvBinary("and", x, x, 4), "and_self"), x)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("or", x, x, 4), "or_self"), x)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("xor", x, x, 4), "xor_self"), zero)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("sub", x, x, 4), "sub_self"), zero)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("and", x, zero, 4), "and_zero"), zero)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("and", x, ones, 4), "and_ones"), x)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("or", x, zero, 4), "or_zero"), x)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("or", x, ones, 4), "or_ones"), ones)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("xor", x, zero, 4), "xor_zero"), x)
        self._assert_rewrites_sound(BvBinary("xor", x, ones, 4), "xor_ones")
        self.assertEqual(self._assert_rewrites_sound(BvBinary("add", x, zero, 4), "add_zero"), x)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("sub", x, zero, 4), "sub_zero"), x)
        self._assert_rewrites_sound(BvBinary("sub", zero, x, 4), "zero_sub")
        self.assertEqual(self._assert_rewrites_sound(BvBinary("mul", x, zero, 4), "mul_zero"), zero)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("mul", x, one, 4), "mul_one"), x)
        self._assert_rewrites_sound(BvBinary("mul", x, BvConst(4, 4), 4), "mul_pow2_to_shl")
        self.assertEqual(self._assert_rewrites_sound(BvBinary("and", x, BvBinary("or", x, y, 4), 4), "absorb_and_or"), x)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("or", x, BvBinary("and", x, y, 4), 4), "absorb_or_and"), x)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("eq", x, x, 4), "eq_self"), one)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("ne", x, x, 4), "ne_self"), zero)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("ult", x, x, 4), "ult_self"), zero)
        self.assertEqual(self._assert_rewrites_sound(BvBinary("ule", x, x, 4), "ule_self"), one)

    def test_hackers_delight_and_souper_rules(self) -> None:
        x = BvVar("x", 4)
        y = BvVar("y", 4)
        one = BvConst(1, 4)

        # (x + ~y) + 1 -> x - y
        expr_sub1 = BvBinary("add", BvBinary("add", x, BvUnary("not", y, 4), 4), one, 4)
        self.assertEqual(self._assert_rewrites_sound(expr_sub1, "add_twos_comp_to_sub"), BvBinary("sub", x, y, 4))

        # x + (~y + 1) -> x - y
        expr_sub2 = BvBinary("add", x, BvBinary("add", BvUnary("not", y, 4), one, 4), 4)
        opt_sub2, _ = souper_optimize(expr_sub2)
        self.assertEqual(opt_sub2, BvBinary("sub", x, y, 4))
        ok, cex = souper_check_equiv(expr_sub2, opt_sub2, width=4)
        self.assertTrue(ok, msg=f"cex={cex}")

        # ((x | y) - (x ^ y)) -> (x & y)
        expr_and = BvBinary("sub", BvBinary("or", x, y, 4), BvBinary("xor", x, y, 4), 4)
        self.assertEqual(self._assert_rewrites_sound(expr_and, "or_sub_xor_to_and"), BvBinary("and", x, y, 4))

        # ((x & y) + (x | y)) -> (x + y)
        expr_add = BvBinary("add", BvBinary("and", x, y, 4), BvBinary("or", x, y, 4), 4)
        self.assertEqual(self._assert_rewrites_sound(expr_add, "and_add_or_to_add"), BvBinary("add", x, y, 4))

        # (x ^ y) + ((x & y) << 1) -> x + y
        expr_carry = BvBinary(
            "add",
            BvBinary("xor", x, y, 4),
            BvBinary("shl", BvBinary("and", x, y, 4), one, 4),
            4,
        )
        self.assertEqual(self._assert_rewrites_sound(expr_carry, "xor_add_carry_to_add"), BvBinary("add", x, y, 4))

        # (x | y) ^ (x & y) -> x ^ y
        expr_xor = BvBinary("xor", BvBinary("or", x, y, 4), BvBinary("and", x, y, 4), 4)
        self.assertEqual(self._assert_rewrites_sound(expr_xor, "or_xor_and_to_xor"), BvBinary("xor", x, y, 4))

    def test_double_neg_not_and_demorgan(self) -> None:
        x = BvVar("x", 4)
        y = BvVar("y", 4)
        self.assertEqual(self._assert_rewrites_sound(BvUnary("neg", BvUnary("neg", x, 4), 4), "double_neg"), x)
        self.assertEqual(self._assert_rewrites_sound(BvUnary("not", BvUnary("not", x, 4), 4), "double_not"), x)
        self._assert_rewrites_sound(BvUnary("neg", BvUnary("not", x, 4), 4), "neg_not_to_add_one")
        self._assert_rewrites_sound(BvUnary("not", BvBinary("sub", x, BvConst(1, 4), 4), 4), "not_sub_one_to_neg")
        self.assertEqual(
            self._assert_rewrites_sound(BvBinary("and", x, BvUnary("not", x, 4), 4), "and_not_self"),
            BvConst(0, 4),
        )
        self.assertEqual(
            self._assert_rewrites_sound(BvBinary("or", x, BvUnary("not", x, 4), 4), "or_not_self"),
            BvConst(bv_mask(4), 4),
        )
        self.assertEqual(
            self._assert_rewrites_sound(BvBinary("xor", x, BvUnary("not", x, 4), 4), "xor_not_self"),
            BvConst(bv_mask(4), 4),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvUnary("not", BvBinary("or", BvUnary("not", x, 4), BvUnary("not", y, 4), 4), 4),
                "demorgan_nor_not",
            ),
            BvBinary("and", x, y, 4),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvUnary("not", BvBinary("and", BvUnary("not", x, 4), BvUnary("not", y, 4), 4), 4),
                "demorgan_nand_not",
            ),
            BvBinary("or", x, y, 4),
        )

    def test_shift_mask_and_constant_folding(self) -> None:
        x = BvVar("x", 8)
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("and", BvBinary("and", x, BvConst(0xF0, 8), 8), BvConst(0x3C, 8), 8),
                "and_mask_fold",
                width=4,
            ),
            BvBinary("and", x, BvConst(0x30, 8), 8),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("or", BvBinary("or", x, BvConst(0x01, 8), 8), BvConst(0x04, 8), 8),
                "or_mask_fold",
                width=4,
            ),
            BvBinary("or", x, BvConst(0x05, 8), 8),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("xor", BvBinary("xor", x, BvConst(0x0F, 8), 8), BvConst(0x03, 8), 8),
                "xor_mask_fold",
                width=4,
            ),
            BvBinary("xor", x, BvConst(0x0C, 8), 8),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("shl", BvBinary("shl", x, BvConst(2, 8), 8), BvConst(3, 8), 8),
                "shl_shl_fold",
                width=8,
            ),
            BvBinary("shl", x, BvConst(5, 8), 8),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("lshr", BvBinary("lshr", x, BvConst(2, 8), 8), BvConst(3, 8), 8),
                "lshr_lshr_fold",
                width=8,
            ),
            BvBinary("lshr", x, BvConst(5, 8), 8),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("and", BvBinary("shl", x, BvConst(4, 8), 8), BvConst(0x0F, 8), 8),
                "shl_and_low_zero",
                width=8,
            ),
            BvConst(0, 8),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("lshr", BvBinary("shl", x, BvConst(3, 8), 8), BvConst(3, 8), 8),
                "shl_lshr_to_mask",
                width=8,
            ),
            BvBinary("and", x, BvConst(0x1F, 8), 8),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("and", BvBinary("lshr", x, BvConst(4, 8), 8), BvConst(0x0F, 8), 8),
                "lshr_and_redundant_mask",
                width=8,
            ),
            BvBinary("lshr", x, BvConst(4, 8), 8),
        )
        self.assertEqual(
            self._assert_rewrites_sound(
                BvBinary("lshr", BvBinary("and", x, BvConst(0x07, 8), 8), BvConst(3, 8), 8),
                "and_mask_lshr_zero",
                width=8,
            ),
            BvConst(0, 8),
        )
        # Constant folding mod 2^W
        self.assertEqual(
            self._assert_rewrites_sound(BvBinary("add", BvConst(13, 4), BvConst(5, 4), 4), "const_fold_binary"),
            BvConst(2, 4),
        )
        self.assertEqual(
            self._assert_rewrites_sound(BvUnary("popcount", BvConst(0b1011, 4), 4), "const_fold_unary"),
            BvConst(3, 4),
        )

    def test_idiom_recognition_and_counterexample(self) -> None:
        x = BvVar("x", 8)
        blsr = BvBinary("and", x, BvBinary("sub", x, BvConst(1, 8), 8), 8)
        self.assertEqual(souper_recognize_idiom(blsr), "clear_lowest_set_bit")
        self.assertEqual(
            souper_recognize_idiom(BvBinary("and", x, BvUnary("neg", x, 8), 8)),
            "isolate_lowest_set_bit",
        )
        is_pow2_or_zero = BvBinary("eq", blsr, BvConst(0, 8), 8)
        self.assertEqual(souper_recognize_idiom(is_pow2_or_zero), "is_pow2_or_zero")
        is_pow2 = BvBinary("and", BvBinary("ne", x, BvConst(0, 8), 8), is_pow2_or_zero, 8)
        self.assertEqual(souper_recognize_idiom(is_pow2), "is_pow2")
        self.assertEqual(souper_recognize_idiom(BvUnary("popcount", x, 8)), "popcount")

        # Verify is_pow2 idiom matches exact math on all 8-bit ints
        for val in range(256):
            expected = 1 if (val > 0 and (val & (val - 1)) == 0) else 0
            self.assertEqual(bv_eval(is_pow2, {"x": val}), expected)

        # Equiv checker rejects false identity with concrete counterexample
        ok, cex = souper_check_equiv(BvBinary("and", x, BvConst(1, 4), 4), x, width=4)
        self.assertFalse(ok)
        self.assertIsNotNone(cex)


class TestNetKatAndAfXdp(unittest.TestCase):
    def test_idempotent_filter_and_contradiction_pruning(self) -> None:
        dup = Seq(Filter("dst_port", 80), Filter("dst_port", 80))
        self.assertEqual(netkat_optimize(dup), Filter("dst_port", 80))

        contra = Seq(Filter("dst_port", 80), Filter("dst_port", 443))
        self.assertEqual(netkat_optimize(contra), Drop())

        # Contradiction across unrelated field filter
        contra_cross = Seq(
            Seq(Filter("proto", 6), Filter("dst_port", 80)),
            Filter("proto", 17),
        )
        self.assertEqual(netkat_optimize(contra_cross), Drop())

        # Modify followed by matching/contradicting filter
        self.assertEqual(
            netkat_optimize(Seq(Modify("vlan", 10), Filter("vlan", 10))),
            Modify("vlan", 10),
        )
        self.assertEqual(
            netkat_optimize(Seq(Modify("vlan", 10), Filter("vlan", 20))),
            Drop(),
        )
        # Dead write elimination
        self.assertEqual(
            netkat_optimize(Seq(Modify("vlan", 10), Modify("vlan", 20))),
            Modify("vlan", 20),
        )

    def test_dead_branch_and_kleene_laws(self) -> None:
        p = Filter("proto", 6)
        self.assertEqual(netkat_optimize(Seq(Drop(), p)), Drop())
        self.assertEqual(netkat_optimize(Seq(p, Drop())), Drop())
        self.assertEqual(netkat_optimize(Seq(Pass(), p)), p)
        self.assertEqual(netkat_optimize(Seq(p, Pass())), p)
        self.assertEqual(netkat_optimize(Union(Drop(), p)), p)
        self.assertEqual(netkat_optimize(Union(p, Drop())), p)
        self.assertEqual(netkat_optimize(Union(p, p)), p)

        # Dead code after terminal XDP_TX
        after_tx = Seq(XdpAction(XDP_TX), Modify("vlan", 99))
        self.assertEqual(netkat_optimize(after_tx), XdpAction(XDP_TX))

    def test_af_xdp_lowering_and_semantic_equivalence(self) -> None:
        pipeline = Union(
            Seq(Filter("dst_port", 80), Seq(Filter("dst_port", 443), XdpAction(XDP_TX))),
            Union(
                Seq(Filter("dst_port", 53), Seq(Modify("vlan", 100), XdpAction(XDP_REDIRECT, queue_id=3))),
                Union(
                    Seq(Filter("dst_port", 22), XdpAction(XDP_DROP)),
                    Seq(Filter("dst_port", 443), XdpAction(XDP_PASS)),
                ),
            ),
        )
        table = netkat_lower_to_af_xdp(pipeline, default_action=XDP_DROP)
        self.assertEqual(len(table.entries), 2)

        sample_packets = [
            {"dst_port": 53, "vlan": 1},
            {"dst_port": 22, "vlan": 1},
            {"dst_port": 443, "vlan": 1},
            {"dst_port": 9999, "vlan": 1},
        ]
        for pkt in sample_packets:
            nk_out = netkat_eval(pipeline, pkt)
            out_pkt, act, qid = af_xdp_eval_table(table, pkt)
            if not nk_out:
                self.assertEqual(act, XDP_DROP)
            else:
                self.assertEqual(len(nk_out), 1)
                expected = nk_out[0]
                self.assertEqual(act, expected.action)
                self.assertEqual(qid, expected.queue_id)
                self.assertEqual(dict(expected.packet), out_pkt)


class TestHighwayDispatch(unittest.TestCase):
    def test_x86_64_fallback_order(self) -> None:
        all_flags = (
            X86_SSE42
            | X86_AVX2
            | X86_FMA
            | X86_AVX512F
            | X86_AVX512BW
            | X86_AVX512VNNI
        )
        chain = highway_dispatch_fallback_chain(IsaCapability(ARCH_X86_64, all_flags))
        self.assertEqual([t.name for t in chain], ["avx512_vnni", "avx2_fma", "sse42", "scalar"])
        self.assertEqual(highway_dispatch_index(IsaCapability(ARCH_X86_64, all_flags), HIGHWAY_X86_64_TABLE), 0)

        # Missing VNNI falls back to avx2_fma
        no_vnni = X86_SSE42 | X86_AVX2 | X86_FMA | X86_AVX512F | X86_AVX512BW
        self.assertEqual(highway_select_target(IsaCapability(ARCH_X86_64, no_vnni)).name, "avx2_fma")
        self.assertEqual(highway_dispatch_index(IsaCapability(ARCH_X86_64, no_vnni)), 1)

        # Missing FMA falls back to sse42
        no_fma = X86_SSE42 | X86_AVX2
        self.assertEqual(highway_select_target(IsaCapability(ARCH_X86_64, no_fma)).name, "sse42")
        self.assertEqual(highway_dispatch_index(IsaCapability(ARCH_X86_64, no_fma)), 2)

        # Zero flags falls back to scalar
        self.assertEqual(highway_select_target(IsaCapability(ARCH_X86_64, 0)).name, "scalar")
        self.assertEqual(highway_dispatch_index(IsaCapability(ARCH_X86_64, 0)), 3)

    def test_aarch64_fallback_order(self) -> None:
        all_arm = ARM_NEON | ARM_DOTPROD | ARM_CRC | ARM_SVE2
        chain = highway_dispatch_fallback_chain(IsaCapability(ARCH_AARCH64, all_arm))
        self.assertEqual([t.name for t in chain], ["sve2", "neon_dotprod_crc", "neon", "scalar"])
        self.assertEqual(highway_dispatch_index(IsaCapability(ARCH_AARCH64, all_arm), HIGHWAY_AARCH64_TABLE), 0)

        no_sve2 = ARM_NEON | ARM_DOTPROD | ARM_CRC
        self.assertEqual(highway_select_target(IsaCapability(ARCH_AARCH64, no_sve2)).name, "neon_dotprod_crc")

        no_crc = ARM_NEON | ARM_DOTPROD
        self.assertEqual(highway_select_target(IsaCapability(ARCH_AARCH64, no_crc)).name, "neon")

        self.assertEqual(highway_select_target(IsaCapability(ARCH_AARCH64, 0)).name, "scalar")

    def test_unknown_arch_and_host_probe(self) -> None:
        unk = IsaCapability(ARCH_UNKNOWN, 0xFFFF)
        self.assertEqual(highway_select_target(unk).name, "scalar")
        self.assertEqual(highway_dispatch_index(unk), -1)

        host = highway_detect_host_capability()
        self.assertIsInstance(host.flags, int)
        self.assertIsInstance(host.page_bytes, int)
        self.assertGreater(host.page_bytes, 0)
        selected = highway_select_target(host)
        self.assertIsInstance(selected.vector_bytes, int)
        self.assertGreaterEqual(selected.vector_bytes, 8)


if __name__ == "__main__":
    unittest.main()
