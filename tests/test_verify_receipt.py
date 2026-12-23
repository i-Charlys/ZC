"""Unit tests for zclang.verify_receipt and `bin/zc verify --receipt`."""

from __future__ import annotations

import ast
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.verify_receipt import (  # noqa: E402
    ALLOWED_LEAN_AXIOMS,
    audit_lean_axioms,
    build_merkle_tree,
    build_receipt,
    build_receipt_merkle_leaves,
    check_zerocopy_abi,
    compute_merkle_root,
    generate_merkle_inclusion_proof,
    load_kbuild_log,
    parse_lean_axiom_output,
    render_receipt_markdown,
    scan_assumed_boundaries,
    verify_merkle_inclusion_proof,
    verify_receipt_digest,
    verify_receipt_file,
    verify_receipt_hmac,
)


class TestVerifyReceipt(unittest.TestCase):
    def test_zero_float_and_no_truediv_ast_audit(self) -> None:
        src = (REPO_ROOT / "zclang" / "verify_receipt.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"Found float literal {node.value!r} at line {node.lineno}")
            if isinstance(node, ast.Name) and node.id == "float":
                self.fail(f"Found float reference at line {node.lineno}")
            if isinstance(node, ast.Div):
                self.fail(f"Found true division `/` at line {node.lineno}")

    def test_receipt_sha256_binding_and_tamper_detection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            src_a = Path(td) / "a.zc"
            src_a.write_text("fn add(a: i32, b: i32) -> i32 { return a + b; }\n", encoding="utf-8")

            r1 = build_receipt(
                inputs=[src_a],
                target="x86_64-unknown-linux-gnu",
                flags="-O2 -std=c11",
                proven=[{"theorem": "add_comm", "axioms": ["propext", "Quot.sound"], "source": "Add.lean"}],
            )
            self.assertTrue(verify_receipt_digest(r1))
            self.assertEqual(r1["summary"]["proven_count"], 1)
            self.assertEqual(r1["summary"]["assumed_count"], 0)
            self.assertEqual(r1["summary"]["unverified_count"], 0)
            self.assertTrue(r1["summary"]["all_verified"])

            # 0 proofs MUST result in all_verified=False even with 0 unverified and 0 ABI errors.
            r_empty = build_receipt(inputs=[src_a], target="x86_64-unknown-linux-gnu", flags="-O2 -std=c11")
            self.assertEqual(r_empty["summary"]["proven_count"], 0)
            self.assertEqual(r_empty["summary"]["unverified_count"], 0)
            self.assertFalse(r_empty["summary"]["all_verified"])

            # Tampering invalidates the digest.
            tampered = dict(r1)
            tampered["flags"] = "-O0"
            self.assertFalse(verify_receipt_digest(tampered))

            # Changing target or flags changes receipt_sha256.
            r_target = build_receipt(inputs=[src_a], target="aarch64-apple-darwin", flags="-O2 -std=c11")
            r_flags = build_receipt(inputs=[src_a], target="x86_64-unknown-linux-gnu", flags="-O3 -std=c11")
            self.assertNotEqual(r1["receipt_sha256"], r_target["receipt_sha256"])
            self.assertNotEqual(r1["receipt_sha256"], r_flags["receipt_sha256"])

            # Changing input content changes input digest and receipt_sha256.
            src_a.write_text("fn add(a: i32, b: i32) -> i32 { return a + b + 0; }\n", encoding="utf-8")
            r2 = build_receipt(
                inputs=[src_a],
                target="x86_64-unknown-linux-gnu",
                flags="-O2 -std=c11",
                proven=[{"theorem": "add_comm", "axioms": ["propext", "Quot.sound"], "source": "Add.lean"}],
            )
            self.assertNotEqual(r1["inputs"][0]["sha256"], r2["inputs"][0]["sha256"])
            self.assertNotEqual(r1["receipt_sha256"], r2["receipt_sha256"])

    def test_proven_assumed_unverified_and_comment_stripping(self) -> None:
        self.assertEqual(ALLOWED_LEAN_AXIOMS, frozenset({"propext", "Classical.choice", "Quot.sound"}))

        ok_audit = audit_lean_axioms("ring_ok", ["propext", "Classical.choice", "Quot.sound"])
        self.assertTrue(ok_audit["ok"])

        bad_sorry = audit_lean_axioms("bad_sorry", ["propext", "sorryAx"])
        self.assertFalse(bad_sorry["ok"])
        self.assertEqual(bad_sorry["disallowed_axioms"], ["sorryAx"])

        bad_nd = audit_lean_axioms("bad_nd", ["Lean.ofReduceBool"])
        self.assertFalse(bad_nd["ok"])
        self.assertEqual(bad_nd["disallowed_axioms"], ["Lean.ofReduceBool"])

        bad_tc = audit_lean_axioms("bad_tc", ["Lean.trustCompiler"])
        self.assertFalse(bad_tc["ok"])
        self.assertEqual(bad_tc["disallowed_axioms"], ["Lean.trustCompiler"])

        lean_out = (
            "'Zc.ok_thm' depends on axioms: [propext, Quot.sound]\n"
            "'Zc.pure_thm' does not depend on any axioms\n"
            "'Zc.sorry_thm' depends on axioms: [propext, sorryAx]\n"
        )
        parsed = parse_lean_axiom_output(lean_out, source="Test.lean")
        self.assertEqual(len(parsed), 3)
        self.assertTrue(parsed[0]["ok"])
        self.assertTrue(parsed[1]["ok"])
        self.assertFalse(parsed[2]["ok"])

        src = (
            "#[silicon_op(mmio_write)]\n"
            "extern \"C\" fn raw_write(addr: u64, val: u32);\n"
            "fn barrier() { __asm__ volatile(\"mfence\"); }\n"
            "fn custom() { opaque_asm(\"nop\"); }\n"
            "/* ok */ __asm__(\"nop\");\n"
            "/* multi\n"
            "   line */ extern \"C\" fn hidden_after_block();\n"
            "// #[silicon_op(ignored_comment)]\n"
            "/* #[silicon_op(ignored_block)] */\n"
        )
        boundaries = scan_assumed_boundaries(src, path="hw.zc")
        kinds = {b["kind"] for b in boundaries}
        self.assertEqual(kinds, {"silicon_op", "ffi", "opaque_asm"})
        # 4 original + /* ok */ __asm__ + hidden_after_block
        self.assertEqual(len(boundaries), 6)
        symbols = {b["symbol"] for b in boundaries}
        self.assertIn("hidden_after_block", symbols)
        self.assertNotIn("#[silicon_op(ignored_comment)]", symbols)
        self.assertNotIn("#[silicon_op(ignored_block)]", symbols)

        with tempfile.TemporaryDirectory() as td:
            src_path = Path(td) / "hw.zc"
            src_path.write_text(src, encoding="utf-8")
            log_path = Path(td) / "kbuild.jsonl"
            log_path.write_text(
                "\n".join([
                    json.dumps({"tu": "lib/hweight.c", "input": "lib/hweight.c", "output": "lib/hweight.o", "status": "lifted"}),
                    json.dumps({"tu": "lib/foo.c", "input": "lib/foo.c", "output": "lib/foo.o", "status": "fallback", "reason": "native64_lift_failed"}),
                    json.dumps({"tu": "lib/bar.c", "input": "lib/bar.c", "output": "lib/bar.o", "status": "error_strict", "reason": "lifted_compile_failed"}),
                    "[]",
                    "123",
                    "not-json",
                ]) + "\n",
                encoding="utf-8",
            )
            kb = load_kbuild_log(log_path)
            self.assertEqual(len(kb["lifted_units"]), 1)
            # 2 fallback/error + 3 malformed (list, int, bad json)
            self.assertEqual(kb["malformed_lines"], 3)
            self.assertEqual(len(kb["unverified_units"]), 5)

            receipt = build_receipt(
                inputs=[src_path],
                target="x86_64-linux-gnu",
                flags="-O2",
                proven=parsed,
                kbuild_log=log_path,
            )
            self.assertEqual(receipt["summary"]["proven_count"], 2)
            self.assertEqual(receipt["summary"]["assumed_count"], 6)
            self.assertEqual(receipt["summary"]["malformed_kbuild_lines"], 3)
            # 1 rejected proof + 5 kbuild unverified units
            self.assertEqual(receipt["summary"]["unverified_count"], 6)
            self.assertFalse(receipt["summary"]["all_verified"])

            md = render_receipt_markdown(receipt)
            self.assertIn("# ZC Verification Receipt", md)
            self.assertIn("## Proven", md)
            self.assertIn("## Assumed Boundaries", md)
            self.assertIn("## Unverified", md)
            self.assertIn("lib/foo.c", md)

    def test_check_zerocopy_abi_bit_patterns_padding_and_align(self) -> None:
        # Clean naturally aligned fixed-width integer struct with zero padding.
        clean = check_zerocopy_abi([
            {"name": "a", "size": 4, "align": 4, "type": "u32"},
            {"name": "b", "size": 2, "align": 2, "type": "u16"},
            {"name": "c", "size": 1, "align": 1, "type": "u8"},
            {"name": "d", "size": 1, "align": 1, "type": "i8"},
        ])
        self.assertEqual(clean["size"], 8)
        self.assertEqual(clean["align"], 4)
        self.assertEqual(clean["total_padding_bytes"], 0)
        self.assertFalse(clean["has_padding"])
        self.assertTrue(clean["as_bytes_sound"])
        self.assertTrue(clean["from_bytes_sound"])
        self.assertTrue(clean["sound"])
        self.assertEqual(clean["misaligned_fields"], [])
        self.assertEqual(clean["invalid_bit_pattern_fields"], [])

        # bool / enum / pointer / char / untyped tuple MUST fail from_bytes_sound.
        for bad_spec in (
            {"name": "flag", "size": 1, "align": 1, "type": "bool"},
            {"name": "tag", "size": 1, "align": 1, "type": "enum"},
            {"name": "p", "size": 8, "align": 8, "type": "*u8"},
            {"name": "ch", "size": 4, "align": 4, "type": "char"},
            ("untyped", 4, 4),
        ):
            res = check_zerocopy_abi([bad_spec])
            self.assertTrue(res["as_bytes_sound"], bad_spec)
            self.assertFalse(res["from_bytes_sound"], bad_spec)
            self.assertFalse(res["sound"], bad_spec)
            self.assertEqual(len(res["invalid_bit_pattern_fields"]), 1, bad_spec)

        # Explicit all_bit_patterns_valid=True opts in.
        explicit = check_zerocopy_abi([
            {"name": "raw", "size": 4, "align": 4, "all_bit_patterns_valid": True},
        ])
        self.assertTrue(explicit["from_bytes_sound"])
        self.assertTrue(explicit["sound"])

        # Padded struct: internal (3 bytes after u8) + trailing (7 bytes after u8).
        padded = check_zerocopy_abi([
            {"name": "tag", "size": 1, "align": 1, "type": "u8"},
            {"name": "val", "size": 4, "align": 4, "type": "u32"},
            {"name": "wide", "size": 8, "align": 8, "type": "u64"},
            {"name": "tail", "size": 1, "align": 1, "type": "u8"},
        ])
        self.assertEqual(padded["size"], 24)
        self.assertEqual(padded["align"], 8)
        self.assertEqual(padded["internal_padding_bytes"], 3)
        self.assertEqual(padded["trailing_padding_bytes"], 7)
        self.assertEqual(padded["total_padding_bytes"], 10)
        self.assertTrue(padded["has_padding"])
        self.assertFalse(padded["as_bytes_sound"])
        self.assertFalse(padded["from_bytes_sound"])
        self.assertFalse(padded["sound"])

        # Packed struct: zero padding holes (as_bytes sound), but misaligned fields.
        packed = check_zerocopy_abi([
            {"name": "a", "size": 1, "align": 1, "type": "u8"},
            {"name": "b", "size": 4, "align": 4, "type": "u32"},
            {"name": "c", "size": 8, "align": 8, "type": "u64"},
        ], packed=True)
        self.assertEqual(packed["size"], 13)
        self.assertEqual(packed["total_padding_bytes"], 0)
        self.assertTrue(packed["as_bytes_sound"])
        self.assertFalse(packed["from_bytes_sound"])
        self.assertFalse(packed["sound"])
        self.assertEqual([m["name"] for m in packed["misaligned_fields"]], ["b", "c"])

        # Non-power-of-2 alignment is flagged.
        bad = check_zerocopy_abi([("x", 3, 3)], align=6)
        self.assertFalse(bad["as_bytes_sound"])
        self.assertFalse(bad["from_bytes_sound"])
        self.assertFalse(bad["sound"])
        self.assertGreaterEqual(len(bad["align_errors"]), 2)

    def test_forged_lean_proof_rejected_and_prechecked_log_flagged(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_path = Path(td) / "forged.json"
            res = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--out",
                    str(out_path),
                    "--lean-proof",
                    "fake_theorem_name",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(res.returncode, 0)
            self.assertFalse(out_path.exists())

            # Prechecked log requires --trust-prechecked-log and is NEVER live_lean_verified.
            log_file = Path(td) / "axioms.txt"
            log_file.write_text("'Fake.thm' depends on axioms: [propext]\n", encoding="utf-8")
            res_no_flag = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--out",
                    str(out_path),
                    "--lean-proof",
                    str(log_file),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(res_no_flag.returncode, 0)

            res_opt_in = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--out",
                    str(out_path),
                    "--trust-prechecked-log",
                    "--lean-proof",
                    str(log_file),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_opt_in.returncode, 0, res_opt_in.stderr)
            rec = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(rec["summary"]["proven_count"], 1)
            self.assertEqual(rec["summary"]["live_lean_verified_count"], 0)
            self.assertEqual(rec["summary"]["prechecked_log_count"], 1)
            self.assertEqual(rec["proven"][0]["source_mode"], "prechecked_log")
            self.assertFalse(rec["proven"][0]["live_lean_verified"])

    def test_live_lean_proof_and_sorry_rejection(self) -> None:
        pinned = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
        if not pinned.is_file():
            self.skipTest("Lean 4.36.0 not installed on host")

        with tempfile.TemporaryDirectory() as td:
            good_lean = Path(td) / "Good.lean"
            good_lean.write_text(
                "theorem zc_smoke : 2 + 2 = 4 := rfl\n#print axioms zc_smoke\n",
                encoding="utf-8",
            )
            out_good = Path(td) / "good_receipt.json"
            res_good = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--out",
                    str(out_good),
                    "--lean-proof",
                    str(good_lean),
                    "--strict",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_good.returncode, 0, res_good.stderr)
            rec_good = json.loads(out_good.read_text(encoding="utf-8"))
            self.assertTrue(rec_good["summary"]["all_verified"])
            self.assertEqual(rec_good["summary"]["live_lean_verified_count"], 1)
            self.assertEqual(rec_good["proven"][0]["source_mode"], "live_lean_verified")
            self.assertTrue(rec_good["proven"][0]["live_lean_verified"])
            self.assertTrue(rec_good["proven"][0]["source_sha256"])
            self.assertIn("Lean", rec_good["proven"][0]["lean_version"])

            bad_lean = Path(td) / "Bad.lean"
            bad_lean.write_text(
                "theorem zc_bad : 2 + 2 = 5 := by sorry\n#print axioms zc_bad\n",
                encoding="utf-8",
            )
            out_bad = Path(td) / "bad_receipt.json"
            res_bad = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--out",
                    str(out_bad),
                    "--lean-proof",
                    str(bad_lean),
                    "--strict",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(res_bad.returncode, 0)
            rec_bad = json.loads(out_bad.read_text(encoding="utf-8"))
            self.assertFalse(rec_bad["summary"]["all_verified"])
            self.assertEqual(rec_bad["summary"]["live_lean_verified_count"], 0)
            self.assertGreaterEqual(rec_bad["summary"]["unverified_count"], 1)

    def test_hmac_signing_and_verify_mode(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            in_file = Path(td) / "sample.zc"
            in_file.write_text("fn f() {}\n", encoding="utf-8")
            rec_path = Path(td) / "signed.json"
            env = dict(os.environ)
            env["ZC_TEST_HMAC_KEY"] = "super-secret-test-key"

            gen = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--out",
                    str(rec_path),
                    "--input",
                    str(in_file),
                    "--hmac-key-env",
                    "ZC_TEST_HMAC_KEY",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                env=env,
            )
            self.assertEqual(gen.returncode, 0, gen.stderr)
            rec = json.loads(rec_path.read_text(encoding="utf-8"))
            self.assertTrue(verify_receipt_hmac(rec, b"super-secret-test-key"))
            self.assertFalse(verify_receipt_hmac(rec, b"wrong-key"))

            # --verify succeeds with matching key & intact input
            ver_ok = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--verify",
                    str(rec_path),
                    "--hmac-key-env",
                    "ZC_TEST_HMAC_KEY",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                env=env,
            )
            self.assertEqual(ver_ok.returncode, 0, ver_ok.stdout + ver_ok.stderr)

            # Wrong key fails --verify
            wrong_env = dict(os.environ)
            wrong_env["ZC_TEST_HMAC_KEY"] = "wrong-key"
            ver_bad_key = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--verify",
                    str(rec_path),
                    "--hmac-key-env",
                    "ZC_TEST_HMAC_KEY",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                env=wrong_env,
            )
            self.assertNotEqual(ver_bad_key.returncode, 0)

            # Tampering summary fails verify_receipt_file
            tampered_path = Path(td) / "tampered.json"
            tampered = dict(rec)
            tampered["summary"] = dict(rec["summary"])
            tampered["summary"]["all_verified"] = True
            tampered_path.write_text(json.dumps(tampered, indent=2), encoding="utf-8")
            rep_tampered = verify_receipt_file(tampered_path, hmac_key=b"super-secret-test-key")
            self.assertFalse(rep_tampered["ok"])

            # Modifying input file fails --verify
            in_file.write_text("fn f() { /* modified */ }\n", encoding="utf-8")
            ver_bad_inp = verify_receipt_file(rec_path, hmac_key=b"super-secret-test-key")
            self.assertFalse(ver_bad_inp["ok"])

    def test_cli_module_and_bin_zc_hook_and_mode(self) -> None:
        zc_bin = REPO_ROOT / "bin" / "zc"
        mode = stat.S_IMODE(os.stat(zc_bin).st_mode)
        self.assertEqual(mode, 0o755)

        with tempfile.TemporaryDirectory() as td:
            in_file = Path(td) / "sample.zc"
            in_file.write_text("#[silicon_op(nop)]\nfn f() {}\n", encoding="utf-8")
            log_file = Path(td) / "kbuild.jsonl"
            log_file.write_text(
                json.dumps({"tu": "lib/gcd.c", "status": "lifted"}) + "\n",
                encoding="utf-8",
            )
            out_mod = Path(td) / "receipt_mod.json"
            out_bin = Path(td) / "receipt_bin.json"

            res_mod = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.verify_receipt",
                    "--out",
                    str(out_mod),
                    "--kbuild-log",
                    str(log_file),
                    "--target",
                    "x86_64-unknown-linux-gnu",
                    "--flags",
                    "-O2",
                    "--input",
                    str(in_file),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_mod.returncode, 0, res_mod.stderr)
            self.assertTrue(out_mod.is_file())
            self.assertTrue(out_mod.with_suffix(".md").is_file())
            rec_mod = json.loads(out_mod.read_text(encoding="utf-8"))
            self.assertTrue(verify_receipt_digest(rec_mod))
            self.assertEqual(rec_mod["summary"]["assumed_count"], 1)
            self.assertEqual(rec_mod["summary"]["unverified_count"], 0)
            self.assertFalse(rec_mod["summary"]["all_verified"])

            res_bin = subprocess.run(
                [
                    str(zc_bin),
                    "verify",
                    "--receipt",
                    str(out_bin),
                    "--kbuild-log",
                    str(log_file),
                    "--target",
                    "x86_64-unknown-linux-gnu",
                    "--flags",
                    "-O2",
                    "--input",
                    str(in_file),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res_bin.returncode, 0, res_bin.stderr)
            self.assertTrue(out_bin.is_file())
            self.assertTrue(out_bin.with_suffix(".md").is_file())
            rec_bin = json.loads(out_bin.read_text(encoding="utf-8"))
            self.assertEqual(rec_mod["receipt_sha256"], rec_bin["receipt_sha256"])

    def test_merkle_root_commitment_and_inclusion_proofs(self) -> None:
        # 1. Empty and single-leaf trees
        self.assertEqual(len(compute_merkle_root([])), 64)
        single = [b"leaf-only"]
        root_single = compute_merkle_root(single)
        proof_single = generate_merkle_inclusion_proof(single, 0)
        self.assertEqual(proof_single, [])
        self.assertTrue(verify_merkle_inclusion_proof(b"leaf-only", proof_single, root_single))
        self.assertFalse(verify_merkle_inclusion_proof(b"tampered", proof_single, root_single))

        # 2. Odd leaf count non-malleability (RFC 6962 odd-promote != duplicate last)
        leaves_3 = [b"a", b"b", b"c"]
        leaves_4_dup = [b"a", b"b", b"c", b"c"]
        self.assertNotEqual(compute_merkle_root(leaves_3), compute_merkle_root(leaves_4_dup))

        # 3. Inclusion proof verification & tamper rejection for every leaf
        leaves_5 = [b"inp:a.zc", b"inp:b.zc", b"thm:t1", b"asm:mmio", b"unv:foo.o"]
        tree = build_merkle_tree(leaves_5)
        root = tree["root"]
        self.assertEqual(tree["leaf_count"], 5)
        for idx, payload in enumerate(leaves_5):
            proof = generate_merkle_inclusion_proof(leaves_5, idx)
            self.assertTrue(verify_merkle_inclusion_proof(payload, proof, root))
            self.assertFalse(verify_merkle_inclusion_proof(payload + b"!", proof, root))
            if proof:
                bad_side = [dict(proof[0], side=("left" if proof[0]["side"] == "right" else "right"))] + proof[1:]
                self.assertFalse(verify_merkle_inclusion_proof(payload, bad_side, root))
                bad_sib = [dict(proof[0], sibling="0" * 64)] + proof[1:]
                self.assertFalse(verify_merkle_inclusion_proof(payload, bad_sib, root))

        # 4. End-to-end receipt Merkle binding & verify_receipt_file rejection on tamper
        with tempfile.TemporaryDirectory() as td:
            in_a = Path(td) / "a.zc"
            in_a.write_text("#[silicon_op(nop)]\nfn a() {}\n", encoding="utf-8")
            rec = build_receipt(
                inputs=[in_a],
                target="aarch64-linux-gnu",
                flags="-O2",
                proven=[{"theorem": "ok_thm", "axioms": ["propext"], "source": "Ok.lean"}],
            )
            self.assertIn("merkle", rec)
            self.assertEqual(rec["merkle"]["leaf_count"], 3)  # 1 input + 1 proven + 1 assumed
            leaves = build_receipt_merkle_leaves(rec)
            payloads = [lf["payload"] for lf in leaves]
            for idx, pay in enumerate(payloads):
                proof = generate_merkle_inclusion_proof(payloads, idx)
                self.assertTrue(verify_merkle_inclusion_proof(pay, proof, rec["merkle"]["root"]))

            md = render_receipt_markdown(rec)
            self.assertIn("**Merkle Root**:", md)

            rec_path = Path(td) / "rec.json"
            rec_path.write_text(json.dumps(rec, indent=2), encoding="utf-8")
            self.assertTrue(verify_receipt_file(rec_path)["ok"])

            # Tampering merkle.root (even after recomputing receipt_sha256) fails verify_receipt_file
            tampered = dict(rec)
            tampered["merkle"] = dict(rec["merkle"], root="f" * 64)
            from zclang.verify_receipt import compute_receipt_digest
            tampered["receipt_sha256"] = compute_receipt_digest(tampered)
            bad_path = Path(td) / "bad_merkle.json"
            bad_path.write_text(json.dumps(tampered, indent=2), encoding="utf-8")
            ver_bad = verify_receipt_file(bad_path)
            self.assertFalse(ver_bad["ok"])
            self.assertIn("merkle.root mismatch", ver_bad["errors"])


if __name__ == "__main__":
    unittest.main()
