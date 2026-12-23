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
    build_receipt,
    check_zerocopy_abi,
    load_kbuild_log,
    parse_lean_axiom_output,
    render_receipt_markdown,
    scan_assumed_boundaries,
    verify_receipt_digest,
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

    def test_proven_assumed_unverified_separation(self) -> None:
        self.assertEqual(ALLOWED_LEAN_AXIOMS, frozenset({"propext", "Classical.choice", "Quot.sound"}))

        ok_audit = audit_lean_axioms("ring_ok", ["propext", "Classical.choice", "Quot.sound"])
        self.assertTrue(ok_audit["ok"])

        bad_sorry = audit_lean_axioms("bad_sorry", ["propext", "sorryAx"])
        self.assertFalse(bad_sorry["ok"])
        self.assertEqual(bad_sorry["disallowed_axioms"], ["sorryAx"])

        bad_nd = audit_lean_axioms("bad_nd", ["Lean.ofReduceBool"])
        self.assertFalse(bad_nd["ok"])
        self.assertEqual(bad_nd["disallowed_axioms"], ["Lean.ofReduceBool"])

        lean_out = (
            "'Zc.ok_thm' depends on axioms: [propext, Quot.sound]\n"
            "'Zc.pure_thm' depends on axioms: []\n"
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
            "// #[silicon_op(ignored_comment)]\n"
        )
        boundaries = scan_assumed_boundaries(src, path="hw.zc")
        kinds = {b["kind"] for b in boundaries}
        self.assertEqual(kinds, {"silicon_op", "ffi", "opaque_asm"})
        self.assertEqual(len(boundaries), 4)

        with tempfile.TemporaryDirectory() as td:
            src_path = Path(td) / "hw.zc"
            src_path.write_text(src, encoding="utf-8")
            log_path = Path(td) / "kbuild.jsonl"
            log_path.write_text(
                "\n".join([
                    json.dumps({"tu": "lib/hweight.c", "input": "lib/hweight.c", "output": "lib/hweight.o", "status": "lifted"}),
                    json.dumps({"tu": "lib/foo.c", "input": "lib/foo.c", "output": "lib/foo.o", "status": "fallback", "reason": "native64_lift_failed"}),
                    json.dumps({"tu": "lib/bar.c", "input": "lib/bar.c", "output": "lib/bar.o", "status": "error_strict", "reason": "lifted_compile_failed"}),
                ]) + "\n",
                encoding="utf-8",
            )
            kb = load_kbuild_log(log_path)
            self.assertEqual(len(kb["lifted_units"]), 1)
            self.assertEqual(len(kb["unverified_units"]), 2)

            receipt = build_receipt(
                inputs=[src_path],
                target="x86_64-linux-gnu",
                flags="-O2",
                proven=parsed,
                kbuild_log=log_path,
            )
            self.assertEqual(receipt["summary"]["proven_count"], 2)
            self.assertEqual(receipt["summary"]["assumed_count"], 4)
            # 1 rejected proof + 2 fallback/error kbuild units
            self.assertEqual(receipt["summary"]["unverified_count"], 3)
            self.assertFalse(receipt["summary"]["all_verified"])

            md = render_receipt_markdown(receipt)
            self.assertIn("# ZC Verification Receipt", md)
            self.assertIn("## Proven", md)
            self.assertIn("## Assumed Boundaries", md)
            self.assertIn("## Unverified", md)
            self.assertIn("lib/foo.c", md)

    def test_check_zerocopy_abi_clean_padded_packed_and_bad_align(self) -> None:
        # Clean naturally aligned struct with zero padding.
        clean = check_zerocopy_abi([
            ("a", 4, 4),
            ("b", 2, 2),
            ("c", 1, 1),
            ("d", 1, 1),
        ])
        self.assertEqual(clean["size"], 8)
        self.assertEqual(clean["align"], 4)
        self.assertEqual(clean["total_padding_bytes"], 0)
        self.assertFalse(clean["has_padding"])
        self.assertTrue(clean["as_bytes_sound"])
        self.assertTrue(clean["from_bytes_sound"])
        self.assertTrue(clean["sound"])
        self.assertEqual(clean["misaligned_fields"], [])

        # Padded struct: internal (3 bytes after u8) + trailing (7 bytes after u8).
        padded = check_zerocopy_abi([
            {"name": "tag", "size": 1, "align": 1},
            {"name": "val", "size": 4, "align": 4},
            {"name": "wide", "size": 8, "align": 8},
            {"name": "tail", "size": 1, "align": 1},
        ])
        self.assertEqual(padded["size"], 24)
        self.assertEqual(padded["align"], 8)
        self.assertEqual(padded["internal_padding_bytes"], 3)
        self.assertEqual(padded["trailing_padding_bytes"], 7)
        self.assertEqual(padded["total_padding_bytes"], 10)
        self.assertTrue(padded["has_padding"])
        self.assertFalse(padded["as_bytes_sound"])
        self.assertFalse(padded["sound"])
        self.assertEqual(len(padded["padding_holes"]), 2)
        self.assertEqual(padded["padding_holes"][0]["kind"], "internal")
        self.assertEqual(padded["padding_holes"][0]["offset"], 1)
        self.assertEqual(padded["padding_holes"][0]["size"], 3)
        self.assertEqual(padded["padding_holes"][1]["kind"], "trailing")
        self.assertEqual(padded["padding_holes"][1]["offset"], 17)
        self.assertEqual(padded["padding_holes"][1]["size"], 7)

        # Packed struct: zero padding holes (as_bytes sound), but misaligned fields.
        packed = check_zerocopy_abi([("a", 1, 1), ("b", 4, 4), ("c", 8, 8)], packed=True)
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


if __name__ == "__main__":
    unittest.main()
