"""Unit tests for zclang/cangjie_chir_opt.py including Python -> C11 `.zcm` cross-validation."""

from __future__ import annotations

import os
import struct
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO_ROOT not in sys.path:
    sys.path.insert(0, REPO_ROOT)

from zclang.cangjie_chir_opt import (
    ChirAlloc,
    ChirCallSite,
    ChirFunction,
    ZCM_CRC_OFFSET,
    ZCM_ESC_ARG_ESCAPE,
    ZCM_ESC_FLAG_SROA_OK,
    ZCM_ESC_FLAG_ZERO_LEAK,
    ZCM_ESC_GLOBAL_ESCAPE,
    ZCM_ESC_NO_ESCAPE,
    ZCM_LAYOUT_NO_RAW_PTR,
    ZCM_LAYOUT_REPR_C,
    ZCM_LAYOUT_TRIVIAL_COPY,
    ZCM_SYM_FLAG_EXPORTED,
    ZCM_SYM_FLAG_FINAL,
    ZCM_SYM_FN,
    ZcmEscapeSummary,
    ZcmLayout,
    ZcmModule,
    ZcmModuleCache,
    ZcmSymbol,
    ZcmValidationError,
    analyze_escapes,
    classify_alloc_escape,
    compute_module_fingerprint,
    compute_zcm_crc32,
    decode_zcm,
    devirtualize_ir,
    encode_zcm,
    is_canonical_zcm_layout,
)


class TestCangjieChirOpt(unittest.TestCase):
    def _sample_module(self) -> ZcmModule:
        fp = compute_module_fingerprint(b"fn dot(a: Vec4, b: Vec4) -> i64", [b"\x01" * 32])
        return ZcmModule(
            source_sha256=fp,
            symbols=(
                ZcmSymbol(
                    name="dot",
                    kind=ZCM_SYM_FN,
                    flags=ZCM_SYM_FLAG_EXPORTED | ZCM_SYM_FLAG_FINAL,
                    target_id=7,
                ),
                ZcmSymbol(
                    name="scratch",
                    kind=ZCM_SYM_FN,
                    flags=ZCM_SYM_FLAG_EXPORTED,
                    target_id=11,
                ),
            ),
            layouts=(
                ZcmLayout(
                    name="Vec4",
                    size_bytes=16,
                    align_bytes=16,
                    field_count=4,
                    repr_flags=ZCM_LAYOUT_REPR_C | ZCM_LAYOUT_TRIVIAL_COPY | ZCM_LAYOUT_NO_RAW_PTR,
                ),
            ),
            escapes=(
                ZcmEscapeSummary(
                    sym_index=0,
                    tier=ZCM_ESC_NO_ESCAPE,
                    max_bytes=32,
                    flags=ZCM_ESC_FLAG_SROA_OK | ZCM_ESC_FLAG_ZERO_LEAK,
                ),
                ZcmEscapeSummary(
                    sym_index=1,
                    tier=ZCM_ESC_ARG_ESCAPE,
                    max_bytes=128,
                    flags=ZCM_ESC_FLAG_ZERO_LEAK,
                ),
            ),
            payload=b"\xDE\xAD\xBE\xEF",
        )

    def test_zcm_roundtrip(self) -> None:
        mod = self._sample_module()
        blob = encode_zcm(mod)
        decoded = decode_zcm(blob)
        self.assertEqual(decoded.source_sha256, mod.source_sha256)
        self.assertEqual(len(decoded.symbols), 2)
        self.assertEqual(decoded.symbols[0].name, "dot")
        self.assertEqual(decoded.symbols[0].target_id, 7)
        self.assertEqual(decoded.layouts[0].name, "Vec4")
        self.assertEqual(decoded.layouts[0].size_bytes, 16)
        self.assertEqual(decoded.escapes[0].tier, ZCM_ESC_NO_ESCAPE)
        self.assertEqual(decoded.escapes[1].tier, ZCM_ESC_ARG_ESCAPE)
        self.assertEqual(decoded.payload, b"\xDE\xAD\xBE\xEF")

    def test_corrupted_buffer_rejection(self) -> None:
        blob = bytearray(encode_zcm(self._sample_module()))

        with self.assertRaises(ZcmValidationError):
            decode_zcm(bytes(blob[:32]))

        bad_magic = bytearray(blob)
        bad_magic[0] ^= 0xFF
        with self.assertRaises(ZcmValidationError):
            decode_zcm(bytes(bad_magic))

        bad_crc = bytearray(blob)
        bad_crc[-1] ^= 0x01
        with self.assertRaises(ZcmValidationError):
            decode_zcm(bytes(bad_crc))

        bad_align = bytearray(blob)
        struct.pack_into("<I", bad_align, 80, 129)
        struct.pack_into("<I", bad_align, ZCM_CRC_OFFSET, compute_zcm_crc32(bytes(bad_align)))
        with self.assertRaises(ZcmValidationError):
            decode_zcm(bytes(bad_align))

        bad_oob = bytearray(blob)
        struct.pack_into("<I", bad_oob, 108, 99999)
        struct.pack_into("<I", bad_oob, ZCM_CRC_OFFSET, compute_zcm_crc32(bytes(bad_oob)))
        with self.assertRaises(ZcmValidationError):
            decode_zcm(bytes(bad_oob))

    def test_devirtualization(self) -> None:
        fns = (
            ChirFunction(
                name="main",
                target_id=1,
                calls=(
                    ChirCallSite("c1", "vtable", "Hasher"),
                    ChirCallSite("c2", "fn_ptr", "Plugin", target="plugin_fast", is_final=True),
                    ChirCallSite("c3", "vtable", "MultiTrait"),
                ),
            ),
        )
        impl_map = {
            "Hasher": ["fnv1a_impl"],
            "MultiTrait": ["impl_a", "impl_b"],
        }
        res = devirtualize_ir(fns, impl_map, closed_world=True)
        self.assertEqual(res.folded_count, 2)
        calls = res.functions[0].calls
        self.assertEqual((calls[0].kind, calls[0].target), ("direct", "fnv1a_impl"))
        self.assertEqual((calls[1].kind, calls[1].target), ("direct", "plugin_fast"))
        self.assertEqual(calls[2].kind, "vtable")

        res_open = devirtualize_ir(fns, impl_map, closed_world=False)
        self.assertEqual(res_open.folded_count, 1)

    def test_escape_analysis_tiering(self) -> None:
        a_local = ChirAlloc("a0", "tmp", 32)
        a_arg = ChirAlloc("a1", "ret_buf", 128, returned=True)
        a_global = ChirAlloc("a2", "shared", 256, captured_by_spawn=True)

        self.assertEqual(
            classify_alloc_escape(a_local),
            (ZCM_ESC_NO_ESCAPE, ZCM_ESC_FLAG_SROA_OK | ZCM_ESC_FLAG_ZERO_LEAK),
        )
        self.assertEqual(classify_alloc_escape(a_arg), (ZCM_ESC_ARG_ESCAPE, ZCM_ESC_FLAG_ZERO_LEAK))
        self.assertEqual(classify_alloc_escape(a_global), (ZCM_ESC_GLOBAL_ESCAPE, 0))

        fns = (
            ChirFunction(name="f_local", target_id=1, allocs=(a_local,)),
            ChirFunction(name="f_mixed", target_id=2, allocs=(a_local, a_arg)),
            ChirFunction(name="f_glob", target_id=3, allocs=(a_arg, a_global)),
        )
        sums = analyze_escapes(fns, {"f_local": 0, "f_mixed": 1, "f_glob": 2})
        self.assertEqual([s.tier for s in sums], [0, 1, 2])
        self.assertEqual([s.max_bytes for s in sums], [32, 128, 256])

    def test_incremental_cache_hit_and_invalidation(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            cache = ZcmModuleCache(tmpdir)
            fns = (
                ChirFunction(
                    name="compute",
                    target_id=9,
                    calls=(ChirCallSite("c0", "vtable", "Op"),),
                    allocs=(ChirAlloc("a0", "vec", 64),),
                    is_final=True,
                ),
            )
            mod1, hit1 = cache.get_or_build(
                "math/ops", b"v1", [b"\x02" * 32], fns, {"Op": ["op_fast"]}
            )
            self.assertFalse(hit1)
            mod2, hit2 = cache.get_or_build(
                "math/ops", b"v1", [b"\x02" * 32], fns, {"Op": ["op_fast"]}
            )
            self.assertTrue(hit2)
            self.assertEqual(mod1.source_sha256, mod2.source_sha256)
            self.assertEqual(cache.hits, 1)
            self.assertEqual(cache.misses, 1)

            mod3, hit3 = cache.get_or_build(
                "math/ops", b"v2", [b"\x02" * 32], fns, {"Op": ["op_fast"]}
            )
            self.assertFalse(hit3)
            self.assertNotEqual(mod3.source_sha256, mod1.source_sha256)

    def test_python_to_c11_cross_validation(self) -> None:
        c_src = os.path.join(REPO_ROOT, "csrc", "test_module_cjo.c")
        with tempfile.TemporaryDirectory() as tmpdir:
            bin_path = os.path.join(tmpdir, "test_module_cjo")
            zcm_path = os.path.join(tmpdir, "sample.zcm")
            subprocess.run(
                [
                    "gcc",
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-UNDEBUG",
                    c_src,
                    "-o",
                    bin_path,
                ],
                check=True,
            )
            # First run the C11 self-test suite.
            subprocess.run([bin_path], capture_output=True, text=True, check=True)

            # Direct Python `encode_zcm` output must pass hardened C11 validation.
            blob = encode_zcm(self._sample_module())
            with open(zcm_path, "wb") as f:
                f.write(blob)

            proc = subprocess.run([bin_path, zcm_path], capture_output=True, text=True, check=True)
            self.assertIn("OK symbols=2 layouts=1 escapes=2", proc.stdout)
            self.assertIn("SYM dot kind=1", proc.stdout)
            self.assertIn("SYM scratch kind=1", proc.stdout)

            # Corrupt a byte and verify C11 rejects it (CRC mismatch = status 9).
            bad_path = os.path.join(tmpdir, "bad.zcm")
            corrupted = bytearray(blob)
            corrupted[-1] ^= 0x40
            with open(bad_path, "wb") as f:
                f.write(corrupted)
            bad_proc = subprocess.run([bin_path, bad_path], capture_output=True, text=True)
            self.assertNotEqual(bad_proc.returncode, 0)
            self.assertIn("INVALID status=9", bad_proc.stderr)

            # Overlapping sections (layouts_off == symbols_off) must be rejected (status 14).
            ov_path = os.path.join(tmpdir, "overlap.zcm")
            overlap = bytearray(blob)
            sym_off = struct.unpack_from("<I", overlap, 80)[0]
            struct.pack_into("<I", overlap, 88, sym_off)
            struct.pack_into("<I", overlap, ZCM_CRC_OFFSET, compute_zcm_crc32(bytes(overlap)))
            with open(ov_path, "wb") as f:
                f.write(overlap)
            ov_proc = subprocess.run([bin_path, ov_path], capture_output=True, text=True)
            self.assertNotEqual(ov_proc.returncode, 0)
            self.assertIn("INVALID status=14", ov_proc.stderr)
            with self.assertRaises(ZcmValidationError):
                decode_zcm(bytes(overlap))

            # Missing NUL terminator must be rejected by both Python and C11.
            nonul_path = os.path.join(tmpdir, "nonul.zcm")
            nonul = bytearray(blob)
            str_off = struct.unpack_from("<I", nonul, 104)[0]
            nonul[str_off + 3] = ord("X")
            struct.pack_into("<I", nonul, ZCM_CRC_OFFSET, compute_zcm_crc32(bytes(nonul)))
            with open(nonul_path, "wb") as f:
                f.write(nonul)
            nonul_proc = subprocess.run([bin_path, nonul_path], capture_output=True, text=True)
            self.assertNotEqual(nonul_proc.returncode, 0)
            self.assertIn("INVALID status=13", nonul_proc.stderr)
            with self.assertRaises(ZcmValidationError):
                decode_zcm(bytes(nonul))

    def test_canonical_zcm_layout_sweep_line(self) -> None:
        blob = encode_zcm(self._sample_module())
        self.assertTrue(is_canonical_zcm_layout(blob))

        # Adding 8 bytes of trailing dead slack fails the canonical zero-slack certificate.
        padded = bytearray(blob) + b"\x00" * 8
        struct.pack_into("<I", padded, 8, len(padded))
        struct.pack_into("<I", padded, ZCM_CRC_OFFSET, compute_zcm_crc32(bytes(padded)))
        decode_zcm(bytes(padded))  # structurally valid
        self.assertFalse(is_canonical_zcm_layout(bytes(padded)))

        # Corrupt CRC fails canonical check as well.
        bad = bytearray(blob)
        bad[-1] ^= 0x01
        self.assertFalse(is_canonical_zcm_layout(bytes(bad)))


if __name__ == "__main__":
    unittest.main()
