#!/usr/bin/env python3
"""Verify optimal ?T Option representation:
  1. Niche packing (bool, ??bool, ???bool, ?FlatEnum, ??FlatEnum) in 1 byte.
  2. Exact typesys.c_size_estimate vs emitted C11 sizeof parity across all Option shapes.
  3. Payload-first { T val; bool is_some; } layout for full-domain types (?i64, ?u64, ?f64, ?*i64).
  4. Differential runtime semantics under GCC -O3 -Werror, Clang -O3 -Werror, and GCC UBSan:
     nested Some(none) vs none vs Some(Some(false/true)), cross-type ? propagation, ??,
     if/while cond-init unwrap, switch pattern matching, try_cast, chan try_recv(?bool) empty,
     bit-exact f64 quiet NaN payload round-trip, and std/opt_soa OptBlock64I64/U64/F64 (520 B).
"""

import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zclang.typesys import (  # noqa: E402
    BOOL_TY,
    F64_TY,
    I64_TY,
    U8_TY,
    U16_TY,
    U32_TY,
    U64_TY,
    EnumDefInfo,
    EnumTy,
    EnumVariantInfo,
    OptionTy,
    PtrTy,
    c_align_of,
    c_size_estimate,
    option_niche_info,
)


def _run(cmd, cwd=ROOT):
    r = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    if r.returncode != 0:
        raise AssertionError(
            f"command failed (rc={r.returncode}): {' '.join(cmd)}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
        )
    return r


def test_typesys_sizes_and_niches() -> None:
    color_variants = (
        EnumVariantInfo(name="Red", tag=0, payload_types=(), ast_node=None),
        EnumVariantInfo(name="Green", tag=1, payload_types=(), ast_node=None),
        EnumVariantInfo(name="Blue", tag=2, payload_types=(), ast_node=None),
    )
    e255_variants = tuple(
        EnumVariantInfo(name=f"V{i}", tag=i, payload_types=(), ast_node=None)
        for i in range(255)
    )
    wide_variants = (
        EnumVariantInfo(name="W0", tag=0, payload_types=(), ast_node=None),
        EnumVariantInfo(name="W1", tag=1, payload_types=(), ast_node=None),
    )
    enums = {
        "Color": EnumDefInfo(
            name="Color",
            variants=color_variants,
            variant_map={v.name: v for v in color_variants},
            is_recursive=False,
            is_flat_value=True,
            attrs=(),
            ast_node=None,
            underlying_type=U8_TY,
        ),
        "E255": EnumDefInfo(
            name="E255",
            variants=e255_variants,
            variant_map={v.name: v for v in e255_variants},
            is_recursive=False,
            is_flat_value=True,
            attrs=(),
            ast_node=None,
            underlying_type=U8_TY,
        ),
        "Wide": EnumDefInfo(
            name="Wide",
            variants=wide_variants,
            variant_map={v.name: v for v in wide_variants},
            is_recursive=False,
            is_flat_value=True,
            attrs=(),
            ast_node=None,
            underlying_type=U16_TY,
        ),
    }
    cases = [
        (OptionTy(BOOL_TY), 1, 1, True),
        (OptionTy(OptionTy(BOOL_TY)), 1, 1, True),
        (OptionTy(OptionTy(OptionTy(BOOL_TY))), 1, 1, True),
        (OptionTy(EnumTy("Color")), 1, 1, True),
        (OptionTy(OptionTy(EnumTy("Color"))), 1, 1, True),
        (OptionTy(EnumTy("E255")), 1, 1, True),
        (OptionTy(OptionTy(EnumTy("E255"))), 2, 1, False),
        (OptionTy(EnumTy("Wide")), 4, 2, False),
        (OptionTy(U8_TY), 2, 1, False),
        (OptionTy(U16_TY), 4, 2, False),
        (OptionTy(U32_TY), 8, 4, False),
        (OptionTy(I64_TY), 16, 8, False),
        (OptionTy(U64_TY), 16, 8, False),
        (OptionTy(F64_TY), 16, 8, False),
        (OptionTy(PtrTy(I64_TY, is_const=False)), 16, 8, False),
    ]
    for ty, exp_sz, exp_al, exp_niche in cases:
        got_sz = c_size_estimate(ty, enums=enums)
        got_al = c_align_of(ty, enums=enums)
        got_niche = option_niche_info(ty, enums=enums) is not None
        assert got_sz == exp_sz, f"{ty.pretty()}: size {got_sz} != {exp_sz}"
        assert got_al == exp_al, f"{ty.pretty()}: align {got_al} != {exp_al}"
        assert got_niche == exp_niche, f"{ty.pretty()}: niche {got_niche} != {exp_niche}"
    # Verify distinct nested none sentinels for ?bool (2), ? ?bool (3), ? ? ?bool (4)
    assert option_niche_info(OptionTy(BOOL_TY), enums)[3] == 2
    assert option_niche_info(OptionTy(OptionTy(BOOL_TY)), enums)[3] == 3
    assert option_niche_info(OptionTy(OptionTy(OptionTy(BOOL_TY))), enums)[3] == 4
    # Verify distinct descending sentinels for ?Color (255), ? ?Color (254)
    assert option_niche_info(OptionTy(EnumTy("Color")), enums)[3] == 255
    assert option_niche_info(OptionTy(OptionTy(EnumTy("Color"))), enums)[3] == 254
    # Verify 255-variant u8 enum uses none=255 with 0 remaining niches
    e255_info = option_niche_info(OptionTy(EnumTy("E255")), enums)
    assert e255_info is not None and e255_info[3] == 255 and e255_info[4] == 0
    assert option_niche_info(OptionTy(OptionTy(EnumTy("E255"))), enums) is None
    assert option_niche_info(OptionTy(EnumTy("Wide")), enums) is None
    print("PASS test_typesys_sizes_and_niches")


def test_c11_sizeof_parity_and_runtime() -> None:
    zc_src = """import "std/opt_soa"

enum Color: u8 {
    Red = 0,
    Green = 1,
    Blue = 2,
}

fn check_bool_nested(x: ? ?bool) -> i64 {
    return switch x {
        None => 10
        Some(None) => 20
        Some(Some(false)) => 30
        Some(Some(true)) => 40
    }
}

fn check_bool_triple(x: ? ? ?bool) -> i64 {
    return switch x {
        None => 100
        Some(None) => 200
        Some(Some(None)) => 300
        Some(Some(Some(false))) => 400
        Some(Some(Some(true))) => 500
    }
}

fn check_color_nested(c: ? ?Color) -> i64 {
    return switch c {
        None => 1
        Some(None) => 2
        Some(Some(Color.Red)) => 3
        Some(Some(Color.Green)) => 4
        Some(Some(Color.Blue)) => 5
    }
}

fn cross_try(b: ?bool) -> ?i64 {
    v := b?
    if v {
        return Some(77)
    }
    return Some(33)
}

fn opt_if_unwrap(x: ?bool) -> i64 {
    if (v := x) {
        if v {
            return 11
        }
        return 22
    }
    return 33
}

fn opt_while_unwrap() -> i64 {
    cur: ?bool := Some(false)
    hits := 0
    while (v := cur) {
        hits = hits + 1
        if !v {
            cur = Some(true)
        } else {
            cur = none
        }
    }
    return hits
}

fn check_chan_empty_bool() -> i64 {
    ch := pipe bool[4]
    r0: ?bool := ch.try_recv()
    a := switch r0 {
        None => 1000
        Some(false) => -1
        Some(true) => -2
    }
    _ := try_send(ch, false)
    r1: ?bool := ch.try_recv()
    b := switch r1 {
        None => -3
        Some(false) => 200
        Some(true) => -4
    }
    return a + b
}

fn check_nan_payload() -> i64 {
    nan_bits: u64 := 0x7FF8000000001234u64
    f_in: f64 := f64_from_bits(nan_bits)
    of: ?f64 := Some(f_in)
    return switch of {
        None => 0
        Some(v) => {
            if f64_to_bits(v) == nan_bits { 1 } else { 0 }
        }
    }
}

fn is_some_ptr(p: ?*i64) -> i64 {
    return switch p {
        None => 0
        Some(_) => 1
    }
}

fn probe_sizes(
    _ob: ?bool,
    _obb: ? ?bool,
    _ot: ? ? ?bool,
    _oc: ?Color,
    _occ: ? ?Color,
    _ou8: ?u8,
    _ou16: ?u16,
    _ou32: ?u32,
    _oi64: ?i64,
    _of64: ?f64,
    _optr: ?*i64,
    _blk: &OptBlock64I64,
) -> i64 {
    return 0
}

fn main() -> i64 {
    ob1: ?bool := none
    ob2: ?bool := Some(false)
    ob3: ?bool := Some(true)
    obb1: ? ?bool := none
    obb2: ? ?bool := Some(none)
    obb3: ? ?bool := Some(Some(false))
    obb4: ? ?bool := Some(Some(true))
    ot1: ? ? ?bool := none
    ot2: ? ? ?bool := Some(none)
    ot3: ? ? ?bool := Some(Some(none))
    ot4: ? ? ?bool := Some(Some(Some(false)))
    ot5: ? ? ?bool := Some(Some(Some(true)))
    oc1: ?Color := none
    oc2: ?Color := Some(Color.Green)
    occ1: ? ?Color := none
    occ2: ? ?Color := Some(none)
    occ3: ? ?Color := Some(Some(Color.Blue))
    ou8: ?u8 := Some(u8(5))
    ou16: ?u16 := Some(u16(5))
    ou32: ?u32 := Some(u32(5))
    oi64: ?i64 := Some(5i64)
    of64: ?f64 := Some(5.0)
    optr: ?*i64 := none

    if check_bool_nested(obb1) != 10 => return 1
    if check_bool_nested(obb2) != 20 => return 2
    if check_bool_nested(obb3) != 30 => return 3
    if check_bool_nested(obb4) != 40 => return 4
    if check_bool_triple(ot1) != 100 => return 5
    if check_bool_triple(ot2) != 200 => return 6
    if check_bool_triple(ot3) != 300 => return 7
    if check_bool_triple(ot4) != 400 => return 8
    if check_bool_triple(ot5) != 500 => return 9
    if check_color_nested(occ1) != 1 => return 10
    if check_color_nested(occ2) != 2 => return 11
    if check_color_nested(occ3) != 5 => return 12
    if (cross_try(ob1) ?? -1) != -1 => return 13
    if (cross_try(ob2) ?? -1) != 33 => return 14
    if (cross_try(ob3) ?? -1) != 77 => return 15
    if opt_if_unwrap(ob1) != 33 => return 16
    if opt_if_unwrap(ob2) != 22 => return 17
    if opt_if_unwrap(ob3) != 11 => return 18
    if opt_while_unwrap() != 2 => return 19
    if check_chan_empty_bool() != 1200 => return 20
    if check_nan_payload() != 1 => return 21
    if (ob2 ?? true) != false => return 22
    if (ob1 ?? true) != true => return 23
    if (oc1 ?? Color.Red) != Color.Red => return 24
    if (oc2 ?? Color.Red) != Color.Green => return 25
    if (ou8 ?? u8(0)) != u8(5) => return 26
    if (ou16 ?? u16(0)) != u16(5) => return 27
    if (ou32 ?? u32(0)) != u32(5) => return 28
    if (oi64 ?? 0) != 5 => return 29
    if (of64 ?? 0.0) != 5.0 => return 30
    if is_some_ptr(optr) != 0 => return 31
    _ := ob3

    // OptBlock64I64 AoSoA bitmap checks (including empty and all-valid fast paths)
    blk: OptBlock64I64 := uninit
    opt_b64_i64_init(&blk)
    if opt_b64_i64_sum_valid(&blk) != 0i64 => return 32
    opt_b64_i64_set_some(&blk, 0u64, 100i64)
    opt_b64_i64_set_some(&blk, 63u64, -25i64)
    opt_b64_i64_set_some(&blk, 7u64, 999i64)
    opt_b64_i64_set_none(&blk, 7u64)
    if opt_b64_i64_count_some(&blk) != 2u64 => return 33
    if opt_b64_i64_sum_valid(&blk) != 75i64 => return 34
    if (opt_b64_i64_get(&blk, 0u64) ?? -1) != 100 => return 35
    if (opt_b64_i64_get(&blk, 7u64) ?? -1) != -1 => return 36
    if (opt_b64_i64_get(&blk, 63u64) ?? -1) != -25 => return 37
    for i in 0u64..64u64 {
        opt_b64_i64_set_some(&blk, i, i64(i + 1u64))
    }
    if opt_b64_i64_count_some(&blk) != 64u64 => return 38
    if opt_b64_i64_sum_valid(&blk) != 2080i64 => return 39

    return probe_sizes(ob1, obb1, ot1, oc1, occ1, ou8, ou16, ou32, oi64, of64, optr, &blk)
}
"""
    with tempfile.TemporaryDirectory(prefix="zc_opt_repr_") as tmp:
        d = pathlib.Path(tmp)
        zf = d / "opt_test.zc"
        cf = d / "opt_test.c"
        cf_chk = d / "opt_test_chk.c"
        zf.write_text(zc_src, encoding="utf-8")

        # Strict syntax check on std/opt_soa.zc itself
        _run([str(ROOT / "bin" / "zc"), "--check-only", "--strict-syntax", str(ROOT / "stdlib" / "std" / "opt_soa.zc")])
        _run([str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)])
        emitted = cf.read_text(encoding="utf-8")
        # Confirm niche typedefs and payload-first struct definitions are emitted
        assert "niche-packed Option" in emitted, "missing niche-packed Option typedef"
        assert re.search(r"int64_t val;\s+bool is_some;", emitted), "expected payload-first ?i64 struct"
        assert re.search(r"double val;\s+bool is_some;", emitted), "expected payload-first ?f64 struct"

        # Extract the exact emitted C types from probe_sizes signature for C11 _Static_assert checks
        m_sig = re.search(r"int64_t\s+zc_fn_probe_sizes\(([^)]*)\)", emitted)
        assert m_sig is not None, "could not find zc_fn_probe_sizes signature in emitted C"
        params = [p.strip() for p in m_sig.group(1).split(",") if p.strip()]
        ptypes = [re.sub(r"\s+[A-Za-z_][A-Za-z0-9_]*$", "", p).strip() for p in params]
        assert len(ptypes) == 12, f"expected 12 params in probe_sizes, got {len(ptypes)}: {ptypes}"
        t_ob, t_obb, t_ot, t_oc, t_occ, t_ou8, t_ou16, t_ou32, t_oi64, t_of64, t_optr, t_blk_ptr = ptypes
        t_blk = re.sub(r"\bZC_RESTRICT\b|\bconst\b|\brestrict\b", "", t_blk_ptr).replace("*", " ").strip().split()[0]

        c11_checks = f"""
#include <stddef.h>
#include <assert.h>
_Static_assert(sizeof({t_ob}) == 1, "sizeof(?bool) != 1");
_Static_assert(sizeof({t_obb}) == 1, "sizeof(??bool) != 1");
_Static_assert(sizeof({t_ot}) == 1, "sizeof(???bool) != 1");
_Static_assert(sizeof({t_oc}) == 1, "sizeof(?Color) != 1");
_Static_assert(sizeof({t_occ}) == 1, "sizeof(??Color) != 1");
_Static_assert(sizeof({t_ou8}) == 2, "sizeof(?u8) != 2");
_Static_assert(sizeof({t_ou16}) == 4, "sizeof(?u16) != 4");
_Static_assert(sizeof({t_ou32}) == 8, "sizeof(?u32) != 8");
_Static_assert(sizeof({t_oi64}) == 16, "sizeof(?i64) != 16");
_Static_assert(sizeof({t_of64}) == 16, "sizeof(?f64) != 16");
_Static_assert(sizeof({t_optr}) == 16, "sizeof(?*i64) != 16");
_Static_assert(sizeof({t_blk}) == 520, "sizeof(OptBlock64I64) != 520");
_Static_assert(offsetof({t_ou32}, val) == 0, "offsetof(?u32, val) != 0");
_Static_assert(offsetof({t_oi64}, val) == 0, "offsetof(?i64, val) != 0");
_Static_assert(offsetof({t_of64}, val) == 0, "offsetof(?f64, val) != 0");
_Static_assert(offsetof({t_optr}, val) == 0, "offsetof(?*i64, val) != 0");

static int zc_check_some_null_ptr(void) {{
    {t_optr} p = {{ .val = NULL, .is_some = true }};
    return zc_fn_is_some_ptr(p) == 1 ? 0 : 1;
}}
"""
        patched, n_sub = re.subn(
            r"(int\s+main\s*\([^)]*\)\s*\{)",
            c11_checks + r"\n\1\n    if (zc_check_some_null_ptr() != 0) return 99;",
            emitted,
            count=1,
        )
        assert n_sub == 1, "failed to inject Some(NULL) runtime check before main"
        cf_chk.write_text(patched, encoding="utf-8")

        for cc_name, extra in [
            ("gcc", ["-O3", "-Wall", "-Wextra", "-Werror"]),
            ("clang", ["-O3", "-Wall", "-Wextra", "-Werror"]),
            ("gcc", ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-Wall", "-Wextra", "-Werror"]),
        ]:
            if shutil.which(cc_name) is None:
                continue
            out_bin = d / f"opt_test_{cc_name}_{len(extra)}"
            _run([cc_name, "-std=c11", *extra, "-I", str(ROOT / "csrc"), str(cf_chk), "-pthread", "-lm", "-o", str(out_bin)])
            _run([str(out_bin)])
    print("PASS test_c11_sizeof_parity_and_runtime (GCC -Werror, Clang -Werror, GCC UBSan)")


if __name__ == "__main__":
    test_typesys_sizes_and_niches()
    test_c11_sizeof_parity_and_runtime()
    print("[ALL PASS] test_option_representation.py")
