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

fn check_ternary_shift_ub(v: u64, sh: u64) -> u64 {
    return (sh < 64u64) ? ((v >> sh) & 1u64) : 0u64
}

struct FlatRec {
    x: ?i64,
    flags: u32,
    tag: u16,
    ok: u8,
}

struct FlatPair {
    a: ?i64,
    b: ?i64,
}

struct FlatF64Rec {
    x: ?f64,
    id: u32,
    tag: u16,
    ok: u8,
}

pub struct PubRec {
    x: ?i64,
    flags: u32,
    tag: u16,
    ok: u8,
}

fn check_flattened_structs(
    _fr: &FlatRec,
    _fp: &FlatPair,
    _ff: &FlatF64Rec,
    _pr: &PubRec,
) -> i64 {
    r: FlatRec := FlatRec { x: Some(42i64), flags: 7u32, tag: 9u16, ok: 1u8 }
    if (r.x ?? -1i64) != 42i64 => return 201
    r.x = none
    if (r.x ?? -1i64) != -1i64 => return 202
    r.x = Some(-999i64)
    if (r.x ?? 0i64) != -999i64 => return 203
    if r.flags != 7u32 || r.tag != 9u16 || r.ok != 1u8 => return 204
    // Positional constructor
    r2 := FlatRec(Some(77i64), 3u32, 4u16, 2u8)
    if (r2.x ?? 0i64) != 77i64 || r2.flags != 3u32 => return 205
    // Slice indexing read & write on flattened struct
    arr: FlatRec[2] := [r, r2]
    sl: FlatRec[] := arr[0..2]
    if (sl[0].x ?? 0i64) != -999i64 || (sl[1].x ?? 0i64) != 77i64 => return 206
    sl[0].x = Some(555i64)
    if (sl[0].x ?? 0i64) != 555i64 => return 207
    // FlatPair (32 B -> 24 B)
    fp := FlatPair { a: Some(10i64), b: none }
    if (fp.a ?? 0i64) != 10i64 || (fp.b ?? -1i64) != -1i64 => return 208
    fp.b = Some(20i64)
    if (fp.a ?? 0i64) + (fp.b ?? 0i64) != 30i64 => return 209
    // FlatF64Rec (24 B -> 16 B) + NaN payload round-trip
    nb: u64 := 0x7FF800000000ABCDu64
    ff := FlatF64Rec { x: Some(f64_from_bits(nb)), id: 1u32, tag: 2u16, ok: 3u8 }
    ok_nan := switch ff.x {
        None => 0
        Some(v) => if f64_to_bits(v) == nb { 1 } else { 0 }
    }
    if ok_nan != 1 => return 210
    // PubRec stays unflattened
    pr := PubRec { x: Some(123i64), flags: 5u32, tag: 6u16, ok: 7u8 }
    if (pr.x ?? 0i64) != 123i64 || pr.flags != 5u32 => return 211
    return 0
}

fn check_combined_pillars(
    _prot: &OptProtectedI64,
    _chdr: &OptCompactHdr,
    _dhdr: &OptDeltaCompact64I64,
) -> i64 {
    // 0. Hardware popcount_u64 + safe guarded shift in TernaryExpr (sh == 64)
    if popcount_u64(0xF0F0F0F00F0F0F0Fu64) != 32u64 => return 100
    if check_ternary_shift_ub(1u64, 0u64) != 1u64 => return 100
    if check_ternary_shift_ub(1u64, 64u64) != 0u64 => return 100

    // 1. OptProtectedI64: O(1) 7-mask SECDED(73,65) + provenance site_id + linear catalytic borrow
    orig_val: i64 := -123456789012345i64
    p := opt_prot_i64_some(orig_val, 0xA5u8, 7u8, 0x12345678u32)
    // Reserved lock bit 7 must be masked out on construction
    if opt_prot_i64_is_borrowed(&p) => return 101
    (st0, r0) := opt_prot_i64_read(&p)
    if st0 != 0u8 || (r0 ?? 0i64) != orig_val => return 101

    // All 64 single-bit flips in `val`
    for b in 0u64..64u64 {
        pf := p
        pf.val = i64(u64(pf.val) ^ (1u64 << b))
        (stf, rf) := opt_prot_i64_read(&pf)
        if stf != 1u8 || (rf ?? 0i64) != orig_val => return 102
        (st2, r2) := opt_prot_i64_read(&pf)
        if st2 != 0u8 || (r2 ?? 0i64) != orig_val => return 103
    }
    // Single-bit flip in `is_some`
    ps := p
    ps.is_some = ps.is_some ^ 1u8
    (sts, rs) := opt_prot_i64_read(&ps)
    if sts != 1u8 || (rs ?? 0i64) != orig_val => return 104
    // All 8 single-bit flips in `ecc`
    for k in 0u8..8u8 {
        pe := p
        pe.ecc = pe.ecc ^ (1u8 << k)
        (ste, re) := opt_prot_i64_read(&pe)
        if ste != 1u8 || (re ?? 0i64) != orig_val => return 105
    }
    // EXHAUSTIVE: ALL 73*72/2 = 2,628 double-bit flips across (val, is_some, ecc) must return status == 2!
    for a in 0u64..73u64 {
        for b in (a + 1u64)..73u64 {
            pd := p
            if a < 64u64 {
                pd.val = i64(u64(pd.val) ^ (1u64 << a))
            } else if a == 64u64 {
                pd.is_some = pd.is_some ^ 1u8
            } else {
                pd.ecc = pd.ecc ^ (1u8 << u8(a -% 65u64))
            }
            if b < 64u64 {
                pd.val = i64(u64(pd.val) ^ (1u64 << b))
            } else if b == 64u64 {
                pd.is_some = pd.is_some ^ 1u8
            } else {
                pd.ecc = pd.ecc ^ (1u8 << u8(b -% 65u64))
            }
            (stdb, _) := opt_prot_i64_read(&pd)
            if stdb != 2u8 => return 106
        }
    }

    // `none` provenance site_id stored in `gen`
    pn := opt_prot_i64_none(1u8, 2u8, 4242u32)
    if (opt_prot_i64_gen(&pn) ?? 0u32) != 4242u32 => return 109
    (stn, rn) := opt_prot_i64_read(&pn)
    if stn != 0u8 || (rn ?? 999i64) != 999i64 => return 110
    pn.is_some = pn.is_some ^ 1u8
    (stnf, rnf) := opt_prot_i64_read(&pn)
    if stnf != 1u8 || (rnf ?? 999i64) != 999i64 => return 111

    // Linear-token catalytic borrow + runtime lock bit
    saved_gen := opt_prot_i64_gen(&p) ?? 0u32
    cat_err: i64 := 0
    tok := opt_prot_i64_cat_begin(&p, 0xDEADBEEFu32)
    if !opt_prot_i64_is_borrowed(&p) {
        cat_err = 112
    } else if (opt_prot_i64_gen(&p) ?? 0xFFFFFFFFu32) != 0xFFFFFFFFu32 {
        cat_err = 113
    }
    // Double-borrow is rejected cleanly (active == 0, gen untouched)
    tok2 := opt_prot_i64_cat_begin(&p, 0xCAFEBABEu32)
    if cat_err == 0 && tok2.active != 0u8 {
        cat_err = 114
    }
    opt_prot_i64_cat_end(&p, tok2)
    if cat_err == 0 && !opt_prot_i64_is_borrowed(&p) {
        cat_err = 115
    }
    (stc, rc) := opt_prot_i64_read(&p)
    if cat_err == 0 && (stc != 0u8 || (rc ?? 0i64) != orig_val) {
        cat_err = 116
    }
    opt_prot_i64_cat_end(&p, tok)
    if cat_err != 0 => return cat_err
    if opt_prot_i64_is_borrowed(&p) => return 117
    if (opt_prot_i64_gen(&p) ?? 0u32) != saved_gen => return 118

    // 2. Mutable OptCompactHdr: pack, O(1) overwrite, bounded insert, delete, cap guard, SECDED repair
    blk: OptBlock64I64 := uninit
    opt_b64_i64_init(&blk)
    opt_b64_i64_set_some(&blk, 0u64, 11i64)
    opt_b64_i64_set_some(&blk, 7u64, -22i64)
    opt_b64_i64_set_some(&blk, 31u64, 333i64)
    opt_b64_i64_set_some(&blk, 63u64, 4444i64)
    slab: i64[8] := [0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64]
    hdr: OptCompactHdr := uninit
    cnt := opt_compact_pack_i64(&blk, &hdr, slab, 2u32, 9u16, 3u8)
    if cnt != 4u64 => return 120
    if opt_compact_sum_i64(&hdr, slab) != 4766i64 => return 121
    // Overwrite existing lane 7 (-22 -> -10)
    if !opt_compact_set_i64(&hdr, slab, 6u64, 7u64, -10i64) => return 122
    // Insert new lane 15 (+500)
    if !opt_compact_set_i64(&hdr, slab, 6u64, 15u64, 500i64) => return 123
    // Insert new lane 2 (+100)
    if !opt_compact_set_i64(&hdr, slab, 6u64, 2u64, 100i64) => return 124
    // Capacity full (k == 6 == cap_slots): inserting lane 3 must fail
    if opt_compact_set_i64(&hdr, slab, 6u64, 3u64, 999i64) => return 125
    // Delete lane 31 (333)
    if !opt_compact_set_none_i64(&hdr, slab, 31u64) => return 126
    // Expected live: {0:11, 2:100, 7:-10, 15:500, 63:4444} => sum 5045
    if opt_compact_sum_i64(&hdr, slab) != 5045i64 => return 127
    if (opt_compact_get_i64(&hdr, slab, 2u64) ?? 0i64) != 100i64 => return 128
    if (opt_compact_get_i64(&hdr, slab, 31u64) ?? -1i64) != -1i64 => return 129
    // Single-bit bitmap flip repaired cleanly after mutations
    orig_valid := hdr.valid
    hdr.valid = hdr.valid ^ (1u64 << 15u64)
    if opt_compact_verify_repair_hdr(&hdr) != 1u8 => return 130
    if hdr.valid != orig_valid => return 131
    if opt_compact_sum_i64(&hdr, slab) != 5045i64 => return 132
    // Double-bit bitmap flip detected
    hdr.valid = hdr.valid ^ 0x3u64
    if opt_compact_verify_repair_hdr(&hdr) != 2u8 => return 133

    // 2b. OptDeltaCompact64I64 differential oracle parity vs OptBlock64I64 across >12 mutations + auto-flush
    d_slab: i64[16] := [0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64]
    oracle: OptBlock64I64 := uninit
    opt_b64_i64_init(&oracle)
    dc: OptDeltaCompact64I64 := uninit
    opt_delta64_init(&dc, 0u32, 3u16, 0u8)
    for k in 0u64..12u64 {
        lane := (k *% 5u64) % 64u64
        v := i64(k *% 10u64) -% 30i64
        opt_b64_i64_set_some(&oracle, lane, v)
        if !opt_delta64_set_some(&dc, d_slab, 16u64, lane, v) => return 140
    }
    // Tombstone one base lane (0) and one delta lane (55), overwrite base lane (10) and delta lane (50)
    opt_b64_i64_set_none(&oracle, 0u64)
    if !opt_delta64_set_none(&dc, 0u64) => return 141
    opt_b64_i64_set_none(&oracle, 55u64)
    if !opt_delta64_set_none(&dc, 55u64) => return 142
    opt_b64_i64_set_some(&oracle, 10u64, 777i64)
    if !opt_delta64_set_some(&dc, d_slab, 16u64, 10u64, 777i64) => return 143
    opt_b64_i64_set_some(&oracle, 50u64, -888i64)
    if !opt_delta64_set_some(&dc, d_slab, 16u64, 50u64, -888i64) => return 144
    // Check parity BEFORE flush
    if opt_delta64_count_some(&dc) != opt_b64_i64_count_some(&oracle) => return 145
    if opt_delta64_sum(&dc, d_slab) != opt_b64_i64_sum_valid(&oracle) => return 146
    for i in 0u64..64u64 {
        if (opt_delta64_get(&dc, d_slab, i) ?? -999999i64) != (opt_b64_i64_get(&oracle, i) ?? -999999i64) => return 147
    }
    // Check capacity enforcement without mutating
    if opt_delta64_set_some(&dc, d_slab, opt_delta64_count_some(&dc), 62u64, 123i64) => return 148
    // Flush and re-verify parity + SECDED bitmap cleanliness
    if !opt_delta64_flush(&dc, d_slab, 16u64) => return 149
    if opt_compact_verify_repair_hdr(&dc.hdr) != 0u8 => return 150
    if opt_delta64_sum(&dc, d_slab) != opt_b64_i64_sum_valid(&oracle) => return 151
    for i in 0u64..64u64 {
        if (opt_delta64_get(&dc, d_slab, i) ?? -999999i64) != (opt_b64_i64_get(&oracle, i) ?? -999999i64) => return 152
    }

    // 3. Mixed-radix 5 x ?bool per byte (all 243 valid codes + 13 leftover niches)
    for t4 in 0u64..3u64 {
        for t3 in 0u64..3u64 {
            for t2 in 0u64..3u64 {
                for t1 in 0u64..3u64 {
                    for t0 in 0u64..3u64 {
                        b0 := opt_trit_to_bool(u8(t0))
                        b1 := opt_trit_to_bool(u8(t1))
                        b2 := opt_trit_to_bool(u8(t2))
                        b3 := opt_trit_to_bool(u8(t3))
                        b4 := opt_trit_to_bool(u8(t4))
                        pk := opt_bool5_pack(b0, b1, b2, b3, b4)
                        if !opt_bool5_is_valid(pk) => return 160
                        if opt_bool_to_trit(opt_bool5_get(pk, 0u64)) != u8(t0) => return 161
                        if opt_bool_to_trit(opt_bool5_get(pk, 1u64)) != u8(t1) => return 162
                        if opt_bool_to_trit(opt_bool5_get(pk, 2u64)) != u8(t2) => return 163
                        if opt_bool_to_trit(opt_bool5_get(pk, 3u64)) != u8(t3) => return 164
                        if opt_bool_to_trit(opt_bool5_get(pk, 4u64)) != u8(t4) => return 165
                    }
                }
            }
        }
    }
    for n in 243u64..256u64 {
        if opt_bool5_is_valid(u8(n)) => return 166
        if opt_bool_to_trit(opt_bool5_get(u8(n), 0u64)) != 0u8 => return 167
    }
    buf3: u8[3] := [0u8, 0u8, 0u8]
    if !opt_bool5_bytes_set(buf3, 0u64, Some(false)) => return 168
    if !opt_bool5_bytes_set(buf3, 6u64, Some(true)) => return 169
    if !opt_bool5_bytes_set(buf3, 14u64, Some(false)) => return 170
    if opt_bool_to_trit(opt_bool5_bytes_get(buf3, 0u64)) != 1u8 => return 171
    if opt_bool_to_trit(opt_bool5_bytes_get(buf3, 5u64)) != 0u8 => return 172
    if opt_bool_to_trit(opt_bool5_bytes_get(buf3, 6u64)) != 2u8 => return 173
    if opt_bool_to_trit(opt_bool5_bytes_get(buf3, 14u64)) != 1u8 => return 174
    return 0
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
    _prot: &OptProtectedI64,
    _chdr: &OptCompactHdr,
    _dhdr: &OptDeltaCompact64I64,
    _fr: &FlatRec,
    _fp: &FlatPair,
    _ff: &FlatF64Rec,
    _pr: &PubRec,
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

    prot := opt_prot_i64_none(0u8, 0u8, 0u32)
    chdr := OptCompactHdr { valid: 0u64, base_off: 0u32, gen: 0u16, ecc_valid: 0u8, flags: 0u8 }
    dhdr: OptDeltaCompact64I64 := uninit
    opt_delta64_init(&dhdr, 0u32, 0u16, 0u8)
    crc := check_combined_pillars(&prot, &chdr, &dhdr)
    if crc != 0 => return crc

    fr := FlatRec { x: none, flags: 0u32, tag: 0u16, ok: 0u8 }
    fp := FlatPair { a: none, b: none }
    ff := FlatF64Rec { x: none, id: 0u32, tag: 0u16, ok: 0u8 }
    pr := PubRec { x: none, flags: 0u32, tag: 0u16, ok: 0u8 }
    frc := check_flattened_structs(&fr, &fp, &ff, &pr)
    if frc != 0 => return frc

    return probe_sizes(ob1, obb1, ot1, oc1, occ1, ou8, ou16, ou32, oi64, of64, optr, &blk, &prot, &chdr, &dhdr, &fr, &fp, &ff, &pr)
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
        # Confirm niche typedefs, payload-first structs, hardware popcount, and zero-loop SECDED
        assert "niche-packed Option" in emitted, "missing niche-packed Option typedef"
        assert re.search(r"int64_t val;\s+bool is_some;", emitted), "expected payload-first ?i64 struct"
        assert re.search(r"double val;\s+bool is_some;", emitted), "expected payload-first ?f64 struct"
        assert "zc_popcount_u64" in emitted and "__builtin_popcountll" in emitted, "missing hardware popcount_u64"
        for fn_nm in ("zc_fn_opt_secded73_encode", "zc_fn_opt_secded73_verify_repair"):
            m_fn = re.search(rf"static inline [^\n]*\b{fn_nm}\([^)]*\)\s*\{{(.*?)\n\}}", emitted, re.S)
            assert m_fn is not None, f"missing {fn_nm} in emitted C"
            assert "for (" not in m_fn.group(1), f"expected zero-loop O(1) {fn_nm}"

        # Extract the exact emitted C types from probe_sizes signature for C11 _Static_assert checks
        m_sig = re.search(r"int64_t\s+zc_fn_probe_sizes\(([^)]*)\)", emitted)
        assert m_sig is not None, "could not find zc_fn_probe_sizes signature in emitted C"
        params = [p.strip() for p in m_sig.group(1).split(",") if p.strip()]
        ptypes = [re.sub(r"\s+[A-Za-z_][A-Za-z0-9_]*$", "", p).strip() for p in params]
        assert len(ptypes) == 19, f"expected 19 params in probe_sizes, got {len(ptypes)}: {ptypes}"
        (
            t_ob, t_obb, t_ot, t_oc, t_occ, t_ou8, t_ou16, t_ou32, t_oi64, t_of64, t_optr,
            t_blk_ptr, t_prot_ptr, t_chdr_ptr, t_dhdr_ptr, t_fr_ptr, t_fp_ptr, t_ff_ptr, t_pr_ptr,
        ) = ptypes
        def _strip_ptr(p: str) -> str:
            return re.sub(r"\bZC_RESTRICT\b|\bconst\b|\brestrict\b", "", p).replace("*", " ").strip().split()[0]
        t_blk = _strip_ptr(t_blk_ptr)
        t_prot = _strip_ptr(t_prot_ptr)
        t_chdr = _strip_ptr(t_chdr_ptr)
        t_dhdr = _strip_ptr(t_dhdr_ptr)
        t_fr = _strip_ptr(t_fr_ptr)
        t_fp = _strip_ptr(t_fp_ptr)
        t_ff = _strip_ptr(t_ff_ptr)
        t_pr = _strip_ptr(t_pr_ptr)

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
_Static_assert(sizeof({t_prot}) == 16, "sizeof(OptProtectedI64) != 16");
_Static_assert(sizeof({t_chdr}) == 16, "sizeof(OptCompactHdr) != 16");
_Static_assert(sizeof({t_dhdr}) == 112, "sizeof(OptDeltaCompact64I64) != 112");
_Static_assert(sizeof({t_fr}) == 16, "sizeof(FlatRec) != 16 (expected Option flattening)");
_Static_assert(sizeof({t_fp}) == 24, "sizeof(FlatPair) != 24 (expected Option flattening)");
_Static_assert(sizeof({t_ff}) == 16, "sizeof(FlatF64Rec) != 16 (expected Option flattening)");
_Static_assert(sizeof({t_pr}) == 24, "sizeof(PubRec) != 24 (pub struct must NOT flatten)");
_Static_assert(offsetof({t_ou32}, val) == 0, "offsetof(?u32, val) != 0");
_Static_assert(offsetof({t_oi64}, val) == 0, "offsetof(?i64, val) != 0");
_Static_assert(offsetof({t_of64}, val) == 0, "offsetof(?f64, val) != 0");
_Static_assert(offsetof({t_optr}, val) == 0, "offsetof(?*i64, val) != 0");
_Static_assert(offsetof({t_prot}, val) == 0, "offsetof(OptProtectedI64, val) != 0");
_Static_assert(offsetof({t_chdr}, valid) == 0, "offsetof(OptCompactHdr, valid) != 0");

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


def test_linear_cat_token_negative() -> None:
    cases = [
        (
            "E3002",
            """import "std/opt_soa"
fn main() -> i64 {
    p := opt_prot_i64_some(42i64, 0u8, 0u8, 1u32)
    tok := opt_prot_i64_cat_begin(&p, 0x1234u32)
    return 0
}
""",
        ),
        (
            "E3001",
            """import "std/opt_soa"
fn main() -> i64 {
    p := opt_prot_i64_some(42i64, 0u8, 0u8, 1u32)
    tok := opt_prot_i64_cat_begin(&p, 0x1234u32)
    opt_prot_i64_cat_end(&p, tok)
    opt_prot_i64_cat_end(&p, tok)
    return 0
}
""",
        ),
    ]
    with tempfile.TemporaryDirectory(prefix="zc_opt_lin_") as tmp:
        d = pathlib.Path(tmp)
        for exp_code, src in cases:
            zf = d / f"bad_{exp_code}.zc"
            zf.write_text(src, encoding="utf-8")
            r = subprocess.run(
                [str(ROOT / "bin" / "zc"), "--check-only", str(zf)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
            )
            assert r.returncode != 0, f"expected {exp_code} rejection, got rc=0"
            assert exp_code in (r.stderr + r.stdout), f"expected {exp_code}, got:\n{r.stderr}\n{r.stdout}"
    print("PASS test_linear_cat_token_negative (E3002 silent drop, E3001 double-consume)")


if __name__ == "__main__":
    test_typesys_sizes_and_niches()
    test_c11_sizeof_parity_and_runtime()
    test_linear_cat_token_negative()
    print("[ALL PASS] test_option_representation.py")
