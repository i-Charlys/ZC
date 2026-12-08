#!/usr/bin/env python3
"""Head-to-head benchmark: ZcLang v3.5 (-O3, scalar + Slice<T> + BCE + native portable SIMD) vs hand-written C11 (-O3).

Benchmarks realistic zcrudp / zcvid dense-array kernels:
  Scalar tracks (8 variants vs hand-written scalar C11 -O3):
    1. Cauchy GF(2^8) u8 FEC XOR-scaled pass (1024-byte slices) — [u8; 1024] and VarArray<u8>
    2. rANS-style u8 byte histogram & table encode pass (4096-byte buffer) — [u8; 4096] and VarArray<u8>
    3. 8x8 i32 DCT-style transform — [i32; 64] and VarArray<i32>
    4. 16-record datagram pack & checksum (zero-copy write_u32_le) — [u8; 256] and VarArray<u8>
  Native SIMD tracks (6 variants vs scalar C11 -O3 AND hand-written NEON/SSE-AVX2 C11 -O3):
    5. Cauchy GF(2^8) 1024B nibble-LUT hardware SIMD (u8x16_tbl) — [u8; 1024] and VarArray<u8>
    6. f32x4_fma 1024-float Dot/DSP kernel — [f32; 1024] and VarArray<f32>
    7. i32x4 1024-element Vector MAC + hsum pass — [i32; 1024] and VarArray<i32>

Verifies bit-exact checksum parity across ZcLang v3, scalar C11, and hand-written SIMD C11.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Dict, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source, detect_c_compiler, link_libs_for_compiler  # noqa: E402


BENCH_HELPERS_C = r"""
#if !defined(_WIN32)
#  ifndef _POSIX_C_SOURCE
#    define _POSIX_C_SOURCE 200809L
#  endif
#endif
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static volatile uint64_t zc_bench_volatile_sink = 0u;

uint64_t zc_bench_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

void zc_bench_sink(uint64_t v) {
    zc_bench_volatile_sink ^= v;
}

void zc_bench_warmup(void) {
    uint64_t x = 0x9e3779b97f4a7c15ULL;
    for (uint64_t i = 0; i < 4000000ULL; ++i) {
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        x *= 0x2545F4914F6CDD1DULL;
    }
    zc_bench_volatile_sink ^= x;
}

void zc_bench_report(const char *name, uint64_t checksum, uint64_t elapsed_ns, uint64_t iters) {
    printf("BENCH %s checksum=%" PRIu64 " ns=%" PRIu64 " iters=%" PRIu64 "\n",
           name, checksum, elapsed_ns, iters);
}

uint32_t zc_bench_f32_bits(float x) {
    uint32_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

uint32_t zc_bench_obscure_u32(uint32_t x) {
    volatile uint32_t v = x;
    return v;
}
"""


ZCLANG_BENCH_SOURCE = r"""
extern "C" {
    fn zc_bench_now_ns() -> u64;
    fn zc_bench_sink(v: u64);
    fn zc_bench_warmup();
    fn zc_bench_report(name: cstr, checksum: u64, elapsed_ns: u64, iters: u64);
    fn zc_bench_f32_bits(x: f32) -> u32;
    fn zc_bench_obscure_u32(x: u32) -> u32;
}

// =========================================================================
// Kernel 1: Cauchy GF(2^8) u8 FEC XOR-scaled pass (1024-byte slices)
// =========================================================================

fn gf256_build_lut(mut lut: [u8; 256], coeff: u8) {
    for x in 0..256 {
        let mut a: u8 = x as u8;
        let mut b: u8 = coeff;
        let mut p: u8 = 0u8;
        for bit in 0..8 {
            if (b & 1u8) != 0u8 {
                p = p ^ a;
            };
            let hi: u8 = a & 0x80u8;
            a = a << 1;
            if hi != 0u8 {
                a = a ^ 0x1du8;
            };
            b = b >> 1;
        }
        lut[x] = p;
    }
}

fn cauchy_fec_fixed(mut dst: [u8; 1024], src: [u8; 1024], lut: [u8; 256]) {
    for i in 0..1024 {
        dst[i] = dst[i] ^ lut[src[i] as i64];
    }
}

fn cauchy_fec_va(shared mut dst: VarArray<u8>, shared src: VarArray<u8>, shared lut: VarArray<u8>, n: i64) {
    for i in 0..n {
        dst[i] = dst[i] ^ lut[src[i] as i64];
    }
}

fn cauchy_fec_slice(dst: MutSlice<u8>, src: Slice<u8>, lut: [u8; 256]) {
    let n: i64 = if dst.len() < src.len() { dst.len() } else { src.len() };
    for i in 0..n {
        dst[i] = dst[i] ^ lut[src[i]];
    }
}

// =========================================================================
// Kernel 8 (v3.5): Mask-indexed power-of-2 ring buffer (`arq_ring` pattern)
// =========================================================================

fn arq_ring_mask_fixed(mut ring: [u32; 256], seed: u32) -> u64 {
    let mut acc: u64 = 0u64;
    let mut idx: u32 = seed;
    for k in 0..512 {
        let v: u32 = ring[idx & 255u32];
        let nv: u32 = (v * 1664525u32) + 1013904223u32;
        ring[(idx + 7u32) & 255u32] = nv ^ (k as u32);
        acc = acc + (nv as u64);
        idx = idx + 13u32;
    }
    acc
}

// =========================================================================
// Kernel 9 (v3.5): Guard-dominated stream decode (`rans4way_dec` pattern)
// =========================================================================

fn guard_stream_dec_slice(encoded: Slice<u8>, lut: [u8; 256]) -> u64 {
    let mut pos: u32 = 0u32;
    let mut state: u32 = 0x10000u32;
    let mut acc: u64 = 0u64;
    while pos < (encoded.len() as u32) {
        let b: u8 = encoded[pos];
        let sym: u8 = lut[b];
        state = ((state << 3) ^ (state >> 5)) + (sym as u32) + 1u32;
        acc = acc + (state as u64);
        pos = pos + 1u32;
    }
    acc
}

// =========================================================================
// Kernel 2: rANS-style u8 byte histogram & table encode pass (4096 B)
// =========================================================================

fn rans_hist_encode_fixed(src: [u8; 4096], mut hist: [u32; 256], mut out: [u8; 4096]) -> u64 {
    for k in 0..256 {
        hist[k] = 0u32;
    }
    for i in 0..4096 {
        let b: i64 = src[i] as i64;
        hist[b] = hist[b] + 1u32;
    }
    let mut state: u32 = 0x10000u32;
    for i in 0..4096 {
        let s: i64 = src[i] as i64;
        let freq: u32 = hist[s] | 1u32;
        state = ((state / freq) << 8) + (state % freq) + (s as u32);
        if state >= 0x1000000u32 {
            out[i] = (state & 0xffu32) as u8;
            state = (state >> 8) | 0x10000u32;
        } else {
            out[i] = ((state ^ freq) & 0xffu32) as u8;
        };
    }
    let mut acc: u64 = state as u64;
    for i in 0..4096 {
        acc = acc + (out[i] as u64);
    }
    acc
}

fn rans_hist_encode_va(
    shared src: VarArray<u8>,
    shared mut hist: VarArray<u32>,
    shared mut out: VarArray<u8>,
    n: i64
) -> u64 {
    for k in 0..256 {
        hist[k] = 0u32;
    }
    for i in 0..n {
        let b: i64 = src[i] as i64;
        hist[b] = hist[b] + 1u32;
    }
    let mut state: u32 = 0x10000u32;
    for i in 0..n {
        let s: i64 = src[i] as i64;
        let freq: u32 = hist[s] | 1u32;
        state = ((state / freq) << 8) + (state % freq) + (s as u32);
        if state >= 0x1000000u32 {
            out[i] = (state & 0xffu32) as u8;
            state = (state >> 8) | 0x10000u32;
        } else {
            out[i] = ((state ^ freq) & 0xffu32) as u8;
        };
    }
    let mut acc: u64 = state as u64;
    for i in 0..n {
        acc = acc + (out[i] as u64);
    }
    acc
}

// =========================================================================
// Kernel 3: 8x8 i32 DCT-style separable transform ([i32; 64] & VarArray<i32>)
// =========================================================================

fn dct8_fixed(src: [i32; 64], mut tmp: [i32; 64], mut dst: [i32; 64]) -> u64 {
    // Row 1D butterfly pass
    for r in 0..8 {
        let base: i64 = r * 8;
        let x0: i32 = src[base + 0];
        let x1: i32 = src[base + 1];
        let x2: i32 = src[base + 2];
        let x3: i32 = src[base + 3];
        let x4: i32 = src[base + 4];
        let x5: i32 = src[base + 5];
        let x6: i32 = src[base + 6];
        let x7: i32 = src[base + 7];

        let s07: i32 = x0 + x7;
        let d07: i32 = x0 - x7;
        let s16: i32 = x1 + x6;
        let d16: i32 = x1 - x6;
        let s25: i32 = x2 + x5;
        let d25: i32 = x2 - x5;
        let s34: i32 = x3 + x4;
        let d34: i32 = x3 - x4;

        tmp[base + 0] = s07 + s16 + s25 + s34;
        tmp[base + 4] = s07 - s16 - s25 + s34;
        tmp[base + 2] = (s07 - s34) * 3 + (s16 - s25);
        tmp[base + 6] = (s07 - s34) - (s16 - s25) * 3;
        tmp[base + 1] = d07 * 5 + d16 * 3 + d25 * 2 + d34;
        tmp[base + 3] = d07 * 3 - d16 - d25 * 5 - d34 * 2;
        tmp[base + 5] = d07 * 2 - d16 * 5 + d25 + d34 * 3;
        tmp[base + 7] = d07 - d16 * 2 + d25 * 3 - d34 * 5;
    }
    // Column 1D butterfly pass
    for c in 0..8 {
        let y0: i32 = tmp[0 + c];
        let y1: i32 = tmp[8 + c];
        let y2: i32 = tmp[16 + c];
        let y3: i32 = tmp[24 + c];
        let y4: i32 = tmp[32 + c];
        let y5: i32 = tmp[40 + c];
        let y6: i32 = tmp[48 + c];
        let y7: i32 = tmp[56 + c];

        let s07: i32 = y0 + y7;
        let d07: i32 = y0 - y7;
        let s16: i32 = y1 + y6;
        let d16: i32 = y1 - y6;
        let s25: i32 = y2 + y5;
        let d25: i32 = y2 - y5;
        let s34: i32 = y3 + y4;
        let d34: i32 = y3 - y4;

        dst[0 + c]  = (s07 + s16 + s25 + s34) >> 3;
        dst[32 + c] = (s07 - s16 - s25 + s34) >> 3;
        dst[16 + c] = ((s07 - s34) * 3 + (s16 - s25)) >> 3;
        dst[48 + c] = ((s07 - s34) - (s16 - s25) * 3) >> 3;
        dst[8 + c]  = (d07 * 5 + d16 * 3 + d25 * 2 + d34) >> 3;
        dst[24 + c] = (d07 * 3 - d16 - d25 * 5 - d34 * 2) >> 3;
        dst[40 + c] = (d07 * 2 - d16 * 5 + d25 + d34 * 3) >> 3;
        dst[56 + c] = (d07 - d16 * 2 + d25 * 3 - d34 * 5) >> 3;
    }
    let mut sum: u64 = 0u64;
    for i in 0..64 {
        sum = sum + ((dst[i] as u32) as u64);
    }
    sum
}

fn dct8_va(shared src: VarArray<i32>, shared mut tmp: VarArray<i32>, shared mut dst: VarArray<i32>) -> u64 {
    for r in 0..8 {
        let base: i64 = r * 8;
        let x0: i32 = src[base + 0];
        let x1: i32 = src[base + 1];
        let x2: i32 = src[base + 2];
        let x3: i32 = src[base + 3];
        let x4: i32 = src[base + 4];
        let x5: i32 = src[base + 5];
        let x6: i32 = src[base + 6];
        let x7: i32 = src[base + 7];

        let s07: i32 = x0 + x7;
        let d07: i32 = x0 - x7;
        let s16: i32 = x1 + x6;
        let d16: i32 = x1 - x6;
        let s25: i32 = x2 + x5;
        let d25: i32 = x2 - x5;
        let s34: i32 = x3 + x4;
        let d34: i32 = x3 - x4;

        tmp[base + 0] = s07 + s16 + s25 + s34;
        tmp[base + 4] = s07 - s16 - s25 + s34;
        tmp[base + 2] = (s07 - s34) * 3 + (s16 - s25);
        tmp[base + 6] = (s07 - s34) - (s16 - s25) * 3;
        tmp[base + 1] = d07 * 5 + d16 * 3 + d25 * 2 + d34;
        tmp[base + 3] = d07 * 3 - d16 - d25 * 5 - d34 * 2;
        tmp[base + 5] = d07 * 2 - d16 * 5 + d25 + d34 * 3;
        tmp[base + 7] = d07 - d16 * 2 + d25 * 3 - d34 * 5;
    }
    for c in 0..8 {
        let y0: i32 = tmp[0 + c];
        let y1: i32 = tmp[8 + c];
        let y2: i32 = tmp[16 + c];
        let y3: i32 = tmp[24 + c];
        let y4: i32 = tmp[32 + c];
        let y5: i32 = tmp[40 + c];
        let y6: i32 = tmp[48 + c];
        let y7: i32 = tmp[56 + c];

        let s07: i32 = y0 + y7;
        let d07: i32 = y0 - y7;
        let s16: i32 = y1 + y6;
        let d16: i32 = y1 - y6;
        let s25: i32 = y2 + y5;
        let d25: i32 = y2 - y5;
        let s34: i32 = y3 + y4;
        let d34: i32 = y3 - y4;

        dst[0 + c]  = (s07 + s16 + s25 + s34) >> 3;
        dst[32 + c] = (s07 - s16 - s25 + s34) >> 3;
        dst[16 + c] = ((s07 - s34) * 3 + (s16 - s25)) >> 3;
        dst[48 + c] = ((s07 - s34) - (s16 - s25) * 3) >> 3;
        dst[8 + c]  = (d07 * 5 + d16 * 3 + d25 * 2 + d34) >> 3;
        dst[24 + c] = (d07 * 3 - d16 - d25 * 5 - d34 * 2) >> 3;
        dst[40 + c] = (d07 * 2 - d16 * 5 + d25 + d34 * 3) >> 3;
        dst[56 + c] = (d07 - d16 * 2 + d25 * 3 - d34 * 5) >> 3;
    }
    let mut sum: u64 = 0u64;
    for i in 0..64 {
        sum = sum + ((dst[i] as u32) as u64);
    }
    sum
}

// =========================================================================
// Kernel 4: 16-record datagram pack & checksum (16 * 16 B = 256 B) via write_u32_le
// =========================================================================

fn datagram_pack_fixed(mut buf: [u8; 256], seqs: [u32; 16], lens: [u32; 16], payloads: [u32; 16], flags: [u32; 16]) -> u64 {
    for r in 0..16 {
        let off: i64 = r * 16;
        write_u32_le(buf, off + 0, seqs[r]);
        write_u32_le(buf, off + 4, lens[r]);
        write_u32_le(buf, off + 8, payloads[r]);
        write_u32_le(buf, off + 12, flags[r]);
    }
    // FNV-1a-style 32-bit checksum over 256 bytes
    let mut h: u32 = 2166136261u32;
    for i in 0..256 {
        h = (h ^ (buf[i] as u32)) * 16777619u32;
    }
    h as u64
}

fn datagram_pack_va(
    shared mut buf: VarArray<u8>,
    shared seqs: VarArray<u32>,
    shared lens: VarArray<u32>,
    shared payloads: VarArray<u32>,
    shared flags: VarArray<u32>
) -> u64 {
    for r in 0..16 {
        let off: i64 = r * 16;
        write_u32_le(buf, off + 0, seqs[r]);
        write_u32_le(buf, off + 4, lens[r]);
        write_u32_le(buf, off + 8, payloads[r]);
        write_u32_le(buf, off + 12, flags[r]);
    }
    let mut h: u32 = 2166136261u32;
    for i in 0..256 {
        h = (h ^ (buf[i] as u32)) * 16777619u32;
    }
    h as u64
}

// =========================================================================
// Kernel 5 (SIMD): Cauchy GF(2^8) 1024B nibble-LUT via u8x16_tbl
// =========================================================================

fn gf256_build_nibble_luts(mut lo_lut: [u8; 16], mut hi_lut: [u8; 16], full_lut: [u8; 256]) {
    for k in 0..16 {
        lo_lut[k] = full_lut[k];
        hi_lut[k] = full_lut[k * 16];
    }
}

fn cauchy_fec_simd_fixed(mut dst: [u8; 1024], src: [u8; 1024], lo_arr: [u8; 16], hi_arr: [u8; 16]) {
    let lo_lut: u8x16 = u8x16_load(lo_arr, 0);
    let hi_lut: u8x16 = u8x16_load(hi_arr, 0);
    let mask0f: u8x16 = u8x16_splat(0x0fu8);
    for blk in 0..64 {
        let off: i64 = blk * 16;
        let s: u8x16 = u8x16_load(src, off);
        let d: u8x16 = u8x16_load(dst, off);
        let lo: u8x16 = u8x16_tbl(lo_lut, u8x16_and(s, mask0f));
        let hi: u8x16 = u8x16_tbl(hi_lut, u8x16_shr4(s));
        u8x16_store(dst, off, u8x16_xor(d, u8x16_xor(lo, hi)));
    }
}

fn cauchy_fec_simd_va(
    shared mut dst: VarArray<u8>,
    shared src: VarArray<u8>,
    shared lo_arr: VarArray<u8>,
    shared hi_arr: VarArray<u8>
) {
    let lo_lut: u8x16 = u8x16_load(lo_arr, 0);
    let hi_lut: u8x16 = u8x16_load(hi_arr, 0);
    let mask0f: u8x16 = u8x16_splat(0x0fu8);
    for blk in 0..64 {
        let off: i64 = blk * 16;
        let s: u8x16 = u8x16_load(src, off);
        let d: u8x16 = u8x16_load(dst, off);
        let lo: u8x16 = u8x16_tbl(lo_lut, u8x16_and(s, mask0f));
        let hi: u8x16 = u8x16_tbl(hi_lut, u8x16_shr4(s));
        u8x16_store(dst, off, u8x16_xor(d, u8x16_xor(lo, hi)));
    }
}

fn cauchy_fec_simd_slice(dst: MutSlice<u8>, src: Slice<u8>, lo_arr: Slice<u8>, hi_arr: Slice<u8>) {
    let lo_lut: u8x16 = u8x16_load(lo_arr, 0u32);
    let hi_lut: u8x16 = u8x16_load(hi_arr, 0u32);
    let mask0f: u8x16 = u8x16_splat(0x0fu8);
    for blk in 0..64 {
        let off: i64 = blk * 16;
        let s: u8x16 = u8x16_load(src, off);
        let d: u8x16 = u8x16_load(dst, off);
        let lo: u8x16 = u8x16_tbl(lo_lut, u8x16_and(s, mask0f));
        let hi: u8x16 = u8x16_tbl(hi_lut, u8x16_shr4(s));
        u8x16_store(dst, off, u8x16_xor(d, u8x16_xor(lo, hi)));
    }
}

// =========================================================================
// Kernel 6 (SIMD): f32x4_fma 1024-float Dot/DSP kernel
// =========================================================================

fn f32_dot_simd_fixed(a: [f32; 1024], b: [f32; 1024]) -> f32 {
    let mut acc0: f32x4 = f32x4_splat(0.0f32);
    let mut acc1: f32x4 = f32x4_splat(0.0f32);
    for blk in 0..128 {
        let off: i64 = blk * 8;
        acc0 = f32x4_fma(f32x4_load(a, off), f32x4_load(b, off), acc0);
        acc1 = f32x4_fma(f32x4_load(a, off + 4), f32x4_load(b, off + 4), acc1);
    }
    f32x4_hsum(f32x4_add(acc0, acc1))
}

fn f32_dot_simd_va(shared a: VarArray<f32>, shared b: VarArray<f32>) -> f32 {
    let mut acc0: f32x4 = f32x4_splat(0.0f32);
    let mut acc1: f32x4 = f32x4_splat(0.0f32);
    for blk in 0..128 {
        let off: i64 = blk * 8;
        acc0 = f32x4_fma(f32x4_load(a, off), f32x4_load(b, off), acc0);
        acc1 = f32x4_fma(f32x4_load(a, off + 4), f32x4_load(b, off + 4), acc1);
    }
    f32x4_hsum(f32x4_add(acc0, acc1))
}

// =========================================================================
// Kernel 7 (SIMD): i32x4 1024-element Vector MAC + hsum pass
// =========================================================================

fn i32_vec_simd_fixed(mut dst: [i32; 1024], a: [i32; 1024], b: [i32; 1024]) -> i32 {
    let mut acc: i32x4 = i32x4_splat(0i32);
    let bias: i32x4 = i32x4_splat(3i32);
    for blk in 0..256 {
        let off: i64 = blk * 4;
        let va: i32x4 = i32x4_load(a, off);
        let vb: i32x4 = i32x4_load(b, off);
        let vd: i32x4 = i32x4_load(dst, off);
        let nv: i32x4 = i32x4_sub(i32x4_add(vd, i32x4_mul(va, vb)), bias);
        i32x4_store(dst, off, nv);
        acc = i32x4_add(acc, nv);
    }
    i32x4_hsum(acc)
}

fn i32_vec_simd_va(shared mut dst: VarArray<i32>, shared a: VarArray<i32>, shared b: VarArray<i32>) -> i32 {
    let mut acc: i32x4 = i32x4_splat(0i32);
    let bias: i32x4 = i32x4_splat(3i32);
    for blk in 0..256 {
        let off: i64 = blk * 4;
        let va: i32x4 = i32x4_load(a, off);
        let vb: i32x4 = i32x4_load(b, off);
        let vd: i32x4 = i32x4_load(dst, off);
        let nv: i32x4 = i32x4_sub(i32x4_add(vd, i32x4_mul(va, vb)), bias);
        i32x4_store(dst, off, nv);
        acc = i32x4_add(acc, nv);
    }
    i32x4_hsum(acc)
}

fn bench_cauchy_simd_slice(lut_f: [u8; 256], k1_iters: i64) {
    let mut lo_sl: [u8; 16] = [0u8; 16];
    let mut hi_sl: [u8; 16] = [0u8; 16];
    gf256_build_nibble_luts(lo_sl, hi_sl, lut_f);
    let mut s5_dst_sl: [u8; 1024] = [0u8; 1024];
    let mut s5_src_sl: [u8; 1024] = [0u8; 1024];
    for i in 0..1024 {
        s5_dst_sl[i] = ((i * 7 + 13) & 255) as u8;
        s5_src_sl[i] = ((i * 31 + 5) & 255) as u8;
    }
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k1_iters {
        let pidx: i64 = it & 1023;
        s5_src_sl[pidx] = s5_src_sl[pidx] ^ 1u8;
        cauchy_fec_simd_slice(s5_dst_sl, s5_src_sl, lo_sl, hi_sl);
    }
    let t1: u64 = zc_bench_now_ns();
    let mut c5_sl: u64 = 0u64;
    for i in 0..1024 {
        c5_sl = c5_sl * 131u64 + (s5_dst_sl[i] as u64);
    }
    zc_bench_sink(c5_sl);
    zc_bench_report("cauchy_simd_slice", c5_sl, t1 - t0, k1_iters as u64);
}

fn bench_arq_ring_mask() {
    let mut ring_f: [u32; 256] = [0u32; 256];
    for i in 0..256 {
        ring_f[i] = ((i * 37 + 11) as u32) ^ 0x9e3779b9u32;
    }
    let k8_iters: i64 = 100000;
    let mut c8_f: u64 = 0u64;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k8_iters {
        c8_f = c8_f ^ arq_ring_mask_fixed(ring_f, it as u32);
    }
    let t1: u64 = zc_bench_now_ns();
    zc_bench_sink(c8_f);
    zc_bench_report("arq_ring_mask_fixed", c8_f, t1 - t0, k8_iters as u64);
}

fn bench_guard_stream_dec(lut_f: [u8; 256]) {
    let mut enc_buf: [u8; 2048] = [0u8; 2048];
    for i in 0..2048 {
        enc_buf[i] = ((i * 53 + 19) & 255) as u8;
    }
    let k9_iters: i64 = 50000;
    let mut c9_sl: u64 = 0u64;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k9_iters {
        let pidx: i64 = it & 2047;
        enc_buf[pidx] = enc_buf[pidx] ^ 1u8;
        c9_sl = c9_sl ^ guard_stream_dec_slice(enc_buf, lut_f);
    }
    let t1: u64 = zc_bench_now_ns();
    zc_bench_sink(c9_sl);
    zc_bench_report("guard_stream_dec_slice", c9_sl, t1 - t0, k9_iters as u64);
}

// =========================================================================
// Kernel 10 (v4 SIMD256): Cauchy GF(2^8) 1024B via u8x32_tbl (32B/iter)
// =========================================================================

fn cauchy_fec_simd256_slice(dst: MutSlice<u8>, src: Slice<u8>, lo_lut: [u8; 16], hi_lut: [u8; 16]) {
    let vlo: u8x16 = u8x16_load(lo_lut, 0);
    let vhi: u8x16 = u8x16_load(hi_lut, 0);
    let mask: u8x32 = u8x32_splat(0x0fu8);
    for blk in 0..32 {
        let off: i64 = blk * 32;
        let s: u8x32 = u8x32_load(src, off);
        let d: u8x32 = u8x32_load(dst, off);
        let p_lo: u8x32 = u8x32_tbl(vlo, u8x32_and(s, mask));
        let p_hi: u8x32 = u8x32_tbl(vhi, u8x32_shr4(s));
        u8x32_store(dst, off, u8x32_xor(d, u8x32_xor(p_lo, p_hi)));
    }
}

fn bench_cauchy_simd256(lut_f: [u8; 256], k1_iters: i64) {
    let mut lo_sl: [u8; 16] = [0u8; 16];
    let mut hi_sl: [u8; 16] = [0u8; 16];
    gf256_build_nibble_luts(lo_sl, hi_sl, lut_f);
    let mut dst256: [u8; 1024] = [0u8; 1024];
    let mut src256: [u8; 1024] = [0u8; 1024];
    for i in 0..1024 {
        dst256[i] = ((i * 7 + 13) & 255) as u8;
        src256[i] = ((i * 31 + 5) & 255) as u8;
    }
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k1_iters {
        let pidx: i64 = it & 1023;
        src256[pidx] = src256[pidx] ^ 1u8;
        cauchy_fec_simd256_slice(mut dst256[0..1024], src256[0..1024], lo_sl, hi_sl);
    }
    let t1: u64 = zc_bench_now_ns();
    let mut c10: u64 = 0u64;
    for i in 0..1024 {
        c10 = c10 * 131u64 + (dst256[i] as u64);
    }
    zc_bench_sink(c10);
    zc_bench_report("cauchy_simd256_slice", c10, t1 - t0, k1_iters as u64);
}

// =========================================================================
// Kernel 11 (v4 SIMD256): f32x8_fma 1024-float Dot/DSP kernel
// =========================================================================

fn f32_dot_simd256_fixed(a: [f32; 1024], b: [f32; 1024]) -> f32 {
    let mut acc0: f32x8 = f32x8_splat(0.0f32);
    let mut acc1: f32x8 = f32x8_splat(0.0f32);
    for blk in 0..64 {
        let off: i64 = blk * 16;
        acc0 = f32x8_fma(f32x8_load(a, off), f32x8_load(b, off), acc0);
        acc1 = f32x8_fma(f32x8_load(a, off + 8), f32x8_load(b, off + 8), acc1);
    }
    f32x8_hsum(f32x8_add(acc0, acc1))
}

fn bench_f32_dot_simd256() {
    let mut fa: [f32; 1024] = [0.0f32; 1024];
    let mut fb: [f32; 1024] = [0.0f32; 1024];
    for i in 0..1024 {
        fa[i] = (((i * 5 + 1) & 7) - 3) as f32;
        fb[i] = (((i * 3 + 2) & 7) - 4) as f32;
    }
    let k11_iters: i64 = 100000;
    let mut c11: i64 = 0;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k11_iters {
        let pidx: i64 = it & 1023;
        fa[pidx] = fa[pidx] + 1.0f32;
        c11 = c11 + (f32_dot_simd256_fixed(fa, fb) as i64);
        fa[pidx] = fa[pidx] - 1.0f32;
    }
    let t1: u64 = zc_bench_now_ns();
    zc_bench_sink(c11 as u64);
    zc_bench_report("f32_dot_simd256_fixed", c11 as u64, t1 - t0, k11_iters as u64);
}

// =========================================================================
// Kernel 12 (v4 Wire BE + Sub-Slice): Big-endian 16-frame pack/parse via buf[a..b]
// =========================================================================

fn wire_be_subslice_roundtrip(mut frame: [u8; 256], seed: u32) -> u64 {
    let mut acc: u64 = 0u64;
    for r in 0..16 {
        let off: i64 = r * 16;
        let dst_sub: MutSlice<u8> = mut frame[off..(off + 16)];
        let seq: u32 = seed + ((r as u32) * 19u32);
        let flags: u16 = ((seq ^ 0x5A5Au32) & 0xFFFFu32) as u16;
        let tag: u16 = ((r as u16) * 37u16) + 1u16;
        let ts: u64 = ((seq as u64) * 0x100000001u64) ^ 0x0123456789ABCDEFu64;
        write_u32_be(dst_sub, 0, seq);
        write_u16_be(dst_sub, 4, flags);
        write_u16_be(dst_sub, 6, tag);
        write_u64_be(dst_sub, 8, ts);
    }
    for r in 0..16 {
        let off: i64 = r * 16;
        let src_sub: Slice<u8> = frame[off..(off + 16)];
        let s: u32 = read_u32_be(src_sub, 0);
        let f: u16 = read_u16_be(src_sub, 4);
        let t: u16 = read_u16_be(src_sub, 6);
        let ts: u64 = read_u64_be(src_sub, 8);
        acc = acc + (s as u64) + ((f as u64) << 16) + (t as u64) + (ts & 0xFFFFFFFFu64);
    }
    acc
}

fn bench_wire_be_subslice() {
    let mut frame: [u8; 256] = [0u8; 256];
    let k12_iters: i64 = 100000;
    let mut c12: u64 = 0u64;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k12_iters {
        c12 = c12 ^ wire_be_subslice_roundtrip(frame, (it as u32) + 100u32);
    }
    let t1: u64 = zc_bench_now_ns();
    zc_bench_sink(c12);
    zc_bench_report("wire_be_subslice", c12, t1 - t0, k12_iters as u64);
}

// =========================================================================
// Kernel 13 (v4 BCE Affine + Monotonic Cursor): rANS-style 4-way encode
// =========================================================================

fn rans4_cursor_enc_slice(src: Slice<u8>, lut2d: [u8; 1024], out: MutSlice<u8>) -> u64 {
    let mut rev_len: i64 = 0;
    let mut state: u32 = 0x10000u32;
    for i in 0..src.len() {
        let sym: u8 = src[i];
        let lane: i64 = i & 3;
        let mapped: u8 = lut2d[lane * 256 + (sym as i64)];
        state = state + ((mapped as u32) << 16) + 0x10011u32;
        while state >= 0x1000000u32 {
            if rev_len < out.len() {
                out[rev_len] = (state & 0xFFu32) as u8;
                rev_len = rev_len + 1;
            };
            state = state >> 8;
        }
        state = state | 0x10000u32;
    }
    let mut acc: u64 = (state as u64) ^ ((rev_len as u64) << 32);
    let mut k: i64 = 0;
    while k < rev_len && k < out.len() {
        acc = acc * 31u64 + (out[k] as u64);
        k = k + 1;
    }
    acc
}

fn bench_rans4_cursor_enc(lut_f: [u8; 256]) {
    let mut lut2d: [u8; 1024] = [0u8; 1024];
    for lane in 0..4 {
        for s in 0..256 {
            lut2d[lane * 256 + s] = lut_f[s] ^ ((lane as u8) * 19u8);
        }
    }
    let mut src: [u8; 1024] = [0u8; 1024];
    let mut out: [u8; 2048] = [0u8; 2048];
    for i in 0..1024 {
        src[i] = ((i * 29 + 7) & 255) as u8;
    }
    let k13_iters: i64 = 50000;
    let mut c13: u64 = 0u64;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k13_iters {
        let pidx: i64 = it & 1023;
        src[pidx] = src[pidx] ^ 1u8;
        c13 = c13 ^ rans4_cursor_enc_slice(src[0..1024], lut2d, mut out[0..2048]);
    }
    let t1: u64 = zc_bench_now_ns();
    zc_bench_sink(c13);
    zc_bench_report("rans4_cursor_enc_slice", c13, t1 - t0, k13_iters as u64);
}

// =========================================================================
// Kernel 14 (v4.5): Monomorphized <const N: usize> + impl (mut self) + +=/^= + Result
// =========================================================================

struct V45XorHasher {
    state: u32,
    count: u32,
}

impl V45XorHasher {
    fn new(seed: u32) -> Self {
        Self { count: 0u32, state: seed }
    }

    fn fold_byte(mut self, b: u8) {
        self.state ^= b as u32;
        self.state *= 16777619u32;
        self.count += 1u32;
    }

    fn finalize(self) -> u32 {
        self.state ^ self.count
    }
}

fn v45_generic_xor_hash<const N: usize>(
    mut dst: [u8; N],
    src: [u8; N],
    seed: u32,
) -> Result<u32, i32> {
    let mut h = V45XorHasher::new(seed);
    for i in 0..N {
        dst[i] ^= src[i];
        h.fold_byte(dst[i]);
    }
    Ok(h.finalize())
}

fn bench_v45_generic_impl_result() {
    let mut dst = [0u8; 1024];
    let mut src = [0u8; 1024];
    for i in 0..1024 {
        dst[i] = ((i * 11 + 3) & 255) as u8;
        src[i] = ((i * 37 + 17) & 255) as u8;
    }
    let k14_iters = 50000;
    let mut c14 = 0u64;
    let t0 = zc_bench_now_ns();
    for it in 0..k14_iters {
        src[it & 1023] ^= 1u8;
        match v45_generic_xor_hash(dst, src, (it as u32) + 2166136261u32) {
            Ok(hv) => {
                c14 ^= hv as u64;
            }
            Err(_) => {
                break;
            }
        }
    }
    let t1 = zc_bench_now_ns();
    zc_bench_sink(c14);
    zc_bench_report("v45_generic_impl_result", c14, t1 - t0, k14_iters as u64);
}

// =========================================================================
// Kernel 15 (v4.5): Lock-Free parallel + chan<i64> vs C11 pthread_mutex/cond ring
// =========================================================================

fn v45_parallel_pipeline_once(seed: i64) -> i64 {
    let ch = chan<i64>(64);
    let (_, acc) = parallel(
        {
            for i in 0..65536 {
                let v = (i * 17 + seed) ^ (i >> 2);
                send(ch, v);
            }
            0
        },
        {
            let mut sum = 0;
            let mut got = 0;
            while got < 65536 {
                match recv(ch) {
                    Some(v) => {
                        sum = (sum ^ v) + (v & 255);
                        got += 1;
                    }
                    None => {
                        break;
                    }
                }
            }
            sum
        },
        seed,
    );
    acc
}

fn bench_v45_lockfree_parallel_chan() {
    let k15_rounds = 4;
    let mut c15 = 0u64;
    let t0 = zc_bench_now_ns();
    for r in 0..k15_rounds {
        c15 ^= (v45_parallel_pipeline_once(1000 + r) as u64);
    }
    let t1 = zc_bench_now_ns();
    zc_bench_sink(c15);
    zc_bench_report("v45_parallel_chan_lockfree", c15, t1 - t0, (k15_rounds * 65536) as u64);
}

// =========================================================================
// Kernel 16 (Brique 8): Conflict-Free Odd-Cache-Line SoA Body[4096] + Auto-SIMD FMA
// =========================================================================

soa struct BenchBody {
    x: f32
    y: f32
    z: f32
    vx: f32
    vy: f32
    vz: f32
}

fn step_bench_bodies_soa(mut bodies: BenchBody[4096], ax: f32, ay: f32, az: f32, dt: f32) {
    for i in 0..4096 {
        bodies[i].vx += ax * dt
        bodies[i].vy += ay * dt
        bodies[i].vz += az * dt
        bodies[i].x += bodies[i].vx * dt
        bodies[i].y += bodies[i].vy * dt
        bodies[i].z += bodies[i].vz * dt
    }
}

fn bench_brique8_soa_body4096() {
    let mut bodies: [BenchBody; 4096] = [BenchBody { x: 0.0f32, y: 0.0f32, z: 0.0f32, vx: 0.0f32, vy: 0.0f32, vz: 0.0f32 }; 4096];
    for i in 0..4096 {
        let fi: f32 = (i as f32) * 0.001f32;
        bodies[i].x = fi + 0.1f32;
        bodies[i].y = fi * 1.5f32 - 0.2f32;
        bodies[i].z = fi * 0.5f32 + 0.3f32;
        bodies[i].vx = 0.25f32 - fi * 0.1f32;
        bodies[i].vy = -0.125f32 + fi * 0.05f32;
        bodies[i].vz = 0.0625f32 + fi * 0.02f32;
    }
    let k16_iters: i64 = 8000;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k16_iters {
        let ax: f32 = if (it & 1) == 0 { 0.01f32 } else { -0.005f32 };
        step_bench_bodies_soa(bodies, ax, -0.003f32, 0.002f32, 0.016f32);
    }
    let t1: u64 = zc_bench_now_ns();
    let mut chk: u64 = 0u64;
    for i in 0..4096 {
        let bx: u64 = zc_bench_f32_bits(bodies[i].x) as u64;
        let by: u64 = zc_bench_f32_bits(bodies[i].y) as u64;
        let bz: u64 = zc_bench_f32_bits(bodies[i].z) as u64;
        let bvx: u64 = zc_bench_f32_bits(bodies[i].vx) as u64;
        let bvy: u64 = zc_bench_f32_bits(bodies[i].vy) as u64;
        let bvz: u64 = zc_bench_f32_bits(bodies[i].vz) as u64;
        chk = (chk * 1315423911u64) ^ (bx + (by << 1) + (bz << 2) + (bvx << 3) + (bvy << 4) + (bvz << 5));
    }
    zc_bench_sink(chk);
    zc_bench_report("b8_soa_body_4096", chk, t1 - t0, k16_iters as u64);
}

// =========================================================================
// Kernel 17 (Brique 11): Non-power-of-two u32 division x / 1200 (4096 elems)
// =========================================================================

fn bench_brique11_magic_div_1200() {
    let mut src: [u32; 4096] = [0u32; 4096];
    let mut dst: [u32; 4096] = [0u32; 4096];
    for i in 0..4096 {
        src[i] = ((i as u32) * 2654435761u32) ^ 0x5A5A1234u32;
    }
    let k17_iters: i64 = 12000;
    let mut chk: u64 = 0u64;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k17_iters {
        let d: u32 = zc_bench_obscure_u32(1200u32);
        src[it & 4095] = src[it & 4095] ^ 0x10001u32;
        magic_div_u32_buf(dst, src, d);
        chk = chk + (dst[it & 4095] as u64);
    }
    let t1: u64 = zc_bench_now_ns();
    for i in 0..4096 {
        chk = chk + (dst[i] as u64);
    }
    zc_bench_sink(chk);
    zc_bench_report("b11_magic_div_1200", chk, t1 - t0, k17_iters as u64);
}

// =========================================================================
// Kernel 18 (Brique 11): Non-power-of-two u32 modulo x % 1404 (33-bit add-shift)
// =========================================================================

fn bench_brique11_magic_mod_1404() {
    let mut src: [u32; 4096] = [0u32; 4096];
    let mut dst: [u32; 4096] = [0u32; 4096];
    for i in 0..4096 {
        src[i] = ((i as u32) * 2246822519u32) ^ 0xA5A55678u32;
    }
    let k18_iters: i64 = 12000;
    let mut chk: u64 = 0u64;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k18_iters {
        let d: u32 = zc_bench_obscure_u32(1404u32);
        src[it & 4095] = src[it & 4095] ^ 0x20003u32;
        magic_mod_u32_buf(dst, src, d);
        chk = chk + (dst[it & 4095] as u64);
    }
    let t1: u64 = zc_bench_now_ns();
    for i in 0..4096 {
        chk = chk + (dst[i] as u64);
    }
    zc_bench_sink(chk);
    zc_bench_report("b11_magic_mod_1404", chk, t1 - t0, k18_iters as u64);
}

// =========================================================================
// Kernel 19 (Brique 10): K_4 Multi-Bipolar Zero-Relocation (4 x 256 pushes + Slice sum)
// =========================================================================

fn sum_k4_slice(s: Slice<u64>) -> u64 {
    let mut acc: u64 = 0u64;
    for i in 0..s.len {
        acc = acc + s[i];
    }
    acc
}

fn k4_multi_bipolar_once(seed: u64) -> u64 {
    let mut a: VarArray<u64> = vararray<u64>(256);
    let mut b: VarArray<u64> = vararray<u64>(256);
    let mut c: VarArray<u64> = vararray<u64>(256);
    let mut d: VarArray<u64> = vararray<u64>(256);
    for i in 0..256 {
        let u: u64 = (i as u64) + seed;
        push(a, u * 3u64 + 1u64);
        push(b, u * 5u64 + 2u64);
        push(c, u * 7u64 + 3u64);
        push(d, u * 11u64 + 4u64);
    }
    // K_4 crossing death order: a dies first, then b, then c, then d
    let sa: u64 = sum_k4_slice(a[0..256]);
    let sb: u64 = sum_k4_slice(b[0..256]);
    let sc: u64 = sum_k4_slice(c[0..256]);
    let sd: u64 = sum_k4_slice(d[0..256]);
    sa + sb + sc + sd
}

fn bench_brique10_k4_multi_bipolar() {
    let k19_iters: i64 = 4000;
    let mut chk: u64 = 0u64;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k19_iters {
        chk = chk + k4_multi_bipolar_once(it as u64);
    }
    let t1: u64 = zc_bench_now_ns();
    zc_bench_sink(chk);
    zc_bench_report("b10_k4_multi_bipolar", chk, t1 - t0, k19_iters as u64);
}

fn main() -> i64 {
    zc_bench_warmup();
    // --- Kernel 1 setup ---
    let mut lut_f: [u8; 256] = [0u8; 256];
    gf256_build_lut(lut_f, 0x5bu8);

    let mut dst_f: [u8; 1024] = [0u8; 1024];
    let mut src_f: [u8; 1024] = [0u8; 1024];
    for i in 0..1024 {
        dst_f[i] = ((i * 7 + 13) & 255) as u8;
        src_f[i] = ((i * 31 + 5) & 255) as u8;
    }
    let mut dst_va: VarArray<u8> = vararray<u8>(1024);
    let mut src_va: VarArray<u8> = vararray<u8>(1024);
    let mut lut_va: VarArray<u8> = vararray<u8>(256);
    for i in 0..1024 {
        push(dst_va, dst_f[i]);
        push(src_va, src_f[i]);
    }
    for i in 0..256 {
        push(lut_va, lut_f[i]);
    }

    let k1_iters: i64 = 100001;
    let t0: u64 = zc_bench_now_ns();
    for it in 0..k1_iters {
        let pidx: i64 = it & 1023;
        src_f[pidx] = src_f[pidx] ^ 1u8;
        cauchy_fec_fixed(dst_f, src_f, lut_f);
    }
    let t1: u64 = zc_bench_now_ns();
    let mut c1_f: u64 = 0u64;
    for i in 0..1024 {
        c1_f = c1_f * 131u64 + (dst_f[i] as u64);
    }
    zc_bench_sink(c1_f);
    zc_bench_report("cauchy_fec_fixed", c1_f, t1 - t0, k1_iters as u64);

    let t2: u64 = zc_bench_now_ns();
    for it in 0..k1_iters {
        let pidx: i64 = it & 1023;
        src_va[pidx] = src_va[pidx] ^ 1u8;
        cauchy_fec_va(dst_va, src_va, lut_va, 1024);
    }
    let t3: u64 = zc_bench_now_ns();
    let mut c1_va: u64 = 0u64;
    for i in 0..1024 {
        c1_va = c1_va * 131u64 + (dst_va[i] as u64);
    }
    zc_bench_sink(c1_va);
    zc_bench_report("cauchy_fec_vararray", c1_va, t3 - t2, k1_iters as u64);

    let mut dst_sl: [u8; 1024] = [0u8; 1024];
    let mut src_sl: [u8; 1024] = [0u8; 1024];
    for i in 0..1024 {
        dst_sl[i] = ((i * 7 + 13) & 255) as u8;
        src_sl[i] = ((i * 31 + 5) & 255) as u8;
    }
    let t3a: u64 = zc_bench_now_ns();
    for it in 0..k1_iters {
        let pidx: i64 = it & 1023;
        src_sl[pidx] = src_sl[pidx] ^ 1u8;
        cauchy_fec_slice(dst_sl, src_sl, lut_f);
    }
    let t3b: u64 = zc_bench_now_ns();
    let mut c1_sl: u64 = 0u64;
    for i in 0..1024 {
        c1_sl = c1_sl * 131u64 + (dst_sl[i] as u64);
    }
    zc_bench_sink(c1_sl);
    zc_bench_report("cauchy_fec_slice", c1_sl, t3b - t3a, k1_iters as u64);

    // --- Kernel 2 setup ---
    let mut r_src_f: [u8; 4096] = [0u8; 4096];
    let mut r_out_f: [u8; 4096] = [0u8; 4096];
    let mut r_hist_f: [u32; 256] = [0u32; 256];
    for i in 0..4096 {
        r_src_f[i] = (((i * i + i * 17 + 3) >> 2) & 255) as u8;
    }
    let mut r_src_va: VarArray<u8> = vararray<u8>(4096);
    let mut r_out_va: VarArray<u8> = vararray<u8>(4096);
    let mut r_hist_va: VarArray<u32> = vararray<u32>(256);
    for i in 0..4096 {
        push(r_src_va, r_src_f[i]);
        push(r_out_va, 0u8);
    }
    for i in 0..256 {
        push(r_hist_va, 0u32);
    }

    let k2_iters: i64 = 5001;
    let mut c2_f: u64 = 0u64;
    let t4: u64 = zc_bench_now_ns();
    for it in 0..k2_iters {
        let pidx: i64 = it & 4095;
        r_src_f[pidx] = r_src_f[pidx] + 1u8;
        c2_f = c2_f ^ rans_hist_encode_fixed(r_src_f, r_hist_f, r_out_f);
    }
    let t5: u64 = zc_bench_now_ns();
    zc_bench_sink(c2_f);
    zc_bench_report("rans_hist_fixed", c2_f, t5 - t4, k2_iters as u64);

    let mut c2_va: u64 = 0u64;
    let t6: u64 = zc_bench_now_ns();
    for it in 0..k2_iters {
        let pidx: i64 = it & 4095;
        r_src_va[pidx] = r_src_va[pidx] + 1u8;
        c2_va = c2_va ^ rans_hist_encode_va(r_src_va, r_hist_va, r_out_va, 4096);
    }
    let t7: u64 = zc_bench_now_ns();
    zc_bench_sink(c2_va);
    zc_bench_report("rans_hist_vararray", c2_va, t7 - t6, k2_iters as u64);

    // --- Kernel 3 setup ---
    let mut d_src_f: [i32; 64] = [0i32; 64];
    let mut d_tmp_f: [i32; 64] = [0i32; 64];
    let mut d_dst_f: [i32; 64] = [0i32; 64];
    for i in 0..64 {
        d_src_f[i] = ((i * 29 + 11) % 256 - 128) as i32;
    }
    let mut d_src_va: VarArray<i32> = vararray<i32>(64);
    let mut d_tmp_va: VarArray<i32> = vararray<i32>(64);
    let mut d_dst_va: VarArray<i32> = vararray<i32>(64);
    for i in 0..64 {
        push(d_src_va, d_src_f[i]);
        push(d_tmp_va, 0i32);
        push(d_dst_va, 0i32);
    }

    let k3_iters: i64 = 200000;
    let mut c3_f: u64 = 0u64;
    let t8: u64 = zc_bench_now_ns();
    for it in 0..k3_iters {
        let pidx: i64 = it & 63;
        d_src_f[pidx] = d_src_f[pidx] ^ 1i32;
        c3_f = c3_f + dct8_fixed(d_src_f, d_tmp_f, d_dst_f);
    }
    let t9: u64 = zc_bench_now_ns();
    zc_bench_sink(c3_f);
    zc_bench_report("dct8_fixed", c3_f, t9 - t8, k3_iters as u64);

    let mut c3_va: u64 = 0u64;
    let t10: u64 = zc_bench_now_ns();
    for it in 0..k3_iters {
        let pidx: i64 = it & 63;
        d_src_va[pidx] = d_src_va[pidx] ^ 1i32;
        c3_va = c3_va + dct8_va(d_src_va, d_tmp_va, d_dst_va);
    }
    let t11: u64 = zc_bench_now_ns();
    zc_bench_sink(c3_va);
    zc_bench_report("dct8_vararray", c3_va, t11 - t10, k3_iters as u64);

    // --- Kernel 4 setup ---
    let mut dg_buf_f: [u8; 256] = [0u8; 256];
    let mut dg_seqs_f: [u32; 16] = [0u32; 16];
    let mut dg_lens_f: [u32; 16] = [0u32; 16];
    let mut dg_pays_f: [u32; 16] = [0u32; 16];
    let mut dg_flgs_f: [u32; 16] = [0u32; 16];
    for r in 0..16 {
        dg_seqs_f[r] = (1000 + r * 37) as u32;
        dg_lens_f[r] = (64 + r * 8) as u32;
        dg_pays_f[r] = (0x12345600 + r * 17) as u32;
        dg_flgs_f[r] = (r * 3 + 1) as u32;
    }
    let mut dg_buf_va: VarArray<u8> = vararray<u8>(256);
    let mut dg_seqs_va: VarArray<u32> = vararray<u32>(16);
    let mut dg_lens_va: VarArray<u32> = vararray<u32>(16);
    let mut dg_pays_va: VarArray<u32> = vararray<u32>(16);
    let mut dg_flgs_va: VarArray<u32> = vararray<u32>(16);
    for i in 0..256 {
        push(dg_buf_va, 0u8);
    }
    for r in 0..16 {
        push(dg_seqs_va, dg_seqs_f[r]);
        push(dg_lens_va, dg_lens_f[r]);
        push(dg_pays_va, dg_pays_f[r]);
        push(dg_flgs_va, dg_flgs_f[r]);
    }

    let k4_iters: i64 = 200000;
    let mut c4_f: u64 = 0u64;
    let t12: u64 = zc_bench_now_ns();
    for it in 0..k4_iters {
        let pidx: i64 = it & 15;
        dg_seqs_f[pidx] = dg_seqs_f[pidx] + 1u32;
        c4_f = c4_f + datagram_pack_fixed(dg_buf_f, dg_seqs_f, dg_lens_f, dg_pays_f, dg_flgs_f);
    }
    let t13: u64 = zc_bench_now_ns();
    zc_bench_sink(c4_f);
    zc_bench_report("datagram_pack_fixed", c4_f, t13 - t12, k4_iters as u64);

    let mut c4_va: u64 = 0u64;
    let t14: u64 = zc_bench_now_ns();
    for it in 0..k4_iters {
        let pidx: i64 = it & 15;
        dg_seqs_va[pidx] = dg_seqs_va[pidx] + 1u32;
        c4_va = c4_va + datagram_pack_va(dg_buf_va, dg_seqs_va, dg_lens_va, dg_pays_va, dg_flgs_va);
    }
    let t15: u64 = zc_bench_now_ns();
    zc_bench_sink(c4_va);
    zc_bench_report("datagram_pack_vararray", c4_va, t15 - t14, k4_iters as u64);

    // --- Kernel 5 (SIMD): Cauchy GF(2^8) 1024B nibble-LUT via u8x16_tbl ---
    let mut lo_f: [u8; 16] = [0u8; 16];
    let mut hi_f: [u8; 16] = [0u8; 16];
    gf256_build_nibble_luts(lo_f, hi_f, lut_f);
    let mut s5_dst_f: [u8; 1024] = [0u8; 1024];
    let mut s5_src_f: [u8; 1024] = [0u8; 1024];
    for i in 0..1024 {
        s5_dst_f[i] = ((i * 7 + 13) & 255) as u8;
        s5_src_f[i] = ((i * 31 + 5) & 255) as u8;
    }
    let mut s5_dst_va: VarArray<u8> = vararray<u8>(1024);
    let mut s5_src_va: VarArray<u8> = vararray<u8>(1024);
    let mut lo_va: VarArray<u8> = vararray<u8>(16);
    let mut hi_va: VarArray<u8> = vararray<u8>(16);
    for i in 0..1024 {
        push(s5_dst_va, s5_dst_f[i]);
        push(s5_src_va, s5_src_f[i]);
    }
    for i in 0..16 {
        push(lo_va, lo_f[i]);
        push(hi_va, hi_f[i]);
    }

    let t16: u64 = zc_bench_now_ns();
    for it in 0..k1_iters {
        let pidx: i64 = it & 1023;
        s5_src_f[pidx] = s5_src_f[pidx] ^ 1u8;
        cauchy_fec_simd_fixed(s5_dst_f, s5_src_f, lo_f, hi_f);
    }
    let t17: u64 = zc_bench_now_ns();
    let mut c5_f: u64 = 0u64;
    for i in 0..1024 {
        c5_f = c5_f * 131u64 + (s5_dst_f[i] as u64);
    }
    zc_bench_sink(c5_f);
    zc_bench_report("cauchy_simd_fixed", c5_f, t17 - t16, k1_iters as u64);

    let t18: u64 = zc_bench_now_ns();
    for it in 0..k1_iters {
        let pidx: i64 = it & 1023;
        s5_src_va[pidx] = s5_src_va[pidx] ^ 1u8;
        cauchy_fec_simd_va(s5_dst_va, s5_src_va, lo_va, hi_va);
    }
    let t19: u64 = zc_bench_now_ns();
    let mut c5_va: u64 = 0u64;
    for i in 0..1024 {
        c5_va = c5_va * 131u64 + (s5_dst_va[i] as u64);
    }
    zc_bench_sink(c5_va);
    zc_bench_report("cauchy_simd_vararray", c5_va, t19 - t18, k1_iters as u64);

    bench_cauchy_simd_slice(lut_f, k1_iters);

    // --- Kernel 6 (SIMD): f32x4_fma 1024-float Dot/DSP ---
    let mut fa_f: [f32; 1024] = [0.0f32; 1024];
    let mut fb_f: [f32; 1024] = [0.0f32; 1024];
    for i in 0..1024 {
        fa_f[i] = (((i * 5 + 1) & 7) - 3) as f32;
        fb_f[i] = (((i * 3 + 2) & 7) - 4) as f32;
    }
    let mut fa_va: VarArray<f32> = vararray<f32>(1024);
    let mut fb_va: VarArray<f32> = vararray<f32>(1024);
    for i in 0..1024 {
        push(fa_va, fa_f[i]);
        push(fb_va, fb_f[i]);
    }
    let k6_iters: i64 = 100000;
    let mut c6_f: i64 = 0;
    let t20: u64 = zc_bench_now_ns();
    for it in 0..k6_iters {
        let pidx: i64 = it & 1023;
        fa_f[pidx] = fa_f[pidx] + 1.0f32;
        c6_f = c6_f + (f32_dot_simd_fixed(fa_f, fb_f) as i64);
        fa_f[pidx] = fa_f[pidx] - 1.0f32;
    }
    let t21: u64 = zc_bench_now_ns();
    zc_bench_sink(c6_f as u64);
    zc_bench_report("f32_dot_simd_fixed", c6_f as u64, t21 - t20, k6_iters as u64);

    let mut c6_va: i64 = 0;
    let t22: u64 = zc_bench_now_ns();
    for it in 0..k6_iters {
        let pidx: i64 = it & 1023;
        fa_va[pidx] = fa_va[pidx] + 1.0f32;
        c6_va = c6_va + (f32_dot_simd_va(fa_va, fb_va) as i64);
        fa_va[pidx] = fa_va[pidx] - 1.0f32;
    }
    let t23: u64 = zc_bench_now_ns();
    zc_bench_sink(c6_va as u64);
    zc_bench_report("f32_dot_simd_vararray", c6_va as u64, t23 - t22, k6_iters as u64);

    // --- Kernel 7 (SIMD): i32x4 1024-element Vector MAC + hsum ---
    let mut iv_dst_f: [i32; 1024] = [0i32; 1024];
    let mut iv_a_f: [i32; 1024] = [0i32; 1024];
    let mut iv_b_f: [i32; 1024] = [0i32; 1024];
    for i in 0..1024 {
        iv_dst_f[i] = ((i * 7) % 101 - 50) as i32;
        iv_a_f[i] = ((i * 13 + 3) % 31 - 15) as i32;
        iv_b_f[i] = ((i * 17 + 5) % 29 - 14) as i32;
    }
    let mut iv_dst_va: VarArray<i32> = vararray<i32>(1024);
    let mut iv_a_va: VarArray<i32> = vararray<i32>(1024);
    let mut iv_b_va: VarArray<i32> = vararray<i32>(1024);
    for i in 0..1024 {
        push(iv_dst_va, iv_dst_f[i]);
        push(iv_a_va, iv_a_f[i]);
        push(iv_b_va, iv_b_f[i]);
    }
    let k7_iters: i64 = 100000;
    let mut c7_f: u64 = 0u64;
    let t24: u64 = zc_bench_now_ns();
    for it in 0..k7_iters {
        let pidx: i64 = it & 1023;
        iv_a_f[pidx] = iv_a_f[pidx] ^ 1i32;
        c7_f = c7_f + ((i32_vec_simd_fixed(iv_dst_f, iv_a_f, iv_b_f) as u32) as u64);
    }
    let t25: u64 = zc_bench_now_ns();
    zc_bench_sink(c7_f);
    zc_bench_report("i32_vec_simd_fixed", c7_f, t25 - t24, k7_iters as u64);

    let mut c7_va: u64 = 0u64;
    let t26: u64 = zc_bench_now_ns();
    for it in 0..k7_iters {
        let pidx: i64 = it & 1023;
        iv_a_va[pidx] = iv_a_va[pidx] ^ 1i32;
        c7_va = c7_va + ((i32_vec_simd_va(iv_dst_va, iv_a_va, iv_b_va) as u32) as u64);
    }
    let t27: u64 = zc_bench_now_ns();
    zc_bench_sink(c7_va);
    zc_bench_report("i32_vec_simd_vararray", c7_va, t27 - t26, k7_iters as u64);

    // --- Kernel 8 & 9 (v3.5) ---
    bench_arq_ring_mask();
    bench_guard_stream_dec(lut_f);

    // --- Kernels 10..13 (v4) ---
    bench_cauchy_simd256(lut_f, k1_iters);
    bench_f32_dot_simd256();
    bench_wire_be_subslice();
    bench_rans4_cursor_enc(lut_f);

    // --- Kernels 14..15 (v4.5) ---
    bench_v45_generic_impl_result();
    bench_v45_lockfree_parallel_chan();

    // --- Kernels 16..19 (ZC 2.0 Beyond-C Breakthroughs: Briques 8-11) ---
    bench_brique8_soa_body4096();
    bench_brique11_magic_div_1200();
    bench_brique11_magic_mod_1404();
    bench_brique10_k4_multi_bipolar();

    0
}
"""


C11_BENCH_SOURCE = r"""
#include <math.h>
#include <pthread.h>
#include <stdalign.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "zcvid_algebraic_layout.h"
#include "zcvid_magic_div_simd.h"

#if defined(__aarch64__) || defined(_M_ARM64)
#  include <arm_neon.h>
#  define BENCH_C11_NEON 1
#elif defined(__x86_64__) || defined(_M_X64) || defined(__SSE2__)
#  include <immintrin.h>
#  define BENCH_C11_SSE 1
#endif

extern uint64_t zc_bench_now_ns(void);
extern void zc_bench_sink(uint64_t v);
extern void zc_bench_warmup(void);
extern void zc_bench_report(const char *name, uint64_t checksum, uint64_t elapsed_ns, uint64_t iters);
extern uint32_t zc_bench_f32_bits(float x);

static void gf256_build_lut(uint8_t * restrict lut, uint8_t coeff) {
    for (int64_t x = 0; x < 256; ++x) {
        uint8_t a = (uint8_t)x;
        uint8_t b = coeff;
        uint8_t p = 0u;
        for (int64_t bit = 0; bit < 8; ++bit) {
            if ((b & 1u) != 0u) p ^= a;
            uint8_t hi = (uint8_t)(a & 0x80u);
            a = (uint8_t)(a << 1);
            if (hi != 0u) a ^= 0x1du;
            b = (uint8_t)(b >> 1);
        }
        lut[x] = p;
    }
}

static void cauchy_fec_c11(uint8_t * restrict dst, const uint8_t * restrict src, const uint8_t * restrict lut) {
    for (int64_t i = 0; i < 1024; ++i) {
        dst[i] ^= lut[src[i]];
    }
}

static uint64_t rans_hist_encode_c11(const uint8_t * restrict src, uint32_t * restrict hist, uint8_t * restrict out) {
    for (int64_t k = 0; k < 256; ++k) hist[k] = 0u;
    for (int64_t i = 0; i < 4096; ++i) hist[src[i]] += 1u;
    uint32_t state = 0x10000u;
    for (int64_t i = 0; i < 4096; ++i) {
        uint32_t s = (uint32_t)src[i];
        uint32_t freq = hist[s] | 1u;
        state = ((state / freq) << 8) + (state % freq) + s;
        if (state >= 0x1000000u) {
            out[i] = (uint8_t)(state & 0xffu);
            state = (state >> 8) | 0x10000u;
        } else {
            out[i] = (uint8_t)((state ^ freq) & 0xffu);
        }
    }
    uint64_t acc = (uint64_t)state;
    for (int64_t i = 0; i < 4096; ++i) acc += (uint64_t)out[i];
    return acc;
}

static uint64_t dct8_c11(const int32_t * restrict src, int32_t * restrict tmp, int32_t * restrict dst) {
    for (int64_t r = 0; r < 8; ++r) {
        int64_t base = r * 8;
        int32_t x0 = src[base + 0], x1 = src[base + 1], x2 = src[base + 2], x3 = src[base + 3];
        int32_t x4 = src[base + 4], x5 = src[base + 5], x6 = src[base + 6], x7 = src[base + 7];
        int32_t s07 = x0 + x7, d07 = x0 - x7;
        int32_t s16 = x1 + x6, d16 = x1 - x6;
        int32_t s25 = x2 + x5, d25 = x2 - x5;
        int32_t s34 = x3 + x4, d34 = x3 - x4;
        tmp[base + 0] = s07 + s16 + s25 + s34;
        tmp[base + 4] = s07 - s16 - s25 + s34;
        tmp[base + 2] = (s07 - s34) * 3 + (s16 - s25);
        tmp[base + 6] = (s07 - s34) - (s16 - s25) * 3;
        tmp[base + 1] = d07 * 5 + d16 * 3 + d25 * 2 + d34;
        tmp[base + 3] = d07 * 3 - d16 - d25 * 5 - d34 * 2;
        tmp[base + 5] = d07 * 2 - d16 * 5 + d25 + d34 * 3;
        tmp[base + 7] = d07 - d16 * 2 + d25 * 3 - d34 * 5;
    }
    for (int64_t c = 0; c < 8; ++c) {
        int32_t y0 = tmp[0 + c], y1 = tmp[8 + c], y2 = tmp[16 + c], y3 = tmp[24 + c];
        int32_t y4 = tmp[32 + c], y5 = tmp[40 + c], y6 = tmp[48 + c], y7 = tmp[56 + c];
        int32_t s07 = y0 + y7, d07 = y0 - y7;
        int32_t s16 = y1 + y6, d16 = y1 - y6;
        int32_t s25 = y2 + y5, d25 = y2 - y5;
        int32_t s34 = y3 + y4, d34 = y3 - y4;
        dst[0 + c]  = (s07 + s16 + s25 + s34) >> 3;
        dst[32 + c] = (s07 - s16 - s25 + s34) >> 3;
        dst[16 + c] = ((s07 - s34) * 3 + (s16 - s25)) >> 3;
        dst[48 + c] = ((s07 - s34) - (s16 - s25) * 3) >> 3;
        dst[8 + c]  = (d07 * 5 + d16 * 3 + d25 * 2 + d34) >> 3;
        dst[24 + c] = (d07 * 3 - d16 - d25 * 5 - d34 * 2) >> 3;
        dst[40 + c] = (d07 * 2 - d16 * 5 + d25 + d34 * 3) >> 3;
        dst[56 + c] = (d07 - d16 * 2 + d25 * 3 - d34 * 5) >> 3;
    }
    uint64_t sum = 0u;
    for (int64_t i = 0; i < 64; ++i) sum += (uint64_t)(uint32_t)dst[i];
    return sum;
}

static uint64_t datagram_pack_c11(
    uint8_t * restrict buf,
    const uint32_t * restrict seqs,
    const uint32_t * restrict lens,
    const uint32_t * restrict payloads,
    const uint32_t * restrict flags
) {
    for (int64_t r = 0; r < 16; ++r) {
        int64_t off = r * 16;
        uint32_t s = seqs[r], l = lens[r], p = payloads[r], f = flags[r];
        buf[off + 0]  = (uint8_t)(s & 0xffu);
        buf[off + 1]  = (uint8_t)((s >> 8) & 0xffu);
        buf[off + 2]  = (uint8_t)((s >> 16) & 0xffu);
        buf[off + 3]  = (uint8_t)((s >> 24) & 0xffu);
        buf[off + 4]  = (uint8_t)(l & 0xffu);
        buf[off + 5]  = (uint8_t)((l >> 8) & 0xffu);
        buf[off + 6]  = (uint8_t)((l >> 16) & 0xffu);
        buf[off + 7]  = (uint8_t)((l >> 24) & 0xffu);
        buf[off + 8]  = (uint8_t)(p & 0xffu);
        buf[off + 9]  = (uint8_t)((p >> 8) & 0xffu);
        buf[off + 10] = (uint8_t)((p >> 16) & 0xffu);
        buf[off + 11] = (uint8_t)((p >> 24) & 0xffu);
        buf[off + 12] = (uint8_t)(f & 0xffu);
        buf[off + 13] = (uint8_t)((f >> 8) & 0xffu);
        buf[off + 14] = (uint8_t)((f >> 16) & 0xffu);
        buf[off + 15] = (uint8_t)((f >> 24) & 0xffu);
    }
    uint32_t h = 2166136261u;
    for (int64_t i = 0; i < 256; ++i) {
        h = (h ^ (uint32_t)buf[i]) * 16777619u;
    }
    return (uint64_t)h;
}

static void cauchy_fec_simd_c11(
    uint8_t * restrict dst,
    const uint8_t * restrict src,
    const uint8_t * restrict lo_arr,
    const uint8_t * restrict hi_arr
) {
#if defined(BENCH_C11_NEON)
    uint8x16_t lo_lut = vld1q_u8(lo_arr);
    uint8x16_t hi_lut = vld1q_u8(hi_arr);
    uint8x16_t mask0f = vdupq_n_u8(0x0fu);
    for (int64_t blk = 0; blk < 64; ++blk) {
        int64_t off = blk * 16;
        uint8x16_t s = vld1q_u8(src + off);
        uint8x16_t d = vld1q_u8(dst + off);
        uint8x16_t lo = vqtbl1q_u8(lo_lut, vandq_u8(s, mask0f));
        uint8x16_t hi = vqtbl1q_u8(hi_lut, vshrq_n_u8(s, 4));
        vst1q_u8(dst + off, veorq_u8(d, veorq_u8(lo, hi)));
    }
#elif defined(BENCH_C11_SSE) && (defined(__SSSE3__) || defined(__AVX2__))
    __m128i lo_lut = _mm_loadu_si128((const __m128i *)lo_arr);
    __m128i hi_lut = _mm_loadu_si128((const __m128i *)hi_arr);
    __m128i mask0f = _mm_set1_epi8(0x0f);
    for (int64_t blk = 0; blk < 64; ++blk) {
        int64_t off = blk * 16;
        __m128i s = _mm_loadu_si128((const __m128i *)(src + off));
        __m128i d = _mm_loadu_si128((const __m128i *)(dst + off));
        __m128i lo = _mm_shuffle_epi8(lo_lut, _mm_and_si128(s, mask0f));
        __m128i hi = _mm_shuffle_epi8(hi_lut, _mm_and_si128(_mm_srli_epi16(s, 4), mask0f));
        _mm_storeu_si128((__m128i *)(dst + off), _mm_xor_si128(d, _mm_xor_si128(lo, hi)));
    }
#else
    for (int64_t i = 0; i < 1024; ++i) {
        uint8_t s = src[i];
        dst[i] ^= (uint8_t)(lo_arr[s & 0x0fu] ^ hi_arr[s >> 4u]);
    }
#endif
}

static float f32_dot_scalar_c11(const float * restrict a, const float * restrict b) {
    float acc = 0.0f;
    for (int64_t i = 0; i < 1024; ++i) {
        acc += a[i] * b[i];
    }
    return acc;
}

static float f32_dot_simd_c11(const float * restrict a, const float * restrict b) {
#if defined(BENCH_C11_NEON)
    float32x4_t acc0 = vdupq_n_f32(0.0f);
    float32x4_t acc1 = vdupq_n_f32(0.0f);
    for (int64_t blk = 0; blk < 128; ++blk) {
        int64_t off = blk * 8;
        acc0 = vfmaq_f32(acc0, vld1q_f32(a + off), vld1q_f32(b + off));
        acc1 = vfmaq_f32(acc1, vld1q_f32(a + off + 4), vld1q_f32(b + off + 4));
    }
    return vaddvq_f32(vaddq_f32(acc0, acc1));
#elif defined(BENCH_C11_SSE)
    __m128 acc0 = _mm_setzero_ps();
    __m128 acc1 = _mm_setzero_ps();
    for (int64_t blk = 0; blk < 128; ++blk) {
        int64_t off = blk * 8;
        __m128 a0 = _mm_loadu_ps(a + off), b0 = _mm_loadu_ps(b + off);
        __m128 a1 = _mm_loadu_ps(a + off + 4), b1 = _mm_loadu_ps(b + off + 4);
#  if defined(__FMA__)
        acc0 = _mm_fmadd_ps(a0, b0, acc0);
        acc1 = _mm_fmadd_ps(a1, b1, acc1);
#  else
        acc0 = _mm_add_ps(_mm_mul_ps(a0, b0), acc0);
        acc1 = _mm_add_ps(_mm_mul_ps(a1, b1), acc1);
#  endif
    }
    __m128 s = _mm_add_ps(acc0, acc1);
    __m128 s1 = _mm_add_ps(s, _mm_shuffle_ps(s, s, _MM_SHUFFLE(2, 3, 0, 1)));
    __m128 s2 = _mm_add_ps(s1, _mm_movehl_ps(s1, s1));
    return _mm_cvtss_f32(s2);
#else
    return f32_dot_scalar_c11(a, b);
#endif
}

static int32_t i32_vec_scalar_c11(int32_t * restrict dst, const int32_t * restrict a, const int32_t * restrict b) {
    uint32_t acc = 0u;
    for (int64_t i = 0; i < 1024; ++i) {
        uint32_t nv = (uint32_t)dst[i] + (uint32_t)a[i] * (uint32_t)b[i] - 3u;
        dst[i] = (int32_t)nv;
        acc += nv;
    }
    return (int32_t)acc;
}

static int32_t i32_vec_simd_c11(int32_t * restrict dst, const int32_t * restrict a, const int32_t * restrict b) {
#if defined(BENCH_C11_NEON)
    int32x4_t acc = vdupq_n_s32(0);
    int32x4_t bias = vdupq_n_s32(3);
    for (int64_t blk = 0; blk < 256; ++blk) {
        int64_t off = blk * 4;
        int32x4_t nv = vsubq_s32(vaddq_s32(vld1q_s32(dst + off), vmulq_s32(vld1q_s32(a + off), vld1q_s32(b + off))), bias);
        vst1q_s32(dst + off, nv);
        acc = vaddq_s32(acc, nv);
    }
    return vaddvq_s32(acc);
#else
    return i32_vec_scalar_c11(dst, a, b);
#endif
}

static uint64_t arq_ring_mask_c11(uint32_t * restrict ring, uint32_t seed) {
    uint64_t acc = 0u;
    uint32_t idx = seed;
    for (int64_t k = 0; k < 512; ++k) {
        uint32_t v = ring[idx & 255u];
        uint32_t nv = (v * 1664525u) + 1013904223u;
        ring[(idx + 7u) & 255u] = nv ^ (uint32_t)k;
        acc += (uint64_t)nv;
        idx += 13u;
    }
    return acc;
}

static uint64_t guard_stream_dec_c11(const uint8_t * restrict encoded, uint32_t len, const uint8_t * restrict lut) {
    uint32_t pos = 0u;
    uint32_t state = 0x10000u;
    uint64_t acc = 0u;
    while (pos < len) {
        uint8_t b = encoded[pos];
        uint8_t sym = lut[b];
        state = ((state << 3) ^ (state >> 5)) + (uint32_t)sym + 1u;
        acc += (uint64_t)state;
        pos += 1u;
    }
    return acc;
}

static uint16_t b_bswap16(uint16_t v) { return (uint16_t)((v >> 8u) | (v << 8u)); }
static uint32_t b_bswap32(uint32_t v) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_bswap32(v);
#else
    return ((v & 0xFFu) << 24u) | ((v & 0xFF00u) << 8u) | ((v & 0xFF0000u) >> 8u) | ((v & 0xFF000000u) >> 24u);
#endif
}
static uint64_t b_bswap64(uint64_t v) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_bswap64(v);
#else
    return ((v & 0xFFULL) << 56u) | ((v & 0xFF00ULL) << 40u) | ((v & 0xFF0000ULL) << 24u) |
           ((v & 0xFF000000ULL) << 8u) | ((v & 0xFF00000000ULL) >> 8u) | ((v & 0xFF0000000000ULL) >> 24u) |
           ((v & 0xFF000000000000ULL) >> 40u) | ((v & 0xFF00000000000000ULL) >> 56u);
#endif
}

static uint64_t wire_be_subslice_c11(uint8_t * restrict frame, uint32_t seed) {
    uint64_t acc = 0u;
    for (int64_t r = 0; r < 16; ++r) {
        uint8_t *dst = frame + r * 16;
        uint32_t seq = seed + (uint32_t)r * 19u;
        uint16_t flags = (uint16_t)((seq ^ 0x5A5Au) & 0xFFFFu);
        uint16_t tag = (uint16_t)((uint16_t)r * 37u + 1u);
        uint64_t ts = ((uint64_t)seq * 0x100000001ULL) ^ 0x0123456789ABCDEFULL;
        uint32_t s_be = b_bswap32(seq);
        uint16_t f_be = b_bswap16(flags);
        uint16_t t_be = b_bswap16(tag);
        uint64_t ts_be = b_bswap64(ts);
        memcpy(dst + 0, &s_be, 4u);
        memcpy(dst + 4, &f_be, 2u);
        memcpy(dst + 6, &t_be, 2u);
        memcpy(dst + 8, &ts_be, 8u);
    }
    for (int64_t r = 0; r < 16; ++r) {
        const uint8_t *src = frame + r * 16;
        uint32_t s_be = 0u; uint16_t f_be = 0u, t_be = 0u; uint64_t ts_be = 0u;
        memcpy(&s_be, src + 0, 4u);
        memcpy(&f_be, src + 4, 2u);
        memcpy(&t_be, src + 6, 2u);
        memcpy(&ts_be, src + 8, 8u);
        uint32_t s = b_bswap32(s_be);
        uint16_t f = b_bswap16(f_be);
        uint16_t t = b_bswap16(t_be);
        uint64_t ts = b_bswap64(ts_be);
        acc += (uint64_t)s + ((uint64_t)f << 16u) + (uint64_t)t + (ts & 0xFFFFFFFFULL);
    }
    return acc;
}

static uint64_t rans4_cursor_enc_c11(
    const uint8_t * restrict src, uint32_t src_len,
    const uint8_t * restrict lut2d,
    uint8_t * restrict out, uint32_t out_len
) {
    int64_t rev_len = 0;
    uint32_t state = 0x10000u;
    for (int64_t i = 0; i < (int64_t)src_len; ++i) {
        uint8_t sym = src[i];
        int64_t lane = i & 3;
        uint8_t mapped = lut2d[lane * 256 + (int64_t)sym];
        state = state + ((uint32_t)mapped << 16u) + 0x10011u;
        while (state >= 0x1000000u) {
            if (rev_len < (int64_t)out_len) {
                out[rev_len] = (uint8_t)(state & 0xFFu);
                rev_len += 1;
            }
            state = state >> 8u;
        }
        state = state | 0x10000u;
    }
    uint64_t acc = (uint64_t)state ^ ((uint64_t)rev_len << 32u);
    for (int64_t k = 0; k < rev_len && k < (int64_t)out_len; ++k) {
        acc = acc * 31u + (uint64_t)out[k];
    }
    return acc;
}

static uint32_t v45_generic_xor_hash_c11(uint8_t * restrict dst, const uint8_t * restrict src, uint32_t seed) {
    uint32_t state = seed;
    uint32_t count = 0u;
    for (int64_t i = 0; i < 1024; ++i) {
        dst[i] ^= src[i];
        state ^= (uint32_t)dst[i];
        state *= 16777619u;
        count += 1u;
    }
    return state ^ count;
}

typedef struct {
    int64_t buf[64];
    size_t head;
    size_t tail;
    size_t count;
    int64_t seed;
    pthread_mutex_t mu;
    pthread_cond_t not_full;
    pthread_cond_t not_empty;
} BenchMutexRing;

static void *v45_mutex_ring_producer(void *arg) {
    BenchMutexRing *r = (BenchMutexRing *)arg;
    int64_t seed = r->seed;
    for (int64_t i = 0; i < 65536; ++i) {
        int64_t v = (i * 17 + seed) ^ (i >> 2);
        pthread_mutex_lock(&r->mu);
        while (r->count == 64u) {
            pthread_cond_wait(&r->not_full, &r->mu);
        }
        r->buf[r->tail] = v;
        r->tail = (r->tail + 1u) & 63u;
        r->count += 1u;
        pthread_cond_signal(&r->not_empty);
        pthread_mutex_unlock(&r->mu);
    }
    return NULL;
}

static int64_t v45_mutex_ring_once_c11(int64_t seed) {
    BenchMutexRing ring;
    memset(&ring, 0, sizeof(ring));
    ring.seed = seed;
    pthread_mutex_init(&ring.mu, NULL);
    pthread_cond_init(&ring.not_full, NULL);
    pthread_cond_init(&ring.not_empty, NULL);
    pthread_t th;
    pthread_create(&th, NULL, v45_mutex_ring_producer, &ring);

    int64_t sum = 0;
    for (int64_t got = 0; got < 65536; ++got) {
        pthread_mutex_lock(&ring.mu);
        while (ring.count == 0u) {
            pthread_cond_wait(&ring.not_empty, &ring.mu);
        }
        int64_t v = ring.buf[ring.head];
        ring.head = (ring.head + 1u) & 63u;
        ring.count -= 1u;
        pthread_cond_signal(&ring.not_full);
        pthread_mutex_unlock(&ring.mu);
        sum = (sum ^ v) + (v & 255);
    }

    pthread_join(th, NULL);
    pthread_cond_destroy(&ring.not_empty);
    pthread_cond_destroy(&ring.not_full);
    pthread_mutex_destroy(&ring.mu);
    return sum;
}

int main(void) {
    zc_bench_warmup();
    static _Alignas(128) uint8_t lut[256];
    static _Alignas(128) uint8_t dst[1024];
    static _Alignas(128) uint8_t src[1024];
    gf256_build_lut(lut, 0x5bu);
    for (int64_t i = 0; i < 1024; ++i) {
        dst[i] = (uint8_t)((i * 7 + 13) & 255);
        src[i] = (uint8_t)((i * 31 + 5) & 255);
    }
    const uint64_t k1_iters = 100001u;
    uint64_t t0 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k1_iters; ++it) {
        src[it & 1023u] ^= 1u;
        cauchy_fec_c11(dst, src, lut);
    }
    uint64_t t1 = zc_bench_now_ns();
    uint64_t c1 = 0u;
    for (int64_t i = 0; i < 1024; ++i) c1 = c1 * 131u + (uint64_t)dst[i];
    zc_bench_sink(c1);
    zc_bench_report("cauchy_fec_c11", c1, t1 - t0, k1_iters);

    static _Alignas(128) uint8_t r_src[4096];
    static _Alignas(128) uint8_t r_out[4096];
    static _Alignas(128) uint32_t r_hist[256];
    for (int64_t i = 0; i < 4096; ++i) r_src[i] = (uint8_t)(((i * i + i * 17 + 3) >> 2) & 255);
    const uint64_t k2_iters = 5001u;
    uint64_t c2 = 0u;
    uint64_t t2 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k2_iters; ++it) {
        r_src[it & 4095u] = (uint8_t)(r_src[it & 4095u] + 1u);
        c2 ^= rans_hist_encode_c11(r_src, r_hist, r_out);
    }
    uint64_t t3 = zc_bench_now_ns();
    zc_bench_sink(c2);
    zc_bench_report("rans_hist_c11", c2, t3 - t2, k2_iters);

    static _Alignas(128) int32_t d_src[64];
    static _Alignas(128) int32_t d_tmp[64];
    static _Alignas(128) int32_t d_dst[64];
    for (int64_t i = 0; i < 64; ++i) d_src[i] = (int32_t)((i * 29 + 11) % 256 - 128);
    const uint64_t k3_iters = 200000u;
    uint64_t c3 = 0u;
    uint64_t t4 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k3_iters; ++it) {
        d_src[it & 63u] ^= 1;
        c3 += dct8_c11(d_src, d_tmp, d_dst);
    }
    uint64_t t5 = zc_bench_now_ns();
    zc_bench_sink(c3);
    zc_bench_report("dct8_c11", c3, t5 - t4, k3_iters);

    static _Alignas(128) uint8_t dg_buf[256];
    static _Alignas(128) uint32_t dg_seqs[16], dg_lens[16], dg_pays[16], dg_flgs[16];
    for (int64_t r = 0; r < 16; ++r) {
        dg_seqs[r] = (uint32_t)(1000 + r * 37);
        dg_lens[r] = (uint32_t)(64 + r * 8);
        dg_pays[r] = (uint32_t)(0x12345600 + r * 17);
        dg_flgs[r] = (uint32_t)(r * 3 + 1);
    }
    const uint64_t k4_iters = 200000u;
    uint64_t c4 = 0u;
    uint64_t t6 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k4_iters; ++it) {
        dg_seqs[it & 15u] += 1u;
        c4 += datagram_pack_c11(dg_buf, dg_seqs, dg_lens, dg_pays, dg_flgs);
    }
    uint64_t t7 = zc_bench_now_ns();
    zc_bench_sink(c4);
    zc_bench_report("datagram_pack_c11", c4, t7 - t6, k4_iters);

    /* Kernel 5 (SIMD): Cauchy GF(2^8) 1024B hand-written NEON/AVX2 C11 */
    static _Alignas(128) uint8_t lo_lut[16], hi_lut[16], s5_dst[1024], s5_src[1024];
    for (int64_t k = 0; k < 16; ++k) { lo_lut[k] = lut[k]; hi_lut[k] = lut[k * 16]; }
    for (int64_t i = 0; i < 1024; ++i) {
        s5_dst[i] = (uint8_t)((i * 7 + 13) & 255);
        s5_src[i] = (uint8_t)((i * 31 + 5) & 255);
    }
    uint64_t t8 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k1_iters; ++it) {
        s5_src[it & 1023u] ^= 1u;
        cauchy_fec_simd_c11(s5_dst, s5_src, lo_lut, hi_lut);
    }
    uint64_t t9 = zc_bench_now_ns();
    uint64_t c5 = 0u;
    for (int64_t i = 0; i < 1024; ++i) c5 = c5 * 131u + (uint64_t)s5_dst[i];
    zc_bench_sink(c5);
    zc_bench_report("cauchy_simd_c11", c5, t9 - t8, k1_iters);

    /* Kernel 6: f32 1024-float Dot/DSP (scalar C11 vs hand-written NEON/SSE C11) */
    static _Alignas(128) float fa[1024], fb[1024];
    for (int64_t i = 0; i < 1024; ++i) {
        fa[i] = (float)(((i * 5 + 1) & 7) - 3);
        fb[i] = (float)(((i * 3 + 2) & 7) - 4);
    }
    const uint64_t k6_iters = 100000u;
    int64_t c6_sc = 0;
    uint64_t t10 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k6_iters; ++it) {
        fa[it & 1023u] += 1.0f;
        c6_sc += (int64_t)f32_dot_scalar_c11(fa, fb);
        fa[it & 1023u] -= 1.0f;
    }
    uint64_t t11 = zc_bench_now_ns();
    zc_bench_sink((uint64_t)c6_sc);
    zc_bench_report("f32_dot_scalar_c11", (uint64_t)c6_sc, t11 - t10, k6_iters);

    int64_t c6_sm = 0;
    uint64_t t12 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k6_iters; ++it) {
        fa[it & 1023u] += 1.0f;
        c6_sm += (int64_t)f32_dot_simd_c11(fa, fb);
        fa[it & 1023u] -= 1.0f;
    }
    uint64_t t13 = zc_bench_now_ns();
    zc_bench_sink((uint64_t)c6_sm);
    zc_bench_report("f32_dot_simd_c11", (uint64_t)c6_sm, t13 - t12, k6_iters);

    /* Kernel 7: i32 1024-element Vector MAC (scalar C11 vs hand-written NEON/SSE C11) */
    static _Alignas(128) int32_t iv_dst1[1024], iv_dst2[1024], iv_a1[1024], iv_a2[1024], iv_b[1024];
    for (int64_t i = 0; i < 1024; ++i) {
        iv_dst1[i] = iv_dst2[i] = (int32_t)((i * 7) % 101 - 50);
        iv_a1[i] = iv_a2[i] = (int32_t)((i * 13 + 3) % 31 - 15);
        iv_b[i] = (int32_t)((i * 17 + 5) % 29 - 14);
    }
    const uint64_t k7_iters = 100000u;
    uint64_t c7_sc = 0u;
    uint64_t t14 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k7_iters; ++it) {
        iv_a1[it & 1023u] ^= 1;
        c7_sc += (uint64_t)(uint32_t)i32_vec_scalar_c11(iv_dst1, iv_a1, iv_b);
    }
    uint64_t t15 = zc_bench_now_ns();
    zc_bench_sink(c7_sc);
    zc_bench_report("i32_vec_scalar_c11", c7_sc, t15 - t14, k7_iters);

    uint64_t c7_sm = 0u;
    uint64_t t16 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k7_iters; ++it) {
        iv_a2[it & 1023u] ^= 1;
        c7_sm += (uint64_t)(uint32_t)i32_vec_simd_c11(iv_dst2, iv_a2, iv_b);
    }
    uint64_t t17 = zc_bench_now_ns();
    zc_bench_sink(c7_sm);
    zc_bench_report("i32_vec_simd_c11", c7_sm, t17 - t16, k7_iters);

    /* Kernel 8 (v3.5): Mask-indexed power-of-2 ring buffer */
    static _Alignas(128) uint32_t ring[256];
    for (int64_t i = 0; i < 256; ++i) {
        ring[i] = (uint32_t)(i * 37 + 11) ^ 0x9e3779b9u;
    }
    const uint64_t k8_iters = 100000u;
    uint64_t c8 = 0u;
    uint64_t t18 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k8_iters; ++it) {
        c8 ^= arq_ring_mask_c11(ring, (uint32_t)it);
    }
    uint64_t t19 = zc_bench_now_ns();
    zc_bench_sink(c8);
    zc_bench_report("arq_ring_mask_c11", c8, t19 - t18, k8_iters);

    /* Kernel 9 (v3.5): Guard-dominated stream decode */
    static _Alignas(128) uint8_t enc_buf[2048];
    for (int64_t i = 0; i < 2048; ++i) {
        enc_buf[i] = (uint8_t)((i * 53 + 19) & 255);
    }
    const uint64_t k9_iters = 50000u;
    uint64_t c9 = 0u;
    uint64_t t20 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k9_iters; ++it) {
        enc_buf[it & 2047u] ^= 1u;
        c9 ^= guard_stream_dec_c11(enc_buf, 2048u, lut);
    }
    uint64_t t21 = zc_bench_now_ns();
    zc_bench_sink(c9);
    zc_bench_report("guard_stream_dec_c11", c9, t21 - t20, k9_iters);

    /* Kernel 12 (v4): Wire BE + Sub-Slice */
    static _Alignas(128) uint8_t be_frame[256];
    const uint64_t k12_iters = 100000u;
    uint64_t c12 = 0u;
    uint64_t t22 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k12_iters; ++it) {
        c12 ^= wire_be_subslice_c11(be_frame, (uint32_t)it + 100u);
    }
    uint64_t t23 = zc_bench_now_ns();
    zc_bench_sink(c12);
    zc_bench_report("wire_be_subslice_c11", c12, t23 - t22, k12_iters);

    /* Kernel 13 (v4): rANS 4-way affine LUT + monotonic cursor */
    static _Alignas(128) uint8_t lut2d[1024];
    for (int64_t lane = 0; lane < 4; ++lane) {
        for (int64_t s = 0; s < 256; ++s) {
            lut2d[lane * 256 + s] = (uint8_t)(lut[s] ^ (uint8_t)(lane * 19));
        }
    }
    static _Alignas(128) uint8_t r4_src[1024];
    static _Alignas(128) uint8_t r4_out[2048];
    for (int64_t i = 0; i < 1024; ++i) r4_src[i] = (uint8_t)((i * 29 + 7) & 255);
    const uint64_t k13_iters = 50000u;
    uint64_t c13 = 0u;
    uint64_t t24 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k13_iters; ++it) {
        r4_src[it & 1023u] ^= 1u;
        c13 ^= rans4_cursor_enc_c11(r4_src, 1024u, lut2d, r4_out, 2048u);
    }
    uint64_t t25 = zc_bench_now_ns();
    zc_bench_sink(c13);
    zc_bench_report("rans4_cursor_enc_c11", c13, t25 - t24, k13_iters);

    /* Kernel 14 (v4.5): Monomorphized generic <const N> + impl + +=/^= + Result vs C11 */
    static _Alignas(128) uint8_t v45_dst[1024];
    static _Alignas(128) uint8_t v45_src[1024];
    for (int64_t i = 0; i < 1024; ++i) {
        v45_dst[i] = (uint8_t)((i * 11 + 3) & 255);
        v45_src[i] = (uint8_t)((i * 37 + 17) & 255);
    }
    const uint64_t k14_iters = 50000u;
    uint64_t c14 = 0u;
    uint64_t t26 = zc_bench_now_ns();
    for (uint64_t it = 0; it < k14_iters; ++it) {
        v45_src[it & 1023u] ^= 1u;
        c14 ^= (uint64_t)v45_generic_xor_hash_c11(v45_dst, v45_src, (uint32_t)it + 2166136261u);
    }
    uint64_t t27 = zc_bench_now_ns();
    zc_bench_sink(c14);
    zc_bench_report("v45_generic_impl_result_c11", c14, t27 - t26, k14_iters);

    /* Kernel 15 (v4.5): C11 pthread_mutex/cond bounded ring buffer baseline */
    const int64_t k15_rounds = 4;
    uint64_t c15 = 0u;
    uint64_t t28 = zc_bench_now_ns();
    for (int64_t r = 0; r < k15_rounds; ++r) {
        c15 ^= (uint64_t)v45_mutex_ring_once_c11(1000 + r);
    }
    uint64_t t29 = zc_bench_now_ns();
    zc_bench_sink(c15);
    zc_bench_report("v45_pthread_mutex_ring_c11", c15, t29 - t28, (uint64_t)(k15_rounds * 65536));

    /* Kernel 16 (Brique 8 baseline): Idiomatic C11 AoS struct Body[4096] */
    {
        typedef struct { float x, y, z, vx, vy, vz; } BenchAosBody;
        static BenchAosBody bodies[4096];
        for (int64_t i = 0; i < 4096; ++i) {
            float fi = (float)i * 0.001f;
            bodies[i].x = fi + 0.1f;
            bodies[i].y = fi * 1.5f - 0.2f;
            bodies[i].z = fi * 0.5f + 0.3f;
            bodies[i].vx = 0.25f - fi * 0.1f;
            bodies[i].vy = -0.125f + fi * 0.05f;
            bodies[i].vz = 0.0625f + fi * 0.02f;
        }
        const int64_t k16_iters = 8000;
        uint64_t t30 = zc_bench_now_ns();
        for (int64_t it = 0; it < k16_iters; ++it) {
            float ax = ((it & 1) == 0) ? 0.01f : -0.005f;
            const float ay = -0.003f, az = 0.002f, dt = 0.016f;
            for (int64_t i = 0; i < 4096; ++i) {
                bodies[i].vx = fmaf(ax, dt, bodies[i].vx);
                bodies[i].vy = fmaf(ay, dt, bodies[i].vy);
                bodies[i].vz = fmaf(az, dt, bodies[i].vz);
                bodies[i].x  = fmaf(bodies[i].vx, dt, bodies[i].x);
                bodies[i].y  = fmaf(bodies[i].vy, dt, bodies[i].y);
                bodies[i].z  = fmaf(bodies[i].vz, dt, bodies[i].z);
            }
        }
        uint64_t t31 = zc_bench_now_ns();
        uint64_t chk = 0u;
        for (int64_t i = 0; i < 4096; ++i) {
            uint64_t bx = (uint64_t)zc_bench_f32_bits(bodies[i].x);
            uint64_t by = (uint64_t)zc_bench_f32_bits(bodies[i].y);
            uint64_t bz = (uint64_t)zc_bench_f32_bits(bodies[i].z);
            uint64_t bvx = (uint64_t)zc_bench_f32_bits(bodies[i].vx);
            uint64_t bvy = (uint64_t)zc_bench_f32_bits(bodies[i].vy);
            uint64_t bvz = (uint64_t)zc_bench_f32_bits(bodies[i].vz);
            chk = (chk * 1315423911ULL) ^ (bx + (by << 1) + (bz << 2) + (bvx << 3) + (bvy << 4) + (bvz << 5));
        }
        zc_bench_sink(chk);
        zc_bench_report("b8_aos_body_4096_c11", chk, t31 - t30, (uint64_t)k16_iters);
    }

    /* Kernel 16b (Brique 8 hand-tuned C11 baseline): Conflict-Free SoA NEON/AVX2 from zcvid_algebraic_layout.h */
    {
        static ZcSoaParticles4096 cf_bodies;
        for (int64_t i = 0; i < 4096; ++i) {
            float fi = (float)i * 0.001f;
            cf_bodies.x[i]  = fi + 0.1f;
            cf_bodies.y[i]  = fi * 1.5f - 0.2f;
            cf_bodies.z[i]  = fi * 0.5f + 0.3f;
            cf_bodies.vx[i] = 0.25f - fi * 0.1f;
            cf_bodies.vy[i] = -0.125f + fi * 0.05f;
            cf_bodies.vz[i] = 0.0625f + fi * 0.02f;
        }
        const int64_t k16_iters = 8000;
        uint64_t t30b = zc_bench_now_ns();
        for (int64_t it = 0; it < k16_iters; ++it) {
            float ax = ((it & 1) == 0) ? 0.01f : -0.005f;
            (void)zc_particles_step_cf_soa(&cf_bodies, 4096u, ax, -0.003f, 0.002f, 0.016f);
        }
        uint64_t t31b = zc_bench_now_ns();
        uint64_t chk = 0u;
        for (int64_t i = 0; i < 4096; ++i) {
            uint64_t bx  = (uint64_t)zc_bench_f32_bits(cf_bodies.x[i]);
            uint64_t by  = (uint64_t)zc_bench_f32_bits(cf_bodies.y[i]);
            uint64_t bz  = (uint64_t)zc_bench_f32_bits(cf_bodies.z[i]);
            uint64_t bvx = (uint64_t)zc_bench_f32_bits(cf_bodies.vx[i]);
            uint64_t bvy = (uint64_t)zc_bench_f32_bits(cf_bodies.vy[i]);
            uint64_t bvz = (uint64_t)zc_bench_f32_bits(cf_bodies.vz[i]);
            chk = (chk * 1315423911ULL) ^ (bx + (by << 1) + (bz << 2) + (bvx << 3) + (bvy << 4) + (bvz << 5));
        }
        zc_bench_sink(chk);
        zc_bench_report("b8_cf_soa_simd_c11", chk, t31b - t30b, (uint64_t)k16_iters);
    }

    /* Kernel 17 (Brique 11 baseline): Runtime-invariant u32 division out[i] = in[i] / d (d = 1200) */
    {
        static uint32_t src[4096], dst[4096];
        for (int64_t i = 0; i < 4096; ++i) {
            src[i] = ((uint32_t)i * 2654435761u) ^ 0x5A5A1234u;
        }
        volatile uint32_t vd = 1200u;
        const int64_t k17_iters = 12000;
        uint64_t chk = 0u;
        uint64_t t32 = zc_bench_now_ns();
        for (int64_t it = 0; it < k17_iters; ++it) {
            uint32_t d = vd;
            src[it & 4095] ^= 0x10001u;
            for (int64_t i = 0; i < 4096; ++i) {
                dst[i] = src[i] / d;
            }
            chk += (uint64_t)dst[it & 4095];
        }
        uint64_t t33 = zc_bench_now_ns();
        for (int64_t i = 0; i < 4096; ++i) chk += (uint64_t)dst[i];
        zc_bench_sink(chk);
        zc_bench_report("b11_hw_div_1200_c11", chk, t33 - t32, (uint64_t)k17_iters);
    }

    /* Kernel 17b (Brique 11 hand-tuned C11 baseline): Granlund-Montgomery SIMD from zcvid_magic_div_simd.h */
    {
        static _Alignas(128) uint32_t src[4096], dst[4096];
        for (int64_t i = 0; i < 4096; ++i) {
            src[i] = ((uint32_t)i * 2654435761u) ^ 0x5A5A1234u;
        }
        volatile uint32_t vd = 1200u;
        const int64_t k17_iters = 12000;
        uint64_t chk = 0u;
        uint64_t t32b = zc_bench_now_ns();
        for (int64_t it = 0; it < k17_iters; ++it) {
            uint32_t d = vd;
            src[it & 4095] ^= 0x10001u;
            ZcMagicU32 m = zc_magic_u32_init(d);
            zc_magic_u32_div_buf(src, dst, 4096u, m);
            chk += (uint64_t)dst[it & 4095];
        }
        uint64_t t33b = zc_bench_now_ns();
        for (int64_t i = 0; i < 4096; ++i) chk += (uint64_t)dst[i];
        zc_bench_sink(chk);
        zc_bench_report("b11_magic_div_1200_simd_c11", chk, t33b - t32b, (uint64_t)k17_iters);
    }

    /* Kernel 18 (Brique 11 baseline): Runtime-invariant u32 modulo out[i] = in[i] % d (d = 1404) */
    {
        static uint32_t src[4096], dst[4096];
        for (int64_t i = 0; i < 4096; ++i) {
            src[i] = ((uint32_t)i * 2246822519u) ^ 0xA5A55678u;
        }
        volatile uint32_t vd = 1404u;
        const int64_t k18_iters = 12000;
        uint64_t chk = 0u;
        uint64_t t34 = zc_bench_now_ns();
        for (int64_t it = 0; it < k18_iters; ++it) {
            uint32_t d = vd;
            src[it & 4095] ^= 0x20003u;
            for (int64_t i = 0; i < 4096; ++i) {
                dst[i] = src[i] % d;
            }
            chk += (uint64_t)dst[it & 4095];
        }
        uint64_t t35 = zc_bench_now_ns();
        for (int64_t i = 0; i < 4096; ++i) chk += (uint64_t)dst[i];
        zc_bench_sink(chk);
        zc_bench_report("b11_hw_mod_1404_c11", chk, t35 - t34, (uint64_t)k18_iters);
    }

    /* Kernel 18b (Brique 11 hand-tuned C11 baseline): Granlund-Montgomery 33-bit add-shift SIMD */
    {
        static _Alignas(128) uint32_t src[4096], dst[4096];
        for (int64_t i = 0; i < 4096; ++i) {
            src[i] = ((uint32_t)i * 2246822519u) ^ 0xA5A55678u;
        }
        volatile uint32_t vd = 1404u;
        const int64_t k18_iters = 12000;
        uint64_t chk = 0u;
        uint64_t t34b = zc_bench_now_ns();
        for (int64_t it = 0; it < k18_iters; ++it) {
            uint32_t d = vd;
            src[it & 4095] ^= 0x20003u;
            ZcMagicU32 m = zc_magic_u32_init(d);
            zc_magic_u32_mod_buf(src, dst, 4096u, m);
            chk += (uint64_t)dst[it & 4095];
        }
        uint64_t t35b = zc_bench_now_ns();
        for (int64_t i = 0; i < 4096; ++i) chk += (uint64_t)dst[i];
        zc_bench_sink(chk);
        zc_bench_report("b11_magic_mod_1404_simd_c11", chk, t35b - t34b, (uint64_t)k18_iters);
    }

    /* Kernel 19 (Brique 10 baseline): K_4 dynamic arrays with malloc/realloc/free */
    {
        const int64_t k19_iters = 4000;
        uint64_t chk = 0u;
        uint64_t t36 = zc_bench_now_ns();
        for (int64_t it = 0; it < k19_iters; ++it) {
            uint64_t *arrs[4];
            size_t lens[4] = {0, 0, 0, 0};
            size_t caps[4] = {8, 8, 8, 8};
            for (int k = 0; k < 4; ++k) {
                arrs[k] = (uint64_t *)malloc(caps[k] * sizeof(uint64_t));
            }
            const uint64_t mults[4] = {3ULL, 5ULL, 7ULL, 11ULL};
            for (int64_t i = 0; i < 256; ++i) {
                uint64_t u = (uint64_t)i + (uint64_t)it;
                for (int k = 0; k < 4; ++k) {
                    if (lens[k] == caps[k]) {
                        caps[k] *= 2u;
                        arrs[k] = (uint64_t *)realloc(arrs[k], caps[k] * sizeof(uint64_t));
                    }
                    arrs[k][lens[k]++] = u * mults[k] + (uint64_t)(k + 1);
                }
            }
            for (int k = 0; k < 4; ++k) {
                uint64_t s = 0u;
                for (size_t i = 0; i < lens[k]; ++i) s += arrs[k][i];
                chk += s;
                free(arrs[k]);
            }
        }
        uint64_t t37 = zc_bench_now_ns();
        zc_bench_sink(chk);
        zc_bench_report("b10_k4_malloc_realloc_c11", chk, t37 - t36, (uint64_t)k19_iters);
    }

    return 0;
}
"""


def _parse_bench_output(stdout: str) -> Dict[str, Tuple[int, int, int]]:
    out: Dict[str, Tuple[int, int, int]] = {}
    for line in stdout.splitlines():
        parts = line.strip().split()
        if len(parts) == 5 and parts[0] == "BENCH":
            name = parts[1]
            chk = int(parts[2].split("=")[1])
            ns = int(parts[3].split("=")[1])
            iters = int(parts[4].split("=")[1])
            out[name] = (chk, ns, iters)
    return out


def _probe_march_native(cc: str) -> bool:
    with tempfile.TemporaryDirectory(prefix="zclang_march_") as td:
        src = Path(td) / "p.c"
        obj = Path(td) / "p.o"
        src.write_text("int f(void) { return 0; }\n", encoding="utf-8")
        proc = subprocess.run(
            [cc, "-std=c11", "-O3", "-march=native", "-c", str(src), "-o", str(obj)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        return proc.returncode == 0


def run_benchmark(cc_pref: str = "auto", rounds: int = 3) -> int:
    compiler = detect_c_compiler(cc_pref)
    use_march_native = _probe_march_native(compiler)
    march_opt = "native" if use_march_native else None
    march_desc = ", --march native" if use_march_native else ""
    print(f"Benchmarking ZcLang v4 (-O3{march_desc}, scalar + Slice<T> + BCE + 128b/256b SIMD) vs Hand-Written C11 (-O3{march_desc}) using {compiler} ({rounds} rounds, best-of)...")

    with tempfile.TemporaryDirectory(prefix="zclang_bench_") as td:
        tmp = Path(td)
        helpers_c = tmp / "bench_helpers.c"
        helpers_c.write_text(BENCH_HELPERS_C.lstrip(), encoding="utf-8")

        c11_c = tmp / "bench_c11.c"
        c11_c.write_text(C11_BENCH_SOURCE.lstrip(), encoding="utf-8")
        c11_bin = tmp / "bench_c11"

        zc_c = tmp / "bench_zclang.c"
        zc_bin = tmp / "bench_zclang"

        # Compile ZcLang v4 benchmark
        rc, c_code, _, _ = compile_source(
            ZCLANG_BENCH_SOURCE.lstrip(),
            filename="bench_zclang.zc",
            out_bin=str(zc_bin),
            emit_c_path=str(zc_c),
            cc=cc_pref,
            opt="O3",
            march=march_opt,
            extra_c_files=[str(helpers_c)],
        )
        assert rc == 0 and c_code is not None

        # Verify unboxed views/slices & zero ZcRtAnyArray in hot benchmark kernels!
        if "ZcRtAnyArray" in c_code:
            raise AssertionError("Benchmark emitted C11 unexpectedly boxed VarArray/Slice into ZcRtAnyArray!")
        for sym in (
            "Zc_VWRO_",
            "Zc_VWRW_",
            "Zc_SLRO_",
            "Zc_SLRW_",
            "_Alignas(128) float x[4128u]",
            "zc_rt_f32x8_fma",
            "ZcRtMbLaneArray",
            "zc_rt_magic_div_u32_typed",
            "zc_rt_magic_mod_u32_typed",
        ):
            if sym not in c_code:
                raise AssertionError(f"Benchmark emitted C11 missing expected symbol `{sym}`!")
        for forbidden_heap in ("malloc(", "calloc(", "realloc("):
            if forbidden_heap in c_code:
                raise AssertionError(f"Benchmark emitted C11 unexpectedly calls `{forbidden_heap}`!")
        # Verify zero bounds checks inside v3.5 & v4 hot BCE kernels
        lines = c_code.splitlines()
        for bce_fn in (
            "zc_fn_cauchy_fec_slice",
            "zc_fn_arq_ring_mask_fixed",
            "zc_fn_guard_stream_dec_slice",
            "zc_fn_rans4_cursor_enc_slice",
            "zc_fn_v45_generic_xor_hash__1024",
        ):
            in_fn = False
            fn_lines = []
            for ln in lines:
                if f"{bce_fn}(" in ln and ln.rstrip().endswith("{"):
                    in_fn = True
                if in_fn:
                    fn_lines.append(ln)
                    if ln == "}":
                        break
            if not fn_lines:
                raise AssertionError(f"Could not find `{bce_fn}` in benchmark C11 output!")
            if "zc_rt_check_idx" in "\n".join(fn_lines):
                raise AssertionError(
                    f"Redundant `zc_rt_check_idx` remained inside hot BCE kernel `{bce_fn}`!\n"
                    + "\n".join(fn_lines)
                )
        # Verify nibble-proven Cauchy SIMD kernels emit pure 1-op `*_tbl_nibble` (zero slow `*_tbl(`)
        for tbl_fn, fast_sym, slow_sym in (
            ("zc_fn_cauchy_fec_simd_fixed", "zc_rt_u8x16_tbl_nibble(", "zc_rt_u8x16_tbl("),
            ("zc_fn_cauchy_fec_simd_va", "zc_rt_u8x16_tbl_nibble(", "zc_rt_u8x16_tbl("),
            ("zc_fn_cauchy_fec_simd_slice", "zc_rt_u8x16_tbl_nibble(", "zc_rt_u8x16_tbl("),
            ("zc_fn_cauchy_fec_simd256_slice", "zc_rt_u8x32_tbl_nibble(", "zc_rt_u8x32_tbl("),
        ):
            in_fn = False
            fn_lines = []
            for ln in lines:
                if f"{tbl_fn}(" in ln and ln.rstrip().endswith("{"):
                    in_fn = True
                if in_fn:
                    fn_lines.append(ln)
                    if ln == "}":
                        break
            if not fn_lines:
                raise AssertionError(f"Could not find `{tbl_fn}` in benchmark C11 output!")
            body = "\n".join(fn_lines)
            if slow_sym in body or body.count(fast_sym) < 2:
                raise AssertionError(
                    f"Expected pure `{fast_sym}` (x2) and zero `{slow_sym}` in `{tbl_fn}`!\n{body}"
                )

        # Compile C11 benchmark with identical flags
        c11_cmd = [
            compiler,
            "-std=c11",
            "-O3",
            *(["-march=native"] if use_march_native else []),
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
            f"-I{REPO_ROOT / 'csrc'}",
            str(c11_c),
            str(helpers_c),
            "-o",
            str(c11_bin),
            *link_libs_for_compiler(compiler),
        ]
        proc_c11 = subprocess.run(c11_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if proc_c11.returncode != 0:
            raise AssertionError(f"C11 benchmark compile failed:\n{proc_c11.stderr}")

        # Run multiple rounds and keep minimum ns per kernel (eliminates OS jitter)
        best_c11: Dict[str, Tuple[int, int, int]] = {}
        best_zc: Dict[str, Tuple[int, int, int]] = {}

        for _ in range(rounds):
            r_c11 = subprocess.run([str(c11_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True)
            parsed_c11 = _parse_bench_output(r_c11.stdout)
            for k, v in parsed_c11.items():
                if k not in best_c11 or v[1] < best_c11[k][1]:
                    best_c11[k] = v

            r_zc = subprocess.run([str(zc_bin)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True)
            parsed_zc = _parse_bench_output(r_zc.stdout)
            for k, v in parsed_zc.items():
                if k not in best_zc or v[1] < best_zc[k][1]:
                    best_zc[k] = v

        pairs = [
            ("1a. Cauchy GF(2^8) 1024B [u8; 1024]", "cauchy_fec_fixed", "cauchy_fec_c11"),
            ("1b. Cauchy GF(2^8) 1024B VarArray<u8>", "cauchy_fec_vararray", "cauchy_fec_c11"),
            ("1c. Cauchy GF(2^8) 1024B Slice<u8> u8-LUT", "cauchy_fec_slice", "cauchy_fec_c11"),
            ("2a. rANS hist+encode 4096B [u8; 4096]", "rans_hist_fixed", "rans_hist_c11"),
            ("2b. rANS hist+encode 4096B VarArray<u8>", "rans_hist_vararray", "rans_hist_c11"),
            ("3a. 8x8 i32 DCT [i32; 64]", "dct8_fixed", "dct8_c11"),
            ("3b. 8x8 i32 DCT VarArray<i32>", "dct8_vararray", "dct8_c11"),
            ("4a. 16-rec Datagram pack [u8; 256]", "datagram_pack_fixed", "datagram_pack_c11"),
            ("4b. 16-rec Datagram pack VarArray<u8>", "datagram_pack_vararray", "datagram_pack_c11"),
            ("8.  ARQ Ring idx&255 [u32; 256] (v3.5)", "arq_ring_mask_fixed", "arq_ring_mask_c11"),
            ("9.  Guard stream decode Slice<u8> (v3.5)", "guard_stream_dec_slice", "guard_stream_dec_c11"),
            ("12. Wire BE + sub-slice buf[a..b] (v4)", "wire_be_subslice", "wire_be_subslice_c11"),
            ("13. rANS4 affine+cursor BCE Slice (v4)", "rans4_cursor_enc_slice", "rans4_cursor_enc_c11"),
            ("14. Generic<N>+impl+^=+Result (v4.5)", "v45_generic_impl_result", "v45_generic_impl_result_c11"),
            ("15. Lock-free parallel+chan vs mutex (v4.5)", "v45_parallel_chan_lockfree", "v45_pthread_mutex_ring_c11"),
        ]

        print("")
        print("=== Scalar Tracks (ZcLang v3.5 vs Hand-Written Scalar C11 -O3) ===")
        print(f"{'Kernel':<42} | {'C11 ns/op':>10} | {'ZcLang ns/op':>12} | {'Ratio':>7} | {'Checksum'}")
        print("-" * 92)
        for label, zc_key, c11_key in pairs:
            zc_chk, zc_ns, zc_it = best_zc[zc_key]
            c11_chk, c11_ns, c11_it = best_c11[c11_key]
            if zc_chk != c11_chk:
                raise AssertionError(
                    f"CHECKSUM MISMATCH on {label}: ZcLang={zc_chk} vs C11={c11_chk}"
                )
            c11_ns_op = c11_ns / c11_it
            zc_ns_op = zc_ns / zc_it
            ratio = zc_ns_op / c11_ns_op if c11_ns_op > 0 else 0.0
            print(
                f"{label:<42} | {c11_ns_op:10.1f} | {zc_ns_op:12.1f} | {ratio:6.2f}x | EXACT ({zc_chk})"
            )
        print("-" * 92)

        simd_tracks = [
            ("5a. Cauchy GF(2^8) 1024B u8x16_tbl [u8;1024]", "cauchy_simd_fixed", "cauchy_fec_c11", "cauchy_simd_c11"),
            ("5b. Cauchy GF(2^8) 1024B u8x16_tbl VarArray", "cauchy_simd_vararray", "cauchy_fec_c11", "cauchy_simd_c11"),
            ("5c. Cauchy GF(2^8) 1024B u8x16_tbl Slice<u8>", "cauchy_simd_slice", "cauchy_fec_c11", "cauchy_simd_c11"),
            ("6a. f32x4_fma 1024-float Dot [f32; 1024]", "f32_dot_simd_fixed", "f32_dot_scalar_c11", "f32_dot_simd_c11"),
            ("6b. f32x4_fma 1024-float Dot VarArray<f32>", "f32_dot_simd_vararray", "f32_dot_scalar_c11", "f32_dot_simd_c11"),
            ("7a. i32x4 1024-elem MAC [i32; 1024]", "i32_vec_simd_fixed", "i32_vec_scalar_c11", "i32_vec_simd_c11"),
            ("7b. i32x4 1024-elem MAC VarArray<i32>", "i32_vec_simd_vararray", "i32_vec_scalar_c11", "i32_vec_simd_c11"),
            ("10. Cauchy GF(2^8) 1024B u8x32_tbl (v4)", "cauchy_simd256_slice", "cauchy_fec_c11", "cauchy_simd_c11"),
            ("11. f32x8_fma 1024-float Dot [f32;1024](v4)", "f32_dot_simd256_fixed", "f32_dot_scalar_c11", "f32_dot_simd_c11"),
        ]
        print("")
        print("=== Native Portable SIMD Tracks (ZcLang v3.5 SIMD vs Scalar C11 & Hand-Written NEON/AVX2 C11) ===")
        print(
            f"{'SIMD Kernel':<44} | {'Scalar C11':>10} | {'SIMD C11':>9} | {'ZcLang SIMD':>11} | {'vs Scalar':>9} | {'vs SIMD':>7} | {'Checksum'}"
        )
        print("-" * 124)
        for label, zc_key, sc_key, sm_key in simd_tracks:
            zc_chk, zc_ns, zc_it = best_zc[zc_key]
            sc_chk, sc_ns, sc_it = best_c11[sc_key]
            sm_chk, sm_ns, sm_it = best_c11[sm_key]
            if zc_chk != sc_chk or zc_chk != sm_chk:
                raise AssertionError(
                    f"SIMD CHECKSUM MISMATCH on {label}: ZcLang={zc_chk} vs ScalarC11={sc_chk} vs SimdC11={sm_chk}"
                )
            sc_op = sc_ns / sc_it
            sm_op = sm_ns / sm_it
            zc_op = zc_ns / zc_it
            vs_sc = sc_op / zc_op if zc_op > 0 else 0.0
            vs_sm = zc_op / sm_op if sm_op > 0 else 0.0
            print(
                f"{label:<44} | {sc_op:8.1f}ns | {sm_op:7.1f}ns | {zc_op:9.1f}ns | {vs_sc:6.2f}x faster | {vs_sm:6.2f}x | EXACT ({zc_chk})"
            )
        print("-" * 124)
        beyond_c_tracks = [
            ("16. SoA Body[4096] 128B+FMA (B8)", "b8_soa_body_4096", "b8_aos_body_4096_c11", "b8_cf_soa_simd_c11"),
            ("17. Magic u32 / 1200 SIMD (B11)", "b11_magic_div_1200", "b11_hw_div_1200_c11", "b11_magic_div_1200_simd_c11"),
            ("18. Magic u32 % 1404 SIMD (B11)", "b11_magic_mod_1404", "b11_hw_mod_1404_c11", "b11_magic_mod_1404_simd_c11"),
            ("19. K_4 Multi-Bipolar vs malloc/realloc (B10)", "b10_k4_multi_bipolar", "b10_k4_malloc_realloc_c11", None),
        ]
        print("")
        print("=== ZC 2.0 Beyond-C Tracks (Dual Baselines: Idiomatic C11 -O3 AND Hand-Tuned Optimized C11 -O3) ===")
        print(
            f"{'Kernel':<46} | {'Idiomatic C11':>13} | {'Hand-Tuned C11':>14} | {'ZC 2.0':>10} | {'vs Idiomatic':>14} | {'vs Hand-Tuned':>13} | {'Checksum'}"
        )
        print("-" * 144)
        for label, zc_key, idiomatic_key, tuned_key in beyond_c_tracks:
            zc_chk, zc_ns, zc_it = best_zc[zc_key]
            id_chk, id_ns, id_it = best_c11[idiomatic_key]
            if zc_chk != id_chk:
                raise AssertionError(
                    f"BEYOND-C CHECKSUM MISMATCH on {label}: ZcLang={zc_chk} vs IdiomaticC11={id_chk}"
                )
            id_op = id_ns / id_it
            zc_op = zc_ns / zc_it
            vs_id = id_op / zc_op if zc_op > 0 else 0.0
            if tuned_key is not None:
                tu_chk, tu_ns, tu_it = best_c11[tuned_key]
                if zc_chk != tu_chk:
                    raise AssertionError(
                        f"BEYOND-C HAND-TUNED CHECKSUM MISMATCH on {label}: ZcLang={zc_chk} vs HandTunedC11={tu_chk}"
                    )
                tu_op = tu_ns / tu_it
                vs_tu = zc_op / tu_op if tu_op > 0 else 0.0
                tu_str = f"{tu_op:12.1f}ns"
                vs_tu_str = f"{vs_tu:12.2f}x"
            else:
                tu_str = f"{'(alloc-free)':>14}"
                vs_tu_str = f"{'N/A':>13}"
            print(
                f"{label:<46} | {id_op:11.1f}ns | {tu_str} | {zc_op:8.1f}ns | {vs_id:7.2f}x faster | {vs_tu_str} | EXACT ({zc_chk})"
            )
        print("-" * 144)
        total_tracks = len(pairs) + len(simd_tracks) + len(beyond_c_tracks)
        print(
            f"All {total_tracks} kernel variants ({len(pairs)} scalar + {len(simd_tracks)} native 128b/256b SIMD + {len(beyond_c_tracks)} Beyond-C Briques 8-11, dual-baseline on Tracks 16-18) achieved bit-exact checksum parity with C11!"
        )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="ZcLang v3 vs Scalar & SIMD C11 Benchmark")
    parser.add_argument("--cc", choices=["auto", "gcc", "clang"], default="auto")
    parser.add_argument("--rounds", type=int, default=3)
    ns = parser.parse_args()
    return run_benchmark(cc_pref=ns.cc, rounds=ns.rounds)


if __name__ == "__main__":
    raise SystemExit(main())
