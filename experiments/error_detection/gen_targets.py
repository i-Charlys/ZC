#!/usr/bin/env python3
"""Write targets.zc: pairs of (spec_*, impl_*) functions. Tables are spelled out."""
import pathlib


def crc32_bit(v, bits):
    for _ in range(bits):
        v = (v >> 1) ^ (0xEDB88320 if v & 1 else 0)
    return v


def crc8_bit(v):
    for _ in range(8):
        v = ((v << 1) ^ (0x1D if v & 0x80 else 0)) & 0xFF
    return v


def gf_mul(a, b):
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        b >>= 1
        a = ((a << 1) ^ (0x1D if a & 0x80 else 0)) & 0xFF
    return r


def table(name, ty, values):
    body = ", ".join(f"{v}{ty}" for v in values)
    return f"const {name}: {ty}[{len(values)}] := [{body}]\n"


SRC = []
SRC.append(table("CRC8_T", "u8", [crc8_bit(i) for i in range(256)]))
SRC.append(table("CRC32_N", "u32", [crc32_bit(i, 4) for i in range(16)]))
for k in range(4):
    SRC.append(table(f"CRC32_S{k}", "u32", [crc32_bit(i, 8 * (k + 1)) for i in range(256)]))
SRC.append(table("GF_LO", "u8", [gf_mul(0x57, i) for i in range(16)]))
SRC.append(table("GF_HI", "u8", [gf_mul(0x57, i << 4) for i in range(16)]))

SRC.append(r"""
// 1. CRC-8 step (the zcrudp_node table against its bit-serial definition)
pub fn spec_crc8(crc: u8, b: u8) -> u8 {
    c := u32(crc ^ b)
    for _i in 0..8 {
        if (c & 0x80u32) != 0u32 {
            c = ((c << 1u32) ^ 0x1Du32) & 0xFFu32
        } else {
            c = (c << 1u32) & 0xFFu32
        }
    }
    u8(c)
}
pub fn impl_crc8(crc: u8, b: u8) -> u8 {
    CRC8_T[crc ^ b]
}

// 2. CRC-32 of one word, nibble table
pub fn spec_crc32n(crc: u32, w: u32) -> u32 {
    c := crc ^ w
    for _i in 0..32 {
        mask := 0u32 -% (c & 1u32)
        c = (c >> 1u32) ^ (0xEDB88320u32 & mask)
    }
    c
}
pub fn impl_crc32n(crc: u32, w: u32) -> u32 {
    c := crc ^ w
    for _i in 0..8 {
        c = (c >> 4u32) ^ CRC32_N[c & 15u32]
    }
    c
}

// 3. CRC-32 of one word, slicing-by-4
pub fn spec_crc32s(crc: u32, w: u32) -> u32 {
    spec_crc32n(crc, w)
}
pub fn impl_crc32s(crc: u32, w: u32) -> u32 {
    c := crc ^ w
    CRC32_S3[c & 255u32] ^ CRC32_S2[(c >> 8u32) & 255u32] ^ CRC32_S1[(c >> 16u32) & 255u32] ^ CRC32_S0[c >> 24u32]
}

// 4. xorshift64 (math_cert_hunter) against a bit-by-bit definition
pub fn spec_xorshift(s: u64) -> u64 {
    x := s
    a := x
    for i in 13u64..64u64 {
        a = a ^ (((x >> (i - 13u64)) & 1u64) << i)
    }
    b := a
    for i in 0u64..57u64 {
        b = b ^ (((a >> (i + 7u64)) & 1u64) << i)
    }
    c := b
    for i in 17u64..64u64 {
        c = c ^ (((b >> (i - 17u64)) & 1u64) << i)
    }
    c
}
pub fn impl_xorshift(s: u64) -> u64 {
    x := s
    x = x ^ (x << 13u64)
    x = x ^ (x >> 7u64)
    x = x ^ (x << 17u64)
    x
}

// 5. GF(2^8) multiplication by 0x57, two nibble tables (FEC style)
pub fn spec_gfmul(v: u8) -> u8 {
    a := u32(0x57u8)
    b := u32(v)
    r := 0u32
    for _i in 0..8 {
        if (b & 1u32) != 0u32 {
            r = r ^ a
        }
        b = b >> 1u32
        if (a & 0x80u32) != 0u32 {
            a = ((a << 1u32) ^ 0x1Du32) & 0xFFu32
        } else {
            a = (a << 1u32) & 0xFFu32
        }
    }
    u8(r)
}
pub fn impl_gfmul(v: u8) -> u8 {
    GF_LO[v & 15u8] ^ GF_HI[v >> 4u8]
}

// 6. Parity of a word
pub fn spec_parity(x: u64) -> u64 {
    p := 0u64
    for i in 0u64..64u64 {
        p = p ^ ((x >> i) & 1u64)
    }
    p
}
pub fn impl_parity(x: u64) -> u64 {
    y := x ^ (x >> 32u64)
    y = y ^ (y >> 16u64)
    y = y ^ (y >> 8u64)
    y = y ^ (y >> 4u64)
    y = y ^ (y >> 2u64)
    y = y ^ (y >> 1u64)
    y & 1u64
}

// 7. Byte swap
pub fn spec_bswap(x: u64) -> u64 {
    r := 0u64
    for i in 0u64..8u64 {
        r = r | (((x >> (i * 8u64)) & 255u64) << ((7u64 - i) * 8u64))
    }
    r
}
pub fn impl_bswap(x: u64) -> u64 {
    y := ((x & 0x00FF00FF00FF00FFu64) << 8u64) | ((x >> 8u64) & 0x00FF00FF00FF00FFu64)
    y = ((y & 0x0000FFFF0000FFFFu64) << 16u64) | ((y >> 16u64) & 0x0000FFFF0000FFFFu64)
    (y << 32u64) | (y >> 32u64)
}

// 8. Four-word rotate-xor checksum
pub fn spec_mix4(a: u64, b: u64, c: u64, d: u64) -> u64 {
    h := a
    h = ((h << 5u64) | (h >> 59u64)) ^ b
    h = ((h << 5u64) | (h >> 59u64)) ^ c
    h = ((h << 5u64) | (h >> 59u64)) ^ d
    h
}
pub fn impl_mix4(a: u64, b: u64, c: u64, d: u64) -> u64 {
    ra := (a << 15u64) | (a >> 49u64)
    rb := (b << 10u64) | (b >> 54u64)
    rc := (c << 5u64) | (c >> 59u64)
    ra ^ rb ^ rc ^ d
}

// 9. Degree-3 polynomial, wrapping: Horner against the expanded form
pub fn spec_poly3(x: u64) -> u64 {
    x *% x *% x *% 7u64 +% x *% x *% 5u64 +% x *% 3u64 +% 11u64
}
pub fn impl_poly3(x: u64) -> u64 {
    ((x *% 7u64 +% 5u64) *% x +% 3u64) *% x +% 11u64
}

// 10. Karatsuba on two limbs
pub fn spec_kara(a0: u64, a1: u64, b0: u64, b1: u64) -> u64 {
    a0 *% b0 +% (a0 *% b1 +% a1 *% b0) *% 4294967296u64 +% a1 *% b1 *% 3u64
}
pub fn impl_kara(a0: u64, a1: u64, b0: u64, b1: u64) -> u64 {
    z0 := a0 *% b0
    z2 := a1 *% b1
    z1 := (a0 +% a1) *% (b0 +% b1) -% z0 -% z2
    z0 +% z1 *% 4294967296u64 +% z2 *% 3u64
}

// 11. 3x3 determinant, wrapping
pub fn spec_det3(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64) -> u64 {
    a *% e *% i +% b *% f *% g +% c *% d *% h -% c *% e *% g -% b *% d *% i -% a *% f *% h
}
pub fn impl_det3(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64, i: u64) -> u64 {
    a *% (e *% i -% f *% h) -% b *% (d *% i -% f *% g) +% c *% (d *% h -% e *% g)
}

// 12. Checked signed arithmetic: equal only where neither side traps
pub fn spec_diffsq(a: i64, b: i64) -> i64 {
    a * a - b * b
}
pub fn impl_diffsq(a: i64, b: i64) -> i64 {
    (a + b) * (a - b)
}
""")

pathlib.Path(__file__).with_name("targets.zc").write_text("".join(SRC), encoding="utf-8")
