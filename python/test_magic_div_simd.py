"""Exact arbitrary-precision verification suite for Brique 11:
Formally Verified Granlund–Montgomery Magic-Multiplier SIMD Division & Modulo.

Uses Python standard library ONLY (`fractions.Fraction`, arbitrary-precision `int`,
zero `numpy`, zero float decisions).

Cross-checks every theorem in `lean4/ZcvidMagicDivSimd.lean` and the C11
implementation in `csrc/zcvid_magic_div_simd.h`:
  1. Theorem 4 constructive existence (`s = ceilLog2(d)`, `M = ceil(2^(32+s)/d)`)
     across ALL `d in {1..2048}` + power-of-2-adjacent & large `d` up to `2^32 - 1`,
     verifying BOTH the sharp integer GM inequality and exact `Fraction` error bound.
  2. Optimal `magic_init(d)` (exact mirror of Lean `magicInit` and C11 `zc_magic_u32_init`)
     including the overflow-free `uint64_t` `(B - 1) // d + 1` formula up to `B = 2^64`.
  3. Concrete boundary, worst-case GM rounding cliff, and deterministic PRNG inputs
     verifying scalar mul-shift, 33-bit add-shift (`q0 + (x - q0) // 2`), ARM NEON
     `vhaddq_u32` halving-add (`(x + q0) // 2`), zero overflow/underflow, and exact mod.
  4. Exact certificate table for `zcrudp`/`zcvid` divisors
     `{3, 5, 7, 12, 14, 60, 100, 1000, 1200, 1404}` + necessity of add-shift for `7, 14, 1404`.
  5. Exact equivalence `e * (2^32 - 1) < 2^(32 + s) <=> e <= 2^s` for all `0 <= s <= 31`
     and necessity of `M * d >= 2^(32 + s)` at `x = d`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import List, Tuple

W32: int = 1 << 32
W33: int = 1 << 33
U32_MAX: int = W32 - 1
U64_MAX: int = (1 << 64) - 1


def ceil_log2(d: int) -> int:
    assert d >= 1
    return (d - 1).bit_length()


def floor_log2(d: int) -> int:
    assert d >= 1
    return d.bit_length() - 1


def c11_floor_log2_u32(d: int) -> int:
    """Bit-exact model of C11 `zc_md_floor_log2_u32`."""
    assert 1 <= d < W32
    l = 0
    if d >= 0x10000:
        d >>= 16
        l += 16
    if d >= 0x100:
        d >>= 8
        l += 8
    if d >= 0x10:
        d >>= 4
        l += 4
    if d >= 0x4:
        d >>= 2
        l += 2
    if d >= 0x2:
        l += 1
    return l


@dataclass(frozen=True)
class MagicParams:
    d: int
    mult: int
    shift: int
    is_add_shift: bool


def magic_init_exact(d: int) -> MagicParams:
    """Exact mirror of Lean `ZcvidMagicDivSimd.magicInit`."""
    assert 1 <= d < W32
    if d == 1:
        return MagicParams(d=1, mult=0, shift=0, is_add_shift=False)
    l = floor_log2(d)
    if d == (1 << l):
        return MagicParams(d=d, mult=1 << 31, shift=l - 1, is_add_shift=False)
    b_lo = 1 << (32 + l)
    M_lo = (b_lo + d - 1) // d
    e_lo = M_lo * d - b_lo
    if e_lo * U32_MAX < b_lo:
        assert M_lo < W32
        return MagicParams(d=d, mult=M_lo, shift=l, is_add_shift=False)
    s = ceil_log2(d)
    assert s == l + 1
    b_hi = 1 << (32 + s)
    M_hi = (b_hi + d - 1) // d
    assert W32 <= M_hi < W33
    return MagicParams(d=d, mult=M_hi - W32, shift=s, is_add_shift=True)


def magic_init_u64_c11_model(d: int) -> MagicParams:
    """Bit-exact model of C11 `zc_magic_u32_init` using strictly `uint64_t` values."""
    assert 1 <= d < W32
    if d == 1:
        return MagicParams(d=1, mult=0, shift=0, is_add_shift=False)
    l = floor_log2(d)
    if (d & (d - 1)) == 0:
        return MagicParams(d=d, mult=0x80000000, shift=l - 1, is_add_shift=False)
    b_lo = 1 << (32 + l)
    assert b_lo <= U64_MAX
    b_lo_m1 = b_lo - 1
    M_lo = (b_lo_m1 // d) + 1
    e_lo = (d - 1) - (b_lo_m1 % d)
    assert 0 <= e_lo * U32_MAX <= U64_MAX
    if e_lo * U32_MAX < b_lo:
        assert 0 <= M_lo < W32
        return MagicParams(d=d, mult=M_lo, shift=l, is_add_shift=False)
    s = l + 1
    assert 2 <= s <= 32
    b_hi_m1 = U64_MAX if s == 32 else ((1 << (32 + s)) - 1)
    assert 0 <= b_hi_m1 <= U64_MAX
    M_hi = (b_hi_m1 // d) + 1
    assert W32 <= M_hi < W33
    return MagicParams(d=d, mult=M_hi - W32, shift=s, is_add_shift=True)


def eval_magic_divmod(p: MagicParams, x: int) -> Tuple[int, int]:
    """Evaluate div and mod while asserting zero 32-bit overflow/underflow."""
    assert 0 <= x < W32
    if p.d == 1:
        return x, 0
    q0 = (x * p.mult) >> 32
    assert 0 <= q0 <= x < W32
    if p.is_add_shift:
        assert 1 <= p.shift <= 32
        t_sub = q0 + ((x - q0) >> 1)
        t_vhadd = (x + q0) >> 1
        assert t_sub == t_vhadd  # ARM NEON `vhaddq_u32` exact equivalence
        assert 0 <= t_sub < W32  # Zero 32-bit overflow
        q = t_sub >> (p.shift - 1)
    else:
        assert 0 <= p.shift <= 31
        q = q0 >> p.shift
    prod = q * p.d
    assert prod <= x  # Zero unsigned underflow in modulo reconstruction
    r = x - prod
    return q, r


def build_divisor_suite() -> List[int]:
    divisors = list(range(1, 2049))
    specials = [
        2049, 4095, 4096, 4097, 8191, 8192, 8193,
        65535, 65536, 65537, 100000, 1000000, 1000003,
        (1 << 24) - 1, (1 << 24), (1 << 24) + 1,
        (1 << 30) - 1, (1 << 30), (1 << 30) + 1,
        (1 << 31) - 2, (1 << 31) - 1, (1 << 31), (1 << 31) + 1, (1 << 31) + 2,
        0xAF800000, 0xC0000000, 0xC0000001, 0xD5555555, 0xE0000000, 0xE0000001,
        (1 << 32) - 5, (1 << 32) - 4, (1 << 32) - 3, (1 << 32) - 2, (1 << 32) - 1,
    ]
    # Add all 2^k - 1, 2^k, 2^k + 1 for k = 1..31
    for k in range(1, 32):
        specials.extend([(1 << k) - 1, 1 << k, (1 << k) + 1])
    seen = set(divisors)
    for d in specials:
        if 1 <= d < W32 and d not in seen:
            divisors.append(d)
            seen.add(d)
    return divisors


def boundary_inputs(d: int) -> List[int]:
    xs = [
        0, 1, 2,
        max(0, d - 2), max(0, d - 1), d, min(U32_MAX, d + 1),
        min(U32_MAX, 2 * d - 1), min(U32_MAX, 2 * d),
        65535, 65536,
        (1 << 31) - 1, (1 << 31), (1 << 31) + 1,
        U32_MAX - 2, U32_MAX - 1, U32_MAX,
    ]
    # Worst-case rounding cliffs: largest multiples q*d and q*d - 1 <= U32_MAX
    q_max = U32_MAX // d
    m_max = q_max * d
    xs.append(m_max)
    if m_max >= 1:
        xs.append(m_max - 1)
    if m_max >= d:
        xs.append(m_max - d)
    if m_max >= d + 1:
        xs.append(m_max - d - 1)
    return sorted(set(x for x in xs if 0 <= x < W32))


def verify_constructive_theorem_4(divisors: List[int]) -> None:
    """Verify Theorem 4 constructive existence and exact Fraction error bound."""
    for d in divisors:
        s = ceil_log2(d)
        assert 0 <= s <= 32
        B = 1 << (32 + s)
        M = (B + d - 1) // d
        err = M * d - B
        # 1. Exact Granlund-Montgomery integer inequalities + 33-bit bound
        assert B <= M * d, f"Lower bound failed for d={d}"
        assert err * U32_MAX < B, f"Sharp upper bound failed for d={d}"
        assert M < W33, f"M < 2^33 failed for d={d}"
        # 2. Exact rational Fraction check: 0 <= M/B - 1/d < 1 / (d * (2^32 - 1))
        diff = Fraction(M, B) - Fraction(1, d)
        assert diff >= 0
        assert diff * U32_MAX < Fraction(1, d)
        # 3. Verify constructive M directly on all boundary/cliff inputs
        for x in boundary_inputs(d):
            assert (x * M) // B == x // d
            if d >= 2:
                assert W32 <= M < W33
                m_lo = M - W32
                q0 = (x * m_lo) >> 32
                assert q0 <= x
                t = q0 + ((x - q0) >> 1)
                assert t == ((x + q0) >> 1)
                assert t < W32
                assert (t >> (s - 1)) == x // d


def verify_optimal_init_and_c11_parity(divisors: List[int]) -> Tuple[int, int, int]:
    """Verify `magic_init_exact == magic_init_u64_c11_model` & concrete div/mod."""
    mulshift_count = 0
    addshift_count = 0
    shift32_count = 0
    rng_state = 0x9E3779B97F4A7C15

    for d in divisors:
        assert c11_floor_log2_u32(d) == floor_log2(d), f"floor_log2 mismatch for d={d}"
        p_lean = magic_init_exact(d)
        p_c11 = magic_init_u64_c11_model(d)
        assert p_lean == p_c11, f"Lean/C11 init mismatch for d={d}: {p_lean} vs {p_c11}"
        if p_lean.is_add_shift:
            addshift_count += 1
            if p_lean.shift == 32:
                shift32_count += 1
        elif d >= 2:
            mulshift_count += 1

        # Verify GM bound analytically for the chosen parameters
        if d >= 2:
            M_eff = (W32 + p_lean.mult) if p_lean.is_add_shift else p_lean.mult
            B_eff = 1 << (32 + p_lean.shift)
            assert B_eff <= M_eff * d
            assert (M_eff * d - B_eff) * U32_MAX < B_eff

        # Verify all boundary inputs + 16 deterministic PRNG inputs per divisor
        xs = boundary_inputs(d)
        for _ in range(16):
            rng_state ^= (rng_state >> 12) & U64_MAX
            rng_state ^= (rng_state << 25) & U64_MAX
            rng_state ^= (rng_state >> 27) & U64_MAX
            val = ((rng_state * 2685821657736338717) & U64_MAX) >> 32
            xs.append(val)

        for x in xs:
            q, r = eval_magic_divmod(p_lean, x)
            assert q == x // d, f"div mismatch d={d}, x={x}: got {q}, exp {x // d}"
            assert r == x % d, f"mod mismatch d={d}, x={x}: got {r}, exp {x % d}"

    assert shift32_count >= 3, f"Expected s=32 (UINT64_MAX) divisors exercised, got {shift32_count}"
    return mulshift_count, addshift_count, shift32_count


def verify_protocol_certificates() -> None:
    """Cross-check Theorem 5 concrete `zcrudp`/`zcvid` divisor certificates."""
    expected = [
        (3, 2863311531, 1, False),
        (5, 3435973837, 2, False),
        (7, 613566757, 3, True),
        (12, 2863311531, 3, False),
        (14, 613566757, 4, True),
        (60, 2290649225, 5, False),
        (100, 2748779070, 6, False),
        (1000, 2199023256, 9, False),
        (1200, 3665038760, 10, False),
        (1404, 1970056225, 11, True),
    ]
    for d, mult, shift, is_add in expected:
        p = magic_init_exact(d)
        assert p == MagicParams(d=d, mult=mult, shift=shift, is_add_shift=is_add), (
            f"Protocol cert mismatch for d={d}: got {p}"
        )
        if is_add:
            # Verify floorLog2(d) genuinely FAILS the GM sharp bound
            l = floor_log2(d)
            b_lo = 1 << (32 + l)
            m_lo = (b_lo + d - 1) // d
            assert (m_lo * d - b_lo) * U32_MAX >= b_lo


def verify_fast_predicate_and_sharpness(divisors: List[int]) -> None:
    """Verify `gm_err_le_pow2_iff` and necessity of `M * d >= 2^(32 + s)`."""
    for s in range(32):
        B = 1 << (32 + s)
        p2 = 1 << s
        for e in (0, 1, max(0, p2 - 1), p2, p2 + 1, (1 << (s + 1)) - 1):
            lhs = (e * U32_MAX) < B
            rhs = e <= p2
            assert lhs == rhs, f"Fast predicate mismatch for s={s}, e={e}"

    for d in divisors:
        s = ceil_log2(d)
        B = 1 << (32 + s)
        M_under = (B - 1) // d  # Strictly satisfies M_under * d < B
        assert M_under * d < B
        assert (d * M_under) // B == 0 != (d // d)


def main() -> None:
    divisors = build_divisor_suite()
    verify_constructive_theorem_4(divisors)
    mul_cnt, add_cnt, s32_cnt = verify_optimal_init_and_c11_parity(divisors)
    verify_protocol_certificates()
    verify_fast_predicate_and_sharpness(divisors)
    print(
        f"[PASS] Python exact verification: {len(divisors)} divisors "
        f"(d=1..2048 + special/large up to 2^32-1; mulshift={mul_cnt}, addshift={add_cnt}, s32_u64max={s32_cnt}), "
        f"zero float decisions, 100% Lean/C11 parity."
    )


if __name__ == "__main__":
    main()
