#!/usr/bin/env python3
"""Exact stdlib-only verification suite for Brique 8:
Algebraic Layout & Cache-Conflict-Free AoS <-> SoA / AoSoA Tensor Compilation.

Constraints strictly enforced:
  - Python 3 standard library ONLY (ZERO numpy, ZERO float decisions).
  - Exact arbitrary-precision `int` and `fractions.Fraction` arithmetic.
  - Mirrors `lean4/ZcvidAlgebraicLayout.lean` and `csrc/zcvid_algebraic_layout.h`.
"""

from __future__ import annotations

from fractions import Fraction
import math
import sys


# ============================================================================
# Exact Mirrors of Lean 4 Definitions
# ============================================================================

def aos_offset(stride: int, field_off: int, i: int) -> int:
    return i * stride + field_off


def soa_offset(field_base: int, elem_size: int, i: int) -> int:
    return field_base + i * elem_size


def aosoa_offset(tile_k: int, tile_bytes: int, field_tile_off: int, elem_size: int, i: int) -> int:
    return (i // tile_k) * tile_bytes + field_tile_off + (i % tile_k) * elem_size


def aos_addr(base: int, stride: int, elem_size: int, f: int, i: int) -> int:
    return base + aos_offset(stride, f * elem_size, i)


def soa_addr(base: int, field_stride: int, elem_size: int, f: int, i: int) -> int:
    return soa_offset(base + f * field_stride, elem_size, i)


def aosoa_addr(
    base: int,
    tile_k: int,
    tile_bytes: int,
    tile_field_stride: int,
    elem_size: int,
    f: int,
    i: int,
) -> int:
    return base + aosoa_offset(tile_k, tile_bytes, f * tile_field_stride, elem_size, i)


def cache_set(line_bytes: int, num_sets: int, addr: int) -> int:
    return (addr // line_bytes) % num_sets


def conflict_free_stride(raw_bytes: int, line_bytes: int) -> int:
    assert raw_bytes >= 0
    assert line_bytes > 0
    lines = (raw_bytes + line_bytes - 1) // line_bytes
    odd_lines = lines + 1 if lines % 2 == 0 else lines
    return odd_lines * line_bytes


def odd_inv_pow2(q: int, s: int) -> int:
    """Constructive Hensel-lifted modular inverse of odd `q` modulo `2**s`
    (exact mirror of Lean `oddInvPow2`)."""
    assert q % 2 == 1
    if s <= 1:
        return 1
    x = odd_inv_pow2(q, s - 1)
    if ((q * x) // (1 << (s - 1))) % 2 == 0:
        return x
    return x + (1 << (s - 1))


# ============================================================================
# Suite 1: AoS / SoA / AoSoA Byte-Level Injectivity, Disjointness & Unification
# ============================================================================

def suite_1_layout_bijections_and_disjointness() -> None:
    configs = [
        # (F, N, elem_size, tile_k, base)
        (6, 0, 4, 8, 128),
        (6, 1, 4, 1, 0),
        (6, 7, 4, 4, 64),
        (6, 13, 4, 8, 256),
        (6, 25, 8, 16, 128),
        (4, 19, 4, 32, 0),  # N <= tile_k -> AoSoA specializes to SoA
    ]

    for F, N, elem_size, tile_k, base in configs:
        aos_stride = F * elem_size + 4  # include struct tail padding
        soa_stride = conflict_free_stride(N * elem_size, 64)
        tile_field_stride = tile_k * elem_size + 4
        tile_bytes = F * tile_field_stride + 8

        aos_bytes: dict[int, tuple[int, int, int]] = {}
        soa_bytes: dict[int, tuple[int, int, int]] = {}
        aosoa_bytes: dict[int, tuple[int, int, int]] = {}

        soa_by_field: list[set[int]] = [set() for _ in range(F)]
        aosoa_by_field: list[set[int]] = [set() for _ in range(F)]

        for f in range(F):
            for i in range(N):
                # Algebraic unification checks
                assert aosoa_offset(1, aos_stride, f * elem_size, elem_size, i) == aos_offset(
                    aos_stride, f * elem_size, i
                )
                if i < tile_k:
                    assert aosoa_offset(
                        tile_k, tile_bytes, f * tile_field_stride, elem_size, i
                    ) == soa_offset(f * tile_field_stride, elem_size, i)

                a_aos = aos_addr(base, aos_stride, elem_size, f, i)
                a_soa = soa_addr(base, soa_stride, elem_size, f, i)
                a_aosoa = aosoa_addr(
                    base, tile_k, tile_bytes, tile_field_stride, elem_size, f, i
                )

                for b in range(elem_size):
                    key = (f, i, b)
                    assert (a_aos + b) not in aos_bytes, "AoS byte collision"
                    assert (a_soa + b) not in soa_bytes, "SoA byte collision"
                    assert (a_aosoa + b) not in aosoa_bytes, "AoSoA byte collision"
                    aos_bytes[a_aos + b] = key
                    soa_bytes[a_soa + b] = key
                    aosoa_bytes[a_aosoa + b] = key
                    soa_by_field[f].add(a_soa + b)
                    aosoa_by_field[f].add(a_aosoa + b)

        expected_total = F * N * elem_size
        assert len(aos_bytes) == expected_total
        assert len(soa_bytes) == expected_total
        assert len(aosoa_bytes) == expected_total

        # Field disjointness (`soa_fields_disjoint`, `aosoa_fields_disjoint`)
        for f1 in range(F):
            for f2 in range(f1 + 1, F):
                assert soa_by_field[f1].isdisjoint(soa_by_field[f2])
                assert aosoa_by_field[f1].isdisjoint(aosoa_by_field[f2])

    print("[PASS] Suite 1: AoS/SoA/AoSoA byte-level injectivity, disjointness & unification")


# ============================================================================
# Suite 2: Exact Rational Observational Equivalence & Read-Write Commutation
# ============================================================================

def suite_2_observational_equivalence_fraction() -> None:
    F = 6
    elem_size = 4
    ax = Fraction(161803, 100000)
    ay = Fraction(-980665, 100000)
    az = Fraction(314159, 1000000)
    dt = Fraction(1, 60)
    accels = (ax, ay, az)

    for N in (0, 1, 7, 13, 33):
        aos_stride = F * elem_size
        naive_stride = max(N * elem_size, 1)
        cf_stride = conflict_free_stride(N * elem_size, 128)
        tile_k = 8
        tile_field_stride = tile_k * elem_size
        tile_bytes = F * tile_field_stride

        def l_aos(f: int, i: int) -> int:
            return aos_addr(0, aos_stride, elem_size, f, i)

        def l_naive(f: int, i: int) -> int:
            return soa_addr(0, naive_stride, elem_size, f, i)

        def l_cf(f: int, i: int) -> int:
            return soa_addr(0, cf_stride, elem_size, f, i)

        def l_aosoa(f: int, i: int) -> int:
            return aosoa_addr(0, tile_k, tile_bytes, tile_field_stride, elem_size, f, i)

        m_aos: dict[int, Fraction] = {}
        m_naive: dict[int, Fraction] = {}
        m_cf: dict[int, Fraction] = {}
        m_aosoa: dict[int, Fraction] = {}

        # Initialize all 4 layouts identically with exact rationals
        for i in range(N):
            for f in range(F):
                val = Fraction((i * 17 + f * 31) - 100, 7 + (i % 5))
                m_aos[l_aos(f, i)] = val
                m_naive[l_naive(f, i)] = val
                m_cf[l_cf(f, i)] = val
                m_aosoa[l_aosoa(f, i)] = val

        # Execute 10 steps of 6-field kick-drift particle integration + targeted writes
        # + cross-index pairwise rmwPair, using tiled (K=8) + epilogue loop on CF SoA
        # (mirroring `tiled_loop_equiv_scalar_loop` + `rmwPair` commutation)
        layouts = (
            (l_aos, m_aos, False),
            (l_naive, m_naive, False),
            (l_cf, m_cf, True),
            (l_aosoa, m_aosoa, False),
        )
        for step in range(10):
            for L, mem, use_tiled in layouts:
                if use_tiled:
                    num_tiles = N // tile_k
                    for t in range(num_tiles):
                        for lane in range(tile_k):
                            i = t * tile_k + lane
                            for d in range(3):
                                mem[L(3 + d, i)] = mem[L(3 + d, i)] + accels[d] * dt
                            for d in range(3):
                                mem[L(d, i)] = mem[L(d, i)] + mem[L(3 + d, i)] * dt
                    for e in range(N % tile_k):
                        i = num_tiles * tile_k + e
                        for d in range(3):
                            mem[L(3 + d, i)] = mem[L(3 + d, i)] + accels[d] * dt
                        for d in range(3):
                            mem[L(d, i)] = mem[L(d, i)] + mem[L(3 + d, i)] * dt
                else:
                    for i in range(N):
                        # Kick velocities (fields 3, 4, 5)
                        for d in range(3):
                            mem[L(3 + d, i)] = mem[L(3 + d, i)] + accels[d] * dt
                        # Drift positions (fields 0, 1, 2)
                        for d in range(3):
                            mem[L(d, i)] = mem[L(d, i)] + mem[L(3 + d, i)] * dt
                if N > 0:
                    # Interleaved direct write op + cross-index pairwise rmwPair op
                    idx = (step * 5) % N
                    src_idx = (step * 7 + 1) % N
                    mem[L(step % F, idx)] = mem[L(step % F, idx)] + Fraction(1, step + 2)
                    mem[L(3, idx)] = mem[L(3, idx)] + mem[L(0, src_idx)] * Fraction(1, 1000)

        # Verify 100% exact Fraction equality across ALL 4 layouts
        for f in range(F):
            for i in range(N):
                ref = m_aos[l_aos(f, i)]
                assert m_naive[l_naive(f, i)] == ref
                assert m_cf[l_cf(f, i)] == ref
                assert m_aosoa[l_aosoa(f, i)] == ref

        # Exact roundtrip repacking AoS -> CF SoA -> AoSoA -> AoS
        repacked_cf = {l_cf(f, i): m_aos[l_aos(f, i)] for f in range(F) for i in range(N)}
        repacked_aosoa = {
            l_aosoa(f, i): repacked_cf[l_cf(f, i)] for f in range(F) for i in range(N)
        }
        repacked_aos = {
            l_aos(f, i): repacked_aosoa[l_aosoa(f, i)] for f in range(F) for i in range(N)
        }
        for f in range(F):
            for i in range(N):
                assert repacked_aos[l_aos(f, i)] == m_aos[l_aos(f, i)]

    print("[PASS] Suite 2: Exact Fraction observational equivalence (AoS == Naive == CF == AoSoA)")


# ============================================================================
# Suite 3: SIMD Tile Alignment & Vectorization Decomposition Bijection
# ============================================================================

def suite_3_tile_decomposition_bijection() -> None:
    test_ns = list(range(0, 66)) + [127, 128, 129, 1023, 1024, 4095, 4096]
    for K in (1, 2, 4, 8, 16, 32):
        for N in test_ns:
            num_tiles = N // K
            rem = N % K
            assert num_tiles * K + rem == N

            visited_body: list[int] = []
            for t in range(num_tiles):
                assert (t * K) % K == 0
                for lane in range(K):
                    idx = t * K + lane
                    assert 0 <= idx < N
                    visited_body.append(idx)

            visited_epilogue: list[int] = []
            for e in range(rem):
                idx = num_tiles * K + e
                assert 0 <= idx < N
                visited_epilogue.append(idx)

            body_set = set(visited_body)
            epilogue_set = set(visited_epilogue)
            assert len(body_set) == len(visited_body)
            assert len(epilogue_set) == len(visited_epilogue)
            assert body_set.isdisjoint(epilogue_set)
            assert (body_set | epilogue_set) == set(range(N))
            assert visited_body + visited_epilogue == list(range(N))

    # SIMD tile address alignment under conflict-free stride (`simd_tile_addr_aligned`)
    for elem_size, K, L in ((4, 4, 64), (4, 8, 64), (4, 8, 128), (8, 4, 128), (4, 16, 128)):
        vec_bytes = K * elem_size
        assert L % vec_bytes == 0
        stride = conflict_free_stride(4096 * elem_size, L)
        assert stride % vec_bytes == 0
        for base in (0, L, 3 * L):
            for f in range(6):
                for t in range(0, 4096 // K, 17):
                    addr = soa_addr(base, stride, elem_size, f, t * K)
                    assert addr % vec_bytes == 0

    print("[PASS] Suite 3: SIMD tile decomposition bijection & aligned vector tile bases")


# ============================================================================
# Suite 4: Odd-Line Cache-Set Bijection & Pow2 Total-Collision (s in 1..10)
# ============================================================================

def suite_4_cache_conflict_free_number_theory() -> None:
    odd_qs = (1, 3, 5, 7, 13, 65, 129, 257, 513, 1025)
    bases = (0, 17, 64, 128, 4096 + 31)

    # s = 0 base case (`oddInvPow2_spec`)
    for q in odd_qs:
        assert (q * odd_inv_pow2(q, 0)) % 1 == 1 % 1

    for s in range(1, 11):  # s in {1..10} => S in {2, 4, ..., 1024}
        S = 1 << s
        for q in odd_qs:
            # Explicit coprimality (`odd_coprime_pow2`)
            assert math.gcd(q, S) == 1
            # Constructive Hensel-lifted inverse (`oddInvPow2_lt`, `oddInvPow2_spec`)
            inv = odd_inv_pow2(q, s)
            assert 0 < inv < S
            assert (q * inv) % S == 1

        for L in (64, 128):
            for base in bases:
                # Power-of-two total-collision obstruction (`pow2_stride_total_collision`)
                for m in (1, 2, 4):
                    bad_stride = m * S * L
                    ref_set = cache_set(L, S, base)
                    for f in range(min(S, 32)):
                        assert cache_set(L, S, base + f * bad_stride) == ref_set

                # Odd-line conflict-free bijection (`odd_cacheline_stride_injective` & surjective)
                for q in odd_qs:
                    stride = q * L
                    sets = [cache_set(L, S, base + f * stride) for f in range(S)]
                    assert len(set(sets)) == S
                    assert set(sets) == set(range(S))

                    # Verify Lean's constructive surjectivity formula recovers exact target sets
                    inv = odd_inv_pow2(q, s)
                    b = (base // L) % S
                    for target in (0, 1, S // 2, S - 1):
                        f_hit = (((target + S - b) % S) * inv) % S
                        assert 0 <= f_hit < S
                        assert cache_set(L, S, base + f_hit * stride) == target

                    # Verify simultaneous conflict-freedom at shifted element offsets
                    for elem_off in (0, 4, 60, 124, 4092):
                        shifted = [
                            cache_set(L, S, base + elem_off + f * stride)
                            for f in range(min(S, 32))
                        ]
                        assert len(set(shifted)) == min(S, 32)

        # Cross-architecture bonus: `2 * q * L` on 2**s sets is conflict-free for 2**(s-1) streams
        half_S = S >> 1
        for q in (1, 129, 257):
            stride_2q = (2 * q) * 64
            half_sets = [cache_set(64, S, 128 + f * stride_2q) for f in range(half_S)]
            assert len(set(half_sets)) == half_S

    # Hardware witness check: 6 streams at 16384B (collide) vs 16512B (distinct)
    assert [cache_set(128, 128, f * 16384) for f in range(6)] == [0, 0, 0, 0, 0, 0]
    assert [cache_set(128, 128, f * 16512) for f in range(6)] == [0, 1, 2, 3, 4, 5]
    assert [cache_set(64, 64, f * 16512) for f in range(6)] == [0, 2, 4, 6, 8, 10]

    print("[PASS] Suite 4: Odd-line bijection & pow2 collision verified for ALL s in 1..10")


# ============================================================================
# Suite 5: Minimal Conflict-Free Padding Formula & Exact `< 2*L` Overhead Bound
# ============================================================================

def suite_5_minimal_padding_formula() -> None:
    assert conflict_free_stride(4096 * 4, 128) == 16512
    assert conflict_free_stride(4096 * 4, 64) == 16448

    # Exact rational overhead for N=4096 float32 with L=128: 128 / 16384 = 1/128
    exact_overhead_ratio = Fraction(conflict_free_stride(16384, 128) - 16384, 16384)
    assert exact_overhead_ratio == Fraction(1, 128)

    for L in (1, 2, 3, 4, 7, 8, 16, 32, 64, 128, 256):
        limit = 17000 if L >= 16 else 512
        for raw in range(0, limit):
            st = conflict_free_stride(raw, L)
            assert st >= raw
            assert st % L == 0
            assert (st // L) % 2 == 1
            assert st < raw + 2 * L
            # Minimality: previous odd multiple of L is strictly < raw
            if st >= 2 * L:
                assert st - 2 * L < raw

    print(
        f"[PASS] Suite 5: Minimal conflict-free padding (< 2*L overhead; "
        f"4096x4B @ 128B exact overhead = {exact_overhead_ratio})"
    )


def main() -> int:
    print("=== Brique 8 Algebraic Layout Exact Python Verification (stdlib-only) ===")
    suite_1_layout_bijections_and_disjointness()
    suite_2_observational_equivalence_fraction()
    suite_3_tile_decomposition_bijection()
    suite_4_cache_conflict_free_number_theory()
    suite_5_minimal_padding_formula()
    print("=== ALL BRIQUE 8 PYTHON EXACT CHECKS PASSED ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
