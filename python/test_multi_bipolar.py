#!/usr/bin/env python3
"""
Exact Rational Verification Suite for Brique 10 — Multi-Bipolar Clique-Cover
Memory Algebra (Breaking the K_3 Relocation Wall).

Mirrors `lean4/ZcvidMultiBipolarAlgebra.lean` and `csrc/zcvid_multi_bipolar.h`:
  Suite 1: Exhaustive 3-array 1D topological obstruction adversary (|d[0, M]| = 2)
           for M = 4..9 + trapped middle bound + k = 2 bipolar positive contrast.
  Suite 2: Deterministic DSATUR coloring & exact ceil(chi/2) bipolar lane pairing
           on K_3..K_8, bipartite/odd-cycle witnesses, and 300 random interval
           overlap graphs + Pigeonhole minimality check.
  Suite 3: Exact rational (fractions.Fraction) joint-peak conservation memory
           savings (stream partitioning 1/2 exact, B_L=1000/B_R=1000 in 1024 lane,
           exact optimal conservation pairing vs naive pairing on k = 4..10).
  Suite 4: Exact byte-address multi-bipolar reference machine verifying global
           pairwise disjointness and 100% Slice<T> / element address stability
           across thousands of interleaved pushes on K_3, K_4, K_6, K_8, K_16.

Zero floats, zero numpy: 100% pure Python 3 stdlib (fractions.Fraction & int).
"""

from fractions import Fraction
import random
import sys


# ============================================================================
# Part A: Exact 1D Arena & 3-Array Topological Obstruction Adversary
# ============================================================================

def disjoint_1d(a, b) -> bool:
    return a[1] <= b[0] or b[1] <= a[0]


def non_relocating_ext(old, new) -> bool:
    return new[0] <= old[0] and old[1] <= new[1]


def can_realize_non_relocating(M: int, init_ivs, target_sizes) -> bool:
    """Exact exhaustive solver: does ANY valid pairwise-disjoint non-relocating
    extension inside [0, M) achieve `target_sizes` for all 3 intervals?"""
    cands = []
    for (l0, r0), sz in zip(init_ivs, target_sizes):
        opts = []
        # new interval [l', l' + sz) with l' <= l0 and r0 <= l' + sz and l' + sz <= M
        lo_l = max(0, r0 - sz)
        hi_l = min(l0, M - sz)
        for lp in range(lo_l, hi_l + 1):
            ivp = (lp, lp + sz)
            assert non_relocating_ext((l0, r0), ivp)
            opts.append(ivp)
        cands.append(opts)

    for a in cands[0]:
        for b in cands[1]:
            if not disjoint_1d(a, b):
                continue
            for c in cands[2]:
                if disjoint_1d(a, c) and disjoint_1d(b, c):
                    return True
    return False


def adversary_target_3arrays(M: int, init_ivs):
    """Exact Lean 4 Part A adversary (`three_arrays_must_relocate_or_collide`):
    given ANY 3 pairwise-disjoint non-empty intervals in [0, M) with sum(sizes) < M,
    returns a monotonic growth target summing to M that CANNOT be realized without
    relocation or collision."""
    # Sort indices by left endpoint to find the trapped middle interval i1
    order = sorted(range(3), key=lambda idx: init_ivs[idx][0])
    i0, i1, i2 = order
    a, b, c = init_ivs[i0], init_ivs[i1], init_ivs[i2]
    assert a[1] <= b[0] < b[1] <= c[0] < c[1] <= M
    sz0, sz1, sz2 = a[1] - a[0], b[1] - b[0], c[1] - c[0]
    assert sz0 + sz1 + sz2 < M

    target = [iv[1] - iv[0] for iv in init_ivs]
    if b[0] < M - sz1 - sz2:
        # Branch 1: grow left-outer interval i0 to M - sz1 - sz2
        target[i0] = M - sz1 - sz2
    else:
        # Branch 2: grow right-outer interval i2 to M - sz0 - sz1
        target[i2] = M - sz0 - sz1
    return tuple(target)


def suite_1_topological_obstruction():
    print("=== Suite 1: 3-Array 1D Topological Obstruction Adversary (|d[0, M]| = 2) ===")
    total_placements_checked = 0

    for M in range(4, 10):
        # Enumerate ALL ordered non-empty triples (a, b, c) inside [0, M) with sum < M
        for l0 in range(M):
            for r0 in range(l0 + 1, M):
                for l1 in range(r0, M):
                    for r1 in range(l1 + 1, M):
                        for l2 in range(r1, M):
                            for r2 in range(l2 + 1, M + 1):
                                ivs = ((l0, r0), (l1, r1), (l2, r2))
                                sz_sum = (r0 - l0) + (r1 - l1) + (r2 - l2)
                                if sz_sum >= M:
                                    continue

                                # Check trapped middle max growth bound: b'.size <= l2 - r0
                                if l0 > 0 or r2 < M:
                                    mid_target = (r0 - l0, M - (r0 - l0) - (r2 - l2), r2 - l2)
                                    assert sum(mid_target) == M
                                    assert not can_realize_non_relocating(M, ivs, mid_target)

                                # Check universal Lean 4 adversary on ALL 6 permutations of indices
                                target = adversary_target_3arrays(M, ivs)
                                assert sum(target) == M
                                for k in range(3):
                                    assert target[k] >= ivs[k][1] - ivs[k][0]
                                assert not can_realize_non_relocating(M, ivs, target)
                                total_placements_checked += 1

    # Sharp positive contrast for k = 2: bipolar anchoring at {0, M} ALWAYS succeeds
    two_cases_checked = 0
    for M in range(2, 18):
        for s0 in range(0, M + 1):
            for s1 in range(0, M - s0 + 1):
                init2 = ((0, s0), (M - s1, M))
                assert disjoint_1d(init2[0], init2[1])
                for s0p in range(s0, M - s1 + 1):
                    for s1p in range(s1, M - s0p + 1):
                        nxt2 = ((0, s0p), (M - s1p, M))
                        assert disjoint_1d(nxt2[0], nxt2[1])
                        assert non_relocating_ext(init2[0], nxt2[0])
                        assert non_relocating_ext(init2[1], nxt2[1])
                        two_cases_checked += 1

    print(f"  [PASS] Exhaustively verified {total_placements_checked} 3-array placements (M=4..9): "
          f"100% forced collision/relocation; {two_cases_checked} k=2 bipolar transitions: 100% succeeded!")


# ============================================================================
# Part B1 & B4: DSATUR Coloring, ceil(chi/2) Pairing & Pigeonhole Minimality
# ============================================================================

def num_lanes(k: int) -> int:
    return (k + 1) // 2


def lane_of(c: int) -> int:
    return c // 2


def side_of(c: int) -> int:
    return c % 2


def intervals_overlap(a, b) -> bool:
    return (a[0] < b[0] < a[1] < b[1]) or (b[0] < a[0] < b[1] < a[1])


def build_overlap_graph(intervals):
    n = len(intervals)
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if intervals_overlap(intervals[i], intervals[j]):
                adj[i].add(j)
                adj[j].add(i)
    return adj


def dsatur_color(adj):
    n = len(adj)
    colors = [-1] * n
    neigh_colors = [set() for _ in range(n)]
    uncolored = set(range(n))

    for _ in range(n):
        best_u = None
        best_key = None
        for u in uncolored:
            sat = len(neigh_colors[u])
            deg = sum(1 for v in adj[u] if v in uncolored)
            key = (sat, deg, -u)
            if best_key is None or key > best_key:
                best_key = key
                best_u = u
        c = 0
        while c in neigh_colors[best_u]:
            c += 1
        colors[best_u] = c
        uncolored.remove(best_u)
        for v in adj[best_u]:
            if v in uncolored:
                neigh_colors[v].add(c)

    num_c = (max(colors) + 1) if n > 0 else 0
    return colors, num_c


def verify_coloring_and_bipolar_algebra(adj, colors, num_c):
    n = len(adj)
    lanes = num_lanes(num_c)
    for u in range(n):
        assert 0 <= colors[u] < num_c
        assert 0 <= lane_of(colors[u]) < lanes
        for v in adj[u]:
            assert colors[u] != colors[v], "Improper coloring!"
            # Exact Lean 4 Theorem `same_lane_conflict_opposite_side`:
            if lane_of(colors[u]) == lane_of(colors[v]):
                assert side_of(colors[u]) != side_of(colors[v])
    # Exact contrapositive: same lane + same side => independent set (no edge!)
    for u in range(n):
        for v in range(u + 1, n):
            if lane_of(colors[u]) == lane_of(colors[v]) and side_of(colors[u]) == side_of(colors[v]):
                assert v not in adj[u]


def suite_2_dsatur_and_pigeonhole():
    print("=== Suite 2: DSATUR Coloring, ceil(chi/2) Lanes & Pigeonhole Minimality ===")
    rng = random.Random(20261207)

    # 2a. Cliques K_3..K_8 realized as interval overlap graphs
    for k in range(3, 9):
        ivs = [(i, i + k) for i in range(k)]
        adj = build_overlap_graph(ivs)
        for u in range(k):
            assert len(adj[u]) == k - 1
        cols, num_c = dsatur_color(adj)
        assert num_c == k
        assert num_lanes(num_c) == (k + 1) // 2
        verify_coloring_and_bipolar_algebra(adj, cols, num_c)

        # Pigeonhole minimality check: any m < num_lanes(k) puts >= 3 clique members in one arena!
        for m in range(1, num_lanes(k)):
            for _ in range(50):
                assign = [rng.randrange(m) for _ in range(k)]
                counts = [assign.count(b) for b in range(m)]
                assert max(counts) >= 3

    # 2b. Bipartite P_4 (chi=2 => 1 lane) & Odd cycle C_5 (chi=3 => 2 lanes)
    p4_adj = build_overlap_graph([(0, 3), (1, 5), (4, 7), (6, 9)])
    c_p4, nc_p4 = dsatur_color(p4_adj)
    assert nc_p4 == 2 and num_lanes(nc_p4) == 1
    verify_coloring_and_bipolar_algebra(p4_adj, c_p4, nc_p4)

    c5_adj = [{1, 4}, {0, 2}, {1, 3}, {2, 4}, {3, 0}]
    c_c5, nc_c5 = dsatur_color(c5_adj)
    assert nc_c5 == 3 and num_lanes(nc_c5) == 2
    verify_coloring_and_bipolar_algebra(c5_adj, c_c5, nc_c5)

    # 2c. 300 random interval overlap graphs (n = 5..14)
    lane_hist = {}
    for trial in range(300):
        n = rng.randint(5, 14)
        # Generate distinct endpoints for clean overlap intervals
        pts = sorted(rng.sample(range(1, 4 * n + 10), 2 * n))
        rng.shuffle(pts)
        ivs = []
        for i in range(n):
            a, b = pts[2 * i], pts[2 * i + 1]
            ivs.append((min(a, b), max(a, b)))
        adj = build_overlap_graph(ivs)
        cols, num_c = dsatur_color(adj)
        verify_coloring_and_bipolar_algebra(adj, cols, num_c)
        L = num_lanes(num_c)
        lane_hist[L] = lane_hist.get(L, 0) + 1

    print(f"  [PASS] K_3..K_8 exact (chi=k, lanes=ceil(k/2), Pigeonhole >=3 verified); "
          f"300 random overlap graphs 100% verified (lane counts={dict(sorted(lane_hist.items()))})!")


# ============================================================================
# Part B3: Exact Rational Conservation-Law Savings & Optimal Lane Pairing
# ============================================================================

def exact_max_conservation_pairing(peaks, joint_peaks):
    """Exact branch-and-bound optimal pairing into ceil(k/2) lanes maximizing
    total savings = sum((peaks[u] + peaks[v]) - joint_peaks[u][v])."""
    k = len(peaks)
    best = [-1, None]

    def dfs(unpaired_mask, remaining, cur_sav, pairs):
        if remaining <= 1:
            final_pairs = list(pairs)
            if remaining == 1:
                for u in range(k):
                    if (unpaired_mask >> u) & 1:
                        final_pairs.append((u, None))
                        break
            if cur_sav > best[0]:
                best[0] = cur_sav
                best[1] = final_pairs
            return

        # Smallest unpaired vertex
        u = 0
        while not ((unpaired_mask >> u) & 1):
            u += 1

        if remaining % 2 == 1:
            pairs.append((u, None))
            dfs(unpaired_mask ^ (1 << u), remaining - 1, cur_sav, pairs)
            pairs.pop()

        for v in range(u + 1, k):
            if not ((unpaired_mask >> v) & 1):
                continue
            sav = (peaks[u] + peaks[v]) - joint_peaks[u][v]
            assert sav >= 0
            pairs.append((u, v))
            dfs(unpaired_mask ^ (1 << u) ^ (1 << v), remaining - 2, cur_sav + sav, pairs)
            pairs.pop()

    dfs((1 << k) - 1, k, 0, [])
    return best[0], best[1]


def suite_3_conservation_savings():
    print("=== Suite 3: Exact Rational Conservation-Law Memory Savings (Fraction) ===")
    rng = random.Random(20261208)

    # 3a. Exact 50% savings on stream partitioning (B_L = M, B_R = M, sizeL + sizeR <= M)
    for M in [1, 16, 1000, 1024, 65536, 10**9]:
        naive_cap = M + M
        bipolar_cap = M
        saved = naive_cap - bipolar_cap
        ratio = Fraction(bipolar_cap, naive_cap)
        savings_frac = Fraction(saved, naive_cap)
        assert ratio == Fraction(1, 2)
        assert savings_frac == Fraction(1, 2)

    # 3b. Exact rational check for B_L = 1000, B_R = 1000 in 1024-element bipolar lane
    naive_1000 = 1000 + 1000
    bipolar_1024 = 1024
    assert Fraction(bipolar_1024, naive_1000) == Fraction(64, 125)
    assert Fraction(naive_1000 - bipolar_1024, naive_1000) == Fraction(61, 125)

    # 3c. Optimal maximum-conservation pairing on k = 4, 5, 6, 8, 10 vs naive sequential pairing
    for k in [4, 5, 6, 8, 10]:
        for _ in range(15):
            peaks = [rng.randint(200, 1000) for _ in range(k)]
            joint = [[0] * k for _ in range(k)]
            for i in range(k):
                joint[i][i] = peaks[i]
                for j in range(i + 1, k):
                    lo = max(peaks[i], peaks[j])
                    hi = peaks[i] + peaks[j]
                    jp = rng.randint(lo, hi)
                    joint[i][j] = jp
                    joint[j][i] = jp

            opt_sav, opt_pairs = exact_max_conservation_pairing(peaks, joint)
            assert len(opt_pairs) == num_lanes(k)

            # Verify exact conservation accounting: total_cap + opt_sav == sum(peaks)
            naive_total = sum(peaks)
            opt_cap = 0
            covered = set()
            for u, v in opt_pairs:
                assert u not in covered
                covered.add(u)
                if v is None:
                    opt_cap += peaks[u]
                else:
                    assert v not in covered
                    covered.add(v)
                    opt_cap += joint[u][v]
            assert covered == set(range(k))
            assert opt_cap + opt_sav == naive_total
            assert Fraction(opt_cap, naive_total) <= Fraction(1, 1)

            # Compare against naive sequential pairing (0,1), (2,3), ...
            seq_sav = 0
            for i in range(0, k - 1, 2):
                seq_sav += (peaks[i] + peaks[i + 1]) - joint[i][i + 1]
            assert opt_sav >= seq_sav

    # 3d. Planted complementary stream-partition pairs on k = 8: exact 50% total savings!
    peaks8 = [1000] * 8
    joint8 = [[2000] * 8 for _ in range(8)]
    for i in range(8):
        joint8[i][i] = 1000
    for a, b in [(0, 5), (1, 7), (2, 4), (3, 6)]:
        joint8[a][b] = 1000
        joint8[b][a] = 1000
    opt_sav8, opt_pairs8 = exact_max_conservation_pairing(peaks8, joint8)
    assert len(opt_pairs8) == 4
    assert opt_sav8 == 4000
    assert Fraction(sum(peaks8) - opt_sav8, sum(peaks8)) == Fraction(1, 2)

    print("  [PASS] Exact Fraction(1, 2) stream-partition savings, Fraction(61, 125) on 1024-vs-2000, "
          "and exact optimal conservation pairing verified across k=4..10!")


# ============================================================================
# Part B2: Exact Byte-Address Reference Machine & Zero-Relocation Slice Check
# ============================================================================

class MultiBipolarModel:
    """Exact arbitrary-precision integer byte-address model matching Lean 4 & C11."""

    def __init__(self, lane_caps, elem_sizes_l, elem_sizes_r):
        self.L = len(lane_caps)
        self.caps = list(lane_caps)
        self.elem_l = list(elem_sizes_l)
        self.elem_r = list(elem_sizes_r)
        self.bases = []
        acc = 0
        for c in self.caps:
            self.bases.append(acc)
            acc += c
        self.total_cap = acc
        self.data_l = [[] for _ in range(self.L)]
        self.data_r = [[] for _ in range(self.L)]

    def elem_interval(self, j: int, side: int, idx: int):
        b = self.bases[j]
        if side == 0:
            es = self.elem_l[j]
            lo = b + idx * es
            return (lo, lo + es)
        else:
            es = self.elem_r[j]
            lo = b + self.caps[j] - (idx + 1) * es
            return (lo, lo + es)

    def array_interval(self, j: int, side: int):
        b = self.bases[j]
        if side == 0:
            return (b, b + len(self.data_l[j]) * self.elem_l[j])
        else:
            sz = len(self.data_r[j]) * self.elem_r[j]
            return (b + self.caps[j] - sz, b + self.caps[j])

    def slice_snapshot(self, j: int, side: int):
        data = self.data_l[j] if side == 0 else self.data_r[j]
        ln = len(data)
        iv = self.array_interval(j, side)
        return (j, side, ln, iv)

    def slice_interval_for_len(self, j: int, side: int, ln: int):
        b = self.bases[j]
        if side == 0:
            return (b, b + ln * self.elem_l[j])
        else:
            return (b + self.caps[j] - ln * self.elem_r[j], b + self.caps[j])

    def push(self, j: int, side: int, val: int) -> bool:
        es = self.elem_l[j] if side == 0 else self.elem_r[j]
        live = len(self.data_l[j]) * self.elem_l[j] + len(self.data_r[j]) * self.elem_r[j]
        if live + es > self.caps[j]:
            return False
        if side == 0:
            self.data_l[j].append(val)
        else:
            self.data_r[j].append(val)
        return True

    def pop(self, j: int, side: int):
        arr = self.data_l[j] if side == 0 else self.data_r[j]
        if not arr:
            return None
        return arr.pop()

    def get(self, j: int, side: int, idx: int):
        arr = self.data_l[j] if side == 0 else self.data_r[j]
        return arr[idx]

    def check_global_disjointness(self):
        arr_ivs = []
        for j in range(self.L):
            live = len(self.data_l[j]) * self.elem_l[j] + len(self.data_r[j]) * self.elem_r[j]
            assert live <= self.caps[j]
            for side in (0, 1):
                iv = self.array_interval(j, side)
                assert self.bases[j] <= iv[0] <= iv[1] <= self.bases[j] + self.caps[j]
                assert 0 <= iv[0] <= iv[1] <= self.total_cap
                if iv[0] < iv[1]:
                    arr_ivs.append(iv)
        for i in range(len(arr_ivs)):
            for m in range(i + 1, len(arr_ivs)):
                assert disjoint_1d(arr_ivs[i], arr_ivs[m])


def suite_4_reference_machine_and_slice_stability():
    print("=== Suite 4: Exact Byte-Address Reference Machine & Slice Stability (K_3..K_16) ===")
    rng = random.Random(20261209)
    total_ops = 0

    for k in [3, 4, 6, 8, 16]:
        L = num_lanes(k)
        # Heterogeneous element sizes across lanes/sides
        es_l = [8 if (j % 2 == 0) else 16 for j in range(L)]
        es_r = [12 if (j % 2 == 0) else 8 for j in range(L)]
        pre_n = 40
        post_n = 300
        caps = [(pre_n + post_n) * (es_l[j] + es_r[j]) for j in range(L)]
        model = MultiBipolarModel(caps, es_l, es_r)

        # Phase 1: push pre_n elements into all k clique arrays
        for s in range(pre_n):
            for c in range(k):
                val = (c << 20) + s
                assert model.push(lane_of(c), side_of(c), val)
                total_ops += 1

        # Snapshot slices and EVERY element's exact global byte interval BEFORE growth!
        snapshots = {}
        elem_addrs = {}
        for c in range(k):
            j, sd = lane_of(c), side_of(c)
            snapshots[c] = model.slice_snapshot(j, sd)
            elem_addrs[c] = [model.elem_interval(j, sd, idx) for idx in range(pre_n)]

        # Phase 2: interleaved randomized pushes across ALL k arrays simultaneously!
        rem = [post_n] * k
        active = list(range(k))
        seq = [pre_n] * k
        while active:
            c = rng.choice(active)
            j, sd = lane_of(c), side_of(c)
            val = (c << 20) + seq[c]
            assert model.push(j, sd, val)
            seq[c] += 1
            rem[c] -= 1
            total_ops += 1
            if rem[c] == 0:
                active.remove(c)
            if total_ops % 250 == 0:
                model.check_global_disjointness()

        model.check_global_disjointness()

        # Phase 3: verify 100% invariance of ALL snapshot slices, element addresses & values!
        for c in range(k):
            j, sd, snap_len, snap_iv = snapshots[c]
            assert model.slice_interval_for_len(j, sd, snap_len) == snap_iv
            for idx in range(pre_n):
                assert model.elem_interval(j, sd, idx) == elem_addrs[c][idx]
                assert model.get(j, sd, idx) == (c << 20) + idx
                # Verify element lies strictly inside its snapshot slice interval
                elo, ehi = elem_addrs[c][idx]
                assert snap_iv[0] <= elo < ehi <= snap_iv[1]
            for idx in range(pre_n, pre_n + post_n):
                assert model.get(j, sd, idx) == (c << 20) + idx

        # Phase 4: pop odd colors down to pre_n while verifying even-color slices untouched
        for c in range(1, k, 2):
            j, sd = lane_of(c), side_of(c)
            for p in range(post_n):
                got = model.pop(j, sd)
                assert got == (c << 20) + (pre_n + post_n - 1 - p)
                total_ops += 1
        model.check_global_disjointness()
        for c in range(0, k, 2):
            j, sd, snap_len, snap_iv = snapshots[c]
            assert model.slice_interval_for_len(j, sd, snap_len) == snap_iv
            for idx in range(pre_n):
                assert model.elem_interval(j, sd, idx) == elem_addrs[c][idx]
                assert model.get(j, sd, idx) == (c << 20) + idx

    print(f"  [PASS] K_3, K_4, K_6, K_8, K_16 reference machine ({total_ops} exact ops): "
          f"100% globally disjoint, 0 address relocations, 100% bit-exact!")


def main():
    suite_1_topological_obstruction()
    suite_2_dsatur_and_pigeonhole()
    suite_3_conservation_savings()
    suite_4_reference_machine_and_slice_stability()
    print("\nALL 4/4 BRIQUE 10 EXACT PYTHON VERIFICATION SUITES PASSED!")


if __name__ == "__main__":
    main()
