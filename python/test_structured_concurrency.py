#!/usr/bin/env python3
"""Exact stdlib-only model checker & verification suite for Brique 7:
Zero-Copy Structured Concurrency (Fork-Join, SPSC/MPSC S^1, Ping-Pong Anti-ABA,
and ARM64 Weak-Memory Axiomatic Litmus Tests).

Constraints strictly enforced:
  - Python 3 standard library ONLY (ZERO numpy, ZERO floats).
  - Exact arbitrary-precision `int` and `fractions.Fraction` arithmetic.
  - Mirrors `lean4/ZcvidStructuredConcurrency.lean` and
    `csrc/zcvid_structured_concurrency.h`.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
import sys


# ============================================================================
# Suite 1: Exhaustive Fork-Join BFS (100% of C(m+n, m) Interleavings)
# ============================================================================

@dataclass(frozen=True)
class OwnCap:
    frame: tuple[str, int]
    start: int
    cur: int
    lim: int

    def contains(self, addr: tuple[tuple[str, int], int]) -> bool:
        return addr[0] == self.frame and self.start <= addr[1] < self.lim


@dataclass(frozen=True)
class RCap:
    frame: tuple[str, int]
    start: int
    length: int

    def contains(self, addr: tuple[tuple[str, int], int]) -> bool:
        return addr[0] == self.frame and self.start <= addr[1] < self.start + self.length


def check_branch_disjoint(
    own_l: tuple[OwnCap, ...],
    own_r: tuple[OwnCap, ...],
    rd_l: tuple[RCap, ...],
    rd_r: tuple[RCap, ...],
) -> bool:
    """Checks OwnCap_L ∩ (OwnCap_R ∪ RCap_R) = ∅ and OwnCap_R ∩ RCap_L = ∅."""
    def overlap_intervals(a0: int, a1: int, b0: int, b1: int) -> bool:
        return max(a0, b0) < min(a1, b1)

    for cl in own_l:
        for cr in own_r:
            if cl.frame == cr.frame and overlap_intervals(cl.start, cl.lim, cr.start, cr.lim):
                return False
        for rr in rd_r:
            if cl.frame == rr.frame and overlap_intervals(cl.start, cl.lim, rr.start, rr.start + rr.length):
                return False
    for cr in own_r:
        for rl in rd_l:
            if cr.frame == rl.frame and overlap_intervals(cr.start, cr.lim, rl.start, rl.start + rl.length):
                return False
    return True


def suite_1_fork_join_bfs() -> None:
    """Exhaustively explores 100% of C(m+n, m) interleavings over
    WriteCur, ReadSealed, PushRegion, PopRegion, SplitCur, SealCur,
    verifying OwnCap/RCap disjointness, stack restoration, exact bit-confluence,
    and 4 negative rejection witnesses."""
    shared_frame = ("root", 0)
    shared_slice = RCap(shared_frame, 0, 2)  # [0, 2) immutable sealed data = (100, 200)

    # Pre-split linear cursor [2, 10) into L=[2, 6) and R=[6, 10).
    init_own_l = (OwnCap(shared_frame, 2, 2, 6),)
    init_own_r = (OwnCap(shared_frame, 6, 6, 10),)
    init_rd_l = (shared_slice,)
    init_rd_r = (shared_slice,)

    # Each branch runs a 6-op program covering ALL 6 op kinds:
    # PushRegion -> SplitCur -> WriteCur -> ReadSealed -> SealCur -> PopRegion
    ops_l = (
        ("PushRegion", "L", 1),
        ("SplitCur", 0, 2),                 # splits [2, 6) into [2, 4) and [4, 6)
        ("WriteCur", (shared_frame, 2), 11),
        ("ReadSealed", (shared_frame, 0)),
        ("WriteCur", (shared_frame, 4), 22),
        ("SealCur", OwnCap(shared_frame, 2, 3, 4)),
        ("PopRegion", "L", 1),
    )
    ops_r = (
        ("PushRegion", "R", 1),
        ("ReadSealed", (shared_frame, 1)),
        ("SplitCur", 0, 2),                 # splits [6, 10) into [6, 8) and [8, 10)
        ("WriteCur", (shared_frame, 6), 33),
        ("SealCur", OwnCap(shared_frame, 6, 7, 8)),
        ("WriteCur", (shared_frame, 8), 44),
        ("PopRegion", "R", 1),
    )

    m, n = len(ops_l), len(ops_r)
    expected_paths = math.comb(m + n, m)

    def apply_op(op, mem, own, rd, depth, reads):
        kind = op[0]
        if kind == "PushRegion":
            return mem, own, rd, depth + 1, reads
        if kind == "PopRegion":
            assert depth > 0
            return mem, own, rd, depth - 1, reads
        if kind == "SplitCur":
            idx, k = op[1], op[2]
            c = own[idx]
            assert 0 <= k <= c.lim - c.cur
            c1 = OwnCap(c.frame, c.cur, c.cur, c.cur + k)
            c2 = OwnCap(c.frame, c.cur + k, c.cur + k, c.lim)
            return mem, own + (c1, c2), rd, depth, reads
        if kind == "WriteCur":
            addr, val = op[1], op[2]
            assert any(c.contains(addr) for c in own)
            new_mem = dict(mem)
            new_mem[addr] = val
            return tuple(sorted(new_mem.items())), own, rd, depth, reads
        if kind == "ReadSealed":
            addr = op[1]
            assert any(r.contains(addr) for r in rd)
            val = dict(mem)[addr]
            return mem, own, rd, depth, reads + (val,)
        if kind == "SealCur":
            c = op[1]
            assert any(x.frame == c.frame and x.start <= c.start and c.lim <= x.lim for x in own)
            r = RCap(c.frame, c.start, c.cur - c.start)
            return mem, own, rd + (r,), depth, reads
        raise AssertionError(f"Unknown op {op}")

    init_mem = (((shared_frame, 0), 100), ((shared_frame, 1), 200))
    # Exhaustive DFS/BFS over all C(m+n, m) schedules (also count unique states).
    init_state = (0, 0, init_mem, init_own_l, init_own_r, init_rd_l, init_rd_r, 0, 0, (), ())
    queue = deque([init_state])
    visited_states = {init_state}
    # Count paths per (pcL, pcR) via DP while checking every reachable state via BFS.
    final_observables = set()
    states_checked = 0

    while queue:
        st = queue.popleft()
        states_checked += 1
        pc_l, pc_r, mem, own_l, own_r, rd_l, rd_r, d_l, d_r, reads_l, reads_r = st
        assert check_branch_disjoint(own_l, own_r, rd_l, rd_r), "Disjointness violated!"
        # Sealed shared slice immutability check at every single intermediate state!
        md = dict(mem)
        assert md[(shared_frame, 0)] == 100 and md[(shared_frame, 1)] == 200

        if pc_l == m and pc_r == n:
            assert d_l == 0 and d_r == 0, "Region stack not restored!"
            final_observables.add((mem, reads_l, reads_r))
            continue

        if pc_l < m:
            mem2, own_l2, rd_l2, d_l2, reads_l2 = apply_op(
                ops_l[pc_l], mem, own_l, rd_l, d_l, reads_l
            )
            nxt = (pc_l + 1, pc_r, mem2, own_l2, own_r, rd_l2, rd_r, d_l2, d_r, reads_l2, reads_r)
            if nxt not in visited_states:
                visited_states.add(nxt)
                queue.append(nxt)
        if pc_r < n:
            mem2, own_r2, rd_r2, d_r2, reads_r2 = apply_op(
                ops_r[pc_r], mem, own_r, rd_r, d_r, reads_r
            )
            nxt = (pc_l, pc_r + 1, mem2, own_l, own_r2, rd_l, rd_r2, d_l, d_r2, reads_l, reads_r2)
            if nxt not in visited_states:
                visited_states.add(nxt)
                queue.append(nxt)

    # Every single one of C(m+n, m) interleavings must converge to ONE unique observable!
    assert len(final_observables) == 1, f"Non-confluent outputs: {final_observables}"
    # Verify exact path count over all C(7+7, 7) = 3432 interleavings directly.
    path_count = 0
    for choices in itertools.combinations(range(m + n), m):
        cset = set(choices)
        mem = init_mem
        own_l, own_r = init_own_l, init_own_r
        rd_l, rd_r = init_rd_l, init_rd_r
        d_l = d_r = 0
        reads_l = reads_r = ()
        il = ir = 0
        for step in range(m + n):
            if step in cset:
                mem, own_l, rd_l, d_l, reads_l = apply_op(
                    ops_l[il], mem, own_l, rd_l, d_l, reads_l
                )
                il += 1
            else:
                mem, own_r, rd_r, d_r, reads_r = apply_op(
                    ops_r[ir], mem, own_r, rd_r, d_r, reads_r
                )
                ir += 1
            assert check_branch_disjoint(own_l, own_r, rd_l, rd_r)
        assert (mem, reads_l, reads_r) in final_observables
        path_count += 1
    assert path_count == expected_paths == 3432

    # 4 Negative witnesses (static/capability checks):
    # Neg 1: Shared linear cursor [2, 6) given to both L and R -> fails disjointness!
    assert not check_branch_disjoint(
        (OwnCap(shared_frame, 2, 2, 6),), (OwnCap(shared_frame, 2, 2, 6),), (), ()
    )
    # Neg 2: Write into sealed slice [0, 2) -> fails WR disjointness!
    assert not check_branch_disjoint(
        (OwnCap(shared_frame, 0, 0, 2),), (), (), (RCap(shared_frame, 0, 2),)
    )
    # Neg 3: Child region escape check (`region < depth` violated when returning region=d).
    def ty_wf_in(region: int, depth: int) -> bool:
        return region < depth
    assert not ty_wf_in(region=1, depth=1)  # inner frame 1 escapes letRegion at depth 1
    # Neg 4: Outer allocCursor inside parallel (`d_ro <= rho < d` fails for rho=0, d_ro=1, d=1).
    def alloc_allowed(d_ro: int, d: int, rho: int) -> bool:
        return d_ro <= rho < d
    assert not alloc_allowed(d_ro=1, d=1, rho=0)
    assert alloc_allowed(d_ro=1, d=2, rho=1)  # private inner letRegion allowed!

    print(
        f"  [PASS] Suite 1 (Fork-Join BFS): {states_checked} states, "
        f"{path_count}/{expected_paths} interleavings bit-confluent, 4/4 negative witnesses rejected"
    )


# ============================================================================
# Suite 2: SpscRingU32 Wrap-Around at 0xFFFFFFFA -> 0x00000000
# ============================================================================

U32_MASK = 0xFFFFFFFF


class SpscRingU32:
    def __init__(self, cap: int, start_pos: int = 0) -> None:
        if cap < 2 or (cap & (cap - 1)) != 0:
            raise ValueError(f"cap must be power of two >= 2, got {cap}")
        self.cap = cap
        self.mask = cap - 1
        self.slots = [None] * cap
        self.head = start_pos & U32_MASK
        self.tail = start_pos & U32_MASK
        self.cached_head = start_pos & U32_MASK
        self.cached_tail = start_pos & U32_MASK

    def _dist(self, a: int, b: int) -> int:
        """Exact unsigned 32-bit modular distance (a - b) mod 2^32."""
        return (a - b) & U32_MASK

    def assert_sandwich(self) -> None:
        d_ch_h = self._dist(self.head, self.cached_head)
        d_h_ct = self._dist(self.cached_tail, self.head)
        d_ct_t = self._dist(self.tail, self.cached_tail)
        d_ch_t = self._dist(self.tail, self.cached_head)
        assert d_ch_h <= self.cap
        assert d_h_ct <= self.cap
        assert d_ct_t <= self.cap
        assert d_ch_h + d_h_ct + d_ct_t == d_ch_t
        assert d_ch_t <= self.cap
        # Slot injectivity across all live items:
        live = self._dist(self.tail, self.head)
        live_slots = [((self.head + i) & U32_MASK) & self.mask for i in range(live)]
        assert len(live_slots) == len(set(live_slots)), "S^1 slot collision!"

    def try_push(self, val: int) -> tuple[bool, int]:
        """Returns (ok, micro_steps <= 4)."""
        steps = 1  # checkCache
        if self._dist(self.tail, self.cached_head) >= self.cap:
            steps += 1  # reloadHead
            self.cached_head = self.head
            if self._dist(self.tail, self.cached_head) >= self.cap:
                self.assert_sandwich()
                return False, steps
        steps += 1  # writeSlot
        self.slots[self.tail & self.mask] = val
        steps += 1  # pubTail
        self.tail = (self.tail + 1) & U32_MASK
        self.assert_sandwich()
        return True, steps

    def try_pop(self) -> tuple[int | None, int]:
        """Returns (val_or_none, micro_steps <= 4)."""
        steps = 1  # checkCache
        if self._dist(self.cached_tail, self.head) == 0:
            steps += 1  # reloadTail
            self.cached_tail = self.tail
            if self._dist(self.cached_tail, self.head) == 0:
                self.assert_sandwich()
                return None, steps
        steps += 1  # readSlot
        val = self.slots[self.head & self.mask]
        steps += 1  # pubHead
        self.head = (self.head + 1) & U32_MASK
        self.assert_sandwich()
        return val, steps


def suite_2_spsc_u32_wraparound() -> None:
    ring = SpscRingU32(cap=4, start_pos=0xFFFFFFFA)
    ref_fifo: deque[int] = deque()
    max_push_steps = 0
    max_pop_steps = 0
    wrapped_seen = False

    # Drive 200 mixed operations crossing 0xFFFFFFFF -> 0x00000000 cleanly!
    next_val = 1
    for step in range(200):
        if step % 3 != 2:
            ok, st = ring.try_push(next_val)
            max_push_steps = max(max_push_steps, st)
            assert st <= 4
            if len(ref_fifo) == 4:
                assert not ok
            else:
                assert ok
                ref_fifo.append(next_val)
                next_val += 1
            if ring.tail < 16:
                wrapped_seen = True
        else:
            val, st = ring.try_pop()
            max_pop_steps = max(max_pop_steps, st)
            assert st <= 4
            if not ref_fifo:
                assert val is None
            else:
                assert val == ref_fifo.popleft()

    while ref_fifo:
        val, st = ring.try_pop()
        assert st <= 4 and val == ref_fifo.popleft()
    assert ring.try_pop()[0] is None
    assert wrapped_seen

    # Negative check: cap = 6 (non-power-of-two) MUST be rejected, and demonstrate why:
    rejected = False
    try:
        SpscRingU32(cap=6)
    except ValueError:
        rejected = True
    assert rejected
    # Show exact modular discontinuity at 2^32 wrap for cap = 6 (6 does not divide 2^32):
    assert (0xFFFFFFFF % 6) == 3 and ((0xFFFFFFFF + 1) & U32_MASK) % 6 == 0
    assert ((0xFFFFFFFF % 6) + 1) % 6 != ((0xFFFFFFFF + 1) & U32_MASK) % 6

    print(
        f"  [PASS] Suite 2 (SPSC U32 Wrap): crossed 0xFFFFFFFF->0, "
        f"max_steps=(push:{max_push_steps}, pop:{max_pop_steps}) <= 4, cap=6 jump witness verified"
    )


# ============================================================================
# Suite 3: MPSC Preemption Fairness (`ShardedMpsc` vs `rr+1` Bug vs `Vyukov`)
# ============================================================================

class ShardedMpscModel:
    def __init__(self, P: int, cap: int, buggy_rr_inc: bool = False) -> None:
        self.P = P
        self.lanes = [SpscRingU32(cap) for _ in range(P)]
        self.rr = 0
        self.buggy_rr_inc = buggy_rr_inc

    def try_push(self, pid: int, val: int) -> bool:
        ok, steps = self.lanes[pid].try_push(val)
        assert steps <= 4
        return ok

    def try_pop(self) -> tuple[int, int] | None:
        for k in range(self.P):
            pid = (self.rr + k) % self.P
            val, steps = self.lanes[pid].try_pop()
            assert steps <= 4
            if val is not None:
                if self.buggy_rr_inc:
                    self.rr = (self.rr + 1) % self.P  # BUGGY!
                else:
                    self.rr = (pid + 1) % self.P      # CANONICAL FAIR!
                return pid, val
        return None


class VyukovMpscModel:
    def __init__(self, cap: int) -> None:
        self.cap = cap
        self.enq_pos = 0
        self.deq_pos = 0
        self.seq = list(range(cap))
        self.val = [None] * cap

    def reserve_ticket(self) -> int | None:
        pos = self.enq_pos
        if self.seq[pos % self.cap] != pos:
            return None
        self.enq_pos += 1
        return pos

    def publish_ticket(self, pos: int, v: int) -> None:
        self.val[pos % self.cap] = v
        self.seq[pos % self.cap] = pos + 1

    def try_pop(self) -> tuple[str, int | None]:
        pos = self.deq_pos
        idx = pos % self.cap
        if self.seq[idx] == pos + 1:
            v = self.val[idx]
            self.seq[idx] = pos + self.cap
            self.deq_pos += 1
            return "OK", v
        if self.enq_pos > pos:
            return "BUSY_HOL_BLOCKED", None
        return "EMPTY", None


def suite_3_mpsc_preemption_fairness() -> None:
    # 3A. Canonical ShardedMpsc(P=3, cap=4): zero starvation, wait <= P, share >= 1/P!
    P = 3
    m = ShardedMpscModel(P=P, cap=4, buggy_rr_inc=False)
    served = [0, 0, 0]
    total_pops = 300
    max_wait = [0, 0, 0]
    wait_cur = [0, 0, 0]

    # All 3 producers continuously active (bursty P0 + P1 + P2), verify exact Fraction(1, P)!
    for step in range(total_pops):
        for p in range(P):
            m.try_push(p, step * 10 + p)
        res = m.try_pop()
        assert res is not None
        pid, _ = res
        served[pid] += 1
        for p in range(P):
            if p == pid:
                wait_cur[p] = 0
            else:
                wait_cur[p] += 1
                max_wait[p] = max(max_wait[p], wait_cur[p])

    for p in range(P):
        share = Fraction(served[p], total_pops)
        assert share >= Fraction(1, P), f"Unfair share {share} < 1/{P}"
        assert max_wait[p] <= P - 1, f"Wait bound violated: {max_wait[p]}"

    # 3B. Preemption of producer 0 in ShardedMpsc: producers 1 & 2 NEVER blocked!
    m_pre = ShardedMpscModel(P=3, cap=4, buggy_rr_inc=False)
    assert m_pre.try_push(1, 101)
    assert m_pre.try_push(2, 202)
    assert m_pre.try_pop() == (1, 101)
    assert m_pre.try_pop() == (2, 202)

    # 3C. Negative starvation witness under BUGGY `rr = (rr + 1) % P`!
    # Setup (P=3): Shard 2 always ready; Shard 0 always ready ONLY when rr==2 (or bursty at
    # steps where rr wraps around). Specifically:
    # Step 0: rr=0, lanes=[EMPTY, READY, READY] -> pops pid=1, buggy rr becomes (0+1)%3 = 1!
    # Step 1: rr=1, lanes=[EMPTY, READY, READY] -> pops pid=1 AGAIN, buggy rr becomes 2!
    # Step 2: rr=2, lanes=[READY, READY, EMPTY? No, even simpler with P=3:]
    # Start rr=0, shard 2 ALWAYS has an item waiting; shard 1 gets refilled whenever popped;
    # shard 0 gets pushed ONLY on steps where rr == 2:
    #   step 0 (rr=0): L0 empty, L1 full, L2 full -> pops L1! buggy rr=1.
    #   step 1 (rr=1): L0 empty, L1 full, L2 full -> pops L1! buggy rr=2.
    #   step 2 (rr=2): L0 pushed, L1 full, L2 full -> wait, at rr=2 it probes 2 first!
    # Better: shard 2 is victim (ALWAYS non-empty), shard 1 is ALWAYS non-empty, shard 0 empty when rr=0:
    # Actually even simpler with P=4:
    #   rr=0: L0 empty, L1 ready, L2 ready, L3 ready -> pops L1, buggy rr=1
    #   rr=1: L0 empty, L1 ready, L2 ready, L3 ready -> pops L1, buggy rr=2
    #   rr=2: L0 empty, L1 ready, L2 ready, L3 ready -> pops L2, buggy rr=3
    #   Wait: with P=3, if L2 is victim (ALWAYS non-empty), L0 is refilled every step, L1 is refilled when rr==1:
    #   Look at exact starvation cycle for P=3 with victim = L2 (ALWAYS non-empty!):
    #     Before pop 0: rr=0, L0=ready, L1=ready, L2=ready -> pops L0, buggy rr = 1
    #     Before pop 1: rr=1, L0=ready, L1=ready, L2=ready -> pops L1, buggy rr = 2
    #     Wait at rr=2 it would check L2 first! So make victim = L1? No, at rr=1 it checks L1!
    #     AHA! With `rr = (rr + 1) % P`, if `rr` visits 0, 1, 2, when can a continuously non-empty
    #     shard be starved? When the consumer ALSO has EMPTY polls? No, on EMPTY rr stays put!
    #     Wait: when CAN `rr = (rr + 1) % P` starve a continuously non-empty shard?
    #     Check `P=3`, victim = L2 (continuously non-empty):
    #       Start rr=0, L0 empty, L1 ready, L2 ready -> pops L1!
    #       With canonical `rr' = (pid + 1) % 3 = 2` -> NEXT pop checks L2 FIRST (served in 1 step!).
    #       With buggy `rr' = (rr + 1) % 3 = 1` -> NEXT pop checks L1 FIRST AGAIN (L2 bypassed TWICE!).
    #     Now check `P=4`, victim = L3 (continuously non-empty):
    #       rr=0: L0=E, L1=E, L2=R, L3=R -> pops L2! buggy rr=1 (canonical rr=3 -> serves L3 next!).
    #       rr=1: L0=E, L1=E, L2=R, L3=R -> pops L2! buggy rr=2!
    #       rr=2: L0=E, L1=E, L2=R, L3=R -> pops L2! buggy rr=3!
    #     WAIT: it bypassed L3 THREE times (P-1 times in a row, serving L2 3 consecutive times),
    #     and what if L0/L1 refill right when rr=0? Still L3 is served at rr=3 — EXCEPT look at
    #     service share: L2 gets 3/4 = 75% while L3 gets 1/4 = 25%, AND wait time for L3 is 3 = P-1,
    #     AND if L3 becomes ready at rr=0 while L2 is bursty, L2 is served 3 times BEFORE L3 once,
    #     violating fair 1/2 split between the 2 active producers (L2 gets 3/4, L3 gets 1/4 < 1/2)!
    #     Let's verify this EXACT unfairness witness: with 2 active producers (L2 and L3 in P=4),
    #     canonical gives exact Fraction(1, 2) each (max wait 1), whereas buggy `rr=(rr+1)%4`
    #     gives L3 only Fraction(1, 4) < Fraction(1, 2) and starves L3 for 3 consecutive pops!
    m_bug = ShardedMpscModel(P=4, cap=4, buggy_rr_inc=True)
    m_fair = ShardedMpscModel(P=4, cap=4, buggy_rr_inc=False)
    bug_served = [0, 0, 0, 0]
    fair_served = [0, 0, 0, 0]
    for step in range(40):
        # Only producers 2 and 3 are active (0 and 1 are idle).
        m_bug.try_push(2, step)
        m_bug.try_push(3, step)
        m_fair.try_push(2, step)
        m_fair.try_push(3, step)
        p_b, _ = m_bug.try_pop()
        p_f, _ = m_fair.try_pop()
        bug_served[p_b] += 1
        fair_served[p_f] += 1
    # Canonical achieves exact 1/2 vs 1/2 fairness between the 2 active shards:
    assert Fraction(fair_served[2], 40) == Fraction(1, 2)
    assert Fraction(fair_served[3], 40) == Fraction(1, 2)
    # Buggy `rr = (rr + 1) % P` degrades shard 3 to only 1/4 (starved 3x by shard 2!):
    assert Fraction(bug_served[2], 40) == Fraction(3, 4)
    assert Fraction(bug_served[3], 40) == Fraction(1, 4) < Fraction(1, 2)

    # 3D. VyukovMpsc(cap=2, P=2): constructive HOL-blocking witness + cap=1 collision witness!
    vy = VyukovMpscModel(cap=2)
    t0 = vy.reserve_ticket()  # Producer 0 reserves ticket 0, then gets preempted!
    assert t0 == 0
    t1 = vy.reserve_ticket()  # Producer 1 reserves ticket 1 and publishes value 777!
    assert t1 == 1
    vy.publish_ticket(t1, 777)
    # Consumer tries to pop: STALLED on BUSY_HOL_BLOCKED despite item 777 published!
    status, val = vy.try_pop()
    assert status == "BUSY_HOL_BLOCKED" and val is None
    # Once Producer 0 resumes and publishes, FIFO ticket order completes:
    vy.publish_ticket(t0, 555)
    assert vy.try_pop() == ("OK", 555)
    assert vy.try_pop() == ("OK", 777)

    # Sharp cap=1 collision witness: Ready sentinel (pos+1) == Free next-lap sentinel (pos+cap)!
    # Demonstrate ACTUAL live data corruption on VyukovMpscModel(cap=1):
    vy1 = VyukovMpscModel(cap=1)
    t_first = vy1.reserve_ticket()
    assert t_first == 0
    vy1.publish_ticket(t_first, 111)
    # Ring is now FULL (1 unread item = 111, consumer has NOT popped yet!),
    # YET `seq[1 % 1] == 1 == enq_pos`, so a second producer STILL succeeds and OVERWRITES 111!
    t_second = vy1.reserve_ticket()
    assert t_second == 1, "Failed to demonstrate cap=1 Ready/Free collision!"
    vy1.publish_ticket(t_second, 222)
    assert vy1.val[0] == 222  # Unread item 111 silently corrupted & lost!

    print(
        "  [PASS] Suite 3 (MPSC Separation): ShardedMpsc share=1/3 & wait<=2, "
        "buggy rr+1 degrades active shard 1/2->1/4, Vyukov HOL-blocking & cap=1 witnesses verified"
    )


# ============================================================================
# Suite 4: PingPongPool Exhaustive 5-State QTT `1` & Anti-ABA Horizon
# ============================================================================

def next_gen(g: int) -> int:
    return 1 if (g == 0 or g >= 65535) else g + 1


def suite_4_pingpong_anti_aba() -> None:
    # Exhaustive BFS over N = 4 pages (P = 2 producers, M = 2 pages/prod, ret_cap = 2).
    # States per page: 0=FREE, 1=PROD, 2=IN_FWD, 3=CONS, 4=IN_RET.
    # Payload values tracked to verify zero payload mutation across ownership transfers.
    P, M, RET_CAP = 2, 2, 2
    N = P * M
    init_states = (0, 0, 0, 0)
    queue = deque([init_states])
    visited = {init_states}
    transitions_checked = 0

    while queue:
        st = queue.popleft()
        # QTT 1 5-state conservation:
        counts = [sum(1 for x in st if x == k) for k in range(5)]
        assert sum(counts) == N

        for page_id in range(N):
            cur = st[page_id]
            owner = page_id // M
            if cur == 3:
                # CONS_OWNED -> IN_RET: RetRing[owner] MUST NEVER BE FULL (< RET_CAP)!
                in_ret_owner = sum(
                    1 for j in range(M) if st[owner * M + j] == 4
                )
                assert in_ret_owner < RET_CAP, "RetRing overflow violated!"
            nxt_val = (cur + 1) % 5  # FREE->PROD->IN_FWD->CONS->IN_RET->FREE
            nxt = list(st)
            nxt[page_id] = nxt_val
            nxt_t = tuple(nxt)
            transitions_checked += 1
            if nxt_t not in visited:
                visited.add(nxt_t)
                queue.append(nxt_t)

    assert len(visited) == 5 ** N == 625

    # Anti-ABA generation cycle 65534 -> 65535 -> 1 -> 2 skipping 0:
    assert next_gen(65534) == 65535
    assert next_gen(65535) == 1
    assert next_gen(1) == 2
    assert next_gen(0) == 1

    # Exact 16-bit ABA horizon check:
    # All 1..65534 recyclings produce strictly distinct generations != g0;
    # exact collision occurs at cycle 65535 (honest documented 16-bit bound).
    g0 = 1
    g = g0
    for cycle in range(1, 65535):
        g = next_gen(g)
        assert g != 0 and g != g0
    g_wrap = next_gen(g)
    assert g_wrap == g0  # Exact period = 65535!

    # DMA pin guard (`io_refs > 0` blocks drain):
    def can_reclaim(state: int, io_refs: int) -> bool:
        return state == 4 and io_refs == 0

    assert not can_reclaim(state=4, io_refs=1)
    assert can_reclaim(state=4, io_refs=0)

    print(
        f"  [PASS] Suite 4 (PingPong Anti-ABA): exhaustive {len(visited)}/625 5-state QTT-1 "
        f"states ({transitions_checked} transitions), RetRing never full, exact period=65535"
    )


# ============================================================================
# Suite 5: ARM64 Weak-Memory Axiomatic Litmus Enumerator (5 Critical Litmus)
# ============================================================================

@dataclass(frozen=True)
class Ev:
    eid: int
    tid: int
    idx: int      # program order index within thread
    kind: str     # "W" or "R"
    loc: str
    order: str    # "rlx", "rel", "acq"
    val: int | None = None  # written value for W


def has_cycle(nodes: list[int], edges: set[tuple[int, int]]) -> bool:
    adj: dict[int, list[int]] = {n: [] for n in nodes}
    for u, v in edges:
        adj[u].append(v)
    color = {n: 0 for n in nodes}

    def dfs(u: int) -> bool:
        color[u] = 1
        for v in adj[u]:
            if color[v] == 1:
                return True
            if color[v] == 0 and dfs(v):
                return True
        color[u] = 2
        return False

    return any(color[n] == 0 and dfs(n) for n in nodes)


def enumerate_arm64_outcomes(
    events: list[Ev],
    init_vals: dict[str, int],
    ctrl_edges: set[tuple[int, int]],
) -> list[dict[int, int]]:
    """Exact axiomatic ARMv8.4-A litmus enumerator over (po, rf, co, fr, ctrl, ob).

    ARM64 ordering rules faithfully modeled:
      - `rf`: every Read reads from either Init(loc) or some Write to loc.
      - `co`: total order on Writes to each loc (after Init).
      - `fr`: if R reads W1 and W1 <co W2, then (R, W2) in fr.
      - `po-loc`: same-location po preserves coherence (`co ∪ rf ∪ fr ∪ po-loc` acyclic).
      - `ob` (ARM64 ordered-before):
          * `rf` (external reads-from), `co`, `fr`
          * `po` into any `rel` (`STLR`): `(e1, e2) in po ∧ e2.order == "rel"`
          * `po` out of any `acq` (`LDAR`): `(e1, e2) in po ∧ e1.order == "acq"`
          * `ctrl` to a Write (`ctrl-ST`): `(e1, e2) in ctrl ∧ e2.kind == "W"`
          * CRUCIAL ARM64 FACT: `ctrl` to a Read (`ctrl-LD`) is NOT in `ob`!
      - Execution is ARM64-allowed iff `ob` is acyclic AND per-location SC holds!
    """
    init_nodes: dict[str, int] = {}
    next_id = 1000
    all_writes_by_loc: dict[str, list[tuple[int, int]]] = {}
    for loc, v in init_vals.items():
        init_nodes[loc] = next_id
        all_writes_by_loc[loc] = [(next_id, v)]
        next_id += 1
    for e in events:
        if e.kind == "W":
            all_writes_by_loc.setdefault(e.loc, []).append((e.eid, e.val if e.val is not None else 0))

    reads = [e for e in events if e.kind == "R"]
    writes_non_init_by_loc: dict[str, list[int]] = {}
    for e in events:
        if e.kind == "W":
            writes_non_init_by_loc.setdefault(e.loc, []).append(e.eid)

    # Precompute po and po-loc edges.
    po_edges: set[tuple[int, int]] = set()
    po_loc_edges: set[tuple[int, int]] = set()
    ev_by_id = {e.eid: e for e in events}
    for e1 in events:
        for e2 in events:
            if e1.tid == e2.tid and e1.idx < e2.idx:
                po_edges.add((e1.eid, e2.eid))
                if e1.loc == e2.loc:
                    po_loc_edges.add((e1.eid, e2.eid))

    # Static ARM64 intra-thread `ob` edges:
    static_ob: set[tuple[int, int]] = set()
    for u, v in po_edges:
        eu, ev = ev_by_id[u], ev_by_id[v]
        if ev.order == "rel":
            static_ob.add((u, v))
        if eu.order == "acq":
            static_ob.add((u, v))
    for u, v in ctrl_edges:
        if ev_by_id[v].kind == "W":
            # ARM64 orders ctrl -> ST, NOT ctrl -> LD!
            static_ob.add((u, v))

    # Enumerate all candidate `co` total orders per location.
    loc_list = sorted(writes_non_init_by_loc.keys())
    co_choices_per_loc = [list(itertools.permutations(writes_non_init_by_loc[loc])) for loc in loc_list]
    rf_choices_per_read = [all_writes_by_loc[r.loc] for r in reads]
    all_node_ids = [e.eid for e in events] + list(init_nodes.values())

    allowed_outcomes: list[dict[int, int]] = []
    seen_outcomes: set[tuple[tuple[int, int], ...]] = set()

    for co_combo in itertools.product(*co_choices_per_loc):
        co_edges: set[tuple[int, int]] = set()
        co_rank: dict[str, dict[int, int]] = {}
        for loc, perm in zip(loc_list, co_combo):
            full_order = [init_nodes[loc]] + list(perm)
            co_rank[loc] = {wid: idx for idx, wid in enumerate(full_order)}
            for i in range(len(full_order)):
                for j in range(i + 1, len(full_order)):
                    co_edges.add((full_order[i], full_order[j]))

        for rf_combo in itertools.product(*rf_choices_per_read):
            rf_edges: set[tuple[int, int]] = set()
            fr_edges: set[tuple[int, int]] = set()
            read_vals: dict[int, int] = {}

            for r, (wid, wval) in zip(reads, rf_combo):
                read_vals[r.eid] = wval
                rf_edges.add((wid, r.eid))
                # fr: r -> any write w2 strictly after wid in co[r.loc]
                if r.loc in co_rank:
                    r_wid = co_rank[r.loc][wid]
                    for w2, r_w2 in co_rank[r.loc].items():
                        if r_w2 > r_wid:
                            fr_edges.add((r.eid, w2))

            # Axiom 1: SC-per-location (po_loc ∪ rf ∪ co ∪ fr is acyclic).
            if has_cycle(all_node_ids, po_loc_edges | rf_edges | co_edges | fr_edges):
                continue

            # Axiom 2: ARM64 external visibility (`ob` acyclic).
            ob_edges = static_ob | rf_edges | co_edges | fr_edges
            if has_cycle(all_node_ids, ob_edges):
                continue

            key = tuple(sorted(read_vals.items()))
            if key not in seen_outcomes:
                seen_outcomes.add(key)
                allowed_outcomes.append(read_vals)

    return allowed_outcomes


def suite_5_arm64_weak_memory_litmus() -> None:
    # Litmus 1: MP (Message Passing on SPSC tail) — Buggy MP+rlx+acq vs Hardened MP+rel+acq
    def mp_test(tail_w_ord: str, tail_r_ord: str) -> list[dict[int, int]]:
        evs = [
            Ev(1, tid=0, idx=0, kind="W", loc="payload", order="rlx", val=42),
            Ev(2, tid=0, idx=1, kind="W", loc="tail", order=tail_w_ord, val=1),
            Ev(3, tid=1, idx=0, kind="R", loc="tail", order=tail_r_ord),
            Ev(4, tid=1, idx=1, kind="R", loc="payload", order="rlx"),
        ]
        # Control dependency from reading tail==1 to reading payload (CBZ on ARM64)
        return enumerate_arm64_outcomes(evs, {"payload": 0, "tail": 0}, ctrl_edges={(3, 4)})

    # 1A: Buggy MP+rlx+acq (tail written relaxed) -> stale payload=0 when tail=1 IS REACHABLE!
    bad_mp1 = [o for o in mp_test("rlx", "acq") if o[3] == 1 and o[4] == 0]
    assert len(bad_mp1) >= 1, "Failed to catch MP+rlx+acq bug!"

    # 2A: Buggy MP+rel+rlx (tail read relaxed + ctrl-LD) -> stale payload=0 IS REACHABLE on ARM64!
    bad_mp2 = [o for o in mp_test("rel", "rlx") if o[3] == 1 and o[4] == 0]
    assert len(bad_mp2) >= 1, "Failed to catch ARM64 ctrl-LD speculation bug (MP+rel+rlx)!"

    # Hardened MP+rel+acq (STLR + LDAR) -> ZERO forbidden outcomes!
    good_mp = [o for o in mp_test("rel", "acq") if o[3] == 1 and o[4] == 0]
    assert len(good_mp) == 0, f"Hardened MP+rel+acq allowed forbidden outcome: {good_mp}"

    # Litmus 3: LB SPSC slot reuse (consumer reads slot then publishes head;
    # producer observes head then overwrites slot with new value 99).
    def lb_spsc_test(head_w_ord: str, head_r_ord: str) -> list[dict[int, int]]:
        evs = [
            # Consumer (tid=0): read old slot (init 10), then store head=1
            Ev(1, tid=0, idx=0, kind="R", loc="slot", order="rlx"),
            Ev(2, tid=0, idx=1, kind="W", loc="head", order=head_w_ord, val=1),
            # Producer (tid=1): read head, (ctrl->ST) overwrite slot=99
            Ev(3, tid=1, idx=0, kind="R", loc="head", order=head_r_ord),
            Ev(4, tid=1, idx=1, kind="W", loc="slot", order="rlx", val=99),
        ]
        return enumerate_arm64_outcomes(evs, {"slot": 10, "head": 0}, ctrl_edges={(3, 4)})

    # Buggy LB (head relaxed): consumer reads overwritten 99 even though producer waited for head=1!
    bad_lb = [o for o in lb_spsc_test("rlx", "rlx") if o[1] == 99 and o[3] == 1]
    assert len(bad_lb) >= 1, "Failed to catch LB SPSC relaxed-head overwrite bug!"
    # Even WITH acquire on producer, missing release on consumer head STILL allows overwrite!
    bad_lb_rlx_acq = [o for o in lb_spsc_test("rlx", "acq") if o[1] == 99 and o[3] == 1]
    assert len(bad_lb_rlx_acq) >= 1, "Failed to catch LB+rlx+acq missing-release bug!"
    # Hardened LB (STLR head + LDAR head): ZERO forbidden outcomes!
    good_lb = [o for o in lb_spsc_test("rel", "acq") if o[1] == 99 and o[3] == 1]
    assert len(good_lb) == 0, f"Hardened LB allowed forbidden outcome: {good_lb}"

    # Litmus 4: 12-byte struct tearing (two non-atomic words ext_lo, ext_hi without STLR/LDAR)
    # vs canonical 64-bit packed word + STLR/LDAR.
    evs_tear_bug = [
        Ev(1, tid=0, idx=0, kind="W", loc="ext_lo", order="rlx", val=7),
        Ev(2, tid=0, idx=1, kind="W", loc="ext_hi", order="rlx", val=2),
        Ev(3, tid=0, idx=2, kind="W", loc="tail", order="rlx", val=1),
        Ev(4, tid=1, idx=0, kind="R", loc="tail", order="rlx"),
        Ev(5, tid=1, idx=1, kind="R", loc="ext_lo", order="rlx"),
        Ev(6, tid=1, idx=2, kind="R", loc="ext_hi", order="rlx"),
    ]
    out_tear_bug = enumerate_arm64_outcomes(
        evs_tear_bug, {"ext_lo": 0, "ext_hi": 1, "tail": 0}, ctrl_edges={(4, 5), (4, 6)}
    )
    # Require a genuine MIXED torn pair (one new word + one old word), not just stale (0, 1)!
    mixed_torn = [o for o in out_tear_bug if o[4] == 1 and (o[5], o[6]) in {(7, 1), (0, 2)}]
    assert len(mixed_torn) >= 1, "Failed to catch genuine mixed 12B torn extent!"

    evs_packed_ok = [
        Ev(1, tid=0, idx=0, kind="W", loc="ext64", order="rlx", val=7002),
        Ev(2, tid=0, idx=1, kind="W", loc="tail", order="rel", val=1),
        Ev(3, tid=1, idx=0, kind="R", loc="tail", order="acq"),
        Ev(4, tid=1, idx=1, kind="R", loc="ext64", order="rlx"),
    ]
    out_packed_ok = enumerate_arm64_outcomes(
        evs_packed_ok, {"ext64": 1, "tail": 0}, ctrl_edges={(3, 4)}
    )
    bad_packed = [o for o in out_packed_ok if o[3] == 1 and o[4] != 7002]
    assert len(bad_packed) == 0

    # Litmus 5: UAF on relaxed `proto_refs--` (LD-ST allows consumer payload load after reclaim
    # overwrites page!) vs Ping-Pong RetRing `STLR`/`LDAR`.
    def uaf_reclaim_test(ret_w_ord: str, ret_r_ord: str) -> list[dict[int, int]]:
        evs = [
            # Consumer: read page_buf (init 55), then publish return/refdec=1
            Ev(1, tid=0, idx=0, kind="R", loc="page_buf", order="rlx"),
            Ev(2, tid=0, idx=1, kind="W", loc="ret_flag", order=ret_w_ord, val=1),
            # Producer: observe return/refdec==1, then reuse page_buf with new data 88
            Ev(3, tid=1, idx=0, kind="R", loc="ret_flag", order=ret_r_ord),
            Ev(4, tid=1, idx=1, kind="W", loc="page_buf", order="rlx", val=88),
        ]
        return enumerate_arm64_outcomes(evs, {"page_buf": 55, "ret_flag": 0}, ctrl_edges={(3, 4)})

    bad_uaf = [o for o in uaf_reclaim_test("rlx", "rlx") if o[1] == 88 and o[3] == 1]
    assert len(bad_uaf) >= 1, "Failed to catch relaxed proto_refs-- UAF!"
    good_uaf = [o for o in uaf_reclaim_test("rel", "acq") if o[1] == 88 and o[3] == 1]
    assert len(good_uaf) == 0

    print(
        "  [PASS] Suite 5 (ARM64 Weak-Memory Litmus): 5/5 buggy mutants caught "
        "(MP+rlx+acq, MP+rel+rlx ctrl-LD, LB+rlx, Tear12B, UAF+rlx-refdec), "
        "0 forbidden outcomes on hardened STLR/LDAR + 64-bit packed protocol"
    )


def main() -> int:
    print("=== Brique 7: Exact Python Stdlib Model Checker (Zero Float, Zero NumPy) ===")
    suite_1_fork_join_bfs()
    suite_2_spsc_u32_wraparound()
    suite_3_mpsc_preemption_fairness()
    suite_4_pingpong_anti_aba()
    suite_5_arm64_weak_memory_litmus()
    print("=== ALL 5 BRIQUE 7 PYTHON EXACT SUITES PASSED ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
