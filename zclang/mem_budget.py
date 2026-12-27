"""ZC Ultra-Memory Engine: Exact Integer Phase Memory Overlay, Static RAM Budget
Enforcer (`E5601`), 4-Lock Guarded Remat-vs-Store (`E5602`/`E5603`), Exact
Griewank-Walther Treeverse Checkpointing, and `bitpacked struct` C11 Emitter.

ZERO-FLOAT INVARIANT:
Every sizing computation, alignment calculation, interval overlap proof,
cost/benefit ratio, binomial checkpoint DP, and bit-offset layout in this
module uses strictly exact Python `int` and `fractions.Fraction` arithmetic.
Zero floating-point literals, zero `float()` conversions, and zero `/` ops.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple, Union

from zclang.aara_verifier import AaraCertificateReport
from zclang.ast import (
    ArrayFillExpr,
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
    BinExpr,
    Block,
    BlockYieldStmt,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ClosureExpr,
    DeferStmt,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForEachStmt,
    ForStmt,
    GhostStmt,
    IdentBind,
    IfExpr,
    ImplBlock,
    IndexExpr,
    LetBind,
    LetStmt,
    MatchExpr,
    ParForStmt,
    ParReduceExpr,
    ParallelExpr,
    Program,
    RangeExpr,
    RawBlockExpr,
    RegionExpr,
    ReturnStmt,
    Stmt,
    StructLitExpr,
    SubSliceExpr,
    TernaryExpr,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    UnaryExpr,
    WhileStmt,
)
from zclang.errors import EXIT_AARA, Diagnostic, SourceSpan, ZcError
from zclang.loop_fusion import LoopFusionReport
from zclang.phase_scheduler import PhaseScheduleReport
from zclang.storage_coloring import StorageClass, StorageColorReport
from zclang.typesys import (
    MAX_STATIC_BSS_BYTES,
    EnumTy,
    FixedArrayTy,
    StructTy,
    TupleTy,
    TypeCheckResult,
    c_size_estimate,
    checked_static_byte_size,
    format_byte_size,
)


# ---------------------------------------------------------------------------
# Exact integer helpers
# ---------------------------------------------------------------------------


def _align_up(offset: int, align: int) -> int:
    """Round non-negative `offset` up to the next multiple of positive `align`."""
    if offset < 0:
        raise ValueError(f"offset must be >= 0, got {offset}")
    if align < 1:
        raise ValueError(f"align must be >= 1, got {align}")
    rem = offset % align
    if rem == 0:
        return offset
    return offset + (align - rem)


def _lifetimes_overlap(b1: int, d1: int, b2: int, d2: int) -> bool:
    """Return True iff closed phase intervals `[b1, d1]` and `[b2, d2]` overlap."""
    return b1 <= d2 and b2 <= d1


# ---------------------------------------------------------------------------
# 1. Phase Memory Overlay Planner & Independent Disjointness Verifier
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BufferSpec:
    """Specification of a buffer participating in static phase memory planning."""

    name: str
    size_bytes: int
    align: int = 8
    birth_phase: int = 0
    death_phase: int = 0
    pinned_global: bool = False

    def __post_init__(self) -> None:
        if not self.name or not self.name.strip():
            raise ValueError("BufferSpec.name must be non-empty")
        if self.size_bytes < 0:
            raise ValueError(f"BufferSpec `{self.name}` size_bytes must be >= 0")
        if self.align < 1:
            raise ValueError(f"BufferSpec `{self.name}` align must be >= 1")
        if self.death_phase < self.birth_phase:
            raise ValueError(
                f"BufferSpec `{self.name}` death_phase ({self.death_phase}) "
                f"< birth_phase ({self.birth_phase})"
            )


@dataclass(frozen=True)
class BufferPlacement:
    """Exact byte placement of a buffer in the overlay scratchpad or pinned globals."""

    name: str
    size_bytes: int
    align: int
    birth_phase: int
    death_phase: int
    pinned_global: bool
    offset: int

    @property
    def end_offset(self) -> int:
        return self.offset + self.size_bytes

    def to_dict(self) -> Dict[str, Any]:
        return {
            "name": self.name,
            "size_bytes": self.size_bytes,
            "align": self.align,
            "birth_phase": self.birth_phase,
            "death_phase": self.death_phase,
            "pinned_global": self.pinned_global,
            "offset": self.offset,
            "end_offset": self.end_offset,
        }


@dataclass(frozen=True)
class OverlayPlan:
    """Deterministic physical byte-offset overlay plan for phase buffers."""

    placements: Tuple[BufferPlacement, ...]
    overlay_bytes: int
    pinned_bytes: int
    naive_overlay_bytes: int
    saved_bytes: int
    max_alignment: int
    interference_edges: Tuple[Tuple[str, str], ...]
    strategy: str

    def placement_map(self) -> Dict[str, BufferPlacement]:
        return {p.name: p for p in self.placements}

    def to_dict(self) -> Dict[str, Any]:
        return {
            "overlay_bytes": self.overlay_bytes,
            "pinned_bytes": self.pinned_bytes,
            "naive_overlay_bytes": self.naive_overlay_bytes,
            "saved_bytes": self.saved_bytes,
            "max_alignment": self.max_alignment,
            "strategy": self.strategy,
            "interference_edge_count": len(self.interference_edges),
            "interference_edges": [[a, b] for a, b in self.interference_edges],
            "placements": [p.to_dict() for p in self.placements],
        }


def _find_lowest_aligned_offset(
    size_bytes: int,
    align: int,
    occupied: Sequence[Tuple[int, int]],
) -> int:
    """Find the lowest aligned byte offset >= 0 disjoint from all `occupied` `[lo, hi)` intervals."""
    if size_bytes == 0:
        return 0
    cand = 0
    for lo, hi in sorted(occupied):
        cand = _align_up(cand, align)
        if cand + size_bytes <= lo:
            return cand
        if cand < hi:
            cand = hi
    return _align_up(cand, align)


def _pack_overlaid_order(
    ordered: Sequence[BufferSpec],
    adj: Mapping[str, Tuple[str, ...]],
) -> Tuple[int, Dict[str, int]]:
    """Pack buffers in `ordered` sequence at lowest aligned non-interfering byte offsets."""
    placed_offsets: Dict[str, int] = {}
    size_by_name: Dict[str, int] = {b.name: b.size_bytes for b in ordered}
    peak = 0
    for buf in ordered:
        occupied: List[Tuple[int, int]] = []
        for nb in adj.get(buf.name, ()):
            if nb in placed_offsets:
                nb_size = size_by_name[nb]
                if nb_size > 0:
                    nb_off = placed_offsets[nb]
                    occupied.append((nb_off, nb_off + nb_size))
        off = _find_lowest_aligned_offset(buf.size_bytes, buf.align, occupied)
        placed_offsets[buf.name] = off
        end = off + buf.size_bytes
        if end > peak:
            peak = end
    return peak, placed_offsets


def plan_phase_overlays(buffers: Sequence[BufferSpec]) -> OverlayPlan:
    """Build exact lifetime interference graph and pack non-pinned buffers into minimal overlay RAM."""
    seen_names: Dict[str, int] = {}
    for idx, buf in enumerate(buffers):
        if buf.name in seen_names:
            raise ValueError(f"duplicate BufferSpec name `{buf.name}`")
        seen_names[buf.name] = idx

    pinned_specs = [b for b in buffers if b.pinned_global]
    overlay_specs = [b for b in buffers if not b.pinned_global]

    # Lay out pinned global buffers sequentially with strict alignment
    pinned_cursor = 0
    pinned_offsets: Dict[str, int] = {}
    for b in pinned_specs:
        off = _align_up(pinned_cursor, b.align)
        pinned_offsets[b.name] = off
        pinned_cursor = off + b.size_bytes
    pinned_bytes = pinned_cursor

    # Naive (non-overlaid) aligned footprint for non-pinned buffers
    naive_cursor = 0
    for b in overlay_specs:
        off = _align_up(naive_cursor, b.align)
        naive_cursor = off + b.size_bytes
    naive_overlay_bytes = naive_cursor

    # Build exact lifetime interference graph on non-pinned buffers
    adj_sets: Dict[str, List[str]] = {b.name: [] for b in overlay_specs}
    edges: List[Tuple[str, str]] = []
    n_ov = len(overlay_specs)
    for i in range(n_ov):
        bi = overlay_specs[i]
        for j in range(i + 1, n_ov):
            bj = overlay_specs[j]
            if _lifetimes_overlap(bi.birth_phase, bi.death_phase, bj.birth_phase, bj.death_phase):
                adj_sets[bi.name].append(bj.name)
                adj_sets[bj.name].append(bi.name)
                edges.append((bi.name, bj.name))
    adj: Dict[str, Tuple[str, ...]] = {k: tuple(v) for k, v in adj_sets.items()}

    # Evaluate deterministic DSA packing orderings and select strictly smallest peak bytes
    degree = {k: len(v) for k, v in adj.items()}
    orderings: List[Tuple[str, List[BufferSpec]]] = [
        (
            "largest_first",
            sorted(
                overlay_specs,
                key=lambda b: (-b.size_bytes, -b.align, b.birth_phase, b.death_phase, b.name),
            ),
        ),
        (
            "birth_order",
            sorted(
                overlay_specs,
                key=lambda b: (b.birth_phase, -b.size_bytes, -b.align, b.death_phase, b.name),
            ),
        ),
        (
            "longest_span_first",
            sorted(
                overlay_specs,
                key=lambda b: (
                    -(b.death_phase - b.birth_phase + 1),
                    -b.size_bytes,
                    b.birth_phase,
                    b.name,
                ),
            ),
        ),
        (
            "highest_degree_first",
            sorted(
                overlay_specs,
                key=lambda b: (-degree[b.name], -b.size_bytes, -b.align, b.birth_phase, b.name),
            ),
        ),
        (
            "death_order",
            sorted(
                overlay_specs,
                key=lambda b: (b.death_phase, -b.size_bytes, b.birth_phase, b.name),
            ),
        ),
    ]

    best_peak: Optional[int] = None
    best_offsets: Dict[str, int] = {}
    best_strategy = "empty"
    for strat_name, seq in orderings:
        peak, offsets = _pack_overlaid_order(seq, adj)
        if best_peak is None or peak < best_peak:
            best_peak = peak
            best_offsets = offsets
            best_strategy = strat_name

    overlay_bytes = 0 if best_peak is None else best_peak
    max_alignment = max((b.align for b in overlay_specs), default=1)

    placements: List[BufferPlacement] = []
    for b in buffers:
        off = pinned_offsets[b.name] if b.pinned_global else best_offsets[b.name]
        placements.append(
            BufferPlacement(
                name=b.name,
                size_bytes=b.size_bytes,
                align=b.align,
                birth_phase=b.birth_phase,
                death_phase=b.death_phase,
                pinned_global=b.pinned_global,
                offset=off,
            )
        )

    plan = OverlayPlan(
        placements=tuple(placements),
        overlay_bytes=overlay_bytes,
        pinned_bytes=pinned_bytes,
        naive_overlay_bytes=naive_overlay_bytes,
        saved_bytes=max(0, naive_overlay_bytes - overlay_bytes),
        max_alignment=max_alignment,
        interference_edges=tuple(edges),
        strategy=best_strategy if overlay_specs else "empty",
    )
    if not verify_overlay_disjoint(plan):
        raise RuntimeError("internal error: generated overlay plan failed disjointness verification")
    return plan


def find_overlay_conflicts(plan: OverlayPlan) -> List[str]:
    """Independently check all alignment, bounds, and pairwise overlap disjointness invariants."""
    errors: List[str] = []
    overlaid: List[BufferPlacement] = []
    for p in plan.placements:
        if p.offset < 0:
            errors.append(f"buffer `{p.name}` has negative offset {p.offset}")
        if p.size_bytes < 0:
            errors.append(f"buffer `{p.name}` has negative size {p.size_bytes}")
        if p.align < 1:
            errors.append(f"buffer `{p.name}` has invalid align {p.align}")
        elif p.offset % p.align != 0:
            errors.append(
                f"buffer `{p.name}` offset {p.offset} violates alignment {p.align}"
            )
        if not p.pinned_global:
            if p.offset + p.size_bytes > plan.overlay_bytes:
                errors.append(
                    f"buffer `{p.name}` [{p.offset}, {p.offset + p.size_bytes}) "
                    f"exceeds overlay_bytes={plan.overlay_bytes}"
                )
            overlaid.append(p)

    n = len(overlaid)
    for i in range(n):
        a = overlaid[i]
        if a.size_bytes == 0:
            continue
        a_lo = a.offset
        a_hi = a.offset + a.size_bytes
        for j in range(i + 1, n):
            b = overlaid[j]
            if b.size_bytes == 0:
                continue
            if _lifetimes_overlap(a.birth_phase, a.death_phase, b.birth_phase, b.death_phase):
                b_lo = b.offset
                b_hi = b.offset + b.size_bytes
                if not (a_hi <= b_lo or b_hi <= a_lo):
                    errors.append(
                        f"overlapping-lifetime buffers `{a.name}` [{a_lo}, {a_hi}) "
                        f"and `{b.name}` [{b_lo}, {b_hi}) collide in overlay scratchpad"
                    )
    return errors


def verify_overlay_disjoint(plan: OverlayPlan) -> bool:
    """Return True iff EVERY pair of overlapping-lifetime buffers has strictly disjoint intervals."""
    return len(find_overlay_conflicts(plan)) == 0


# ---------------------------------------------------------------------------
# 1b. MiniMalloc (ASPLOS 2023) Exact 2D (Space x Time) ST-IR Canonical DFS
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class MiniMallocResult:
    """Result of MiniMalloc (ASPLOS 2023) exact canonical DFS 2D overlay packing."""

    plan: OverlayPlan
    greedy_overlay_bytes: int
    minimalloc_overlay_bytes: int
    lower_bound_bytes: int
    dfs_nodes_visited: int
    pruned_by_bound: int
    pruned_by_dominance: int
    used_fallback: bool
    is_provably_optimal: bool

    def to_dict(self) -> Dict[str, Any]:
        return {
            "greedy_overlay_bytes": self.greedy_overlay_bytes,
            "minimalloc_overlay_bytes": self.minimalloc_overlay_bytes,
            "saved_vs_greedy_bytes": max(
                0, self.greedy_overlay_bytes - self.minimalloc_overlay_bytes
            ),
            "lower_bound_bytes": self.lower_bound_bytes,
            "dfs_nodes_visited": self.dfs_nodes_visited,
            "pruned_by_bound": self.pruned_by_bound,
            "pruned_by_dominance": self.pruned_by_dominance,
            "used_fallback": self.used_fallback,
            "is_provably_optimal": self.is_provably_optimal,
            "plan": self.plan.to_dict(),
        }


def _solve_component_minimalloc_dfs(
    comp: Sequence[BufferSpec],
    greedy_offsets: Mapping[str, int],
    remaining_budget: int,
) -> Tuple[int, Dict[str, int], int, int, int, int, bool]:
    """Run MiniMalloc canonical gravity DFS on a single interference connected component.

    Returns:
      `(best_peak, best_offsets, lower_bound, nodes_visited, pruned_bound, pruned_dom, hit_cap)`.
    """
    ordered = sorted(
        comp,
        key=lambda b: (
            -b.size_bytes,
            -(b.death_phase - b.birth_phase + 1),
            b.birth_phase,
            b.name,
        ),
    )
    n = len(ordered)
    if n == 0:
        return 0, {}, 0, 0, 0, 0, False
    if n == 1:
        b0 = ordered[0]
        return b0.size_bytes, {b0.name: 0}, b0.size_bytes, 0, 0, 0, False

    sizes = [b.size_bytes for b in ordered]
    aligns = [b.align for b in ordered]
    births = [b.birth_phase for b in ordered]
    deaths = [b.death_phase for b in ordered]

    adj_lists: List[List[int]] = [[] for _ in range(n)]
    adj_masks: List[int] = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if _lifetimes_overlap(births[i], deaths[i], births[j], deaths[j]):
                adj_lists[i].append(j)
                adj_lists[j].append(i)
                adj_masks[i] |= 1 << j
                adj_masks[j] |= 1 << i

    # Critical time-slice spatial lower bound: max simultaneous live bytes at any birth_phase
    crit_times = sorted(set(births))
    time_live_indices: List[Tuple[int, ...]] = []
    time_live_masks: List[int] = []
    comp_lb = max(sizes)
    for t in crit_times:
        idxs = tuple(i for i in range(n) if births[i] <= t <= deaths[i])
        mask_t = 0
        vol_t = 0
        for i in idxs:
            mask_t |= 1 << i
            vol_t += sizes[i]
        time_live_indices.append(idxs)
        time_live_masks.append(mask_t)
        if vol_t > comp_lb:
            comp_lb = vol_t

    # Warm-start from deterministic greedy solution (guarantees peak <= greedy always!)
    best_off_arr = [greedy_offsets[b.name] for b in ordered]
    best_peak = max(best_off_arr[i] + sizes[i] for i in range(n))
    if best_peak <= comp_lb or remaining_budget <= 0:
        return (
            best_peak,
            {ordered[i].name: best_off_arr[i] for i in range(n)},
            comp_lb,
            0,
            0,
            0,
            remaining_budget <= 0 and best_peak > comp_lb,
        )

    full_mask = (1 << n) - 1
    offsets = [0] * n
    seen_best_peak: Dict[Tuple[int, Tuple[Tuple[int, int], ...]], int] = {}

    nodes_visited = 0
    pruned_bound = 0
    pruned_dom = 0
    hit_cap = False

    def _dfs(
        placed_mask: int,
        cur_peak: int,
        last_offset: int,
        last_idx: int,
    ) -> None:
        nonlocal best_peak, best_off_arr, nodes_visited, pruned_bound, pruned_dom, hit_cap
        if hit_cap or best_peak <= comp_lb:
            return
        nodes_visited += 1
        if nodes_visited > remaining_budget:
            hit_cap = True
            return

        if placed_mask == full_mask:
            if cur_peak < best_peak:
                best_peak = cur_peak
                best_off_arr = list(offsets)
            return

        unplaced_mask = full_mask ^ placed_mask

        # Dominated-solution elimination via active frontier memoization
        frontier: List[Tuple[int, int]] = []
        pm = placed_mask
        while pm:
            lsb = pm & -pm
            p = lsb.bit_length() - 1
            if adj_masks[p] & unplaced_mask:
                frontier.append((p, offsets[p]))
            pm ^= lsb
        state_key = (placed_mask, tuple(frontier))
        prev_seen = seen_best_peak.get(state_key)
        if prev_seen is not None and cur_peak >= prev_seen:
            pruned_dom += 1
            return
        seen_best_peak[state_key] = cur_peak

        # Compute exact lowest feasible aligned offset for every unplaced buffer
        lows: Dict[int, int] = {}
        um = unplaced_mask
        while um:
            lsb = um & -um
            u = lsb.bit_length() - 1
            occ: List[Tuple[int, int]] = []
            for nb in adj_lists[u]:
                if (placed_mask >> nb) & 1:
                    o_nb = offsets[nb]
                    occ.append((o_nb, o_nb + sizes[nb]))
            lu = _find_lowest_aligned_offset(sizes[u], aligns[u], occ)
            # Single-buffer spatial lower bound
            if lu + sizes[u] >= best_peak:
                pruned_bound += 1
                return
            # Canonical gravity fixed-point pruning: if u sits strictly below last_offset
            # with zero overlap against [last_offset, inf), u can never be pushed >= last_offset
            if lu + sizes[u] <= last_offset:
                pruned_dom += 1
                return
            lows[u] = lu
            um ^= lsb

        # Multi-buffer time-slice spatial lower-bound pruning
        for idxs_t, mask_t in zip(time_live_indices, time_live_masks):
            unp_t = mask_t & unplaced_mask
            if unp_t == 0:
                continue
            min_low_t: Optional[int] = None
            sum_unp_t = 0
            for i in idxs_t:
                if (unp_t >> i) & 1:
                    li = lows[i]
                    if min_low_t is None or li < min_low_t:
                        min_low_t = li
                    sum_unp_t += sizes[i]
            assert min_low_t is not None
            placed_above_t = 0
            for i in idxs_t:
                if (placed_mask >> i) & 1:
                    end_i = offsets[i] + sizes[i]
                    if end_i > min_low_t:
                        start_i = offsets[i] if offsets[i] > min_low_t else min_low_t
                        placed_above_t += end_i - start_i
            if min_low_t + placed_above_t + sum_unp_t >= best_peak:
                pruned_bound += 1
                return

        # Canonical monotonic branching: (low[u], u) > (last_offset, last_idx)
        cands: List[Tuple[int, int, int]] = []
        for u, lu in lows.items():
            if lu > last_offset or (lu == last_offset and u > last_idx):
                cands.append((lu, -sizes[u], u))
        cands.sort()

        for lu, _, u in cands:
            if hit_cap or best_peak <= comp_lb:
                break
            if lu + sizes[u] >= best_peak:
                pruned_bound += 1
                continue
            offsets[u] = lu
            nxt_peak = lu + sizes[u]
            if cur_peak > nxt_peak:
                nxt_peak = cur_peak
            _dfs(placed_mask | (1 << u), nxt_peak, lu, u)

    _dfs(0, 0, 0, -1)
    return (
        best_peak,
        {ordered[i].name: best_off_arr[i] for i in range(n)},
        comp_lb,
        nodes_visited,
        pruned_bound,
        pruned_dom,
        hit_cap,
    )


def pack_overlays_minimalloc(
    buffers: Sequence[BufferSpec],
    *,
    max_dfs_nodes: int = 20000,
) -> MiniMallocResult:
    """MiniMalloc (ASPLOS 2023) exact 2D (space x time) ST-IR overlay packer.

    Combines:
      1. Connected-component decomposition of the lifetime interference graph.
      2. Deterministic multi-heuristic greedy warm-start (strictly guarantees
         `minimalloc_overlay_bytes <= greedy_overlay_bytes`, even under fallback!).
      3. Exact canonical gravity DFS with time-slice spatial lower-bound pruning
         and frontier dominated-solution elimination.
      4. Deterministic fallback to best-found / greedy solution if `max_dfs_nodes`
         is reached.
    """
    if max_dfs_nodes < 0:
        raise ValueError(f"max_dfs_nodes must be >= 0, got {max_dfs_nodes}")

    greedy_plan = plan_phase_overlays(buffers)
    greedy_map = greedy_plan.placement_map()
    greedy_offsets = {name: pl.offset for name, pl in greedy_map.items()}
    greedy_peak = greedy_plan.overlay_bytes

    overlay_specs = [b for b in buffers if not b.pinned_global]
    nonzero_specs = [b for b in overlay_specs if b.size_bytes > 0]

    # Partition non-zero non-pinned buffers into interference connected components
    n_nz = len(nonzero_specs)
    visited = [False] * n_nz
    components: List[List[BufferSpec]] = []
    for i in range(n_nz):
        if visited[i]:
            continue
        stack = [i]
        visited[i] = True
        comp: List[BufferSpec] = []
        while stack:
            cur = stack.pop()
            bc = nonzero_specs[cur]
            comp.append(bc)
            for j in range(n_nz):
                if not visited[j]:
                    bj = nonzero_specs[j]
                    if _lifetimes_overlap(
                        bc.birth_phase, bc.death_phase, bj.birth_phase, bj.death_phase
                    ):
                        visited[j] = True
                        stack.append(j)
        components.append(comp)

    final_offsets: Dict[str, int] = {b.name: 0 for b in overlay_specs if b.size_bytes == 0}
    total_nodes = 0
    total_pruned_bound = 0
    total_pruned_dom = 0
    global_lb = 0
    any_fallback = False
    final_peak = 0

    for comp in components:
        rem = max(0, max_dfs_nodes - total_nodes)
        c_peak, c_offs, c_lb, c_nodes, c_pb, c_pd, c_cap = _solve_component_minimalloc_dfs(
            comp, greedy_offsets, rem
        )
        final_offsets.update(c_offs)
        total_nodes += c_nodes
        total_pruned_bound += c_pb
        total_pruned_dom += c_pd
        if c_lb > global_lb:
            global_lb = c_lb
        if c_peak > final_peak:
            final_peak = c_peak
        if c_cap:
            any_fallback = True

    if not overlay_specs:
        strategy = "empty"
    elif any_fallback:
        strategy = (
            "minimalloc_bounded"
            if final_peak < greedy_peak
            else f"minimalloc_fallback_{greedy_plan.strategy}"
        )
    else:
        strategy = "minimalloc_exact"

    placements: List[BufferPlacement] = []
    for b in buffers:
        off = greedy_offsets[b.name] if b.pinned_global else final_offsets[b.name]
        placements.append(
            BufferPlacement(
                name=b.name,
                size_bytes=b.size_bytes,
                align=b.align,
                birth_phase=b.birth_phase,
                death_phase=b.death_phase,
                pinned_global=b.pinned_global,
                offset=off,
            )
        )

    plan = OverlayPlan(
        placements=tuple(placements),
        overlay_bytes=final_peak,
        pinned_bytes=greedy_plan.pinned_bytes,
        naive_overlay_bytes=greedy_plan.naive_overlay_bytes,
        saved_bytes=max(0, greedy_plan.naive_overlay_bytes - final_peak),
        max_alignment=greedy_plan.max_alignment,
        interference_edges=greedy_plan.interference_edges,
        strategy=strategy,
    )
    if not verify_overlay_disjoint(plan):
        raise RuntimeError(
            "internal error: MiniMalloc overlay plan failed disjointness verification"
        )
    if plan.overlay_bytes > greedy_peak:
        raise RuntimeError(
            f"internal error: MiniMalloc peak {plan.overlay_bytes} exceeded greedy {greedy_peak}"
        )

    return MiniMallocResult(
        plan=plan,
        greedy_overlay_bytes=greedy_peak,
        minimalloc_overlay_bytes=plan.overlay_bytes,
        lower_bound_bytes=global_lb,
        dfs_nodes_visited=total_nodes,
        pruned_by_bound=total_pruned_bound,
        pruned_by_dominance=total_pruned_dom,
        used_fallback=any_fallback,
        is_provably_optimal=(not any_fallback) or (plan.overlay_bytes == global_lb),
    )


# ---------------------------------------------------------------------------
# 2. Static RAM Budget Enforcer (`#[ram_budget(...)]`, E5601)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RamBudgetReport:
    """Byte-exact static RAM budget verification result and memory map."""

    static_globals_bytes: int
    pinned_globals_bytes: int
    overlay_bytes: int
    worst_call_stack_bytes: int
    total_bytes: int
    budget_bytes: int
    headroom_bytes: int
    overflow_bytes: int
    overlay_plan: OverlayPlan
    diagnostics: Tuple[Diagnostic, ...]
    overlays_emitted: bool = True
    theoretical_overlay_bytes: int = -1
    emitted_ram_bytes: int = -1
    actual_emitted_bytes: int = -1
    overlay_saved_bytes: int = -1

    def __post_init__(self) -> None:
        if self.theoretical_overlay_bytes < 0:
            object.__setattr__(self, "theoretical_overlay_bytes", self.overlay_plan.overlay_bytes)
        if self.emitted_ram_bytes < 0:
            object.__setattr__(self, "emitted_ram_bytes", self.total_bytes)
        if self.actual_emitted_bytes < 0:
            object.__setattr__(self, "actual_emitted_bytes", self.emitted_ram_bytes)
        if self.overlay_saved_bytes < 0:
            saved = self.overlay_plan.saved_bytes if self.overlays_emitted else 0
            object.__setattr__(self, "overlay_saved_bytes", saved)

    @property
    def is_ok(self) -> bool:
        return not any(d.is_error() for d in self.diagnostics)

    def memory_map_sections(self) -> List[Dict[str, Any]]:
        sections: List[Dict[str, Any]] = []
        cursor = 0
        sections.append(
            {
                "section": "static_globals",
                "start_byte": cursor,
                "end_byte": cursor + self.static_globals_bytes,
                "size_bytes": self.static_globals_bytes,
            }
        )
        cursor += self.static_globals_bytes
        if self.pinned_globals_bytes > 0:
            sections.append(
                {
                    "section": "pinned_globals",
                    "start_byte": cursor,
                    "end_byte": cursor + self.pinned_globals_bytes,
                    "size_bytes": self.pinned_globals_bytes,
                }
            )
            cursor += self.pinned_globals_bytes
        overlay_base = cursor
        sections.append(
            {
                "section": (
                    "phase_overlay_scratchpad"
                    if self.overlays_emitted
                    else "unoverlaid_phase_buffers"
                ),
                "start_byte": overlay_base,
                "end_byte": overlay_base + self.overlay_bytes,
                "size_bytes": self.overlay_bytes,
                "overlays_emitted": self.overlays_emitted,
                "buffers": [
                    {
                        "name": p.name,
                        "abs_start": overlay_base + p.offset,
                        "abs_end": overlay_base + p.end_offset,
                        "rel_offset": p.offset,
                        "size_bytes": p.size_bytes,
                        "align": p.align,
                        "phases": [p.birth_phase, p.death_phase],
                    }
                    for p in self.overlay_plan.placements
                    if not p.pinned_global
                ],
            }
        )
        cursor += self.overlay_bytes
        sections.append(
            {
                "section": "worst_call_stack",
                "start_byte": cursor,
                "end_byte": cursor + self.worst_call_stack_bytes,
                "size_bytes": self.worst_call_stack_bytes,
            }
        )
        return sections

    def to_dict(self) -> Dict[str, Any]:
        return {
            "status": "ok" if self.is_ok else "error",
            "static_globals_bytes": self.static_globals_bytes,
            "pinned_globals_bytes": self.pinned_globals_bytes,
            "overlay_bytes": self.overlay_bytes,
            "theoretical_overlay_bytes": self.theoretical_overlay_bytes,
            "naive_overlay_bytes": self.overlay_plan.naive_overlay_bytes,
            "worst_call_stack_bytes": self.worst_call_stack_bytes,
            "total_bytes": self.total_bytes,
            "emitted_ram_bytes": self.emitted_ram_bytes,
            "actual_emitted_bytes": self.actual_emitted_bytes,
            "budget_bytes": self.budget_bytes,
            "headroom_bytes": self.headroom_bytes,
            "overflow_bytes": self.overflow_bytes,
            "overlays_emitted": self.overlays_emitted,
            "overlay_saved_bytes": self.overlay_saved_bytes,
            "memory_map": self.memory_map_sections(),
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }

    def format_human(self) -> str:
        lines: List[str] = [
            f"Static RAM Budget Report: {'PASS' if self.is_ok else 'FAIL [E5601]'}",
            f"  static_globals   : {self.static_globals_bytes} B",
        ]
        if self.pinned_globals_bytes > 0:
            lines.append(f"  pinned_globals   : {self.pinned_globals_bytes} B")
        if self.overlays_emitted:
            ov_note = (
                f"saved {self.overlay_saved_bytes} B vs naive {self.overlay_plan.naive_overlay_bytes} B; "
                f"emitted union"
            )
        else:
            ov_note = (
                f"overlays NOT emitted; saved 0 B vs naive {self.overlay_plan.naive_overlay_bytes} B, "
                f"theoretical overlay {self.theoretical_overlay_bytes} B"
            )
        lines.extend(
            [
                f"  phase_overlay    : {self.overlay_bytes} B ({ov_note})",
                f"  worst_call_stack : {self.worst_call_stack_bytes} B",
                f"  ----------------------------------------",
                f"  actual_emitted   : {self.actual_emitted_bytes} B (overlay_saved: {self.overlay_saved_bytes} B)",
                f"  total_bytes      : {self.total_bytes} B",
                f"  budget_bytes     : {self.budget_bytes} B",
            ]
        )
        if self.is_ok:
            lines.append(f"  headroom_bytes   : {self.headroom_bytes} B")
        else:
            lines.append(f"  overflow_bytes   : {self.overflow_bytes} B (exceeds budget)")
        lines.append("  Memory Map:")
        for sec in self.memory_map_sections():
            lines.append(
                f"    [{sec['start_byte']:>8} .. {sec['end_byte']:>8}) "
                f"{sec['section']} ({sec['size_bytes']} B)"
            )
            for b in sec.get("buffers", ()):
                lines.append(
                    f"      + [{b['abs_start']:>8} .. {b['abs_end']:>8}) "
                    f"{b['name']} (rel=+{b['rel_offset']}, {b['size_bytes']} B, align={b['align']}, "
                    f"phases={b['phases'][0]}..{b['phases'][1]})"
                )
        return "\n".join(lines)


def verify_ram_budget(
    plan: OverlayPlan,
    static_globals_bytes: int,
    worst_call_stack_bytes: int,
    budget_bytes: int,
    *,
    overlays_emitted: bool = True,
) -> RamBudgetReport:
    """Verify exact static RAM total against `budget_bytes` (returns E5601 if exceeded even by 1 byte).

    When `overlays_emitted=False`, NO overlay savings are credited: every non-pinned buffer is
    charged its full un-overlaid (`naive_overlay_bytes`) size so `#[ram_budget]` never falsely passes.
    """
    if static_globals_bytes < 0:
        raise ValueError(f"static_globals_bytes must be >= 0, got {static_globals_bytes}")
    if worst_call_stack_bytes < 0:
        raise ValueError(f"worst_call_stack_bytes must be >= 0, got {worst_call_stack_bytes}")
    if budget_bytes < 0:
        raise ValueError(f"budget_bytes must be >= 0, got {budget_bytes}")

    charged_overlay_bytes = plan.overlay_bytes if overlays_emitted else plan.naive_overlay_bytes
    actual_saved_bytes = plan.saved_bytes if overlays_emitted else 0
    total_bytes = (
        static_globals_bytes
        + plan.pinned_bytes
        + charged_overlay_bytes
        + worst_call_stack_bytes
    )
    headroom = budget_bytes - total_bytes
    overflow = max(0, total_bytes - budget_bytes)

    diags: List[Diagnostic] = []
    if total_bytes > budget_bytes:
        diags.append(
            Diagnostic(
                code="E5601",
                severity="error",
                kind="ram_budget_exceeded",
                message=(
                    f"static RAM footprint {total_bytes} B exceeds #[ram_budget({budget_bytes})] "
                    f"by {overflow} B"
                ),
                hint=(
                    "Overlay disjoint phase buffers, pack structs with `bitpacked struct`, "
                    "compress constant LUTs with `zc pack`, or rematerialize pure DRAM-spilling nodes."
                ),
                facts={
                    "static_globals_bytes": static_globals_bytes,
                    "pinned_globals_bytes": plan.pinned_bytes,
                    "overlay_bytes": charged_overlay_bytes,
                    "theoretical_overlay_bytes": plan.overlay_bytes,
                    "naive_overlay_bytes": plan.naive_overlay_bytes,
                    "overlays_emitted": overlays_emitted,
                    "overlay_saved_bytes": actual_saved_bytes,
                    "worst_call_stack_bytes": worst_call_stack_bytes,
                    "total_bytes": total_bytes,
                    "emitted_ram_bytes": total_bytes,
                    "actual_emitted_bytes": total_bytes,
                    "budget_bytes": budget_bytes,
                    "overflow_bytes": overflow,
                },
            )
        )

    return RamBudgetReport(
        static_globals_bytes=static_globals_bytes,
        pinned_globals_bytes=plan.pinned_bytes,
        overlay_bytes=charged_overlay_bytes,
        worst_call_stack_bytes=worst_call_stack_bytes,
        total_bytes=total_bytes,
        budget_bytes=budget_bytes,
        headroom_bytes=headroom,
        overflow_bytes=overflow,
        overlay_plan=plan,
        diagnostics=tuple(diags),
        overlays_emitted=overlays_emitted,
        theoretical_overlay_bytes=plan.overlay_bytes,
        emitted_ram_bytes=total_bytes,
        actual_emitted_bytes=total_bytes,
        overlay_saved_bytes=actual_saved_bytes,
    )


# ---------------------------------------------------------------------------
# 3. 4-Lock Safe Guarded Remat-vs-Store (`E5602`, `E5603`, `E5601`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RematNode:
    """Computation node evaluated by the 4-lock safe rematerialization planner."""

    name: str
    size_bytes: int
    is_deterministic_pure: bool
    inputs_mutated_before_last_use: bool
    fan_out_reads: int
    recompute_cycles_per_elem: int
    num_elems: int
    dram_miss_cycles_per_elem: int
    explicit_virtual: bool = False

    def __post_init__(self) -> None:
        if not self.name or not self.name.strip():
            raise ValueError("RematNode.name must be non-empty")
        if self.size_bytes < 0:
            raise ValueError(f"RematNode `{self.name}` size_bytes must be >= 0")
        if self.fan_out_reads < 0:
            raise ValueError(f"RematNode `{self.name}` fan_out_reads must be >= 0")
        if self.recompute_cycles_per_elem < 0:
            raise ValueError(f"RematNode `{self.name}` recompute_cycles_per_elem must be >= 0")
        if self.num_elems < 0:
            raise ValueError(f"RematNode `{self.name}` num_elems must be >= 0")
        if self.dram_miss_cycles_per_elem < 0:
            raise ValueError(f"RematNode `{self.name}` dram_miss_cycles_per_elem must be >= 0")


@dataclass(frozen=True)
class RematDecision:
    """Transparent per-node store-vs-remat decision."""

    name: str
    action: str  # "store" | "remat" | "rejected"
    size_bytes: int
    saved_bytes: int
    added_cycles_per_elem: int
    total_added_cycles: int
    reason: str
    error_code: Optional[str] = None

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "name": self.name,
            "action": self.action,
            "size_bytes": self.size_bytes,
            "saved_bytes": self.saved_bytes,
            "added_cycles_per_elem": self.added_cycles_per_elem,
            "total_added_cycles": self.total_added_cycles,
            "reason": self.reason,
        }
        if self.error_code is not None:
            d["error_code"] = self.error_code
        return d


@dataclass(frozen=True)
class RematPlan:
    """Complete guarded rematerialization plan with transparent reporting and diagnostics."""

    decisions: Tuple[RematDecision, ...]
    initial_ram_bytes: int
    final_ram_bytes: int
    ram_budget_bytes: int
    sram_l1_bytes: int
    max_overhead_factor: int
    total_saved_bytes: int
    total_added_cycles: int
    diagnostics: Tuple[Diagnostic, ...]

    @property
    def is_ok(self) -> bool:
        return not any(d.is_error() for d in self.diagnostics)

    def decision_map(self) -> Dict[str, RematDecision]:
        return {d.name: d for d in self.decisions}

    def to_dict(self) -> Dict[str, Any]:
        return {
            "status": "ok" if self.is_ok else "error",
            "initial_ram_bytes": self.initial_ram_bytes,
            "final_ram_bytes": self.final_ram_bytes,
            "ram_budget_bytes": self.ram_budget_bytes,
            "sram_l1_bytes": self.sram_l1_bytes,
            "max_overhead_factor": self.max_overhead_factor,
            "total_saved_bytes": self.total_saved_bytes,
            "total_added_cycles": self.total_added_cycles,
            "decisions": [d.to_dict() for d in self.decisions],
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }

    def format_human(self) -> str:
        lines: List[str] = [
            f"Guarded Remat-vs-Store Plan: {'PASS' if self.is_ok else 'FAIL'}",
            f"  RAM: {self.initial_ram_bytes} B -> {self.final_ram_bytes} B "
            f"(budget={self.ram_budget_bytes} B, sram_l1={self.sram_l1_bytes} B, saved={self.total_saved_bytes} B)",
            f"  Added recompute cycles: {self.total_added_cycles}",
        ]
        for dec in self.decisions:
            err_tag = f" [{dec.error_code}]" if dec.error_code else ""
            lines.append(
                f"  - {dec.name}: {dec.action.upper()}{err_tag} "
                f"(size={dec.size_bytes} B, saved={dec.saved_bytes} B, "
                f"+{dec.added_cycles_per_elem} cyc/elem, reason={dec.reason})"
            )
        return "\n".join(lines)


def plan_remat_guarded(
    nodes: Sequence[RematNode],
    ram_budget_bytes: int,
    sram_l1_bytes: int,
    *,
    max_overhead_factor: int = 4,
) -> RematPlan:
    """Enforce all 4 safety locks on rematerialization (`E5602`, `E5603`, `E5601`).

    Lock 1 (Purity & Immutability):
      Reject `@virtual` if impure or inputs mutated before last use (`E5602`);
      never auto-remat impure or mutated-input nodes.
    Lock 2 (Never Silent):
      Never auto-remat non-`@virtual` nodes when RAM already fits within
      `ram_budget_bytes`. Always emit transparent per-node decision logs.
    Lock 3 (No O(N)->O(N^2) Fan-Out Explosion):
      Reject `@virtual` with `E5603` (and skip auto-remat) when
      `fan_out_reads * recompute_cycles_per_elem > dram_miss_cycles_per_elem * max_overhead_factor`.
    Lock 4 (SRAM vs DRAM Rule):
      Never auto-remat a node with `size_bytes <= sram_l1_bytes` when small
      nodes fit inside `sram_l1_bytes`, avoiding CPU/battery waste on MCUs.
    """
    if ram_budget_bytes < 0:
        raise ValueError(f"ram_budget_bytes must be >= 0, got {ram_budget_bytes}")
    if sram_l1_bytes < 0:
        raise ValueError(f"sram_l1_bytes must be >= 0, got {sram_l1_bytes}")
    if max_overhead_factor < 1:
        raise ValueError(f"max_overhead_factor must be >= 1, got {max_overhead_factor}")

    seen: Dict[str, int] = {}
    for idx, n in enumerate(nodes):
        if n.name in seen:
            raise ValueError(f"duplicate RematNode name `{n.name}`")
        seen[n.name] = idx

    initial_ram = sum(n.size_bytes for n in nodes)
    diags: List[Diagnostic] = []
    decision_by_name: Dict[str, RematDecision] = {}

    # Track non-virtual remaining nodes after processing explicit `@virtual`
    auto_pool: List[RematNode] = []
    current_ram = initial_ram

    for node in nodes:
        recomp_per_elem = node.fan_out_reads * node.recompute_cycles_per_elem
        total_recomp = recomp_per_elem * node.num_elems
        max_allowed_per_elem = node.dram_miss_cycles_per_elem * max_overhead_factor
        max_allowed_total = max_allowed_per_elem * node.num_elems
        impure_or_mutated = (not node.is_deterministic_pure) or node.inputs_mutated_before_last_use
        fanout_explodes = recomp_per_elem > max_allowed_per_elem

        if node.explicit_virtual:
            # Lock 1 check on explicit `@virtual`
            if impure_or_mutated:
                why = (
                    "not deterministically pure"
                    if not node.is_deterministic_pure
                    else "inputs mutated before last use"
                )
                diags.append(
                    Diagnostic(
                        code="E5602",
                        severity="error",
                        kind="remat_impure_or_mutated",
                        message=(
                            f"Lock 1 rejected `@virtual` node `{node.name}`: {why}"
                        ),
                        hint=(
                            "Remove `@virtual` to store the buffer in RAM, or make the "
                            "computation pure over immutable inputs."
                        ),
                        facts={
                            "node": node.name,
                            "is_deterministic_pure": node.is_deterministic_pure,
                            "inputs_mutated_before_last_use": node.inputs_mutated_before_last_use,
                        },
                    )
                )
                decision_by_name[node.name] = RematDecision(
                    name=node.name,
                    action="rejected",
                    size_bytes=node.size_bytes,
                    saved_bytes=0,
                    added_cycles_per_elem=0,
                    total_added_cycles=0,
                    reason="lock1_rejected_impure_or_mutated",
                    error_code="E5602",
                )
                continue

            # Lock 3 check on explicit `@virtual`
            if fanout_explodes:
                diags.append(
                    Diagnostic(
                        code="E5603",
                        severity="error",
                        kind="remat_fanout_explosion",
                        message=(
                            f"Lock 3 rejected `@virtual` node `{node.name}`: "
                            f"recompute cost {recomp_per_elem} cycles/elem "
                            f"(fan_out={node.fan_out_reads} * {node.recompute_cycles_per_elem}) "
                            f"exceeds allowed {max_allowed_per_elem} cycles/elem "
                            f"({max_overhead_factor} * dram_miss={node.dram_miss_cycles_per_elem})"
                        ),
                        hint=(
                            "Store this high-fan-out value in overlaid RAM, fuse consumer loops "
                            "to reduce `fan_out_reads`, or use Treeverse checkpointing."
                        ),
                        facts={
                            "node": node.name,
                            "fan_out_reads": node.fan_out_reads,
                            "recompute_cycles_per_elem": node.recompute_cycles_per_elem,
                            "total_recompute_cycles": total_recomp,
                            "dram_miss_cycles_per_elem": node.dram_miss_cycles_per_elem,
                            "max_overhead_factor": max_overhead_factor,
                            "max_allowed_cycles": max_allowed_total,
                        },
                    )
                )
                decision_by_name[node.name] = RematDecision(
                    name=node.name,
                    action="rejected",
                    size_bytes=node.size_bytes,
                    saved_bytes=0,
                    added_cycles_per_elem=0,
                    total_added_cycles=0,
                    reason="lock3_rejected_fanout_explosion",
                    error_code="E5603",
                )
                continue

            # Valid explicit `@virtual` node -> rematerialize transparently
            current_ram -= node.size_bytes
            decision_by_name[node.name] = RematDecision(
                name=node.name,
                action="remat",
                size_bytes=node.size_bytes,
                saved_bytes=node.size_bytes,
                added_cycles_per_elem=recomp_per_elem,
                total_added_cycles=total_recomp,
                reason="explicit_virtual",
            )
        else:
            auto_pool.append(node)

    # Lock 2: Never silent! If current_ram <= ram_budget_bytes, store ALL non-virtual nodes
    if current_ram <= ram_budget_bytes:
        for node in auto_pool:
            decision_by_name[node.name] = RematDecision(
                name=node.name,
                action="store",
                size_bytes=node.size_bytes,
                saved_bytes=0,
                added_cycles_per_elem=0,
                total_added_cycles=0,
                reason="lock2_within_ram_budget",
            )
    else:
        # First filter Lock 1 (purity/immutability) and Lock 3 (fan-out explosion)
        pure_non_exploding: List[RematNode] = []
        for node in auto_pool:
            impure_or_mutated = (
                (not node.is_deterministic_pure) or node.inputs_mutated_before_last_use
            )
            recomp_per_elem = node.fan_out_reads * node.recompute_cycles_per_elem
            max_allowed_per_elem = node.dram_miss_cycles_per_elem * max_overhead_factor
            fanout_explodes = recomp_per_elem > max_allowed_per_elem

            if impure_or_mutated:
                decision_by_name[node.name] = RematDecision(
                    name=node.name,
                    action="store",
                    size_bytes=node.size_bytes,
                    saved_bytes=0,
                    added_cycles_per_elem=0,
                    total_added_cycles=0,
                    reason="lock1_impure_or_mutated_ineligible",
                )
            elif fanout_explodes:
                decision_by_name[node.name] = RematDecision(
                    name=node.name,
                    action="store",
                    size_bytes=node.size_bytes,
                    saved_bytes=0,
                    added_cycles_per_elem=0,
                    total_added_cycles=0,
                    reason="lock3_fanout_explosion_skipped",
                )
            elif node.size_bytes == 0:
                decision_by_name[node.name] = RematDecision(
                    name=node.name,
                    action="store",
                    size_bytes=0,
                    saved_bytes=0,
                    added_cycles_per_elem=0,
                    total_added_cycles=0,
                    reason="zero_byte_store",
                )
            else:
                pure_non_exploding.append(node)

        # Lock 4: SRAM vs DRAM rule — protect SRAM-resident candidates when they fit in SRAM L1
        total_sram_small = sum(
            n.size_bytes for n in pure_non_exploding if n.size_bytes <= sram_l1_bytes
        )
        protect_sram_small = sram_l1_bytes > 0 and total_sram_small <= sram_l1_bytes

        eligible: List[RematNode] = []
        for node in pure_non_exploding:
            if protect_sram_small and node.size_bytes <= sram_l1_bytes:
                decision_by_name[node.name] = RematDecision(
                    name=node.name,
                    action="store",
                    size_bytes=node.size_bytes,
                    saved_bytes=0,
                    added_cycles_per_elem=0,
                    total_added_cycles=0,
                    reason="lock4_fits_in_sram_l1",
                )
            else:
                eligible.append(node)

        # Rank DRAM-spilling nodes strictly ahead of any SRAM-sized nodes,
        # then by exact rational cycles-per-byte-saved ascending
        def _remat_rank(n: RematNode) -> Tuple[int, Fraction, int, str]:
            tier = 0 if n.size_bytes > sram_l1_bytes else 1
            tot_cyc = n.fan_out_reads * n.recompute_cycles_per_elem * n.num_elems
            return (tier, Fraction(tot_cyc, n.size_bytes), -n.size_bytes, n.name)

        eligible.sort(key=_remat_rank)

        for node in eligible:
            if current_ram > ram_budget_bytes:
                recomp_per_elem = node.fan_out_reads * node.recompute_cycles_per_elem
                total_recomp = recomp_per_elem * node.num_elems
                current_ram -= node.size_bytes
                decision_by_name[node.name] = RematDecision(
                    name=node.name,
                    action="remat",
                    size_bytes=node.size_bytes,
                    saved_bytes=node.size_bytes,
                    added_cycles_per_elem=recomp_per_elem,
                    total_added_cycles=total_recomp,
                    reason="auto_budget_recovery_dram_spill",
                )
            else:
                decision_by_name[node.name] = RematDecision(
                    name=node.name,
                    action="store",
                    size_bytes=node.size_bytes,
                    saved_bytes=0,
                    added_cycles_per_elem=0,
                    total_added_cycles=0,
                    reason="lock2_budget_already_satisfied",
                )

    if current_ram > ram_budget_bytes:
        overflow = current_ram - ram_budget_bytes
        diags.append(
            Diagnostic(
                code="E5601",
                severity="error",
                kind="ram_budget_exceeded",
                message=(
                    f"RAM footprint {current_ram} B still exceeds budget {ram_budget_bytes} B "
                    f"by {overflow} B after guarded rematerialization"
                ),
                hint=(
                    "Reduce buffer sizes, apply phase memory overlays, compress LUTs with `zc pack`, "
                    "or use Treeverse checkpointing."
                ),
                facts={
                    "initial_ram_bytes": initial_ram,
                    "final_ram_bytes": current_ram,
                    "ram_budget_bytes": ram_budget_bytes,
                    "overflow_bytes": overflow,
                },
            )
        )

    ordered_decisions = tuple(decision_by_name[n.name] for n in nodes)
    total_saved = sum(d.saved_bytes for d in ordered_decisions)
    total_added = sum(d.total_added_cycles for d in ordered_decisions)

    return RematPlan(
        decisions=ordered_decisions,
        initial_ram_bytes=initial_ram,
        final_ram_bytes=current_ram,
        ram_budget_bytes=ram_budget_bytes,
        sram_l1_bytes=sram_l1_bytes,
        max_overhead_factor=max_overhead_factor,
        total_saved_bytes=total_saved,
        total_added_cycles=total_added,
        diagnostics=tuple(diags),
    )


# ---------------------------------------------------------------------------
# 4. Exact Griewank-Walther Binomial Treeverse Checkpointing
# ---------------------------------------------------------------------------


def binomial_capacity(slots: int, reps: int) -> int:
    """Exact Griewank-Walther binomial capacity `beta(s, t) = C(s + t, s)`."""
    if slots < 0 or reps < 0:
        return 0
    return math.comb(slots + reps, slots)


def treeverse_repetition_count(num_steps: int, max_slots: int) -> int:
    """Return smallest integer `t >= 0` such that `beta(max_slots, t) >= num_steps`."""
    if num_steps < 0:
        raise ValueError(f"num_steps must be >= 0, got {num_steps}")
    if max_slots < 1:
        raise ValueError(f"max_slots must be >= 1, got {max_slots}")
    if num_steps <= 1:
        return 0
    t = 0
    while binomial_capacity(max_slots, t) < num_steps:
        t += 1
    return t


def treeverse_min_forward_steps(num_steps: int, max_slots: int) -> int:
    """Exact minimum forward recomputation steps `F(N, S)` for Griewank-Walther Treeverse."""
    if num_steps < 0:
        raise ValueError(f"num_steps must be >= 0, got {num_steps}")
    if max_slots < 1:
        raise ValueError(f"max_slots must be >= 1, got {max_slots}")
    if num_steps <= 1:
        return 0
    t = treeverse_repetition_count(num_steps, max_slots)
    return t * num_steps - binomial_capacity(max_slots + 1, t - 1)


@dataclass(frozen=True)
class TreeverseOp:
    """Single deterministic operation in a Treeverse checkpoint schedule."""

    op: str  # "STORE" | "LOAD" | "ADVANCE" | "REVERSE" | "FREE"
    slot: Optional[int] = None
    state: Optional[int] = None
    from_state: Optional[int] = None
    to_state: Optional[int] = None
    steps: int = 0

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {"op": self.op}
        if self.slot is not None:
            d["slot"] = self.slot
        if self.state is not None:
            d["state"] = self.state
        if self.from_state is not None:
            d["from_state"] = self.from_state
        if self.to_state is not None:
            d["to_state"] = self.to_state
        if self.steps:
            d["steps"] = self.steps
        return d


@dataclass(frozen=True)
class TreeversePlan:
    """Exact optimal Treeverse / Revolve checkpointing plan and schedule."""

    num_steps: int
    max_slots: int
    repetition_count: int
    binomial_cap: int
    min_forward_steps: int
    max_slots_used: int
    ram_reduction_floor: int
    ops: Tuple[TreeverseOp, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "num_steps": self.num_steps,
            "max_slots": self.max_slots,
            "repetition_count": self.repetition_count,
            "binomial_capacity": self.binomial_cap,
            "min_forward_steps": self.min_forward_steps,
            "max_slots_used": self.max_slots_used,
            "ram_reduction_floor": self.ram_reduction_floor,
            "op_count": len(self.ops),
        }

    def format_human(self) -> str:
        return (
            f"Treeverse Checkpoint Plan: N={self.num_steps} steps, S={self.max_slots} slots "
            f"(~{self.ram_reduction_floor}x RAM reduction, reps t={self.repetition_count}, "
            f"beta(S,t)={self.binomial_cap}, exact min_forward_steps={self.min_forward_steps}, "
            f"peak_slots={self.max_slots_used})"
        )


def plan_treeverse_checkpoints(num_steps: int, max_slots: int) -> TreeversePlan:
    """Compute exact Griewank-Walther binomial checkpoint schedule for `num_steps` in `max_slots` RAM slots."""
    if num_steps < 0:
        raise ValueError(f"num_steps must be >= 0, got {num_steps}")
    if max_slots < 1:
        raise ValueError(f"max_slots must be >= 1, got {max_slots}")

    if num_steps == 0:
        return TreeversePlan(
            num_steps=0,
            max_slots=max_slots,
            repetition_count=0,
            binomial_cap=1,
            min_forward_steps=0,
            max_slots_used=0,
            ram_reduction_floor=1,
            ops=(),
        )

    eff_slots = min(max_slots, num_steps)
    reps = treeverse_repetition_count(num_steps, eff_slots)
    cap = binomial_capacity(eff_slots, reps)
    min_fwd = treeverse_min_forward_steps(num_steps, eff_slots)

    ops: List[TreeverseOp] = []
    # Root checkpoint: store state 0 in slot 0
    ops.append(TreeverseOp(op="STORE", slot=0, state=0))
    active_state: List[int] = [0]

    def _emit_range(lo: int, hi: int, avail_slots: int, base_slot: int) -> None:
        length = hi - lo
        if length == 1:
            if active_state[0] != lo:
                ops.append(TreeverseOp(op="LOAD", slot=base_slot, state=lo))
                active_state[0] = lo
            ops.append(TreeverseOp(op="REVERSE", state=lo))
            return

        if avail_slots == 1:
            for target in range(hi - 1, lo, -1):
                if active_state[0] != lo:
                    ops.append(TreeverseOp(op="LOAD", slot=base_slot, state=lo))
                    active_state[0] = lo
                steps = target - lo
                ops.append(
                    TreeverseOp(op="ADVANCE", from_state=lo, to_state=target, steps=steps)
                )
                active_state[0] = target
                ops.append(TreeverseOp(op="REVERSE", state=target))
            if active_state[0] != lo:
                ops.append(TreeverseOp(op="LOAD", slot=base_slot, state=lo))
                active_state[0] = lo
            ops.append(TreeverseOp(op="REVERSE", state=lo))
            return

        t = treeverse_repetition_count(length, avail_slots)
        b_prev = binomial_capacity(avail_slots, t - 1)
        b_right_prev = binomial_capacity(avail_slots - 1, t - 1)
        k = min(b_prev, length - b_right_prev)
        if k < 1:
            k = 1
        elif k >= length:
            k = length - 1
        mid = lo + k

        if active_state[0] != lo:
            ops.append(TreeverseOp(op="LOAD", slot=base_slot, state=lo))
            active_state[0] = lo
        ops.append(TreeverseOp(op="ADVANCE", from_state=lo, to_state=mid, steps=k))
        active_state[0] = mid
        child_slot = base_slot + 1
        ops.append(TreeverseOp(op="STORE", slot=child_slot, state=mid))

        _emit_range(mid, hi, avail_slots - 1, child_slot)
        ops.append(TreeverseOp(op="FREE", slot=child_slot, state=mid))
        _emit_range(lo, mid, avail_slots, base_slot)

    _emit_range(0, num_steps, eff_slots, 0)
    ops.append(TreeverseOp(op="FREE", slot=0, state=0))

    plan = TreeversePlan(
        num_steps=num_steps,
        max_slots=max_slots,
        repetition_count=reps,
        binomial_cap=cap,
        min_forward_steps=min_fwd,
        max_slots_used=eff_slots if num_steps >= 2 else 1,
        ram_reduction_floor=max(1, num_steps // max_slots),
        ops=tuple(ops),
    )
    if not verify_treeverse_schedule(plan):
        raise RuntimeError("internal error: Treeverse schedule failed independent execution check")
    return plan


def verify_treeverse_schedule(plan: TreeversePlan) -> bool:
    """Independently simulate `plan.ops` to verify slot bounds, reproducibility, and exact step count."""
    if plan.num_steps == 0:
        return len(plan.ops) == 0 and plan.min_forward_steps == 0

    live_slots: Dict[int, int] = {}
    active: Optional[int] = 0
    peak_slots = 0
    fwd_total = 0
    reversed_steps: List[int] = []

    for op in plan.ops:
        if op.op == "STORE":
            if op.slot is None or op.state is None:
                return False
            if active != op.state:
                return False
            if op.slot in live_slots:
                return False
            live_slots[op.slot] = op.state
            if len(live_slots) > peak_slots:
                peak_slots = len(live_slots)
            if len(live_slots) > plan.max_slots:
                return False
        elif op.op == "LOAD":
            if op.slot is None or op.state is None:
                return False
            if live_slots.get(op.slot) != op.state:
                return False
            active = op.state
        elif op.op == "ADVANCE":
            if op.from_state is None or op.to_state is None or op.steps <= 0:
                return False
            if active != op.from_state:
                return False
            if op.to_state - op.from_state != op.steps:
                return False
            if op.to_state >= plan.num_steps:
                return False
            active = op.to_state
            fwd_total += op.steps
        elif op.op == "REVERSE":
            if op.state is None or active != op.state:
                return False
            reversed_steps.append(op.state)
        elif op.op == "FREE":
            if op.slot is None or live_slots.get(op.slot) != op.state:
                return False
            del live_slots[op.slot]
        else:
            return False

    expected_rev = list(range(plan.num_steps - 1, -1, -1))
    if reversed_steps != expected_rev:
        return False
    if live_slots:
        return False
    if peak_slots > plan.max_slots:
        return False
    if fwd_total != plan.min_forward_steps:
        return False
    return True


# ---------------------------------------------------------------------------
# 5. `bitpacked struct` (`u1..u63`, `i2..i63`, `qM.N`) C11 Emitter
# ---------------------------------------------------------------------------

_C_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_UINT_BIT_RE = re.compile(r"^u([1-9][0-9]*)$")
_SINT_BIT_RE = re.compile(r"^i([1-9][0-9]*)$")
_QFIX_RE = re.compile(r"^(u?)q([0-9]+)\.([1-9][0-9]*)$")


@dataclass(frozen=True)
class BitFieldSpec:
    """Single field inside a `bitpacked struct`."""

    name: str
    type_spec: str  # "u1".."u63", "i2".."i63", "qM.N", "uqM.N"


@dataclass(frozen=True)
class ResolvedBitField:
    """Resolved exact bit offset, width, signedness, and C11 accessor type."""

    name: str
    type_spec: str
    bit_offset: int
    bit_width: int
    signed: bool
    frac_bits: int
    c_type: str


@dataclass(frozen=True)
class BitPackedLayout:
    """Exact bit-packed struct layout with zero padding waste."""

    struct_name: str
    fields: Tuple[ResolvedBitField, ...]
    total_bits: int
    total_bytes: int


def _c_int_type_for_bits(bit_width: int, signed: bool) -> str:
    prefix = "int" if signed else "uint"
    if bit_width <= 8:
        return f"{prefix}8_t"
    if bit_width <= 16:
        return f"{prefix}16_t"
    if bit_width <= 32:
        return f"{prefix}32_t"
    return f"{prefix}64_t"


def parse_bitfield_type(type_spec: str) -> Tuple[int, bool, int]:
    """Parse `u1..u63`, `i2..i63`, `qM.N`, or `uqM.N` into `(bit_width, signed, frac_bits)`."""
    spec = type_spec.strip()
    m_u = _UINT_BIT_RE.match(spec)
    if m_u:
        w = int(m_u.group(1))
        if not (1 <= w <= 63):
            raise ValueError(f"unsigned bitfield width must be in 1..63, got `{type_spec}`")
        return w, False, 0

    m_i = _SINT_BIT_RE.match(spec)
    if m_i:
        w = int(m_i.group(1))
        if not (2 <= w <= 63):
            raise ValueError(f"signed bitfield width must be in 2..63, got `{type_spec}`")
        return w, True, 0

    m_q = _QFIX_RE.match(spec)
    if m_q:
        is_unsigned = m_q.group(1) == "u"
        m_bits = int(m_q.group(2))
        n_bits = int(m_q.group(3))
        total = m_bits + n_bits
        if is_unsigned:
            if not (1 <= total <= 63):
                raise ValueError(f"unsigned fixed-point `{type_spec}` total bits must be in 1..63")
            return total, False, n_bits
        if m_bits < 1 or not (2 <= total <= 63):
            raise ValueError(
                f"signed fixed-point `{type_spec}` requires M >= 1 and 2 <= M+N <= 63"
            )
        return total, True, n_bits

    raise ValueError(
        f"unsupported bitpacked field type `{type_spec}` "
        "(expected `u1..u63`, `i2..i63`, `qM.N`, or `uqM.N`)"
    )


def layout_bitpacked_struct(
    struct_name: str,
    fields: Sequence[Union[BitFieldSpec, Tuple[str, str]]],
) -> BitPackedLayout:
    """Compute exact bit offsets and zero-padding byte size for a `bitpacked struct`."""
    if not _C_IDENT_RE.match(struct_name):
        raise ValueError(f"invalid C identifier for struct_name: `{struct_name}`")
    if not fields:
        raise ValueError("bitpacked struct must contain at least one field")

    resolved: List[ResolvedBitField] = []
    seen: Dict[str, int] = {}
    bit_cursor = 0
    for idx, raw_f in enumerate(fields):
        if isinstance(raw_f, BitFieldSpec):
            fname, ftype = raw_f.name, raw_f.type_spec
        else:
            fname, ftype = raw_f
        if not _C_IDENT_RE.match(fname):
            raise ValueError(f"invalid C identifier for field name: `{fname}`")
        if fname in seen:
            raise ValueError(f"duplicate bitpacked field `{fname}` in `{struct_name}`")
        seen[fname] = idx
        width, signed, frac_bits = parse_bitfield_type(ftype)
        resolved.append(
            ResolvedBitField(
                name=fname,
                type_spec=ftype.strip(),
                bit_offset=bit_cursor,
                bit_width=width,
                signed=signed,
                frac_bits=frac_bits,
                c_type=_c_int_type_for_bits(width, signed),
            )
        )
        bit_cursor += width

    total_bytes = (bit_cursor + 7) // 8
    return BitPackedLayout(
        struct_name=struct_name,
        fields=tuple(resolved),
        total_bits=bit_cursor,
        total_bytes=total_bytes,
    )


def emit_bitpacked_struct_c11(
    struct_name: str,
    fields: Sequence[Union[BitFieldSpec, Tuple[str, str]]],
) -> str:
    """Emit strict ISO C11 `-O3 -Werror -Wpedantic` + UBSan-safe bitpacked struct & accessors."""
    layout = layout_bitpacked_struct(struct_name, fields)
    upper = struct_name.upper()
    guard = f"ZC_BITPACKED_{upper}_H"

    lines: List[str] = [
        f"/* Auto-generated by ZC Ultra-Memory Engine (bitpacked struct `{struct_name}`). */",
        f"#ifndef {guard}",
        f"#define {guard}",
        "",
        "#include <stdint.h>",
        "#include <stddef.h>",
        "#include <string.h>",
        "",
        "#ifndef ZC_BITPACK_HELPERS_DEFINED",
        "#define ZC_BITPACK_HELPERS_DEFINED",
        "static inline uint64_t zc_bitpack_read_u64(",
        "    const uint8_t *bytes, uint32_t bit_offset, uint32_t width) {",
        "    uint64_t acc = 0ULL;",
        "    uint32_t dst_bit = 0U;",
        "    uint32_t cur_bit = bit_offset;",
        "    uint32_t rem = width;",
        "    while (rem > 0U) {",
        "        uint32_t byte_idx = cur_bit >> 3U;",
        "        uint32_t bit_in_byte = cur_bit & 7U;",
        "        uint32_t avail = 8U - bit_in_byte;",
        "        uint32_t take = rem < avail ? rem : avail;",
        "        uint32_t mask = (1U << take) - 1U;",
        "        uint64_t chunk = (uint64_t)(((uint32_t)bytes[byte_idx] >> bit_in_byte) & mask);",
        "        acc |= (chunk << dst_bit);",
        "        dst_bit += take;",
        "        cur_bit += take;",
        "        rem -= take;",
        "    }",
        "    return acc;",
        "}",
        "",
        "static inline void zc_bitpack_write_u64(",
        "    uint8_t *bytes, uint32_t bit_offset, uint32_t width, uint64_t val) {",
        "    uint32_t src_bit = 0U;",
        "    uint32_t cur_bit = bit_offset;",
        "    uint32_t rem = width;",
        "    while (rem > 0U) {",
        "        uint32_t byte_idx = cur_bit >> 3U;",
        "        uint32_t bit_in_byte = cur_bit & 7U;",
        "        uint32_t avail = 8U - bit_in_byte;",
        "        uint32_t take = rem < avail ? rem : avail;",
        "        uint8_t mask = (uint8_t)(((1U << take) - 1U) << bit_in_byte);",
        "        uint64_t piece = (val >> src_bit) & ((1ULL << take) - 1ULL);",
        "        uint8_t chunk = (uint8_t)((uint32_t)piece << bit_in_byte);",
        "        bytes[byte_idx] = (uint8_t)((bytes[byte_idx] & (uint8_t)(~mask)) | chunk);",
        "        src_bit += take;",
        "        cur_bit += take;",
        "        rem -= take;",
        "    }",
        "}",
        "",
        "static inline int64_t zc_bitpack_sext_i64(uint64_t raw, uint32_t width) {",
        "    uint64_t sign_bit = 1ULL << (width - 1U);",
        "    uint64_t mask = (1ULL << width) - 1ULL;",
        "    uint64_t v = raw & mask;",
        "    if ((v & sign_bit) != 0ULL) {",
        "        v |= ~mask;",
        "    }",
        "    int64_t out = 0;",
        "    memcpy(&out, &v, sizeof(out));",
        "    return out;",
        "}",
        "#endif /* ZC_BITPACK_HELPERS_DEFINED */",
        "",
        f"#define {upper}_TOTAL_BITS {layout.total_bits}U",
        f"#define {upper}_TOTAL_BYTES {layout.total_bytes}U",
        "",
        "typedef struct {",
        f"    uint8_t bytes[{layout.total_bytes}];",
        f"}} {struct_name};",
        "",
        f'_Static_assert(sizeof({struct_name}) == {layout.total_bytes}U, '
        f'"{struct_name} must be strictly bit-packed with zero padding");',
        "",
        f"static inline void {struct_name}_zero({struct_name} *s) {{",
        "    memset(s->bytes, 0, sizeof(s->bytes));",
        "}",
    ]

    for fld in layout.fields:
        f_upper = fld.name.upper()
        lines.append("")
        lines.append(
            f"/* field `{fld.name}`: {fld.type_spec} @ bit {fld.bit_offset}..{fld.bit_offset + fld.bit_width - 1} ({fld.bit_width} bits) */"
        )
        if fld.frac_bits > 0:
            lines.append(f"#define {upper}_{f_upper}_FRAC_BITS {fld.frac_bits}U")
            lines.append(f"#define {upper}_{f_upper}_SCALE (1ULL << {fld.frac_bits}U)")

        if fld.signed:
            lines.extend(
                [
                    f"static inline {fld.c_type} {struct_name}_get_{fld.name}(const {struct_name} *s) {{",
                    f"    uint64_t raw = zc_bitpack_read_u64(s->bytes, {fld.bit_offset}U, {fld.bit_width}U);",
                    f"    return ({fld.c_type})zc_bitpack_sext_i64(raw, {fld.bit_width}U);",
                    "}",
                    f"static inline void {struct_name}_set_{fld.name}({struct_name} *s, {fld.c_type} val) {{",
                    "    int64_t s64 = (int64_t)val;",
                    "    uint64_t raw = 0ULL;",
                    "    memcpy(&raw, &s64, sizeof(raw));",
                    f"    zc_bitpack_write_u64(s->bytes, {fld.bit_offset}U, {fld.bit_width}U, raw);",
                    "}",
                ]
            )
        else:
            lines.extend(
                [
                    f"static inline {fld.c_type} {struct_name}_get_{fld.name}(const {struct_name} *s) {{",
                    f"    uint64_t raw = zc_bitpack_read_u64(s->bytes, {fld.bit_offset}U, {fld.bit_width}U);",
                    f"    return ({fld.c_type})raw;",
                    "}",
                    f"static inline void {struct_name}_set_{fld.name}({struct_name} *s, {fld.c_type} val) {{",
                    f"    zc_bitpack_write_u64(s->bytes, {fld.bit_offset}U, {fld.bit_width}U, (uint64_t)val);",
                    "}",
                ]
            )

    lines.extend(["", f"#endif /* {guard} */", ""])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 6. CLI Helper (`zc mem-plan <spec.json>`)
# ---------------------------------------------------------------------------


def run_mem_plan_spec(
    spec: Mapping[str, Any],
    *,
    ram_budget_override: Optional[int] = None,
    sram_override: Optional[int] = None,
) -> Tuple[Dict[str, Any], List[Diagnostic]]:
    """Run phase overlay, RAM budget check, guarded remat, and Treeverse from a JSON spec dict."""
    raw_buffers = spec.get("buffers", [])
    buf_specs = [
        BufferSpec(
            name=str(b["name"]),
            size_bytes=int(b["size_bytes"]),
            align=int(b.get("align", 8)),
            birth_phase=int(b.get("birth_phase", 0)),
            death_phase=int(b.get("death_phase", 0)),
            pinned_global=bool(b.get("pinned_global", False)),
        )
        for b in raw_buffers
    ]
    overlay_plan = plan_phase_overlays(buf_specs)
    overlay_verified = verify_overlay_disjoint(overlay_plan)

    static_globals = int(spec.get("static_globals_bytes", 0))
    worst_stack = int(spec.get("worst_call_stack_bytes", 0))
    eff_budget: Optional[int] = (
        ram_budget_override
        if ram_budget_override is not None
        else (int(spec["ram_budget_bytes"]) if "ram_budget_bytes" in spec else None)
    )
    eff_sram = (
        sram_override
        if sram_override is not None
        else int(spec.get("sram_l1_bytes", 32768))
    )

    all_diags: List[Diagnostic] = []
    payload: Dict[str, Any] = {
        "overlay": overlay_plan.to_dict(),
        "overlay_disjoint_verified": overlay_verified,
    }

    if eff_budget is not None:
        budget_rep = verify_ram_budget(
            overlay_plan,
            static_globals_bytes=static_globals,
            worst_call_stack_bytes=worst_stack,
            budget_bytes=eff_budget,
        )
        payload["ram_budget"] = budget_rep.to_dict()
        all_diags.extend(budget_rep.diagnostics)

    raw_remat = spec.get("remat_nodes")
    if raw_remat is not None:
        remat_nodes = [
            RematNode(
                name=str(n["name"]),
                size_bytes=int(n["size_bytes"]),
                is_deterministic_pure=bool(n["is_deterministic_pure"]),
                inputs_mutated_before_last_use=bool(n["inputs_mutated_before_last_use"]),
                fan_out_reads=int(n["fan_out_reads"]),
                recompute_cycles_per_elem=int(n["recompute_cycles_per_elem"]),
                num_elems=int(n["num_elems"]),
                dram_miss_cycles_per_elem=int(n["dram_miss_cycles_per_elem"]),
                explicit_virtual=bool(n.get("explicit_virtual", False)),
            )
            for n in raw_remat
        ]
        remat_budget = (
            eff_budget
            if eff_budget is not None
            else sum(n.size_bytes for n in remat_nodes)
        )
        max_oh = int(spec.get("max_overhead_factor", 4))
        remat_plan = plan_remat_guarded(
            remat_nodes,
            ram_budget_bytes=remat_budget,
            sram_l1_bytes=eff_sram,
            max_overhead_factor=max_oh,
        )
        payload["remat"] = remat_plan.to_dict()
        all_diags.extend(remat_plan.diagnostics)

    raw_tv = spec.get("treeverse")
    if raw_tv is not None:
        tv_plan = plan_treeverse_checkpoints(
            num_steps=int(raw_tv["num_steps"]),
            max_slots=int(raw_tv["max_slots"]),
        )
        payload["treeverse"] = tv_plan.to_dict()

    raw_ft = spec.get("four_tier")
    if raw_ft is not None:
        ft_budget = (
            int(raw_ft["ram_budget_bytes"])
            if "ram_budget_bytes" in raw_ft
            else (eff_budget if eff_budget is not None else 0)
        )
        ft_spec = TreeEvalSpec(
            name=str(raw_ft.get("name", "tree_eval")),
            tree_nodes=int(raw_ft["tree_nodes"]),
            tree_depth=int(raw_ft["tree_depth"]),
            ram_budget_bytes=ft_budget,
            arity=int(raw_ft.get("arity", 2)),
            frame_bytes=int(raw_ft.get("frame_bytes", 16)),
            has_closed_context_monoid=bool(raw_ft.get("has_closed_context_monoid", False)),
            context_bytes=int(raw_ft.get("context_bytes", 16)),
            is_linear_chain=bool(raw_ft.get("is_linear_chain", False)),
            checkpoint_slot_bytes=int(raw_ft.get("checkpoint_slot_bytes", 0)),
            catalytic_levels=int(raw_ft.get("catalytic_levels", 0)),
            dirty_available_bytes=int(raw_ft.get("dirty_available_bytes", 0)),
            dirty_aliases_clean=bool(raw_ft.get("dirty_aliases_clean", False)),
            is_ring_op=bool(raw_ft.get("is_ring_op", True)),
            max_catalytic_s=int(raw_ft.get("max_catalytic_s", CATALYTIC_MAX_TOP_LEVELS)),
            revolve_max_reps=int(raw_ft.get("revolve_max_reps", 8)),
        )
        ft_plan = plan_four_tier_tree_budget(ft_spec)
        payload["four_tier"] = ft_plan.to_dict()
        all_diags.extend(ft_plan.diagnostics)

    payload["status"] = "error" if any(d.is_error() for d in all_diags) else "ok"
    payload["diagnostics"] = [d.to_dict() for d in all_diags]
    return payload, all_diags


# ---------------------------------------------------------------------------
# 7. Real `.zc` Program Static RAM Budget & Phase Overlay Analysis
# ---------------------------------------------------------------------------


def extract_program_ram_budgets(prog: Program) -> List[Tuple[str, int, SourceSpan]]:
    """Extract all `#[ram_budget(N)]` / `#[ram_budget(bytes = N)]` attributes from `prog`."""
    found: List[Tuple[str, int, SourceSpan]] = []

    def _scan_attrs(label: str, attrs: Sequence[Any]) -> None:
        for attr in attrs:
            if attr.name != "ram_budget":
                continue
            if not attr.args:
                raise ZcError.single(
                    code="E1007",
                    message=f"#[ram_budget(...)] on `{label}` requires an integer byte budget",
                    span=attr.span,
                )
            matched_val: Optional[int] = None
            matched_span: SourceSpan = attr.span
            for arg in attr.args:
                if arg.key in (None, "bytes", "max_bytes"):
                    if isinstance(arg.value, bool) or not isinstance(arg.value, int):
                        raise ZcError.single(
                            code="E1007",
                            message=f"#[ram_budget(...)] on `{label}` requires a non-negative integer byte limit",
                            span=arg.span,
                        )
                    if arg.value < 0:
                        raise ZcError.single(
                            code="E1007",
                            message=f"#[ram_budget({arg.value})] on `{label}` cannot be negative",
                            span=arg.span,
                        )
                    matched_val = arg.value
                    matched_span = arg.span
                else:
                    raise ZcError.single(
                        code="E1007",
                        message=f"unknown #[ram_budget(...)] argument key `{arg.key}` on `{label}`",
                        span=arg.span,
                    )
            if matched_val is None:
                raise ZcError.single(
                    code="E1007",
                    message=f"#[ram_budget(...)] on `{label}` missing integer byte budget",
                    span=attr.span,
                )
            found.append((label, matched_val, matched_span))

    for item in prog.items:
        item_name = str(getattr(item, "name", type(item).__name__))
        _scan_attrs(item_name, getattr(item, "attrs", ()))
        if isinstance(item, ImplBlock):
            for meth in item.methods:
                _scan_attrs(f"{item.target_name}.{meth.name}", meth.attrs)
    return found


def _collect_fixed_array_vars(prog: Program, tc: TypeCheckResult) -> Dict[str, Set[str]]:
    """Collect local variable names bound to `FixedArrayTy` per function."""
    result: Dict[str, Set[str]] = {}

    def _type_contains_fixed_array(ty: Optional[Type]) -> bool:
        if ty is None:
            return False
        if isinstance(ty, FixedArrayTy):
            return True
        if isinstance(ty, TupleTy):
            return any(_type_contains_fixed_array(el) for el in ty.elems)
        if isinstance(ty, StructTy) and ty.name in tc.structs:
            return any(_type_contains_fixed_array(f.ty) for f in tc.structs[ty.name].fields)
        return False

    def _walk_bind(fn_name: str, bind: LetBind) -> None:
        if isinstance(bind, IdentBind):
            bty = tc.bind_types.get(id(bind))
            if _type_contains_fixed_array(bty):
                result.setdefault(fn_name, set()).add(bind.name)
        elif isinstance(bind, TupleBind):
            for el in bind.elems:
                _walk_bind(fn_name, el)

    def _walk_expr(fn_name: str, expr: Optional[Expr]) -> None:
        if expr is None:
            return
        if isinstance(expr, Block):
            for st in expr.stmts:
                _walk_stmt(fn_name, st)
            _walk_expr(fn_name, expr.tail_expr)
        elif isinstance(expr, (RegionExpr, RawBlockExpr)):
            _walk_expr(fn_name, expr.body)
        elif isinstance(expr, IfExpr):
            for ci in expr.cond_inits:
                if ci.kind == "decl":
                    bty = tc.bind_types.get(id(ci))
                    if _type_contains_fixed_array(bty):
                        result.setdefault(fn_name, set()).add(ci.name)
                _walk_expr(fn_name, ci.init)
            _walk_expr(fn_name, expr.cond)
            _walk_expr(fn_name, expr.then_block)
            if expr.else_branch is not None:
                _walk_expr(fn_name, expr.else_branch)
        elif isinstance(expr, MatchExpr):
            _walk_expr(fn_name, expr.scrutinee)
            for arm in expr.arms:
                _walk_expr(fn_name, arm.body)
        elif isinstance(expr, TernaryExpr):
            _walk_expr(fn_name, expr.cond)
            _walk_expr(fn_name, expr.then_expr)
            _walk_expr(fn_name, expr.else_expr)
        elif isinstance(expr, BinExpr):
            _walk_expr(fn_name, expr.left)
            _walk_expr(fn_name, expr.right)
        elif isinstance(expr, ChainedCmpExpr):
            for opnd in expr.operands:
                _walk_expr(fn_name, opnd)
        elif isinstance(expr, UnaryExpr):
            _walk_expr(fn_name, expr.operand)
        elif isinstance(expr, (CastExpr, TryExpr)):
            _walk_expr(fn_name, expr.expr)
        elif isinstance(expr, CallExpr):
            _walk_expr(fn_name, expr.callee)
            for a in expr.args:
                _walk_expr(fn_name, a)
        elif isinstance(expr, (FieldExpr, TupleIndexExpr)):
            _walk_expr(fn_name, expr.target)
        elif isinstance(expr, IndexExpr):
            _walk_expr(fn_name, expr.target)
            _walk_expr(fn_name, expr.index)
        elif isinstance(expr, SubSliceExpr):
            _walk_expr(fn_name, expr.target)
            _walk_expr(fn_name, expr.start)
            _walk_expr(fn_name, expr.end)
        elif isinstance(expr, RangeExpr):
            _walk_expr(fn_name, expr.start)
            _walk_expr(fn_name, expr.end)
        elif isinstance(expr, (TupleExpr, ArrayLitExpr)):
            for el in expr.elems:
                _walk_expr(fn_name, el)
        elif isinstance(expr, StructLitExpr):
            for _, fexpr in expr.fields:
                _walk_expr(fn_name, fexpr)
        elif isinstance(expr, ArrayRepeatExpr):
            _walk_expr(fn_name, expr.value)
        elif isinstance(expr, ArrayFillExpr):
            _walk_expr(fn_name, expr.count)
            _walk_expr(fn_name, expr.value)
        elif isinstance(expr, ClosureExpr):
            _walk_expr(fn_name, expr.body)
        elif isinstance(expr, ParReduceExpr):
            _walk_expr(fn_name, expr.start)
            _walk_expr(fn_name, expr.end)
            _walk_expr(fn_name, expr.body)
        elif isinstance(expr, ParallelExpr):
            _walk_expr(fn_name, expr.left)
            _walk_expr(fn_name, expr.right)

    def _walk_stmt(fn_name: str, stmt: Stmt) -> None:
        if isinstance(stmt, LetStmt):
            _walk_bind(fn_name, stmt.bind)
            if stmt.init is not None:
                _walk_expr(fn_name, stmt.init)
        elif isinstance(stmt, ExprStmt):
            _walk_expr(fn_name, stmt.expr)
        elif isinstance(stmt, AssignStmt):
            _walk_expr(fn_name, stmt.target)
            _walk_expr(fn_name, stmt.value)
        elif isinstance(stmt, (ReturnStmt, BlockYieldStmt)):
            _walk_expr(fn_name, stmt.value)
        elif isinstance(stmt, WhileStmt):
            for ci in stmt.cond_inits:
                if ci.kind == "decl":
                    bty = tc.bind_types.get(id(ci))
                    if _type_contains_fixed_array(bty):
                        result.setdefault(fn_name, set()).add(ci.name)
                _walk_expr(fn_name, ci.init)
            _walk_expr(fn_name, stmt.cond)
            _walk_expr(fn_name, stmt.body)
        elif isinstance(stmt, (ForStmt, ParForStmt)):
            _walk_expr(fn_name, stmt.start)
            _walk_expr(fn_name, stmt.end)
            _walk_expr(fn_name, stmt.body)
        elif isinstance(stmt, ForEachStmt):
            _walk_expr(fn_name, stmt.iterable)
            _walk_expr(fn_name, stmt.body)
        elif isinstance(stmt, (DeferStmt, GhostStmt)):
            _walk_expr(fn_name, stmt.body)

    for item in prog.items:
        if isinstance(item, FnDef):
            _walk_expr(item.name, item.body)
        elif isinstance(item, ImplBlock):
            for meth in item.methods:
                _walk_expr(meth.name, meth.body)
    return result


def analyze_program_mem_budget(
    prog: Program,
    tc: TypeCheckResult,
    sc: StorageColorReport,
    aara: AaraCertificateReport,
    phase_rep: Optional[PhaseScheduleReport] = None,
    fusion_rep: Optional[LoopFusionReport] = None,
    ram_budget_override: Optional[int] = None,
    *,
    enforce: bool = True,
    overlays_emitted: bool = True,
) -> RamBudgetReport:
    """Convert real `.zc` program state into `BufferSpec`s, run phase overlay + RAM budget verification.

    Enforces `#[ram_budget(...)]` attributes and/or `ram_budget_override` (`--ram-budget`), raising
    `ZcError` (`E5601`, `EXIT_AARA`) when `enforce=True` and any byte limit is exceeded.

    Honesty invariant:
    - Only phase-scheduled buffers physically placed in an emitted C11 `ZcPhaseOverlayArena` union
      receive overlay credit when `overlays_emitted=True`.
    - Local function buffers not placed in an emitted overlay union are charged their full size
      (`pinned_global=True`), and when `overlays_emitted=False`, ALL buffers are charged their full
      un-overlaid size (`naive_overlay_bytes`).
    """
    attr_budgets = extract_program_ram_budgets(prog)
    eff_budget: Optional[int] = None
    budget_span: Optional[SourceSpan] = None
    if ram_budget_override is not None:
        if ram_budget_override < 0:
            raise ValueError(f"ram_budget_override must be >= 0, got {ram_budget_override}")
        eff_budget = ram_budget_override
    elif attr_budgets:
        tightest = min(attr_budgets, key=lambda entry: entry[1])
        eff_budget = tightest[1]
        budget_span = tightest[2]

    # 1. Static global aggregate constants (`tc.consts`) + `#[memo]`/`#[memo_ring]` `.bss` tables
    static_globals_bytes = 0
    for cname in sorted(tc.consts.keys()):
        cinfo = tc.consts[cname]
        if isinstance(cinfo.ty, (FixedArrayTy, StructTy, TupleTy, EnumTy)):
            static_globals_bytes += max(0, checked_static_byte_size(cinfo.ty, tc.enums, tc.structs))
    for finfo in tc.fns.values():
        for ma in finfo.attrs:
            if ma.name in ("memo", "memo_ring") and ma.args and isinstance(ma.args[0].value, int):
                cap_n = max(0, ma.args[0].value)
                key_sz = max(1, checked_static_byte_size(finfo.params[0].ty, tc.enums, tc.structs)) if finfo.params else 8
                val_sz = max(1, checked_static_byte_size(finfo.return_type, tc.enums, tc.structs))
                # Static `.bss` arrays: values + keys + validity bitmap (`uint8_t[cap_n]`)
                static_globals_bytes += cap_n * (key_sz + val_sz + 1)

    # 2. Phase-scheduled table column lifetimes from `phase_rep`
    col_waves: Dict[Tuple[str, str, str], Set[int]] = {}
    max_wave = -1
    if phase_rep is not None and phase_rep.schedules:
        for sched in phase_rep.schedules:
            for wave in sched.waves:
                if wave.wave_index > max_wave:
                    max_wave = wave.wave_index
                for pname in wave.phases:
                    pinfo = tc.phases.get(pname)
                    if pinfo is None:
                        continue
                    for col_key in pinfo.reads:
                        col_waves.setdefault(col_key, set()).add(wave.wave_index)
                    for col_key in pinfo.writes:
                        col_waves.setdefault(col_key, set()).add(wave.wave_index)
                    for tname, src_st, dst_st in pinfo.transitions:
                        tinfo = tc.tables.get(tname)
                        if tinfo is not None:
                            for st_name in (src_st, dst_st):
                                st_info = tinfo.state_map.get(st_name)
                                if st_info is not None:
                                    for col in st_info.columns:
                                        col_waves.setdefault(
                                            (tname, st_name, col.name), set()
                                        ).add(wave.wave_index)
    has_phase_waves = max_wave >= 0

    buffers: List[BufferSpec] = []
    for tname in sorted(tc.tables.keys()):
        tinfo = tc.tables[tname]
        for st in tinfo.states:
            for col in st.columns:
                col_elem_sz = max(1, checked_static_byte_size(col.ty, tc.enums, tc.structs))
                col_size = tinfo.capacity * col_elem_sz
                col_align = (
                    64
                    if col_size >= 64
                    else (32 if col_size >= 32 else (16 if col_size >= 16 else 8))
                )
                waves = col_waves.get((tname, st.name, col.name))
                if waves:
                    b_p = min(waves)
                    d_p = max(waves)
                    pinned = False
                else:
                    b_p = 0
                    d_p = 0
                    pinned = True
                buffers.append(
                    BufferSpec(
                        name=f"table.{tname}.{st.name}.{col.name}",
                        size_bytes=col_size,
                        align=col_align,
                        birth_phase=b_p,
                        death_phase=d_p,
                        pinned_global=pinned,
                    )
                )

    # 3. Non-elided static buffers from `sc` (excluding fused/contracted temps)
    elided_fn_vars: Set[Tuple[str, str]] = set()
    if fusion_rep is not None:
        for grp in fusion_rep.groups:
            for ct in grp.contracted_temps:
                elided_fn_vars.add((grp.fn_name, ct.var_name))

    fixed_arr_vars = _collect_fixed_array_vars(prog, tc)
    _CONTAINER_CLASSES = (
        StorageClass.LIFO,
        StorageClass.BIPOLAR,
        StorageClass.BIPOLAR_LANE,
        StorageClass.RING,
        StorageClass.PACKED_COMPACT,
        StorageClass.VM_LANE,
        StorageClass.CHANNEL,
    )
    fn_aara_bufs: Dict[str, List[BufferSpec]] = {}

    for fn_name in sorted(sc.functions.keys()):
        fn_sc = sc.functions[fn_name]
        fn_fixed = fixed_arr_vars.get(fn_name, set())
        for var_key in sorted(fn_sc.decisions.keys()):
            dec = fn_sc.decisions[var_key]
            if (fn_name, dec.name) in elided_fn_vars:
                continue
            buf_size = 0
            is_aara_counted = False
            if (
                dec.static_cap is not None
                and dec.static_cap > 0
                and dec.storage_class in _CONTAINER_CLASSES
            ):
                buf_size = dec.static_cap * max(1, dec.elem_c_size)
                is_aara_counted = True
            elif (
                dec.storage_class == StorageClass.SCALAR
                and dec.name in fn_fixed
                and dec.elem_c_size > 0
            ):
                buf_size = dec.elem_c_size
                is_aara_counted = False
            if buf_size <= 0:
                continue
            buf_align = 32 if buf_size >= 32 else (16 if buf_size >= 16 else 8)
            if has_phase_waves:
                b_p = 0
                d_p = max_wave
            else:
                b_p = max(0, dec.birth)
                d_p = max(b_p, dec.death - 1)
            # Local function buffers are emitted as individual C11 locals (not in ZcPhaseOverlayArena),
            # so charge their full size honestly (`pinned_global=True`, zero phantom overlay credit).
            bspec = BufferSpec(
                name=f"fn.{fn_name}.{var_key}",
                size_bytes=buf_size,
                align=buf_align,
                birth_phase=b_p,
                death_phase=d_p,
                pinned_global=True,
            )
            buffers.append(bspec)
            if is_aara_counted:
                fn_aara_bufs.setdefault(fn_name, []).append(bspec)

    overlay_plan = plan_phase_overlays(buffers)

    # 4. Worst-case call-stack HWM from `aara` (avoiding double-count of static VarArrays already charged)
    worst_call_stack_bytes = 0
    for fn_name, cert in aara.functions.items():
        hwm = max(0, cert.hwm_bytes_const, getattr(cert, "hwm_bytes_at_n_eval", 0))
        fn_bufs = fn_aara_bufs.get(fn_name)
        if fn_bufs:
            fn_plan = plan_phase_overlays(fn_bufs)
            fn_charged = fn_plan.pinned_bytes + (
                fn_plan.overlay_bytes if overlays_emitted else fn_plan.naive_overlay_bytes
            )
            hwm = max(0, hwm - fn_charged)
        if hwm > worst_call_stack_bytes:
            worst_call_stack_bytes = hwm

    charged_overlay = (
        overlay_plan.overlay_bytes if overlays_emitted else overlay_plan.naive_overlay_bytes
    )
    total_actual = (
        static_globals_bytes
        + overlay_plan.pinned_bytes
        + charged_overlay
        + worst_call_stack_bytes
    )
    report_budget = eff_budget if eff_budget is not None else total_actual
    report = verify_ram_budget(
        overlay_plan,
        static_globals_bytes=static_globals_bytes,
        worst_call_stack_bytes=worst_call_stack_bytes,
        budget_bytes=report_budget,
        overlays_emitted=overlays_emitted,
    )

    if not report.is_ok and budget_span is not None:
        spanned_diags = tuple(
            Diagnostic(
                code=d.code,
                severity=d.severity,
                message=d.message,
                span=budget_span,
                hint=d.hint,
                kind=d.kind,
                facts=d.facts,
            )
            for d in report.diagnostics
        )
        report = RamBudgetReport(
            static_globals_bytes=report.static_globals_bytes,
            pinned_globals_bytes=report.pinned_globals_bytes,
            overlay_bytes=report.overlay_bytes,
            worst_call_stack_bytes=report.worst_call_stack_bytes,
            total_bytes=report.total_bytes,
            budget_bytes=report.budget_bytes,
            headroom_bytes=report.headroom_bytes,
            overflow_bytes=report.overflow_bytes,
            overlay_plan=report.overlay_plan,
            diagnostics=spanned_diags,
            overlays_emitted=report.overlays_emitted,
            theoretical_overlay_bytes=report.theoretical_overlay_bytes,
            emitted_ram_bytes=report.emitted_ram_bytes,
            actual_emitted_bytes=report.actual_emitted_bytes,
            overlay_saved_bytes=report.overlay_saved_bytes,
        )

    if enforce and static_globals_bytes > MAX_STATIC_BSS_BYTES:
        raise ZcError.single(
            code="E5601",
            message=(
                f"static `.bss` globals require {static_globals_bytes} B ({format_byte_size(static_globals_bytes)}), "
                f"exceeding the maximum static data limit of {MAX_STATIC_BSS_BYTES} B (256 MiB)"
            ),
            span=budget_span or prog.span,
            exit_code=EXIT_AARA,
            kind="static_bss_overflow",
            facts={"size_bytes": static_globals_bytes, "limit_bytes": MAX_STATIC_BSS_BYTES},
        )

    if enforce and eff_budget is not None and not report.is_ok:
        raise ZcError(diagnostics=list(report.diagnostics), exit_code=EXIT_AARA)

    return report


# ---------------------------------------------------------------------------
# 8. Wave 6 Pillar 2: 4-Tier Space-Time Solver with Guarded Catalytic Tier 4
#    Tier 1: Algebraic / Context-Monoid (O(1) chain or O(log N) Heavy-Child-Last)
#    Tier 2: Flat Slab (16 B/frame, O(H) clean RAM, 1x time)
#    Tier 3: Binomial Revolve (C(s + r, s) >= t for sequential checkpoint chains)
#    Tier 4: Guarded Top-s Catalytic (s <= 3; Ben-Or-Cleve 2^s for D=2,
#            Cook-Mertz (D+1)^s for D>=3) under explicit 4-Lock Guard:
#              - E5601: clean RAM or dirty capacity budget exceeded
#              - E5602: catalytic time-blowup guard (s > 3)
#              - E5603: dirty-memory aliasing conflict with clean output/stack
#              - E5604: non-ring / non-invertible operation in catalytic region
# ---------------------------------------------------------------------------

CATALYTIC_MAX_TOP_LEVELS = 3


def catalytic_time_multiplier(arity: int, top_s: int) -> Tuple[str, int]:
    """Return `(algorithm_name, exact_integer_time_multiplier)` for top-`top_s` catalytic eval.

    - `arity <= 2`: exact Ben-Or-Cleve bilinear catalytic evaluator -> `2^s` (8x at s=3, NOT 27x!)
    - `arity >= 3`: exact Cook-Mertz polynomial interpolation over BabyBear -> `(D + 1)^s`
      (strictly beats `2^(D * s)` for all `D >= 3, s >= 1`!).
    """
    if arity < 1:
        raise ValueError(f"arity must be >= 1, got {arity}")
    if top_s < 0:
        raise ValueError(f"top_s must be >= 0, got {top_s}")
    if top_s == 0:
        return ("none", 1)
    if arity <= 2:
        return ("ben_or_cleve", 1 << top_s)
    return ("cook_mertz", (arity + 1) ** top_s)


def catalytic_dirty_bytes_required(arity: int, top_s: int) -> int:
    """Exact dirty scratchpad bytes required for top-`top_s` catalytic evaluation."""
    if arity < 1:
        raise ValueError(f"arity must be >= 1, got {arity}")
    if top_s <= 0:
        return 0
    if arity <= 2:
        # 2 uint64_t dirty registers (dL, dR) per catalytic level
        return 2 * top_s * 8
    # D BabyBear uint32_t dirty registers per catalytic level
    return arity * top_s * 4


@dataclass(frozen=True)
class TreeEvalSpec:
    """Exact integer specification for the 4-Tier space-time tree evaluation solver."""

    name: str
    tree_nodes: int
    tree_depth: int
    ram_budget_bytes: int
    arity: int = 2
    frame_bytes: int = 16
    has_closed_context_monoid: bool = False
    context_bytes: int = 16
    is_linear_chain: bool = False
    checkpoint_slot_bytes: int = 0
    catalytic_levels: int = 0
    dirty_available_bytes: int = 0
    dirty_aliases_clean: bool = False
    is_ring_op: bool = True
    max_catalytic_s: int = CATALYTIC_MAX_TOP_LEVELS
    revolve_max_reps: int = 8

    def __post_init__(self) -> None:
        if not self.name or not self.name.strip():
            raise ValueError("TreeEvalSpec.name must be non-empty")
        if self.tree_nodes < 1:
            raise ValueError(f"TreeEvalSpec `{self.name}` tree_nodes must be >= 1")
        if self.tree_depth < 0:
            raise ValueError(f"TreeEvalSpec `{self.name}` tree_depth must be >= 0")
        if self.ram_budget_bytes < 0:
            raise ValueError(f"TreeEvalSpec `{self.name}` ram_budget_bytes must be >= 0")
        if self.arity < 1:
            raise ValueError(f"TreeEvalSpec `{self.name}` arity must be >= 1")
        if self.frame_bytes < 1:
            raise ValueError(f"TreeEvalSpec `{self.name}` frame_bytes must be >= 1")
        if self.context_bytes < 1:
            raise ValueError(f"TreeEvalSpec `{self.name}` context_bytes must be >= 1")
        if self.checkpoint_slot_bytes < 0:
            raise ValueError(f"TreeEvalSpec `{self.name}` checkpoint_slot_bytes must be >= 0")
        if self.catalytic_levels < 0:
            raise ValueError(f"TreeEvalSpec `{self.name}` catalytic_levels must be >= 0")
        if self.dirty_available_bytes < 0:
            raise ValueError(f"TreeEvalSpec `{self.name}` dirty_available_bytes must be >= 0")
        if self.max_catalytic_s < 1:
            raise ValueError(f"TreeEvalSpec `{self.name}` max_catalytic_s must be >= 1")
        if self.revolve_max_reps < 1:
            raise ValueError(f"TreeEvalSpec `{self.name}` revolve_max_reps must be >= 1")


@dataclass(frozen=True)
class FourTierPlan:
    """Exact decision record emitted by the 4-Tier space-time solver."""

    name: str
    selected_tier: int  # 1 | 2 | 3 | 4 | 0 (rejected)
    tier_name: str
    clean_ram_bytes: int
    dirty_borrowed_bytes: int
    ram_budget_bytes: int
    time_multiplier: int
    catalytic_s: int
    catalytic_algorithm: str
    revolve_slots: int
    revolve_reps: int
    stack_frames: int
    reason: str
    diagnostics: Tuple[Diagnostic, ...]

    @property
    def is_ok(self) -> bool:
        return not any(d.is_error() for d in self.diagnostics)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "name": self.name,
            "status": "ok" if self.is_ok else "error",
            "selected_tier": self.selected_tier,
            "tier_name": self.tier_name,
            "clean_ram_bytes": self.clean_ram_bytes,
            "dirty_borrowed_bytes": self.dirty_borrowed_bytes,
            "ram_budget_bytes": self.ram_budget_bytes,
            "time_multiplier": self.time_multiplier,
            "catalytic_s": self.catalytic_s,
            "catalytic_algorithm": self.catalytic_algorithm,
            "revolve_slots": self.revolve_slots,
            "revolve_reps": self.revolve_reps,
            "stack_frames": self.stack_frames,
            "reason": self.reason,
            "diagnostics": [d.to_dict() for d in self.diagnostics],
        }

    def format_human(self) -> str:
        status = f"TIER {self.selected_tier} ({self.tier_name})" if self.is_ok else "REJECTED"
        return (
            f"4-Tier Space-Time Plan `{self.name}`: {status} | "
            f"clean={self.clean_ram_bytes} B (budget={self.ram_budget_bytes} B), "
            f"dirty={self.dirty_borrowed_bytes} B, frames={self.stack_frames}, "
            f"time={self.time_multiplier}x, algo={self.catalytic_algorithm}, reason={self.reason}"
        )


def plan_four_tier_tree_budget(spec: TreeEvalSpec) -> FourTierPlan:
    """Solve exact 4-Tier space-time allocation with Guarded Catalytic Tier 4 (`E5601`-`E5604`).

    Tier selection cascade (when `spec.catalytic_levels == 0`):
      1. Tier 1 — Algebraic / Context-Monoid (`O(1)` for linear chains, `O(log N)` HCL frames).
      2. Tier 2 — Flat Slab (`(tree_depth + 1) * frame_bytes`, default 16 B/frame, 1x time).
      3. Tier 3 — Binomial Revolve (`C(slots + reps, slots) >= tree_nodes`) for linear chains.
      4. Tier 4 — Guarded Top-`s` Catalytic (`1 <= s <= max_catalytic_s`, default `s <= 3`):
                  Ben-Or-Cleve `2^s` for `arity <= 2`, Cook-Mertz `(D + 1)^s` for `arity >= 3`.

    When `spec.catalytic_levels > 0`, Tier 4 is explicitly requested and verified directly
    against all 4 catalytic safety locks (`E5601`-`E5604`).
    """
    full_frames = spec.tree_depth + 1
    tier2_ram = full_frames * spec.frame_bytes

    # Auto-cascade through Tiers 1, 2, 3 when caller did not explicitly pin Tier 4
    if spec.catalytic_levels == 0:
        # Tier 1: Algebraic / Context-Monoid (O(1) chain or O(log N) Heavy-Child-Last)
        if spec.has_closed_context_monoid:
            if spec.is_linear_chain or spec.arity == 1:
                t1_frames = 1
                t1_ram = spec.context_bytes
                t1_reason = "tier1_context_monoid_o1_chain"
            else:
                ceil_log2 = (spec.tree_nodes - 1).bit_length() if spec.tree_nodes > 1 else 0
                t1_frames = min(full_frames, ceil_log2 + 2)
                if t1_frames < 1:
                    t1_frames = 1
                t1_ram = t1_frames * (spec.context_bytes + 8)
                t1_reason = "tier1_context_monoid_hcl_log_n"
            if t1_ram <= spec.ram_budget_bytes:
                return FourTierPlan(
                    name=spec.name,
                    selected_tier=1,
                    tier_name="tier1_context_monoid",
                    clean_ram_bytes=t1_ram,
                    dirty_borrowed_bytes=0,
                    ram_budget_bytes=spec.ram_budget_bytes,
                    time_multiplier=1,
                    catalytic_s=0,
                    catalytic_algorithm="none",
                    revolve_slots=0,
                    revolve_reps=0,
                    stack_frames=t1_frames,
                    reason=t1_reason,
                    diagnostics=(),
                )

        # Tier 2: Flat Slab (16 B/frame)
        if tier2_ram <= spec.ram_budget_bytes:
            return FourTierPlan(
                name=spec.name,
                selected_tier=2,
                tier_name="tier2_flat_slab",
                clean_ram_bytes=tier2_ram,
                dirty_borrowed_bytes=0,
                ram_budget_bytes=spec.ram_budget_bytes,
                time_multiplier=1,
                catalytic_s=0,
                catalytic_algorithm="none",
                revolve_slots=0,
                revolve_reps=0,
                stack_frames=full_frames,
                reason="tier2_flat_slab_fits_budget",
                diagnostics=(),
            )

        # Tier 3: Binomial Revolve (`C(s + r, s) >= t`) for linear checkpointable chains
        if spec.is_linear_chain:
            slot_bytes = (
                spec.checkpoint_slot_bytes
                if spec.checkpoint_slot_bytes > 0
                else spec.frame_bytes
            )
            avail_slots = spec.ram_budget_bytes // slot_bytes
            if avail_slots >= 1:
                reps = treeverse_repetition_count(spec.tree_nodes, avail_slots)
                if reps <= spec.revolve_max_reps and (
                    binomial_capacity(avail_slots, reps) >= spec.tree_nodes
                ):
                    return FourTierPlan(
                        name=spec.name,
                        selected_tier=3,
                        tier_name="tier3_binomial_revolve",
                        clean_ram_bytes=avail_slots * slot_bytes,
                        dirty_borrowed_bytes=0,
                        ram_budget_bytes=spec.ram_budget_bytes,
                        time_multiplier=max(1, reps),
                        catalytic_s=0,
                        catalytic_algorithm="none",
                        revolve_slots=avail_slots,
                        revolve_reps=reps,
                        stack_frames=avail_slots,
                        reason="tier3_binomial_revolve_exact",
                        diagnostics=(),
                    )

    # Tier 4: Guarded Top-s Catalytic (`s <= 3`) with explicit 4-Lock Guard (E5601-E5604)
    diags: List[Diagnostic] = []
    explicit_cat = spec.catalytic_levels > 0

    if explicit_cat:
        req_s = spec.catalytic_levels
    else:
        max_clean_frames = spec.ram_budget_bytes // spec.frame_bytes
        req_s = full_frames - max_clean_frames
        if req_s < 1:
            req_s = 1

    # Lock 4 (`E5604`): Non-ring / non-invertible operation rejected in catalytic region
    if not spec.is_ring_op and (explicit_cat or spec.dirty_available_bytes > 0):
        diags.append(
            Diagnostic(
                code="E5604",
                severity="error",
                kind="catalytic_non_ring_op",
                message=(
                    f"Lock 4 rejected catalytic TreeEval for `{spec.name}`: "
                    "non-ring / non-invertible operator cannot guarantee bit-exact dirty restoration"
                ),
                hint=(
                    "Use an algebraic ring/field operator (+, -, *, BabyBear F_p) for Tier 4 "
                    "catalytic evaluation, or apply Tier 1 context-monoid compression instead."
                ),
                facts={"name": spec.name, "is_ring_op": False, "arity": spec.arity},
            )
        )

    # Lock 3 (`E5603`): Dirty-aliasing conflict with clean output / stack
    if spec.dirty_aliases_clean and (explicit_cat or spec.dirty_available_bytes > 0):
        diags.append(
            Diagnostic(
                code="E5603",
                severity="error",
                kind="catalytic_dirty_aliasing",
                message=(
                    f"Lock 3 rejected catalytic TreeEval for `{spec.name}`: "
                    "borrowed dirty scratchpad aliases clean output or active stack memory"
                ),
                hint=(
                    "Borrow a strictly disjoint dirty memory slice that does not overlap the "
                    "target accumulator or live call-stack frames."
                ),
                facts={"name": spec.name, "dirty_aliases_clean": True},
            )
        )

    # Lock 2 (`E5602`): Time-blowup guard (`s > max_catalytic_s`, default `s > 3`)
    if req_s > spec.max_catalytic_s:
        if explicit_cat or spec.dirty_available_bytes > 0:
            algo_preview, mult_preview = catalytic_time_multiplier(spec.arity, req_s)
            diags.append(
                Diagnostic(
                    code="E5602",
                    severity="error",
                    kind="catalytic_time_blowup",
                    message=(
                        f"Lock 2 rejected catalytic TreeEval for `{spec.name}`: "
                        f"requested top-s={req_s} exceeds hard guard s <= {spec.max_catalytic_s} "
                        f"({algo_preview} would incur {mult_preview}x time blowup)"
                    ),
                    hint=(
                        "Cap catalytic top levels to s <= 3, increase clean RAM budget, "
                        "or use Tier 1 context-monoid / Heavy-Child-Last compression."
                    ),
                    facts={
                        "name": spec.name,
                        "requested_s": req_s,
                        "max_catalytic_s": spec.max_catalytic_s,
                        "would_be_multiplier": mult_preview,
                    },
                )
            )
        else:
            overflow = tier2_ram - spec.ram_budget_bytes
            diags.append(
                Diagnostic(
                    code="E5601",
                    severity="error",
                    kind="ram_budget_exceeded",
                    message=(
                        f"TreeEval `{spec.name}` requires {tier2_ram} B clean RAM, exceeding "
                        f"budget {spec.ram_budget_bytes} B by {overflow} B with 0 B dirty scratchpad"
                    ),
                    hint=(
                        "Enable Tier 1 closed context-monoid compression, expand #[ram_budget], "
                        "or provide disjoint dirty memory for guarded Tier 4 catalytic offload (s <= 3)."
                    ),
                    facts={
                        "name": spec.name,
                        "required_bytes": tier2_ram,
                        "ram_budget_bytes": spec.ram_budget_bytes,
                        "overflow_bytes": overflow,
                    },
                )
            )

    eff_s = min(req_s, spec.tree_depth) if req_s > 0 else 0
    algo_name, time_mult = catalytic_time_multiplier(spec.arity, req_s)
    dirty_needed = catalytic_dirty_bytes_required(spec.arity, req_s)
    rem_frames = max(0, spec.tree_depth - eff_s) + 1
    clean_ram_after = rem_frames * spec.frame_bytes

    # Lock 1 (`E5601`): Clean RAM budget OR dirty scratchpad capacity exceeded
    if not any(d.code in ("E5601", "E5602") for d in diags):
        if clean_ram_after > spec.ram_budget_bytes or dirty_needed > spec.dirty_available_bytes:
            clean_over = max(0, clean_ram_after - spec.ram_budget_bytes)
            dirty_short = max(0, dirty_needed - spec.dirty_available_bytes)
            diags.append(
                Diagnostic(
                    code="E5601",
                    severity="error",
                    kind="ram_budget_exceeded",
                    message=(
                        f"Lock 1 rejected `{spec.name}`: clean RAM {clean_ram_after} B "
                        f"(budget {spec.ram_budget_bytes} B, overflow {clean_over} B) or "
                        f"dirty scratchpad need {dirty_needed} B "
                        f"(available {spec.dirty_available_bytes} B, shortfall {dirty_short} B)"
                    ),
                    hint=(
                        "Provide enough disjoint dirty bytes for top-s catalytic registers "
                        "or raise clean RAM budget."
                    ),
                    facts={
                        "name": spec.name,
                        "clean_ram_bytes": clean_ram_after,
                        "ram_budget_bytes": spec.ram_budget_bytes,
                        "dirty_needed_bytes": dirty_needed,
                        "dirty_available_bytes": spec.dirty_available_bytes,
                        "catalytic_s": req_s,
                    },
                )
            )

    if diags:
        return FourTierPlan(
            name=spec.name,
            selected_tier=0,
            tier_name="rejected",
            clean_ram_bytes=clean_ram_after,
            dirty_borrowed_bytes=0,
            ram_budget_bytes=spec.ram_budget_bytes,
            time_multiplier=time_mult,
            catalytic_s=req_s,
            catalytic_algorithm=algo_name,
            revolve_slots=0,
            revolve_reps=0,
            stack_frames=rem_frames,
            reason=f"rejected_{diags[0].code.lower()}",
            diagnostics=tuple(diags),
        )

    tier4_name = (
        "tier4_guarded_catalytic_boc"
        if algo_name == "ben_or_cleve"
        else "tier4_guarded_catalytic_cook_mertz"
    )
    return FourTierPlan(
        name=spec.name,
        selected_tier=4,
        tier_name=tier4_name,
        clean_ram_bytes=clean_ram_after,
        dirty_borrowed_bytes=dirty_needed,
        ram_budget_bytes=spec.ram_budget_bytes,
        time_multiplier=time_mult,
        catalytic_s=req_s,
        catalytic_algorithm=algo_name,
        revolve_slots=0,
        revolve_reps=0,
        stack_frames=rem_frames,
        reason=f"tier4_{algo_name}_s{req_s}_exact",
        diagnostics=(),
    )


__all__ = [
    "BufferSpec",
    "BufferPlacement",
    "OverlayPlan",
    "MiniMallocResult",
    "plan_phase_overlays",
    "pack_overlays_minimalloc",
    "find_overlay_conflicts",
    "verify_overlay_disjoint",
    "RamBudgetReport",
    "verify_ram_budget",
    "extract_program_ram_budgets",
    "analyze_program_mem_budget",
    "RematNode",
    "RematDecision",
    "RematPlan",
    "plan_remat_guarded",
    "binomial_capacity",
    "treeverse_repetition_count",
    "treeverse_min_forward_steps",
    "TreeverseOp",
    "TreeversePlan",
    "plan_treeverse_checkpoints",
    "verify_treeverse_schedule",
    "BitFieldSpec",
    "ResolvedBitField",
    "BitPackedLayout",
    "parse_bitfield_type",
    "layout_bitpacked_struct",
    "emit_bitpacked_struct_c11",
    "run_mem_plan_spec",
    "CATALYTIC_MAX_TOP_LEVELS",
    "catalytic_time_multiplier",
    "catalytic_dirty_bytes_required",
    "TreeEvalSpec",
    "FourTierPlan",
    "plan_four_tier_tree_budget",
    "AllocWitnessChain",
    "find_shortest_alloc_witnesses",
    "format_budget_audit_tsv",
    "audit_program_zero_alloc_witnesses",
]


# ---------------------------------------------------------------------------
# Shortest-Hop Zero-Alloc Witness Chains (Blood `budget_audit.blood`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AllocWitnessChain:
    """Shortest call chain connecting a zero-alloc budgeted entry to a heap allocator."""

    entry_fn: str
    path: Tuple[str, ...]
    offending_cause: str

    @property
    def hops(self) -> int:
        return max(0, len(self.path) - 1)

    def format_chain(self) -> str:
        return f"{' -> '.join(self.path)} ({self.offending_cause})"


def find_shortest_alloc_witnesses(
    call_graph: Mapping[str, Sequence[str]],
    budgeted_entries: Sequence[str],
    direct_allocators: Mapping[str, str],
) -> Tuple[AllocWitnessChain, ...]:
    """Deterministic BFS returning the shortest-hop witness chain per budgeted entry."""
    from collections import deque

    witnesses: List[AllocWitnessChain] = []
    for entry in sorted(set(budgeted_entries)):
        if entry in direct_allocators:
            witnesses.append(
                AllocWitnessChain(
                    entry_fn=entry,
                    path=(entry,),
                    offending_cause=direct_allocators[entry],
                )
            )
            continue
        q: deque[Tuple[str, Tuple[str, ...]]] = deque([(entry, (entry,))])
        seen: Set[str] = {entry}
        found: Optional[AllocWitnessChain] = None
        while q:
            cur, cur_path = q.popleft()
            for callee in sorted(set(call_graph.get(cur, ()))):
                if callee in direct_allocators:
                    found = AllocWitnessChain(
                        entry_fn=entry,
                        path=cur_path + (callee,),
                        offending_cause=direct_allocators[callee],
                    )
                    break
                if callee not in seen:
                    seen.add(callee)
                    q.append((callee, cur_path + (callee,)))
            if found is not None:
                break
        if found is not None:
            witnesses.append(found)
    return tuple(witnesses)


def format_budget_audit_tsv(witnesses: Sequence[AllocWitnessChain]) -> str:
    """Format Blood `budget_audit.blood`-style TSV provenance report."""
    lines = ["entry_fn\thops\tcause\twitness_chain"]
    for w in witnesses:
        lines.append(f"{w.entry_fn}\t{w.hops}\t{w.offending_cause}\t{w.format_chain()}")
    return "\n".join(lines) + "\n"


def _collect_zc_calls_in_expr(expr: Optional[Expr], callees: Set[str], alloc_hits: List[str], forbidden: Set[str]) -> None:
    if expr is None:
        return
    if isinstance(expr, CallExpr):
        cname = ""
        if hasattr(expr.callee, "name") and isinstance(getattr(expr.callee, "name"), str):
            cname = getattr(expr.callee, "name")
        elif isinstance(expr.callee, FieldExpr):
            cname = expr.callee.field
        if cname:
            callees.add(cname)
            if cname in forbidden:
                alloc_hits.append(f"call:{cname}")
        _collect_zc_calls_in_expr(expr.callee, callees, alloc_hits, forbidden)
        for a in expr.args:
            _collect_zc_calls_in_expr(a, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, RawBlockExpr):
        raw_txt = str(getattr(expr, "code", "") or getattr(expr, "body", "") or "")
        for tok in ("malloc", "calloc", "realloc"):
            if re.search(rf"\b{tok}\s*\(", raw_txt):
                alloc_hits.append(f"raw:{tok}")
        return
    if isinstance(expr, Block):
        _collect_zc_calls_in_block(expr, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, BinExpr):
        _collect_zc_calls_in_expr(expr.left, callees, alloc_hits, forbidden)
        _collect_zc_calls_in_expr(expr.right, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, UnaryExpr):
        _collect_zc_calls_in_expr(expr.operand, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, CastExpr):
        _collect_zc_calls_in_expr(expr.expr, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, TryExpr):
        _collect_zc_calls_in_expr(expr.expr, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, IndexExpr):
        _collect_zc_calls_in_expr(expr.target, callees, alloc_hits, forbidden)
        _collect_zc_calls_in_expr(expr.index, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, FieldExpr):
        _collect_zc_calls_in_expr(expr.target, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, IfExpr):
        _collect_zc_calls_in_expr(expr.cond, callees, alloc_hits, forbidden)
        _collect_zc_calls_in_expr(expr.then_block, callees, alloc_hits, forbidden)
        if expr.else_branch is not None:
            _collect_zc_calls_in_expr(expr.else_branch, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, TernaryExpr):
        _collect_zc_calls_in_expr(expr.cond, callees, alloc_hits, forbidden)
        _collect_zc_calls_in_expr(expr.then_expr, callees, alloc_hits, forbidden)
        _collect_zc_calls_in_expr(expr.else_expr, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, (TupleExpr, ArrayLitExpr)):
        for el in expr.elems:
            _collect_zc_calls_in_expr(el, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, ArrayRepeatExpr):
        _collect_zc_calls_in_expr(expr.value, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, StructLitExpr):
        for _, fv in expr.fields:
            _collect_zc_calls_in_expr(fv, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, ClosureExpr):
        _collect_zc_calls_in_expr(expr.body, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, MatchExpr):
        _collect_zc_calls_in_expr(expr.subject, callees, alloc_hits, forbidden)
        for arm in expr.arms:
            _collect_zc_calls_in_expr(getattr(arm, "guard", None), callees, alloc_hits, forbidden)
            _collect_zc_calls_in_expr(getattr(arm, "body", None), callees, alloc_hits, forbidden)
        return
    if isinstance(expr, RegionExpr):
        _collect_zc_calls_in_expr(expr.body, callees, alloc_hits, forbidden)
        return
    if isinstance(expr, ParReduceExpr):
        _collect_zc_calls_in_expr(expr.body, callees, alloc_hits, forbidden)
        return


def _collect_zc_calls_in_block(blk: Block, callees: Set[str], alloc_hits: List[str], forbidden: Set[str]) -> None:
    for st in blk.stmts:
        if isinstance(st, LetStmt):
            _collect_zc_calls_in_expr(st.init, callees, alloc_hits, forbidden)
        elif isinstance(st, AssignStmt):
            _collect_zc_calls_in_expr(st.target, callees, alloc_hits, forbidden)
            _collect_zc_calls_in_expr(st.value, callees, alloc_hits, forbidden)
        elif isinstance(st, ExprStmt):
            _collect_zc_calls_in_expr(st.expr, callees, alloc_hits, forbidden)
        elif isinstance(st, ReturnStmt):
            _collect_zc_calls_in_expr(st.value, callees, alloc_hits, forbidden)
        elif isinstance(st, BlockYieldStmt):
            _collect_zc_calls_in_expr(st.value, callees, alloc_hits, forbidden)
        elif isinstance(st, DeferStmt):
            _collect_zc_calls_in_expr(st.body, callees, alloc_hits, forbidden)
        elif isinstance(st, WhileStmt):
            _collect_zc_calls_in_expr(st.cond, callees, alloc_hits, forbidden)
            _collect_zc_calls_in_block(st.body, callees, alloc_hits, forbidden)
        elif isinstance(st, (ForStmt, ForEachStmt, ParForStmt)):
            _collect_zc_calls_in_block(st.body, callees, alloc_hits, forbidden)
    tail = getattr(blk, "tail", None)
    if tail is not None:
        _collect_zc_calls_in_expr(tail, callees, alloc_hits, forbidden)


def audit_program_zero_alloc_witnesses(
    program: Program,
    budgeted_fns: Sequence[str],
    *,
    forbidden_calls: Sequence[str] = ("malloc", "calloc", "realloc", "free", "alloc", "heap_alloc"),
) -> Tuple[AllocWitnessChain, ...]:
    """Build static ZC call graph and emit shortest-hop zero-alloc violation witnesses."""
    forbidden = set(forbidden_calls)
    call_graph: Dict[str, List[str]] = {}
    direct_allocators: Dict[str, str] = {}

    def _visit_fn(fn: FnDef) -> None:
        callees: Set[str] = set()
        alloc_hits: List[str] = []
        if fn.body is not None:
            _collect_zc_calls_in_block(fn.body, callees, alloc_hits, forbidden)
        call_graph[fn.name] = sorted(callees)
        if alloc_hits:
            direct_allocators[fn.name] = alloc_hits[0]

    for item in program.items:
        if isinstance(item, FnDef):
            _visit_fn(item)
        elif isinstance(item, ImplBlock):
            for m in item.methods:
                _visit_fn(m)

    return find_shortest_alloc_witnesses(call_graph, budgeted_fns, direct_allocators)
