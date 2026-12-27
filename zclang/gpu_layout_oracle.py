"""CPU-Only CuTe Layout Algebra, 32-Bank SRAM Swizzle Oracle, Auto Split-K & 1-CB Planner.

Pure Python 3 standard library only — strictly ZERO floats and ZERO `ast.Div` (`/`).
Every layout bijection check, bank-conflict multiplicity audit, Split-K occupancy
decision, and single-command-buffer barrier plan runs deterministically on CPU
without requiring a live GPU.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Dict, List, Optional, Sequence, Set, Tuple


def _ceil_div(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError(f"divisor must be > 0, got {b}")
    if a <= 0:
        return 0
    return (a + b - 1) // b


# ---------------------------------------------------------------------------
# 1. CuTe Layout Algebra (`ita9naiwa/modern-gpu-programming`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CuteLayout:
    """Colexicographic stride layout `(shape, stride)` over integer coordinates."""

    shape: Tuple[int, ...]
    stride: Tuple[int, ...]

    def __post_init__(self) -> None:
        if len(self.shape) != len(self.stride):
            raise ValueError(f"shape/stride rank mismatch: {len(self.shape)} vs {len(self.stride)}")
        if any(s <= 0 for s in self.shape):
            raise ValueError(f"shape dims must be > 0, got {self.shape}")

    def size(self) -> int:
        prod = 1
        for s in self.shape:
            prod *= s
        return prod

    def cosize(self) -> int:
        span = 0
        for s, d in zip(self.shape, self.stride):
            if d < 0:
                raise ValueError(f"negative stride unsupported in cosize: {self.stride}")
            span += (s - 1) * d
        return span + 1

    def offset(self, coords: Sequence[int]) -> int:
        if len(coords) != len(self.shape):
            raise ValueError(f"coords rank {len(coords)} != layout rank {len(self.shape)}")
        acc = 0
        for c, s, d in zip(coords, self.shape, self.stride):
            if c < 0 or c >= s:
                raise ValueError(f"coord {c} out of range [0, {s})")
            acc += c * d
        return acc

    def idx_to_coords(self, idx: int) -> Tuple[int, ...]:
        total = self.size()
        if idx < 0 or idx >= total:
            raise ValueError(f"index {idx} out of range [0, {total})")
        coords: List[int] = []
        rem = idx
        for s in self.shape:
            coords.append(rem % s)
            rem = rem // s
        return tuple(coords)

    def eval_1d(self, idx: int) -> int:
        return self.offset(self.idx_to_coords(idx))

    def is_bijective(self, codomain_size: Optional[int] = None) -> bool:
        total = self.size()
        target = total if codomain_size is None else codomain_size
        seen: Set[int] = set()
        for i in range(total):
            off = self.eval_1d(i)
            if off < 0 or off >= target or off in seen:
                return False
            seen.add(off)
        return len(seen) == target

    def coalesce(self) -> "CuteLayout":
        """Merge contiguous colexicographic modes `(s1, s2):(d1, d1*s1) -> (s1*s2):d1`."""
        out_s: List[int] = []
        out_d: List[int] = []
        for s, d in zip(self.shape, self.stride):
            if s == 1:
                continue
            if out_s and d == out_s[-1] * out_d[-1]:
                out_s[-1] = out_s[-1] * s
            else:
                out_s.append(s)
                out_d.append(d)
        if not out_s:
            return CuteLayout((1,), (0,))
        return CuteLayout(tuple(out_s), tuple(out_d))

    def complement(self, target_size: int) -> "CuteLayout":
        """Exact complement layout filling gaps up to `target_size` (ordered positive strides)."""
        if target_size <= 0:
            raise ValueError(f"target_size must be > 0, got {target_size}")
        coal = self.coalesce()
        if coal.stride == (0,) or coal.size() == 1:
            return CuteLayout((target_size,), (1,))
        pairs = sorted(zip(coal.stride, coal.shape), key=lambda p: p[0])
        comp_s: List[int] = []
        comp_d: List[int] = []
        cur = 1
        for d, s in pairs:
            if d <= 0:
                continue
            if d > cur:
                if d % cur != 0:
                    raise ValueError(f"layout {self} is not divisibly complementable at stride {d} vs {cur}")
                comp_s.append(d // cur)
                comp_d.append(cur)
            next_cur = d * s
            if next_cur > cur:
                cur = next_cur
        if cur < target_size:
            comp_s.append(_ceil_div(target_size, cur))
            comp_d.append(cur)
        if not comp_s:
            return CuteLayout((1,), (0,))
        return CuteLayout(tuple(comp_s), tuple(comp_d)).coalesce()

    def compose(self, inner: "CuteLayout") -> "CuteLayout":
        """Exact composition `self o inner` where `result.eval_1d(i) == self.eval_1d(inner.eval_1d(i))`."""
        outer = self.coalesce()
        if len(outer.shape) == 1:
            base_d = outer.stride[0]
            return CuteLayout(inner.shape, tuple(d * base_d for d in inner.stride)).coalesce()
        # General exact decomposition for 1D-stride inner layouts over outer modes
        out_s: List[int] = []
        out_d: List[int] = []
        for s_in, d_in in zip(inner.shape, inner.stride):
            if s_in == 1:
                continue
            rem_stride = d_in
            rem_shape = s_in
            for s_out, d_out in zip(outer.shape, outer.stride):
                if rem_shape == 1:
                    break
                if rem_stride >= s_out:
                    if rem_stride % s_out == 0:
                        rem_stride = rem_stride // s_out
                    continue
                if s_out % rem_stride == 0:
                    avail = s_out // rem_stride
                    take = min(avail, rem_shape)
                    out_s.append(take)
                    out_d.append(d_out * rem_stride)
                    rem_shape = _ceil_div(rem_shape, take)
                    rem_stride = 1
            if rem_shape > 1:
                raise ValueError(f"cannot symbolically compose {outer} o {inner}")
        if not out_s:
            return CuteLayout((1,), (0,))
        return CuteLayout(tuple(out_s), tuple(out_d)).coalesce()


# ---------------------------------------------------------------------------
# 2. 32-Bank SRAM Conflict & Swizzle Oracle
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SramBankReport:
    """Exact bank-conflict multiplicity report across a 2D SRAM tile."""

    rows: int
    cols: int
    row_stride: int
    swizzle_xor: bool
    num_banks: int
    max_row_way: int
    max_col_way: int
    conflict_free: bool


def recommend_conflict_free_stride(cols: int, num_banks: int = 32) -> int:
    """Return smallest `stride >= cols` coprime to `num_banks` (0 column conflicts)."""
    if cols <= 0 or num_banks <= 0:
        raise ValueError("cols and num_banks must be > 0")
    s = cols
    while math.gcd(s, num_banks) != 1:
        s += 1
    return s


def analyze_sram_banks(
    rows: int,
    cols: int,
    *,
    row_stride: Optional[int] = None,
    swizzle_xor: bool = False,
    num_banks: int = 32,
) -> SramBankReport:
    """Exhaustively compute max row-way and column-way bank conflict counts on CPU."""
    if rows <= 0 or cols <= 0 or num_banks <= 0:
        raise ValueError("rows, cols, and num_banks must be > 0")
    stride = cols if row_stride is None else int(row_stride)
    if stride <= 0:
        raise ValueError(f"row_stride must be > 0, got {stride}")

    def bank_of(r: int, c: int) -> int:
        col_eff = (c ^ r) if swizzle_xor else c
        return (r * stride + col_eff) % num_banks

    max_row_way = 1
    for r in range(rows):
        counts: Dict[int, int] = {}
        for c in range(cols):
            b = bank_of(r, c)
            nv = counts.get(b, 0) + 1
            counts[b] = nv
            if nv > max_row_way:
                max_row_way = nv

    max_col_way = 1
    for c in range(cols):
        counts_c: Dict[int, int] = {}
        for r in range(rows):
            b = bank_of(r, c)
            nv = counts_c.get(b, 0) + 1
            counts_c[b] = nv
            if nv > max_col_way:
                max_col_way = nv

    return SramBankReport(
        rows=rows,
        cols=cols,
        row_stride=stride,
        swizzle_xor=swizzle_xor,
        num_banks=num_banks,
        max_row_way=max_row_way,
        max_col_way=max_col_way,
        conflict_free=(max_row_way == 1 and max_col_way == 1),
    )


# ---------------------------------------------------------------------------
# 3. Auto Split-K Occupancy Planner (`flashinfer#5481`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SplitKPlan:
    """Split-K tile partitioning decision when `base_ctas < num_sms`."""

    m: int
    n: int
    k: int
    tile_m: int
    tile_n: int
    num_sms: int
    base_ctas: int
    split_k: int
    total_ctas: int
    k_per_split: int
    fused_reduce_epilogue: bool


def plan_split_k(
    m: int,
    n: int,
    k: int,
    tile_m: int,
    tile_n: int,
    num_sms: int,
    *,
    min_k_per_split: int = 64,
) -> SplitKPlan:
    """Choose integer `split_k` to saturate `num_sms` on small decode batches."""
    if min(m, n, k, tile_m, tile_n, num_sms, min_k_per_split) <= 0:
        raise ValueError("all GEMM dimensions, tile sizes, num_sms, and min_k_per_split must be > 0")
    base_ctas = _ceil_div(m, tile_m) * _ceil_div(n, tile_n)
    split_k = 1
    if base_ctas < num_sms and k >= 2 * min_k_per_split:
        needed = _ceil_div(num_sms, base_ctas)
        max_allowed = k // min_k_per_split
        split_k = max(1, min(needed, max_allowed))
    k_per_split = _ceil_div(k, split_k)
    return SplitKPlan(
        m=m,
        n=n,
        k=k,
        tile_m=tile_m,
        tile_n=tile_n,
        num_sms=num_sms,
        base_ctas=base_ctas,
        split_k=split_k,
        total_ctas=base_ctas * split_k,
        k_per_split=k_per_split,
        fused_reduce_epilogue=(split_k > 1),
    )


# ---------------------------------------------------------------------------
# 4. Single-Command-Buffer (1-CB) Pass Planner (`silicon-llm`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class GpuDispatchOp:
    """One GPU kernel dispatch with buffer read/write sets."""

    name: str
    reads: Tuple[str, ...] = ()
    writes: Tuple[str, ...] = ()
    requires_host_sync: bool = False


@dataclass(frozen=True)
class SingleCbPlan:
    """Packed command-buffer schedule with minimal inter-op GPU barriers."""

    total_ops: int
    command_buffers: int
    barriers_inserted: int
    command_buffers_saved: int
    batches: Tuple[Tuple[str, ...], ...]


def plan_single_cb_pass(ops: Sequence[GpuDispatchOp]) -> SingleCbPlan:
    """Pack host-sync-free dispatches into 1 command buffer with hazard barriers."""
    if not ops:
        return SingleCbPlan(
            total_ops=0,
            command_buffers=0,
            barriers_inserted=0,
            command_buffers_saved=0,
            batches=(),
        )
    batches: List[Tuple[str, ...]] = []
    cur_batch: List[str] = []
    pending_reads: Set[str] = set()
    pending_writes: Set[str] = set()
    barriers = 0

    for op in ops:
        rset = set(op.reads)
        wset = set(op.writes)
        if cur_batch and op.requires_host_sync:
            batches.append(tuple(cur_batch))
            cur_batch = []
            pending_reads.clear()
            pending_writes.clear()
        elif cur_batch:
            raw_hazard = bool(rset & pending_writes)
            waw_hazard = bool(wset & pending_writes)
            war_hazard = bool(wset & pending_reads)
            if raw_hazard or waw_hazard or war_hazard:
                barriers += 1
                pending_reads.clear()
                pending_writes.clear()
        cur_batch.append(op.name)
        pending_reads.update(rset)
        pending_writes.update(wset)

    if cur_batch:
        batches.append(tuple(cur_batch))

    n_ops = len(ops)
    n_cb = len(batches)
    return SingleCbPlan(
        total_ops=n_ops,
        command_buffers=n_cb,
        barriers_inserted=barriers,
        command_buffers_saved=max(0, n_ops - n_cb),
        batches=tuple(batches),
    )


__all__ = [
    "CuteLayout",
    "SramBankReport",
    "recommend_conflict_free_stride",
    "analyze_sram_banks",
    "SplitKPlan",
    "plan_split_k",
    "GpuDispatchOp",
    "SingleCbPlan",
    "plan_single_cb_pass",
]
