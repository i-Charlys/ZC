"""Monotone lattice & freshness-gated propagator solver for `zc lift`.

Adapted from OrionReed/bireactive (`src/propagators/lattice.ts` & `solver.ts`)
to pure Python 3 stdlib (zero floats, zero `/` division, Python `int` bitsets).

Guarantees:
  - Monotone narrowing only (`meet` strictly shrinks candidate sets / intervals).
  - Freshness-gated wave fixpoint: only propagators whose `reads` narrowed in
    the previous wave are re-run.
  - Guaranteed termination by construction on finite lattices.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable, Dict, Generic, Iterable, List, Optional, Sequence, Set, Tuple, TypeVar

T = TypeVar("T")


class Lattice(Generic[T]):
    """Meet-semilattice interface with top, meet, equality, and bottom test."""

    top: T

    def meet(self, a: T, b: T) -> T:
        raise NotImplementedError

    def equals(self, a: T, b: T) -> bool:
        return a == b

    def is_bottom(self, a: T) -> bool:
        raise NotImplementedError


class BitSetLattice(Lattice[int]):
    """Finite candidate-set lattice encoded as a Python `int` bitmask."""

    def __init__(self, names: Sequence[str]) -> None:
        self.names: Tuple[str, ...] = tuple(names)
        self.bit_of: Dict[str, int] = {name: (1 << idx) for idx, name in enumerate(self.names)}
        self.top: int = (1 << len(self.names)) - 1

    def mask_of(self, *names: str) -> int:
        m = 0
        for n in names:
            m |= self.bit_of.get(n, 0)
        return m

    def meet(self, a: int, b: int) -> int:
        return a & b

    def is_bottom(self, a: int) -> bool:
        return a == 0

    def members(self, mask: int) -> Tuple[str, ...]:
        return tuple(n for i, n in enumerate(self.names) if mask & (1 << i))


IntInterval = Tuple[Optional[int], Optional[int]]


class IntIntervalLattice(Lattice[IntInterval]):
    """Exact integer interval `[lo, hi]` lattice (`None` = unbounded, zero floats)."""

    top: IntInterval = (None, None)

    def meet(self, a: IntInterval, b: IntInterval) -> IntInterval:
        lo_a, hi_a = a
        lo_b, hi_b = b
        if lo_a is None:
            lo = lo_b
        elif lo_b is None:
            lo = lo_a
        else:
            lo = lo_a if lo_a >= lo_b else lo_b
        if hi_a is None:
            hi = hi_b
        elif hi_b is None:
            hi = hi_a
        else:
            hi = hi_a if hi_a <= hi_b else hi_b
        return (lo, hi)

    def is_bottom(self, a: IntInterval) -> bool:
        lo, hi = a
        return lo is not None and hi is not None and lo > hi


class LatticeCell(Generic[T]):
    """Mutable cell tagged with a `Lattice`, narrowed monotonically via `merge`."""

    __slots__ = ("name", "lattice", "value", "id")

    def __init__(self, lattice: Lattice[T], init: Optional[T] = None, name: str = "") -> None:
        self.name = name
        self.lattice = lattice
        self.value: T = lattice.top if init is None else init
        self.id = id(self)

    def merge(self, info: T) -> bool:
        nxt = self.lattice.meet(self.value, info)
        if self.lattice.equals(nxt, self.value):
            return False
        self.value = nxt
        return True

    def is_contradiction(self) -> bool:
        return self.lattice.is_bottom(self.value)

    def is_top(self) -> bool:
        return self.lattice.equals(self.value, self.lattice.top)


@dataclass
class Propagator:
    """Declares read/write cell topology and a monotone `step` callback."""

    reads: Tuple[LatticeCell, ...]
    writes: Tuple[LatticeCell, ...]
    step: Callable[[], None]


class PropagatorSolver:
    """Freshness-gated monotone fixpoint solver (adapted from `bireactive/solver.ts`)."""

    def __init__(self, max_waves: int = 4096) -> None:
        self._max_waves = max_waves
        self._entries: List[Propagator] = []
        self._readers: Dict[int, List[Propagator]] = {}
        self.stalled: bool = False
        self.waves: int = 0

    def add(self, prop: Propagator) -> None:
        self._entries.append(prop)
        for rc in prop.reads:
            self._readers.setdefault(rc.id, []).append(prop)

    def solve(self) -> bool:
        """Run propagators to fixpoint; returns True if converged without stall."""
        self.stalled = False
        self.waves = 0
        pending: List[Propagator] = list(self._entries)
        while pending:
            if self.waves >= self._max_waves:
                self.stalled = True
                return False
            self.waves += 1
            snapshot_before: Dict[int, object] = {}
            for p in pending:
                for wc in p.writes:
                    if wc.id not in snapshot_before:
                        snapshot_before[wc.id] = wc.value
            for p in pending:
                p.step()
            fresh_ids: Set[int] = set()
            for p in pending:
                for wc in p.writes:
                    if not wc.lattice.equals(wc.value, snapshot_before[wc.id]):
                        fresh_ids.add(wc.id)
            if not fresh_ids:
                break
            next_seen: Set[int] = set()
            next_pending: List[Propagator] = []
            for cid in fresh_ids:
                for rp in self._readers.get(cid, ()):
                    rid = id(rp)
                    if rid not in next_seen:
                        next_seen.add(rid)
                        next_pending.append(rp)
            pending = next_pending
        return True


# ---------------------------------------------------------------------------
# ZC Representation Lattice for C-to-ZC Lifting
# ---------------------------------------------------------------------------

REPR_NAMES: Tuple[str, ...] = (
    "SCALAR",
    "SLICE_RO",
    "SLICE_RW",
    "CURSOR",
    "CURSOR_REF",
    "REF_RO",
    "REF_RW",
    "POOL_NODE",
    "ARRAY_NODE",
    "SPAN",
    "FN_TAG",
    "FILE_CURSOR",
    "OPAQUE_U64",
)

REPR_LATTICE = BitSetLattice(REPR_NAMES)
REPR_ALL = REPR_LATTICE.top
REPR_NON_SPAN = REPR_ALL & ~REPR_LATTICE.mask_of("SPAN")
REPR_SPAN_ONLY = REPR_LATTICE.mask_of("SPAN")
REPR_ARRAY_ONLY = REPR_LATTICE.mask_of("ARRAY_NODE")
REPR_POOL_ONLY = REPR_LATTICE.mask_of("POOL_NODE")
REPR_SCALAR_ONLY = REPR_LATTICE.mask_of("SCALAR")
REPR_SLICE_COMPAT = REPR_LATTICE.mask_of("SLICE_RO", "SLICE_RW", "CURSOR")


def install_bidirectional_compat(
    solver: PropagatorSolver,
    a: LatticeCell[int],
    b: LatticeCell[int],
    *,
    allow_span_mismatch: bool = False,
) -> None:
    """Propagate representation compatibility between `a` and `b` in both directions.

    Specifically: if one side is narrowed to `SPAN`-only (or excludes `SPAN`),
    propagate that constraint across assignments/calls/returns unless explicitly
    bridged, preventing `_ZcSpan` from colliding with `ARRAY_NODE`/`SCALAR`.
    """
    span_bit = REPR_SPAN_ONLY

    def _step() -> None:
        va = a.value
        vb = b.value
        if va == 0 or vb == 0:
            return
        if not allow_span_mismatch:
            # If A cannot be SPAN, B cannot be SPAN-only; if A is SPAN-only, narrow B if compatible
            if not (va & span_bit) and (vb & span_bit) and (vb & ~span_bit):
                b.merge(vb & ~span_bit)
            if not (vb & span_bit) and (va & span_bit) and (va & ~span_bit):
                a.merge(va & ~span_bit)
        # If one side is ARRAY_NODE-only, narrow the other side if it includes ARRAY_NODE
        if va == REPR_ARRAY_ONLY and (vb & REPR_ARRAY_ONLY):
            b.merge(REPR_ARRAY_ONLY)
        if vb == REPR_ARRAY_ONLY and (va & REPR_ARRAY_ONLY):
            a.merge(REPR_ARRAY_ONLY)
        # If one side is POOL_NODE-only, narrow the other side if it includes POOL_NODE
        if va == REPR_POOL_ONLY and (vb & REPR_POOL_ONLY):
            b.merge(REPR_POOL_ONLY)
        if vb == REPR_POOL_ONLY and (va & REPR_POOL_ONLY):
            a.merge(REPR_POOL_ONLY)

    solver.add(Propagator(reads=(a, b), writes=(a, b), step=_step))
