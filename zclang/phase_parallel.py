"""Which waves of `run_phases` may use several cores.

The phases of a wave share no declared column. This rules out the other ways two of
them could still meet: rows added or removed, a common incremental view, C code.
"""

from __future__ import annotations

from typing import Dict, Mapping, Sequence, Set, Tuple

from zclang.typesys import PhaseTraits


def wave_may_share_cores(
    names: Sequence[str],
    traits: Mapping[str, PhaseTraits],
    subscribers: Dict[Tuple[str, str], Tuple[str, ...]],
) -> bool:
    picked = [traits.get(n) for n in names]
    if any(t is None or t.raw for t in picked):
        return False
    if sum(t.extern for t in picked) > 1:  # two C calls at once: nothing says they may
        return False
    fed = [{v for (table, _), vs in subscribers.items() if table in t.written or table in t.structural for v in vs} for t in picked]
    for i, a in enumerate(picked):
        for j, b in enumerate(picked):
            if i == j:
                continue
            if set(a.structural) & set(b.touched):
                return False
            used: Set[str] = fed[j] | set(b.views)
            if fed[i] & used:
                return False
    return True
