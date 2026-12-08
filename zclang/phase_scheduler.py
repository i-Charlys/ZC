"""ZC 2.0 Effect-Declared Phase Conflict Analyzer & Minimal Parallel DAG Wave Scheduler (`--dump-phases`).

Pure Python stdlib only (exact integer/set conflict graph — ZERO floats).

For any `run_phases(P0, P1, ..., Pn-1)` schedule:
  - Computes each phase's exact `(table, state, column)` read set `R(Pi)` and write set `W(Pi)`
    (including structural partition writes implied by `transitions(Table: Src -> Dst)`).
  - Adds directed conflict edge `Pi -> Pj` (`i < j`) iff Bernstein's conditions fail:
      * RAW: `W(Pi) ∩ R(Pj) != ∅`
      * WAR: `R(Pi) ∩ W(Pj) != ∅`
      * WAW: `W(Pi) ∩ W(Pj) != ∅`
  - Computes the exact minimum-depth ASAP wave layering:
      `wave(Pi) = 0` if no predecessor conflict, else `1 + max(wave(Pk) for Pk -> Pi)`.
  - Guarantees every pair of phases in the same wave has strictly disjoint footprints
    (`W(Pa) ∩ (R(Pb) ∪ W(Pb)) == ∅` and `R(Pa) ∩ W(Pb) == ∅`), enabling 0-mutex,
    race-free parallel wave execution in C11.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

from zclang.ast import Program
from zclang.typesys import PhaseInfo, TypeCheckResult


ColKey = Tuple[str, str, str]  # (table, state, column)


def _format_col(c: ColKey) -> str:
    return f"{c[0]}.{c[1]}.{c[2]}"


@dataclass(frozen=True)
class PhaseConflictEdge:
    """Directed dependency edge `src_phase -> dst_phase` induced by column hazard."""

    src_phase: str
    dst_phase: str
    hazard: str  # "RAW" | "WAR" | "WAW" | "RAW+WAR" | ...
    columns: Tuple[ColKey, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "from": self.src_phase,
            "to": self.dst_phase,
            "hazard": self.hazard,
            "columns": [_format_col(c) for c in self.columns],
        }


@dataclass(frozen=True)
class PhaseWave:
    """Single parallel execution wave of mutually conflict-free phases."""

    wave_index: int
    phases: Tuple[str, ...]

    @property
    def is_parallel(self) -> bool:
        return len(self.phases) > 1

    def to_dict(self) -> Dict[str, Any]:
        return {
            "wave": self.wave_index,
            "parallel": self.is_parallel,
            "phases": list(self.phases),
        }


@dataclass(frozen=True)
class PhaseSchedulePlan:
    """Complete conflict DAG and minimal parallel wave schedule for one `run_phases(...)` site."""

    call_expr_id: int
    phase_order: Tuple[str, ...]
    edges: Tuple[PhaseConflictEdge, ...]
    waves: Tuple[PhaseWave, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "phases": list(self.phase_order),
            "wave_count": len(self.waves),
            "conflict_count": len(self.edges),
            "conflicts": [e.to_dict() for e in self.edges],
            "waves": [w.to_dict() for w in self.waves],
        }


@dataclass(frozen=True)
class PhaseScheduleReport:
    """Complete phase footprint & parallel wave schedule report for a compilation unit."""

    phase_footprints: Dict[str, Dict[str, Tuple[str, ...]]]
    schedules: Tuple[PhaseSchedulePlan, ...]
    schedule_by_call: Dict[int, PhaseSchedulePlan]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "phase_count": len(self.phase_footprints),
            "phases": {
                pname: {
                    "reads": list(fp["reads"]),
                    "writes": list(fp["writes"]),
                    "transitions": list(fp["transitions"]),
                    "exec_space": fp["exec_space"][0] if fp["exec_space"] else "auto",
                }
                for pname, fp in sorted(self.phase_footprints.items())
            },
            "schedules": [s.to_dict() for s in self.schedules],
        }

    def format_human(self) -> str:
        if not self.phase_footprints and not self.schedules:
            return "Phase Parallel DAG Schedule: (no phases declared)"
        lines: List[str] = ["=== ZC 2.0 Effect Phase Conflict DAG & Parallel Wave Schedule ==="]
        for pname, fp in self.phase_footprints.items():
            r_str = ", ".join(fp["reads"]) if fp["reads"] else "(none)"
            w_str = ", ".join(fp["writes"]) if fp["writes"] else "(none)"
            t_str = ", ".join(fp["transitions"]) if fp["transitions"] else "(none)"
            sp = fp["exec_space"][0] if fp["exec_space"] else "auto"
            lines.append(f"phase {pname} [on {sp}]")
            lines.append(f"  reads:       {r_str}")
            lines.append(f"  writes:      {w_str}")
            if fp["transitions"]:
                lines.append(f"  transitions: {t_str}")
        for idx, sched in enumerate(self.schedules, start=1):
            lines.append(f"schedule[{idx}]: run_phases({', '.join(sched.phase_order)})")
            if sched.edges:
                for e in sched.edges:
                    cols = ", ".join(_format_col(c) for c in e.columns)
                    lines.append(f"  edge: {e.src_phase} -> {e.dst_phase} [{e.hazard}] on {cols}")
            else:
                lines.append("  edges: (none — all phases completely independent!)")
            for w in sched.waves:
                mode = "PARALLEL (0-mutex)" if w.is_parallel else "serial"
                lines.append(f"  wave {w.wave_index} [{mode}]: {', '.join(w.phases)}")
        return "\n".join(lines)


def _effective_reads_writes(
    pinfo: PhaseInfo, tc: TypeCheckResult
) -> Tuple[FrozenSet[ColKey], FrozenSet[ColKey]]:
    """Return exact `(reads, writes)` sets including partition structural writes from transitions."""
    rset: Set[ColKey] = set(pinfo.reads)
    wset: Set[ColKey] = set(pinfo.writes)
    for tname, src_st, dst_st in pinfo.transitions:
        tinfo = tc.tables.get(tname)
        if tinfo is not None:
            for st_name in (src_st, dst_st):
                st_info = tinfo.state_map.get(st_name)
                if st_info is not None:
                    for col in st_info.columns:
                        wset.add((tname, st_name, col.name))
        else:
            wset.add((tname, src_st, "*"))
            wset.add((tname, dst_st, "*"))
    return frozenset(rset), frozenset(wset)


def build_phase_schedule(
    call_expr_id: int,
    phase_names: Sequence[str],
    tc: TypeCheckResult,
) -> PhaseSchedulePlan:
    """Compute exact conflict DAG and minimum-wave parallel schedule for `phase_names`."""
    n = len(phase_names)
    reads_list: List[FrozenSet[ColKey]] = []
    writes_list: List[FrozenSet[ColKey]] = []
    for pname in phase_names:
        pinfo = tc.phases[pname]
        r, w = _effective_reads_writes(pinfo, tc)
        reads_list.append(r)
        writes_list.append(w)

    edges: List[PhaseConflictEdge] = []
    preds: List[List[int]] = [[] for _ in range(n)]

    for i in range(n):
        for j in range(i + 1, n):
            raw_cols = writes_list[i] & reads_list[j]
            war_cols = reads_list[i] & writes_list[j]
            waw_cols = writes_list[i] & writes_list[j]
            # Also handle same phase invoked twice in one run_phases call
            if phase_names[i] == phase_names[j] and not (raw_cols or war_cols or waw_cols):
                # Same phase twice: preserve sequential order if it has any writes
                if writes_list[i]:
                    waw_cols = writes_list[i]
            if raw_cols or war_cols or waw_cols:
                hazards: List[str] = []
                if raw_cols:
                    hazards.append("RAW")
                if war_cols:
                    hazards.append("WAR")
                if waw_cols:
                    hazards.append("WAW")
                all_cols = tuple(sorted(raw_cols | war_cols | waw_cols))
                edges.append(
                    PhaseConflictEdge(
                        src_phase=phase_names[i],
                        dst_phase=phase_names[j],
                        hazard="+".join(hazards),
                        columns=all_cols,
                    )
                )
                preds[j].append(i)

    # Exact ASAP wave depth (integer topological DP on DAG where all edges satisfy i < j)
    wave_of: List[int] = [0] * n
    for j in range(n):
        if preds[j]:
            wave_of[j] = 1 + max(wave_of[p] for p in preds[j])

    max_wave = max(wave_of) if wave_of else -1
    waves: List[PhaseWave] = []
    for w_idx in range(max_wave + 1):
        members = tuple(phase_names[i] for i in range(n) if wave_of[i] == w_idx)
        if members:
            waves.append(PhaseWave(wave_index=w_idx, phases=members))

    return PhaseSchedulePlan(
        call_expr_id=call_expr_id,
        phase_order=tuple(phase_names),
        edges=tuple(edges),
        waves=tuple(waves),
    )


def analyze_phase_schedules(prog: Program, tc: TypeCheckResult) -> PhaseScheduleReport:
    """Analyze all `phase` footprints and all `run_phases(...)` call sites in `prog`."""
    _ = prog
    footprints: Dict[str, Dict[str, Tuple[str, ...]]] = {}
    for pname, pinfo in tc.phases.items():
        footprints[pname] = {
            "reads": tuple(_format_col(c) for c in sorted(pinfo.reads)),
            "writes": tuple(_format_col(c) for c in sorted(pinfo.writes)),
            "transitions": tuple(f"{t}: {s} -> {d}" for t, s, d in pinfo.transitions),
            "exec_space": (pinfo.exec_space,),
        }

    schedules: List[PhaseSchedulePlan] = []
    by_call: Dict[int, PhaseSchedulePlan] = {}
    for call_id, rp_info in tc.run_phases_calls.items():
        plan = build_phase_schedule(call_id, rp_info.phase_names, tc)
        schedules.append(plan)
        by_call[call_id] = plan

    # If phases are declared without explicit `run_phases`, still compute default declaration-order schedule for `--dump-phases`
    if not schedules and tc.phases:
        default_plan = build_phase_schedule(0, tuple(tc.phases.keys()), tc)
        schedules.append(default_plan)

    return PhaseScheduleReport(
        phase_footprints=footprints,
        schedules=tuple(schedules),
        schedule_by_call=by_call,
    )


__all__ = [
    "ColKey",
    "PhaseConflictEdge",
    "PhaseWave",
    "PhaseSchedulePlan",
    "PhaseScheduleReport",
    "build_phase_schedule",
    "analyze_phase_schedules",
]
