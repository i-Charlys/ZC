"""ZC 2.0 DBSP Algebraic Auto-Differentiation Pass (`--dump-dbsp`).

Pure Python stdlib only (exact integer/algebraic analysis — ZERO floats).

Applies the four exact DBSP algebraic differentiation laws (proved in `lean4/ZcvidDbspAlgebra.lean`):
  1. Linear (`filter`, `map`, `group_by` + `sum`/`count`):
       `L^Δ(Δx) = L(Δx)`  -> `ZcDbspGroupSum` (invertible, `O(|Δ|)`)
  2. Bilinear Equi-Join (`join a in T1.S1, b in T2.S2 on a.k == b.k`):
       `(A ⋈ B)^Δ = (ΔA ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB)`
       -> `ZcDbspJoinState` (exact Leibniz rule, `O(|ΔA|*deg(B) + |ΔB|*deg(A))`)
  3. Recursive Fixpoint (`fixpoint reach from Sources via Cables`):
       `D^2` incremental reachability with exact derivation-count `-1` retraction
       -> `ZcDbspReachState` (`O(|affected_cone|)`)
  4. Non-Invertible Aggregate (`min` / `max`):
       NOT a group homomorphism (no `O(1)` subtraction on `-1` deletion!)
       -> `ZcDbspMinMax` (honest `O(|Δ| log N)` indexed binary heap)
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

from zclang.ast import IncrementalViewDef, Program
from zclang.typesys import IncrementalViewInfo, TypeCheckResult


@dataclass(frozen=True)
class DbspOpNode:
    """Single algebraic operator in a differentiated DBSP dataflow pipeline."""

    op: str  # "scan_delta" | "filter" | "map" | "group_sum" | "group_count" | "minmax_heap" | "leibniz_join" | "fixpoint_reach"
    law: str  # "L^Δ(Δx) = L(Δx)" | "Leibniz: (ΔA ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB)" | "D^2 fixpoint (-1 retraction)" | "non-invertible heap"
    c_runtime_type: str  # "ZcDbspGroupSum" | "ZcDbspJoinState" | "ZcDbspReachState" | "ZcDbspMinMax" | "ZcZSet"
    complexity: str  # "O(|Δ|)" | "O(|Δ| log N)" | "O(|ΔA|*deg + |ΔB|*deg)" | "O(|affected_cone|)"
    invertible: bool
    detail: str = ""

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "op": self.op,
            "law": self.law,
            "c_runtime_type": self.c_runtime_type,
            "complexity": self.complexity,
            "invertible": self.invertible,
        }
        if self.detail:
            d["detail"] = self.detail
        return d


@dataclass(frozen=True)
class DbspViewPlan:
    """Complete differentiated DBSP execution plan for one `incremental view`."""

    view_name: str
    query_kind: str  # "from" | "join" | "fixpoint"
    algebraic_class: str  # "linear" | "bilinear_leibniz" | "recursive_fixpoint" | "non_invertible_heap"
    backing_struct: str  # "ZcDbspGroupSum" | "ZcDbspJoinState" | "ZcDbspReachState" | "ZcDbspMinMax"
    complexity: str
    invertible: bool
    exact_retraction: bool
    source_tables: Tuple[Tuple[str, str], ...]  # ((table, state), ...)
    operators: Tuple[DbspOpNode, ...]
    formula: str
    info: IncrementalViewInfo

    def to_dict(self) -> Dict[str, Any]:
        return {
            "view": self.view_name,
            "query_kind": self.query_kind,
            "algebraic_class": self.algebraic_class,
            "backing_struct": self.backing_struct,
            "complexity": self.complexity,
            "invertible": self.invertible,
            "exact_retraction": self.exact_retraction,
            "sources": [f"{t}.{s}" for t, s in self.source_tables],
            "formula": self.formula,
            "operators": [o.to_dict() for o in self.operators],
        }


@dataclass(frozen=True)
class DbspPlanReport:
    """Complete DBSP auto-differentiation report for a compilation unit."""

    views: Tuple[DbspViewPlan, ...]
    view_map: Dict[str, DbspViewPlan]
    # (table_name, state_name) -> tuple of subscribing view names (deterministic declaration order)
    subscribers: Dict[Tuple[str, str], Tuple[str, ...]]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "view_count": len(self.views),
            "views": [v.to_dict() for v in self.views],
            "subscriptions": {
                f"{t}.{s}": list(vs) for (t, s), vs in sorted(self.subscribers.items())
            },
        }

    def format_human(self) -> str:
        if not self.views:
            return "DBSP Auto-Differentiation Plan: (no incremental views)"
        lines: List[str] = ["=== ZC 2.0 DBSP Algebraic Auto-Differentiation Plan ==="]
        for vp in self.views:
            inv_tag = "invertible (Abelian Z-Set)" if vp.invertible else "non-invertible (indexed heap, no O(1) subtract)"
            lines.append(
                f"view {vp.view_name} [{vp.algebraic_class}] -> {vp.backing_struct}"
            )
            lines.append(f"  sources:    {', '.join(f'{t}.{s}' for t, s in vp.source_tables)}")
            lines.append(f"  formula:    {vp.formula}")
            lines.append(f"  complexity: {vp.complexity} | {inv_tag}")
            for idx, op in enumerate(vp.operators, start=1):
                det = f" ({op.detail})" if op.detail else ""
                lines.append(
                    f"  op[{idx}]:     {op.op}{det} | {op.law} | {op.c_runtime_type} [{op.complexity}]"
                )
        return "\n".join(lines)


def _differentiate_view(vinfo: IncrementalViewInfo) -> DbspViewPlan:
    vdef: IncrementalViewDef = vinfo.ast_node
    ops: List[DbspOpNode] = []
    sources: List[Tuple[str, str]] = [(vinfo.source_table, vinfo.source_state)]

    if vinfo.query_kind == "fixpoint":
        assert vinfo.via_table is not None and vinfo.via_state is not None
        sources.append((vinfo.via_table, vinfo.via_state))
        ops.append(
            DbspOpNode(
                op="scan_delta",
                law="D(Seeds)_t = Seeds_t - Seeds_{t-1}, D(Edges)_t = Edges_t - Edges_{t-1}",
                c_runtime_type="ZcDbspReachState",
                complexity="O(|Δ|)",
                invertible=True,
                detail=f"seeds={vinfo.source_table}.{vinfo.source_state}, edges={vinfo.via_table}.{vinfo.via_state}",
            )
        )
        ops.append(
            DbspOpNode(
                op="fixpoint_reach",
                law="D^2 incremental reachability with exact derivation-count -1 retraction",
                c_runtime_type="ZcDbspReachState",
                complexity="O(|affected_cone|)",
                invertible=True,
                detail="reach(Sources, Cables)",
            )
        )
        return DbspViewPlan(
            view_name=vinfo.name,
            query_kind="fixpoint",
            algebraic_class="recursive_fixpoint",
            backing_struct="ZcDbspReachState",
            complexity="O(|affected_cone|)",
            invertible=True,
            exact_retraction=True,
            source_tables=tuple(sources),
            operators=tuple(ops),
            formula=f"ΔReach = D^2(reach({vinfo.source_table}.{vinfo.source_state}, {vinfo.via_table}.{vinfo.via_state}))",
            info=vinfo,
        )

    if vinfo.query_kind == "join":
        assert vinfo.join_table is not None and vinfo.join_state is not None
        sources.append((vinfo.join_table, vinfo.join_state))
        ops.append(
            DbspOpNode(
                op="scan_delta",
                law="ΔA, ΔB",
                c_runtime_type="ZcZSet",
                complexity="O(|ΔA| + |ΔB|)",
                invertible=True,
                detail=f"A={vinfo.source_table}.{vinfo.source_state}, B={vinfo.join_table}.{vinfo.join_state}",
            )
        )
        ops.append(
            DbspOpNode(
                op="leibniz_join",
                law="(A ⋈ B)^Δ = (ΔA ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB)",
                c_runtime_type="ZcDbspJoinState",
                complexity="O(|ΔA|*deg(B) + |ΔB|*deg(A))",
                invertible=True,
                detail=f"on {vinfo.on_left_col} == {vinfo.on_right_col}",
            )
        )
        if vdef.where_expr is not None:
            ops.append(
                DbspOpNode(
                    op="filter",
                    law="L^Δ(Δx) = L(Δx)",
                    c_runtime_type="ZcZSet",
                    complexity="O(|Δ|)",
                    invertible=True,
                    detail="post-join predicate",
                )
            )
        if vinfo.agg_op in ("sum", "count"):
            ops.append(
                DbspOpNode(
                    op=f"group_{vinfo.agg_op}",
                    law="L^Δ(Δx) = L(Δx) (chain rule)",
                    c_runtime_type="ZcDbspGroupSum",
                    complexity="O(|Δ|)",
                    invertible=True,
                    detail=f"group_by={vinfo.group_key_col or 'global'}",
                )
            )
        return DbspViewPlan(
            view_name=vinfo.name,
            query_kind="join",
            algebraic_class="bilinear_leibniz",
            backing_struct="ZcDbspJoinState",
            complexity="O(|ΔA|*deg(B) + |ΔB|*deg(A))",
            invertible=True,
            exact_retraction=True,
            source_tables=tuple(sources),
            operators=tuple(ops),
            formula=(
                f"Δ({vinfo.source_table}.{vinfo.source_state} ⋈ {vinfo.join_table}.{vinfo.join_state}) = "
                "(ΔA ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB)"
            ),
            info=vinfo,
        )

    # query_kind == "from"
    ops.append(
        DbspOpNode(
            op="scan_delta",
            law="D(S)_t = S_t - S_{t-1}",
            c_runtime_type="ZcZSet",
            complexity="O(|Δ|)",
            invertible=True,
            detail=f"{vinfo.source_table}.{vinfo.source_state}",
        )
    )
    if vdef.where_expr is not None:
        ops.append(
            DbspOpNode(
                op="filter",
                law="L^Δ(Δx) = L(Δx)",
                c_runtime_type="ZcZSet",
                complexity="O(|Δ|)",
                invertible=True,
                detail="linear selection",
            )
        )

    if vinfo.agg_op in ("min", "max"):
        ops.append(
            DbspOpNode(
                op="minmax_heap",
                law="non-invertible: min/max has no Abelian inverse; indexed heap maintains exact deletions",
                c_runtime_type="ZcDbspMinMax",
                complexity="O(|Δ| log N)",
                invertible=False,
                detail=f"{vinfo.agg_op} over {vinfo.source_table}.{vinfo.source_state}",
            )
        )
        return DbspViewPlan(
            view_name=vinfo.name,
            query_kind="from",
            algebraic_class="non_invertible_heap",
            backing_struct="ZcDbspMinMax",
            complexity="O(|Δ| log N)",
            invertible=False,
            exact_retraction=True,
            source_tables=tuple(sources),
            operators=tuple(ops),
            formula=f"{vinfo.agg_op}_heap(Δ{vinfo.source_table}.{vinfo.source_state}) [O(|Δ| log N)]",
            info=vinfo,
        )

    agg_name = vinfo.agg_op or "count"
    ops.append(
        DbspOpNode(
            op=f"group_{agg_name}",
            law="L^Δ(Δx) = L(Δx)",
            c_runtime_type="ZcDbspGroupSum",
            complexity="O(|Δ|)",
            invertible=True,
            detail=f"group_by={vinfo.group_key_col or 'global'}, agg={agg_name}",
        )
    )
    return DbspViewPlan(
        view_name=vinfo.name,
        query_kind="from",
        algebraic_class="linear",
        backing_struct="ZcDbspGroupSum",
        complexity="O(|Δ|)",
        invertible=True,
        exact_retraction=True,
        source_tables=tuple(sources),
        operators=tuple(ops),
        formula=f"L^Δ(Δ{vinfo.source_table}.{vinfo.source_state}) = L(Δ{vinfo.source_table}.{vinfo.source_state}) [O(|Δ|)]",
        info=vinfo,
    )


def analyze_dbsp_views(prog: Program, tc: TypeCheckResult) -> DbspPlanReport:
    """Apply exact DBSP algebraic auto-differentiation to all `incremental view` definitions."""
    plans: List[DbspViewPlan] = []
    view_map: Dict[str, DbspViewPlan] = {}
    subs: Dict[Tuple[str, str], List[str]] = {}

    for item in prog.items:
        if isinstance(item, IncrementalViewDef) and item.name in tc.incremental_views:
            vinfo = tc.incremental_views[item.name]
            plan = _differentiate_view(vinfo)
            plans.append(plan)
            view_map[plan.view_name] = plan
            for src in plan.source_tables:
                lst = subs.setdefault(src, [])
                if plan.view_name not in lst:
                    lst.append(plan.view_name)

    return DbspPlanReport(
        views=tuple(plans),
        view_map=view_map,
        subscribers={k: tuple(v) for k, v in subs.items()},
    )


__all__ = [
    "DbspOpNode",
    "DbspViewPlan",
    "DbspPlanReport",
    "analyze_dbsp_views",
]
