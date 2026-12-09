"""Cranelift-Style Acyclic Directional `aegraphs` + FMCAD 2022 c-graph Proof Certificates.

Pure Python 3 stdlib only. Exact `int` arithmetic throughout — ZERO floats, ZERO `/`.

Design:
  1. Acyclic directional `aegraph` (Cranelift RFC / PLDI):
     - Hashconsing (`ENode -> id`) provides O(1) Global Value Numbering / CSE on insertion.
     - Directional union edges `(src_id -> dst_id)` follow strictly acyclic elaboration
       without AC commutativity/associativity 2^n saturation blowup.
     - Integer algebra rules are tagged with Lean 4 theorem IDs matching `lean4/ZcCoreIRCert.lean`:
       * `x + 0 -> x`, `0 + x -> x`
       * `x * 1 -> x`, `1 * x -> x`
       * `x * 0 -> 0`, `0 * x -> 0`
       * `x * 2^k -> x << k`, `2^k * x -> x << k` (0 < k < bitwidth)
       * `(x ^ y) ^ y -> x` (and symmetric variants), `x ^ x -> 0`
       * `x - x -> 0`, `x - 0 -> x`
       * Exact modular constant folding & CSE
  2. FMCAD 2022 c-graph linear proof certificate extraction (`EGraphCert`):
     - Extracts a flat linear sequence of congruence-tagged `ProofStep`s from the acyclic
       elaboration forest.
     - Verified offline in O(k) linear time by `verify_egraph_cert(cert)` WITHOUT rebuilding
       any e-graph or congruence closure!
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Mapping, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Certified Rule Table (matches `lean4/ZcCoreIRCert.lean` theorem names)
# ---------------------------------------------------------------------------

CERTIFIED_RULES: Dict[str, str] = {
    "add_zero": "ZcCoreIRCert.aegraph_add_zero",
    "zero_add": "ZcCoreIRCert.aegraph_zero_add",
    "mul_one": "ZcCoreIRCert.aegraph_mul_one",
    "one_mul": "ZcCoreIRCert.aegraph_one_mul",
    "mul_zero": "ZcCoreIRCert.aegraph_mul_zero",
    "zero_mul": "ZcCoreIRCert.aegraph_zero_mul",
    "mul_pow2_shl": "ZcCoreIRCert.aegraph_mul_pow2_shl",
    "pow2_mul_shl": "ZcCoreIRCert.aegraph_pow2_mul_shl",
    "xor_cancel_right": "ZcCoreIRCert.aegraph_xor_cancel",
    "xor_cancel_left": "ZcCoreIRCert.aegraph_xor_cancel_left",
    "xor_cancel_outer_left": "ZcCoreIRCert.aegraph_xor_cancel_outer_left",
    "xor_cancel_outer_right": "ZcCoreIRCert.aegraph_xor_cancel_outer_right",
    "xor_self": "ZcCoreIRCert.aegraph_xor_self",
    "sub_self": "ZcCoreIRCert.aegraph_sub_self",
    "sub_zero": "ZcCoreIRCert.aegraph_sub_zero",
    "const_fold": "ZcCoreIRCert.aegraph_const_fold",
    "cse_ref": "ZcCoreIRCert.aegraph_cse_reflexive",
}

_OP_COSTS: Dict[str, int] = {
    "const": 1,
    "var": 1,
    "neg": 1,
    "shl": 1,
    "and": 2,
    "or": 2,
    "xor": 2,
    "add": 2,
    "sub": 2,
    "mul": 4,
}


# ---------------------------------------------------------------------------
# Immutable IR Term Representation & Exact Modular Evaluator
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class IRTerm:
    """Immutable integer IR term (unsigned modular `2^bitwidth` semantics)."""

    op: str
    args: Tuple[IRTerm, ...] = ()
    value: Optional[int] = None
    name: Optional[str] = None

    def cost(self) -> int:
        base = _OP_COSTS.get(self.op, 3)
        return base + sum(a.cost() for a in self.args)

    def to_sexpr(self) -> str:
        if self.op == "const":
            return str(self.value)
        if self.op == "var":
            return str(self.name)
        inner = " ".join(a.to_sexpr() for a in self.args)
        return f"({self.op} {inner})"


def ir_const(v: int, *, bitwidth: int = 64) -> IRTerm:
    mask = (1 << bitwidth) - 1
    return IRTerm(op="const", value=int(v) & mask)


def ir_var(name: str) -> IRTerm:
    return IRTerm(op="var", name=name)


def ir_add(a: IRTerm, b: IRTerm) -> IRTerm:
    return IRTerm(op="add", args=(a, b))


def ir_sub(a: IRTerm, b: IRTerm) -> IRTerm:
    return IRTerm(op="sub", args=(a, b))


def ir_mul(a: IRTerm, b: IRTerm) -> IRTerm:
    return IRTerm(op="mul", args=(a, b))


def ir_xor(a: IRTerm, b: IRTerm) -> IRTerm:
    return IRTerm(op="xor", args=(a, b))


def ir_shl(a: IRTerm, b: IRTerm) -> IRTerm:
    return IRTerm(op="shl", args=(a, b))


def ir_and(a: IRTerm, b: IRTerm) -> IRTerm:
    return IRTerm(op="and", args=(a, b))


def ir_or(a: IRTerm, b: IRTerm) -> IRTerm:
    return IRTerm(op="or", args=(a, b))


def ir_neg(a: IRTerm) -> IRTerm:
    return IRTerm(op="neg", args=(a,))


def _fold_binary_const(op: str, lv: int, rv: int, bitwidth: int) -> Optional[int]:
    mask = (1 << bitwidth) - 1
    lv = lv & mask
    rv = rv & mask
    if op == "add":
        return (lv + rv) & mask
    if op == "sub":
        return (lv - rv) & mask
    if op == "mul":
        return (lv * rv) & mask
    if op == "xor":
        return (lv ^ rv) & mask
    if op == "and":
        return (lv & rv) & mask
    if op == "or":
        return (lv | rv) & mask
    if op == "shl":
        if 0 <= rv < bitwidth:
            return (lv << rv) & mask
        return 0
    return None


def _fold_unary_const(op: str, v: int, bitwidth: int) -> Optional[int]:
    mask = (1 << bitwidth) - 1
    if op == "neg":
        return (-v) & mask
    return None


def eval_term(term: IRTerm, env: Mapping[str, int], *, bitwidth: int = 64) -> int:
    """Evaluate `term` exactly over unsigned modular `2^bitwidth` integers (zero floats)."""
    mask = (1 << bitwidth) - 1
    if term.op == "const":
        assert term.value is not None
        return term.value & mask
    if term.op == "var":
        assert term.name is not None
        return int(env[term.name]) & mask
    if len(term.args) == 1:
        v = eval_term(term.args[0], env, bitwidth=bitwidth)
        res = _fold_unary_const(term.op, v, bitwidth)
        if res is None:
            raise ValueError(f"unsupported unary op `{term.op}`")
        return res
    if len(term.args) == 2:
        lv = eval_term(term.args[0], env, bitwidth=bitwidth)
        rv = eval_term(term.args[1], env, bitwidth=bitwidth)
        res = _fold_binary_const(term.op, lv, rv, bitwidth)
        if res is None:
            raise ValueError(f"unsupported binary op `{term.op}`")
        return res
    raise ValueError(f"unsupported term arity {len(term.args)} for op `{term.op}`")


def _exact_pow2_exponent(val: int, bitwidth: int) -> Optional[int]:
    """Return `k` with `0 < k < bitwidth` iff `val == 1 << k`, else `None`."""
    if val <= 1 or (val & (val - 1)) != 0:
        return None
    k = val.bit_length() - 1
    if 0 < k < bitwidth and (1 << k) == val:
        return k
    return None


# ---------------------------------------------------------------------------
# FMCAD 2022 c-graph Proof Certificate & O(k) Offline Linear Verifier
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ProofStep:
    """Single certified rewrite step along a congruence path in an `EGraphCert`."""

    lhs: IRTerm
    rhs: IRTerm
    rule_id: str
    lean_theorem: str
    path: Tuple[int, ...] = ()

    def to_dict(self) -> Dict[str, object]:
        return {
            "lhs": self.lhs.to_sexpr(),
            "rhs": self.rhs.to_sexpr(),
            "rule_id": self.rule_id,
            "lean_theorem": self.lean_theorem,
            "path": list(self.path),
        }


@dataclass(frozen=True)
class EGraphCert:
    """FMCAD 2022 c-graph linear proof certificate verified offline in O(k) time."""

    source: IRTerm
    target: IRTerm
    steps: Tuple[ProofStep, ...]
    bitwidth: int
    nodes_created: int
    cse_hits: int
    source_cost: int
    target_cost: int

    def to_dict(self) -> Dict[str, object]:
        return {
            "source": self.source.to_sexpr(),
            "target": self.target.to_sexpr(),
            "bitwidth": self.bitwidth,
            "step_count": len(self.steps),
            "nodes_created": self.nodes_created,
            "cse_hits": self.cse_hits,
            "source_cost": self.source_cost,
            "target_cost": self.target_cost,
            "steps": [s.to_dict() for s in self.steps],
        }


def _get_subterm(term: IRTerm, path: Sequence[int]) -> Optional[IRTerm]:
    cur = term
    for idx in path:
        if idx < 0 or idx >= len(cur.args):
            return None
        cur = cur.args[idx]
    return cur


def _replace_subterm(term: IRTerm, path: Sequence[int], replacement: IRTerm) -> Optional[IRTerm]:
    if not path:
        return replacement
    idx = path[0]
    if idx < 0 or idx >= len(term.args):
        return None
    new_child = _replace_subterm(term.args[idx], path[1:], replacement)
    if new_child is None:
        return None
    new_args = list(term.args)
    new_args[idx] = new_child
    return IRTerm(op=term.op, args=tuple(new_args), value=term.value, name=term.name)


def _check_local_rule(
    lhs: IRTerm, rhs: IRTerm, rule_id: str, bitwidth: int
) -> bool:
    """Verify in O(1) syntactic steps that `lhs -> rhs` is a valid instance of `rule_id`."""
    mask = (1 << bitwidth) - 1

    if rule_id == "cse_ref":
        return lhs == rhs

    if rule_id == "add_zero":
        return (
            lhs.op == "add"
            and len(lhs.args) == 2
            and lhs.args[1].op == "const"
            and lhs.args[1].value == 0
            and rhs == lhs.args[0]
        )

    if rule_id == "zero_add":
        return (
            lhs.op == "add"
            and len(lhs.args) == 2
            and lhs.args[0].op == "const"
            and lhs.args[0].value == 0
            and rhs == lhs.args[1]
        )

    if rule_id == "mul_one":
        return (
            lhs.op == "mul"
            and len(lhs.args) == 2
            and lhs.args[1].op == "const"
            and lhs.args[1].value == 1
            and rhs == lhs.args[0]
        )

    if rule_id == "one_mul":
        return (
            lhs.op == "mul"
            and len(lhs.args) == 2
            and lhs.args[0].op == "const"
            and lhs.args[0].value == 1
            and rhs == lhs.args[1]
        )

    if rule_id == "mul_zero":
        return (
            lhs.op == "mul"
            and len(lhs.args) == 2
            and lhs.args[1].op == "const"
            and lhs.args[1].value == 0
            and rhs.op == "const"
            and rhs.value == 0
        )

    if rule_id == "zero_mul":
        return (
            lhs.op == "mul"
            and len(lhs.args) == 2
            and lhs.args[0].op == "const"
            and lhs.args[0].value == 0
            and rhs.op == "const"
            and rhs.value == 0
        )

    if rule_id == "mul_pow2_shl":
        if lhs.op != "mul" or len(lhs.args) != 2 or lhs.args[1].op != "const":
            return False
        assert lhs.args[1].value is not None
        k = _exact_pow2_exponent(lhs.args[1].value & mask, bitwidth)
        return (
            k is not None
            and rhs.op == "shl"
            and len(rhs.args) == 2
            and rhs.args[0] == lhs.args[0]
            and rhs.args[1].op == "const"
            and rhs.args[1].value == k
        )

    if rule_id == "pow2_mul_shl":
        if lhs.op != "mul" or len(lhs.args) != 2 or lhs.args[0].op != "const":
            return False
        assert lhs.args[0].value is not None
        k = _exact_pow2_exponent(lhs.args[0].value & mask, bitwidth)
        return (
            k is not None
            and rhs.op == "shl"
            and len(rhs.args) == 2
            and rhs.args[0] == lhs.args[1]
            and rhs.args[1].op == "const"
            and rhs.args[1].value == k
        )

    if rule_id == "xor_cancel_right":
        # (x ^ y) ^ y -> x
        return (
            lhs.op == "xor"
            and len(lhs.args) == 2
            and lhs.args[0].op == "xor"
            and len(lhs.args[0].args) == 2
            and lhs.args[0].args[1] == lhs.args[1]
            and rhs == lhs.args[0].args[0]
        )

    if rule_id == "xor_cancel_left":
        # (y ^ x) ^ y -> x
        return (
            lhs.op == "xor"
            and len(lhs.args) == 2
            and lhs.args[0].op == "xor"
            and len(lhs.args[0].args) == 2
            and lhs.args[0].args[0] == lhs.args[1]
            and rhs == lhs.args[0].args[1]
        )

    if rule_id == "xor_cancel_outer_left":
        # y ^ (y ^ x) -> x
        return (
            lhs.op == "xor"
            and len(lhs.args) == 2
            and lhs.args[1].op == "xor"
            and len(lhs.args[1].args) == 2
            and lhs.args[1].args[0] == lhs.args[0]
            and rhs == lhs.args[1].args[1]
        )

    if rule_id == "xor_cancel_outer_right":
        # y ^ (x ^ y) -> x
        return (
            lhs.op == "xor"
            and len(lhs.args) == 2
            and lhs.args[1].op == "xor"
            and len(lhs.args[1].args) == 2
            and lhs.args[1].args[1] == lhs.args[0]
            and rhs == lhs.args[1].args[0]
        )

    if rule_id == "xor_self":
        return (
            lhs.op == "xor"
            and len(lhs.args) == 2
            and lhs.args[0] == lhs.args[1]
            and rhs.op == "const"
            and rhs.value == 0
        )

    if rule_id == "sub_self":
        return (
            lhs.op == "sub"
            and len(lhs.args) == 2
            and lhs.args[0] == lhs.args[1]
            and rhs.op == "const"
            and rhs.value == 0
        )

    if rule_id == "sub_zero":
        return (
            lhs.op == "sub"
            and len(lhs.args) == 2
            and lhs.args[1].op == "const"
            and lhs.args[1].value == 0
            and rhs == lhs.args[0]
        )

    if rule_id == "const_fold":
        if rhs.op != "const" or rhs.value is None:
            return False
        if len(lhs.args) == 1 and lhs.args[0].op == "const" and lhs.args[0].value is not None:
            folded = _fold_unary_const(lhs.op, lhs.args[0].value, bitwidth)
            return folded is not None and (rhs.value & mask) == folded
        if (
            len(lhs.args) == 2
            and lhs.args[0].op == "const"
            and lhs.args[1].op == "const"
            and lhs.args[0].value is not None
            and lhs.args[1].value is not None
        ):
            folded = _fold_binary_const(
                lhs.op, lhs.args[0].value, lhs.args[1].value, bitwidth
            )
            return folded is not None and (rhs.value & mask) == folded
        return False

    return False


def verify_egraph_cert(cert: EGraphCert) -> Tuple[bool, str]:
    """Verify an `EGraphCert` offline in O(k) linear time WITHOUT rebuilding any e-graph.

    Validates:
      1. Chain continuity (`step[i].lhs == cur`, `cur_end == cert.target`) matching
         `ZcCoreIRCert.aegraph_chain_trans`.
      2. Congruence along `step.path` (all subtrees outside `step.path` unchanged).
      3. Rule soundness + Lean theorem ID correspondence against `CERTIFIED_RULES`.
    """
    if cert.bitwidth <= 0:
        return False, f"invalid bitwidth {cert.bitwidth}"

    cur = cert.source
    for idx, step in enumerate(cert.steps):
        if step.lhs != cur:
            return False, f"step {idx}: broken proof chain (lhs != previous rhs)"
        expected_thm = CERTIFIED_RULES.get(step.rule_id)
        if expected_thm is None:
            return False, f"step {idx}: unknown rule_id `{step.rule_id}`"
        if step.lean_theorem != expected_thm:
            return (
                False,
                f"step {idx}: lean_theorem `{step.lean_theorem}` != expected `{expected_thm}`",
            )
        sub_lhs = _get_subterm(step.lhs, step.path)
        sub_rhs = _get_subterm(step.rhs, step.path)
        if sub_lhs is None or sub_rhs is None:
            return False, f"step {idx}: invalid congruence path {step.path}"
        rebuilt = _replace_subterm(step.lhs, step.path, sub_rhs)
        if rebuilt != step.rhs:
            return False, f"step {idx}: context outside congruence path {step.path} mutated"
        if not _check_local_rule(sub_lhs, sub_rhs, step.rule_id, cert.bitwidth):
            return (
                False,
                f"step {idx}: local rewrite failed `{step.rule_id}` check on {sub_lhs.to_sexpr()} -> {sub_rhs.to_sexpr()}",
            )
        cur = step.rhs

    if cur != cert.target:
        return False, "final proof term does not match cert.target"
    return True, "verified"


# ---------------------------------------------------------------------------
# Cranelift-Style Acyclic Directional `aegraph` + c-graph Proof Forest
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ENode:
    """Hashconsed node stored in the acyclic `AEGraph` arena."""

    op: str
    children: Tuple[int, ...] = ()
    value: Optional[int] = None
    name: Optional[str] = None


@dataclass(frozen=True)
class UnionEdge:
    """Acyclic directional rewrite edge in the FMCAD c-graph proof forest."""

    src_id: int
    dst_id: int
    rule_id: str
    lean_theorem: str


class AEGraph:
    """Cranelift-style acyclic directional `aegraph` with O(1) GVN/CSE & c-graph proofs.

    Invariants:
      - Node IDs are allocated monotonically (`0, 1, 2, ...`).
      - Every `UnionEdge(src_id -> dst_id)` is strictly acyclic (never creates loops
        or AC 2^n equivalence explosions).
      - Identical `ENode`s share the exact same ID via `hashcons` (CSE / GVN).
    """

    def __init__(self, *, bitwidth: int = 64) -> None:
        if bitwidth <= 0:
            raise ValueError(f"bitwidth must be > 0, got {bitwidth}")
        self.bitwidth = bitwidth
        self._mask = (1 << bitwidth) - 1
        self.nodes: List[ENode] = []
        self.hashcons: Dict[ENode, int] = {}
        # Acyclic directional union edges: src_id -> UnionEdge(src -> dst)
        self.union_edges: Dict[int, UnionEdge] = {}
        # Canonical best (lowest-cost) elaborated ID for every node ID
        self._best_id: List[int] = []
        self._best_cost: List[int] = []
        self.cse_hits: int = 0

    def _intern(self, node: ENode) -> int:
        existing = self.hashcons.get(node)
        if existing is not None:
            self.cse_hits += 1
            return existing
        nid = len(self.nodes)
        self.nodes.append(node)
        self.hashcons[node] = nid
        self._best_id.append(nid)
        c_cost = _OP_COSTS.get(node.op, 3) + sum(self._best_cost[c] for c in node.children)
        self._best_cost.append(c_cost)
        return nid

    def add_const(self, val: int) -> int:
        return self._intern(ENode(op="const", value=int(val) & self._mask))

    def add_var(self, name: str) -> int:
        return self._intern(ENode(op="var", name=name))

    def _canonical_id(self, nid: int) -> int:
        return self._best_id[nid]

    def _node_const_val(self, nid: int) -> Optional[int]:
        nd = self.nodes[nid]
        return nd.value if nd.op == "const" else None

    def _try_directional_rewrite(self, nid: int) -> Optional[Tuple[int, str]]:
        """Apply single-pass acyclic Cranelift optimizing rewrites to `nid`."""
        nd = self.nodes[nid]
        if nd.op in ("const", "var"):
            return None

        # 1. Exact modular constant folding
        if len(nd.children) == 1:
            c0 = self._node_const_val(nd.children[0])
            if c0 is not None:
                folded = _fold_unary_const(nd.op, c0, self.bitwidth)
                if folded is not None:
                    return self.add_const(folded), "const_fold"
            return None

        if len(nd.children) != 2:
            return None

        l_id, r_id = nd.children
        lv = self._node_const_val(l_id)
        rv = self._node_const_val(r_id)

        if lv is not None and rv is not None:
            folded = _fold_binary_const(nd.op, lv, rv, self.bitwidth)
            if folded is not None:
                return self.add_const(folded), "const_fold"

        if nd.op == "add":
            if rv == 0:
                return l_id, "add_zero"
            if lv == 0:
                return r_id, "zero_add"

        elif nd.op == "sub":
            if l_id == r_id:
                return self.add_const(0), "sub_self"
            if rv == 0:
                return l_id, "sub_zero"

        elif nd.op == "mul":
            if rv == 0:
                return self.add_const(0), "mul_zero"
            if lv == 0:
                return self.add_const(0), "zero_mul"
            if rv == 1:
                return l_id, "mul_one"
            if lv == 1:
                return r_id, "one_mul"
            if rv is not None:
                k = _exact_pow2_exponent(rv, self.bitwidth)
                if k is not None:
                    shl_id = self.add_op("shl", (l_id, self.add_const(k)))
                    return shl_id, "mul_pow2_shl"
            if lv is not None:
                k = _exact_pow2_exponent(lv, self.bitwidth)
                if k is not None:
                    shl_id = self.add_op("shl", (r_id, self.add_const(k)))
                    return shl_id, "pow2_mul_shl"

        elif nd.op == "xor":
            if l_id == r_id:
                return self.add_const(0), "xor_self"
            l_node = self.nodes[l_id]
            if l_node.op == "xor" and len(l_node.children) == 2:
                if l_node.children[1] == r_id:
                    return l_node.children[0], "xor_cancel_right"
                if l_node.children[0] == r_id:
                    return l_node.children[1], "xor_cancel_left"
            r_node = self.nodes[r_id]
            if r_node.op == "xor" and len(r_node.children) == 2:
                if r_node.children[0] == l_id:
                    return r_node.children[1], "xor_cancel_outer_left"
                if r_node.children[1] == l_id:
                    return r_node.children[0], "xor_cancel_outer_right"

        return None

    def _add_op_pair(self, op: str, children: Sequence[int]) -> Tuple[int, int]:
        """Insert operation once and return `(raw_nid, best_nid)` with honest CSE accounting."""
        canon_children = tuple(self._canonical_id(c) for c in children)
        nid = self._intern(ENode(op=op, children=canon_children))

        # Elaborate once if not yet unioned (strictly acyclic: no AC 2^n saturation loops)
        if nid not in self.union_edges:
            rw = self._try_directional_rewrite(nid)
            if rw is not None:
                dst_id, rule_id = rw
                dst_best = self._canonical_id(dst_id)
                if dst_best != nid:
                    self.union_edges[nid] = UnionEdge(
                        src_id=nid,
                        dst_id=dst_id,
                        rule_id=rule_id,
                        lean_theorem=CERTIFIED_RULES[rule_id],
                    )
                    if self._best_cost[dst_best] <= self._best_cost[nid]:
                        self._best_id[nid] = dst_best
                        self._best_cost[nid] = self._best_cost[dst_best]
        return nid, self._canonical_id(nid)

    def add_op(self, op: str, children: Sequence[int]) -> int:
        """Insert an operation using canonicalized child IDs and acyclic directional elaboration."""
        _, best_id = self._add_op_pair(op, children)
        return best_id

    def extract_term(self, nid: int) -> IRTerm:
        """Extract the optimal (minimum-cost) `IRTerm` for `nid`."""
        best = self._canonical_id(nid)
        nd = self.nodes[best]
        if nd.op == "const":
            return IRTerm(op="const", value=nd.value)
        if nd.op == "var":
            return IRTerm(op="var", name=nd.name)
        return IRTerm(
            op=nd.op,
            args=tuple(self.extract_term(c) for c in nd.children),
        )

    def _insert_term_with_proof(
        self, term: IRTerm
    ) -> Tuple[int, IRTerm, List[ProofStep]]:
        """Insert `term` bottom-up into the `AEGraph` and emit its FMCAD c-graph proof chain."""
        if term.op == "const":
            assert term.value is not None
            norm = ir_const(term.value, bitwidth=self.bitwidth)
            return self.add_const(term.value), norm, []
        if term.op == "var":
            assert term.name is not None
            return self.add_var(term.name), term, []

        # Step 1: Optimize children bottom-up and lift child proof steps via congruence
        child_ids: List[int] = []
        cur_args: List[IRTerm] = list(term.args)
        steps: List[ProofStep] = []
        cur_term = term

        for idx, arg in enumerate(term.args):
            cid, c_best_term, c_steps = self._insert_term_with_proof(arg)
            child_ids.append(cid)
            for cs in c_steps:
                # Reconstruct full parent term before/after this child step
                lhs_parent = cur_term
                nxt_args = list(cur_args)
                nxt_args[idx] = cs.rhs
                rhs_parent = IRTerm(op=term.op, args=tuple(nxt_args))
                steps.append(
                    ProofStep(
                        lhs=lhs_parent,
                        rhs=rhs_parent,
                        rule_id=cs.rule_id,
                        lean_theorem=cs.lean_theorem,
                        path=(idx,) + cs.path,
                    )
                )
                cur_args = nxt_args
                cur_term = rhs_parent
            cur_args[idx] = c_best_term
            cur_term = IRTerm(op=term.op, args=tuple(cur_args))

        # Step 2: Intern the child-canonicalized node ONCE & follow acyclic directional union chain
        raw_nid, best_nid = self._add_op_pair(term.op, child_ids)

        walk_id = raw_nid
        visited_guard = 0
        while walk_id in self.union_edges and visited_guard < 32:
            edge = self.union_edges[walk_id]
            next_term = self._materialize_raw_id(edge.dst_id)
            if next_term != cur_term:
                steps.append(
                    ProofStep(
                        lhs=cur_term,
                        rhs=next_term,
                        rule_id=edge.rule_id,
                        lean_theorem=edge.lean_theorem,
                        path=(),
                    )
                )
                cur_term = next_term
            walk_id = edge.dst_id
            visited_guard += 1

        final_term = self.extract_term(best_nid)
        return best_nid, final_term, steps

    def _materialize_raw_id(self, nid: int) -> IRTerm:
        """Materialize the direct (un-rewritten) `IRTerm` of node `nid` using canonical children."""
        nd = self.nodes[nid]
        if nd.op == "const":
            return IRTerm(op="const", value=nd.value)
        if nd.op == "var":
            return IRTerm(op="var", name=nd.name)
        return IRTerm(
            op=nd.op,
            args=tuple(self.extract_term(c) for c in nd.children),
        )

    def optimize_with_cert(self, term: IRTerm) -> EGraphCert:
        """Optimize `term` in this acyclic `AEGraph` and extract a linear `EGraphCert`."""
        src_cost = term.cost()
        _best_id, target_term, steps = self._insert_term_with_proof(term)
        return EGraphCert(
            source=term,
            target=target_term,
            steps=tuple(steps),
            bitwidth=self.bitwidth,
            nodes_created=len(self.nodes),
            cse_hits=self.cse_hits,
            source_cost=src_cost,
            target_cost=target_term.cost(),
        )


def optimize_term(term: IRTerm, *, bitwidth: int = 64) -> EGraphCert:
    """Convenience entrypoint: optimize `term` with a fresh `AEGraph` and return its `EGraphCert`."""
    eg = AEGraph(bitwidth=bitwidth)
    return eg.optimize_with_cert(term)


__all__ = [
    "CERTIFIED_RULES",
    "IRTerm",
    "ir_const",
    "ir_var",
    "ir_add",
    "ir_sub",
    "ir_mul",
    "ir_xor",
    "ir_shl",
    "ir_and",
    "ir_or",
    "ir_neg",
    "eval_term",
    "ProofStep",
    "EGraphCert",
    "verify_egraph_cert",
    "ENode",
    "UnionEdge",
    "AEGraph",
    "optimize_term",
]
