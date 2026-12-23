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

from collections import deque
from dataclasses import dataclass
from typing import Any, Callable, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Set, Tuple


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
    "add_shl_mul_right": "ZcvidBinaryLiftProof.bv64_add_shl_eq_mul_pow2_plus_1",
    "add_shl_mul_left": "ZcvidBinaryLiftProof.bv64_shl_add_eq_mul_pow2_plus_1",
    "sub_shl_mul": "ZcvidBinaryLiftProof.bv64_sub_shl_eq_mul_pow2_minus_1",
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

    if rule_id == "add_shl_mul_right":
        # x + (x << k) -> x * (2^k + 1), 1 <= k < bitwidth
        if (
            lhs.op != "add"
            or len(lhs.args) != 2
            or lhs.args[1].op != "shl"
            or len(lhs.args[1].args) != 2
            or lhs.args[1].args[0] != lhs.args[0]
            or lhs.args[1].args[1].op != "const"
            or lhs.args[1].args[1].value is None
        ):
            return False
        k = lhs.args[1].args[1].value
        if not (1 <= k < bitwidth):
            return False
        factor = ((1 << k) + 1) & mask
        return (
            rhs.op == "mul"
            and len(rhs.args) == 2
            and rhs.args[0] == lhs.args[0]
            and rhs.args[1].op == "const"
            and rhs.args[1].value == factor
        )

    if rule_id == "add_shl_mul_left":
        # (x << k) + x -> x * (2^k + 1), 1 <= k < bitwidth
        if (
            lhs.op != "add"
            or len(lhs.args) != 2
            or lhs.args[0].op != "shl"
            or len(lhs.args[0].args) != 2
            or lhs.args[0].args[0] != lhs.args[1]
            or lhs.args[0].args[1].op != "const"
            or lhs.args[0].args[1].value is None
        ):
            return False
        k = lhs.args[0].args[1].value
        if not (1 <= k < bitwidth):
            return False
        factor = ((1 << k) + 1) & mask
        return (
            rhs.op == "mul"
            and len(rhs.args) == 2
            and rhs.args[0] == lhs.args[1]
            and rhs.args[1].op == "const"
            and rhs.args[1].value == factor
        )

    if rule_id == "sub_shl_mul":
        # (x << k) - x -> x * (2^k - 1), 2 <= k < bitwidth
        if (
            lhs.op != "sub"
            or len(lhs.args) != 2
            or lhs.args[0].op != "shl"
            or len(lhs.args[0].args) != 2
            or lhs.args[0].args[0] != lhs.args[1]
            or lhs.args[0].args[1].op != "const"
            or lhs.args[0].args[1].value is None
        ):
            return False
        k = lhs.args[0].args[1].value
        if not (2 <= k < bitwidth):
            return False
        factor = ((1 << k) - 1) & mask
        return (
            rhs.op == "mul"
            and len(rhs.args) == 2
            and rhs.args[0] == lhs.args[1]
            and rhs.args[1].op == "const"
            and rhs.args[1].value == factor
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
            r_node = self.nodes[r_id]
            if r_node.op == "shl" and len(r_node.children) == 2 and r_node.children[0] == l_id:
                kv = self._node_const_val(r_node.children[1])
                if kv is not None and 1 <= kv < self.bitwidth:
                    mul_id = self.add_op("mul", (l_id, self.add_const((1 << kv) + 1)))
                    return mul_id, "add_shl_mul_right"
            l_node = self.nodes[l_id]
            if l_node.op == "shl" and len(l_node.children) == 2 and l_node.children[0] == r_id:
                kv = self._node_const_val(l_node.children[1])
                if kv is not None and 1 <= kv < self.bitwidth:
                    mul_id = self.add_op("mul", (r_id, self.add_const((1 << kv) + 1)))
                    return mul_id, "add_shl_mul_left"

        elif nd.op == "sub":
            if l_id == r_id:
                return self.add_const(0), "sub_self"
            if rv == 0:
                return l_id, "sub_zero"
            l_node = self.nodes[l_id]
            if l_node.op == "shl" and len(l_node.children) == 2 and l_node.children[0] == r_id:
                kv = self._node_const_val(l_node.children[1])
                if kv is not None and 2 <= kv < self.bitwidth:
                    mul_id = self.add_op("mul", (r_id, self.add_const((1 << kv) - 1)))
                    return mul_id, "sub_shl_mul"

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


# ---------------------------------------------------------------------------
# Bridge 04: Certified Bramble / Tree Decomposition & Chip-Firing Dispatcher
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SimpleGraph:
    """Finite undirected loopless simple graph on vertices `0 .. num_vertices - 1`."""

    num_vertices: int
    adj: Tuple[FrozenSet[int], ...]

    @classmethod
    def from_edges(cls, num_vertices: int, edges: Iterable[Tuple[int, int]]) -> SimpleGraph:
        if num_vertices < 0:
            raise ValueError("num_vertices must be non-negative")
        nbrs: List[Set[int]] = [set() for _ in range(num_vertices)]
        for u, v in edges:
            if not (0 <= u < num_vertices and 0 <= v < num_vertices):
                raise ValueError(f"edge ({u}, {v}) out of range for n={num_vertices}")
            if u == v:
                continue
            nbrs[u].add(v)
            nbrs[v].add(u)
        return cls(num_vertices=num_vertices, adj=tuple(frozenset(s) for s in nbrs))

    @classmethod
    def complete(cls, k: int) -> SimpleGraph:
        edges = [(u, v) for u in range(k) for v in range(u + 1, k)]
        return cls.from_edges(k, edges)

    @classmethod
    def star(cls, num_leaves: int) -> SimpleGraph:
        """Star graph `S_k` with center `0` and leaves `1 .. num_leaves`."""
        edges = [(0, i) for i in range(1, num_leaves + 1)]
        return cls.from_edges(num_leaves + 1, edges)

    @classmethod
    def grid(cls, rows: int, cols: int) -> SimpleGraph:
        edges: List[Tuple[int, int]] = []
        for r in range(rows):
            for c in range(cols):
                u = r * cols + c
                if r + 1 < rows:
                    edges.append((u, (r + 1) * cols + c))
                if c + 1 < cols:
                    edges.append((u, r * cols + (c + 1)))
        return cls.from_edges(rows * cols, edges)

    def edges(self) -> Tuple[Tuple[int, int], ...]:
        out: List[Tuple[int, int]] = []
        for u in range(self.num_vertices):
            for v in sorted(self.adj[u]):
                if u < v:
                    out.append((u, v))
        return tuple(out)

    def is_connected_subset(self, subset: FrozenSet[int]) -> bool:
        if not subset:
            return False
        for v in subset:
            if not (0 <= v < self.num_vertices):
                return False
        start = next(iter(subset))
        visited: Set[int] = {start}
        q: deque[int] = deque([start])
        while q:
            u = q.popleft()
            for w in self.adj[u]:
                if w in subset and w not in visited:
                    visited.add(w)
                    q.append(w)
        return len(visited) == len(subset)

    def touches(self, a: FrozenSet[int], b: FrozenSet[int]) -> bool:
        if a & b:
            return True
        for u in a:
            if self.adj[u] & b:
                return True
        return False

    def cross_degree(self, subset: FrozenSet[int], u: int) -> int:
        in_u = u in subset
        cnt = 0
        for v in self.adj[u]:
            if (v in subset) != in_u:
                cnt += 1
        return cnt

    def inner_boundary(self, subset: FrozenSet[int]) -> FrozenSet[int]:
        out: Set[int] = set()
        for u in subset:
            for v in self.adj[u]:
                if v not in subset:
                    out.add(u)
                    break
        return frozenset(out)

    def cut_edges(self, subset: FrozenSet[int]) -> int:
        total = 0
        for u in subset:
            total += self.cross_degree(subset, u)
        return total


def dp_table_bound(domain_size: int, width: int) -> int:
    """Exact treewidth DP table upper bound `c^(w + 1)`."""
    if domain_size < 1:
        raise ValueError("domain_size must be >= 1")
    if width < 0:
        raise ValueError("width must be >= 0")
    return domain_size ** (width + 1)


@dataclass(frozen=True)
class TreeDecomposition:
    """Explicit tree decomposition `(bags, edges)` where `edges` connects bag indices."""

    bags: Tuple[FrozenSet[int], ...]
    edges: Tuple[Tuple[int, int], ...]

    @property
    def max_bag_size(self) -> int:
        if not self.bags:
            return 0
        return max(len(b) for b in self.bags)

    @property
    def width(self) -> int:
        ms = self.max_bag_size
        return ms - 1 if ms > 0 else 0

    def to_dict(self) -> Dict[str, Any]:
        return {
            "num_bags": len(self.bags),
            "max_bag_size": self.max_bag_size,
            "width": self.width,
            "bags": [sorted(b) for b in self.bags],
            "edges": [[u, v] for u, v in self.edges],
        }


def verify_tree_decomposition(
    graph: SimpleGraph,
    td: TreeDecomposition,
    max_width: Optional[int] = None,
) -> Tuple[bool, str]:
    """Independently verify that `td` is a valid tree decomposition of `graph` (and width <= max_width)."""
    n = graph.num_vertices
    num_bags = len(td.bags)
    if n == 0:
        if max_width is not None and td.width > max_width:
            return False, f"width {td.width} exceeds max_width {max_width}"
        return True, "valid_empty_graph"

    if num_bags == 0:
        return False, "empty_bag_list_for_nonempty_graph"

    for bi, bag in enumerate(td.bags):
        for v in bag:
            if not (0 <= v < n):
                return False, f"bag {bi} contains out-of-range vertex {v}"

    if len(td.edges) != num_bags - 1:
        return False, f"bag graph has {len(td.edges)} edges, expected {num_bags - 1} for a tree"
    bag_adj: List[Set[int]] = [set() for _ in range(num_bags)]
    seen_edges: Set[Tuple[int, int]] = set()
    for a, b in td.edges:
        if not (0 <= a < num_bags and 0 <= b < num_bags):
            return False, f"tree edge ({a}, {b}) out of bag range"
        if a == b:
            return False, f"self-loop on bag {a}"
        e_norm = (a, b) if a < b else (b, a)
        if e_norm in seen_edges:
            return False, f"duplicate tree edge {e_norm}"
        seen_edges.add(e_norm)
        bag_adj[a].add(b)
        bag_adj[b].add(a)

    visited_bags: Set[int] = {0}
    q: deque[int] = deque([0])
    while q:
        u = q.popleft()
        for w in bag_adj[u]:
            if w not in visited_bags:
                visited_bags.add(w)
                q.append(w)
    if len(visited_bags) != num_bags:
        return False, "bag graph is disconnected"

    for v in range(n):
        containing = {bi for bi, bag in enumerate(td.bags) if v in bag}
        if not containing:
            return False, f"vertex {v} not covered by any bag"
        start = next(iter(containing))
        seen_v: Set[int] = {start}
        qv: deque[int] = deque([start])
        while qv:
            u = qv.popleft()
            for w in bag_adj[u]:
                if w in containing and w not in seen_v:
                    seen_v.add(w)
                    qv.append(w)
        if len(seen_v) != len(containing):
            return False, f"running intersection violated for vertex {v}"

    for u, v in graph.edges():
        if not any((u in bag and v in bag) for bag in td.bags):
            return False, f"edge ({u}, {v}) not contained in any bag"

    if max_width is not None and td.width > max_width:
        return False, f"width {td.width} exceeds max_width {max_width}"

    return True, "valid_tree_decomposition"


@dataclass(frozen=True)
class BrambleCert:
    """Explicit bramble witness certifying `treewidth(G) >= order - 1` (no width `<= order - 2` TD)."""

    sets: Tuple[FrozenSet[int], ...]
    order: int
    witness_hitting_set: FrozenSet[int]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "num_sets": len(self.sets),
            "order": self.order,
            "sets": [sorted(s) for s in self.sets],
            "witness_hitting_set": sorted(self.witness_hitting_set),
        }


def exact_min_hitting_set(sets: Sequence[FrozenSet[int]]) -> FrozenSet[int]:
    """Compute an exact minimum-cardinality hitting set of a finite family of non-empty sets."""
    if not sets:
        return frozenset()
    for s in sets:
        if not s:
            raise ValueError("empty set has no hitting set")

    unique_sets = sorted(set(sets), key=lambda s: (len(s), sorted(s)))
    minimal: List[FrozenSet[int]] = []
    for s in unique_sets:
        if any(m <= s for m in minimal):
            continue
        minimal.append(s)

    greedy_hs: List[int] = []
    rem = list(minimal)
    while rem:
        counts: Dict[int, int] = {}
        for s in rem:
            for v in s:
                counts[v] = counts.get(v, 0) + 1
        best_v = max(counts.keys(), key=lambda v: (counts[v], -v))
        greedy_hs.append(best_v)
        rem = [s for s in rem if best_v not in s]

    best_sol: List[int] = list(greedy_hs)

    def _disjoint_packing_lb(uncovered: List[FrozenSet[int]]) -> int:
        used: Set[int] = set()
        lb = 0
        for s in uncovered:
            if not (s & used):
                lb += 1
                used.update(s)
        return lb

    def _search(uncovered: List[FrozenSet[int]], chosen: List[int]) -> None:
        nonlocal best_sol
        if not uncovered:
            if len(chosen) < len(best_sol):
                best_sol = list(chosen)
            return
        if len(chosen) >= len(best_sol):
            return
        lb = _disjoint_packing_lb(uncovered)
        if len(chosen) + lb >= len(best_sol):
            return

        pivot = min(uncovered, key=lambda s: (len(s), sorted(s)))
        freq: Dict[int, int] = {}
        for v in pivot:
            c = 0
            for s in uncovered:
                if v in s:
                    c += 1
            freq[v] = c
        ordered_vs = sorted(pivot, key=lambda v: (-freq[v], v))
        for v in ordered_vs:
            next_unc = [s for s in uncovered if v not in s]
            chosen.append(v)
            _search(next_unc, chosen)
            chosen.pop()

    _search(minimal, [])
    return frozenset(best_sol)


def verify_bramble(
    graph: SimpleGraph,
    bramble: BrambleCert,
    min_order: Optional[int] = None,
) -> Tuple[bool, str]:
    """Independently verify connectivity, pairwise touching, and exact hitting-set order of `bramble`."""
    if not bramble.sets:
        if bramble.order != 0:
            return False, "empty bramble must have order 0"
        if min_order is not None and min_order > 0:
            return False, f"bramble order 0 < required {min_order}"
        return True, "valid_empty_bramble"

    for idx, subset in enumerate(bramble.sets):
        if not graph.is_connected_subset(subset):
            return False, f"bramble set {idx} is empty, out-of-range, or disconnected"

    m = len(bramble.sets)
    for i in range(m):
        for j in range(i + 1, m):
            if not graph.touches(bramble.sets[i], bramble.sets[j]):
                return False, f"bramble sets {i} and {j} do not touch"

    for idx, subset in enumerate(bramble.sets):
        if not (subset & bramble.witness_hitting_set):
            return False, f"witness hitting set misses bramble set {idx}"
    if len(bramble.witness_hitting_set) != bramble.order:
        return (
            False,
            f"witness hitting set size {len(bramble.witness_hitting_set)} != order {bramble.order}",
        )

    exact_hs = exact_min_hitting_set(bramble.sets)
    if len(exact_hs) != bramble.order:
        return (
            False,
            f"claimed order {bramble.order} != exact minimum hitting set size {len(exact_hs)}",
        )

    if min_order is not None and bramble.order < min_order:
        return False, f"bramble order {bramble.order} < required {min_order}"

    return True, "valid_bramble"


def fire_set(
    graph: SimpleGraph,
    subset: FrozenSet[int],
    divisor: Sequence[int],
) -> Tuple[int, ...]:
    """Exact integer chip-firing move `fireSet G U D`."""
    if len(divisor) != graph.num_vertices:
        raise ValueError(f"divisor length {len(divisor)} != num_vertices {graph.num_vertices}")
    out: List[int] = []
    for u in range(graph.num_vertices):
        cd = graph.cross_degree(subset, u)
        if u in subset:
            out.append(divisor[u] - cd)
        else:
            out.append(divisor[u] + cd)
    return tuple(out)


@dataclass(frozen=True)
class ChipFiringSweepCert:
    """Verified degree-`k` chip-firing sweep proving `order(B) <= max_degree + 1` for every bramble `B`."""

    steps: Tuple[FrozenSet[int], ...]
    divisors: Tuple[Tuple[int, ...], ...]
    max_degree: int
    max_boundary: int

    @property
    def bramble_order_upper_bound(self) -> int:
        return self.max_degree + 1

    def to_dict(self) -> Dict[str, Any]:
        return {
            "num_steps": len(self.steps),
            "max_degree": self.max_degree,
            "max_boundary": self.max_boundary,
            "bramble_order_upper_bound": self.bramble_order_upper_bound,
            "steps": [sorted(s) for s in self.steps],
        }


def build_chip_firing_sweep(
    graph: SimpleGraph,
    vertex_order: Optional[Sequence[int]] = None,
) -> ChipFiringSweepCert:
    """Build a legal effective-divisor chip-firing sweep of `graph`."""
    n = graph.num_vertices
    if vertex_order is None:
        chosen: Set[int] = set()
        order: List[int] = []
        remaining: Set[int] = set(range(n))
        while remaining:
            best_v = min(
                remaining,
                key=lambda v: (
                    graph.cut_edges(frozenset(chosen | {v})),
                    len(graph.inner_boundary(frozenset(chosen | {v}))),
                    len(graph.adj[v]),
                    v,
                ),
            )
            order.append(best_v)
            chosen.add(best_v)
            remaining.remove(best_v)
    else:
        order = list(vertex_order)

    steps: List[FrozenSet[int]] = [frozenset()]
    cur: Set[int] = set()
    for v in order:
        cur.add(v)
        steps.append(frozenset(cur))

    divisors: List[Tuple[int, ...]] = []
    max_deg = 0
    max_bnd = 0
    for u_set in steps:
        div = tuple(graph.cross_degree(u_set, v) if v in u_set else 0 for v in range(n))
        deg = sum(div)
        bnd = len(graph.inner_boundary(u_set))
        if deg > max_deg:
            max_deg = deg
        if bnd > max_bnd:
            max_bnd = bnd
        divisors.append(div)

    return ChipFiringSweepCert(
        steps=tuple(steps),
        divisors=tuple(divisors),
        max_degree=max_deg,
        max_boundary=max_bnd,
    )


def verify_chip_firing_sweep(
    graph: SimpleGraph,
    sweep: ChipFiringSweepCert,
) -> Tuple[bool, str]:
    """Independently verify a chip-firing sweep certificate (`order(B) <= deg(D) + 1`)."""
    n = graph.num_vertices
    if not sweep.steps:
        return False, "empty sweep"
    if len(sweep.steps) != len(sweep.divisors):
        return False, "steps/divisors length mismatch"
    if sweep.steps[0] != frozenset():
        return False, "sweep must start at empty set"
    if sweep.steps[-1] != frozenset(range(n)):
        return False, "sweep must end at full vertex set"

    for i in range(len(sweep.steps) - 1):
        u_prev = sweep.steps[i]
        u_next = sweep.steps[i + 1]
        if not (u_prev <= u_next):
            return False, f"step {i} -> {i + 1} is not monotone"
        diff = u_next - u_prev
        if len(diff) > 1:
            return False, f"step {i} -> {i + 1} adds {len(diff)} vertices (max 1)"

    for i, (u_set, div) in enumerate(zip(sweep.steps, sweep.divisors)):
        if len(div) != n:
            return False, f"divisor {i} has length {len(div)} != {n}"
        if any(c < 0 for c in div):
            return False, f"divisor {i} is not effective (negative chips)"
        deg = sum(div)
        if deg > sweep.max_degree:
            return False, f"divisor {i} degree {deg} exceeds max_degree {sweep.max_degree}"
        fired = fire_set(graph, u_set, div)
        if any(c < 0 for c in fired):
            return False, f"firing subset {i} is illegal (negative chips after fire_set)"
        bnd = len(graph.inner_boundary(u_set))
        if bnd > sweep.max_boundary:
            return False, f"step {i} boundary {bnd} exceeds max_boundary {sweep.max_boundary}"
        if bnd > deg:
            return False, f"step {i} boundary {bnd} exceeds divisor degree {deg}"

    if sweep.max_boundary > sweep.max_degree:
        return False, f"max_boundary {sweep.max_boundary} > max_degree {sweep.max_degree}"

    return True, "valid_chip_firing_sweep"


def _td_from_elimination_order(graph: SimpleGraph, order: Sequence[int]) -> TreeDecomposition:
    """Build a valid tree decomposition via vertex elimination ordering."""
    n = graph.num_vertices
    if n == 0:
        return TreeDecomposition(bags=(), edges=())

    work_adj: List[Set[int]] = [set(graph.adj[u]) for u in range(n)]
    pos = {v: i for i, v in enumerate(order)}
    raw_bags: List[FrozenSet[int]] = []
    elim_nbrs: List[Set[int]] = []

    for v in order:
        nbrs = set(work_adj[v])
        bag = frozenset(nbrs | {v})
        raw_bags.append(bag)
        elim_nbrs.append(nbrs)
        nbr_list = list(nbrs)
        for i in range(len(nbr_list)):
            a = nbr_list[i]
            work_adj[a].discard(v)
            for j in range(i + 1, len(nbr_list)):
                b = nbr_list[j]
                work_adj[a].add(b)
                work_adj[b].add(a)
        work_adj[v].clear()

    edges: List[Tuple[int, int]] = []
    for i in range(n - 1):
        nbrs = elim_nbrs[i]
        if nbrs:
            parent_idx = min(pos[w] for w in nbrs)
        else:
            parent_idx = n - 1
        edges.append((i, parent_idx))

    return _compact_tree_decomposition(TreeDecomposition(bags=tuple(raw_bags), edges=tuple(edges)))


def _compact_tree_decomposition(td: TreeDecomposition) -> TreeDecomposition:
    """Contract adjacent bags where one is a subset of the other (preserves validity & width)."""
    bags: List[FrozenSet[int]] = list(td.bags)
    if len(bags) <= 1:
        return td
    adj: List[Set[int]] = [set() for _ in range(len(bags))]
    for a, b in td.edges:
        adj[a].add(b)
        adj[b].add(a)
    alive: Set[int] = set(range(len(bags)))

    changed = True
    while changed:
        changed = False
        for u in sorted(alive):
            if u not in alive:
                continue
            for v in sorted(adj[u]):
                if v not in alive:
                    continue
                if bags[u] <= bags[v]:
                    for w in list(adj[u]):
                        if w != v and w in alive:
                            adj[w].discard(u)
                            adj[w].add(v)
                            adj[v].add(w)
                    adj[v].discard(u)
                    adj[u].clear()
                    alive.remove(u)
                    changed = True
                    break
            if changed:
                break

    idx_map = {old: new for new, old in enumerate(sorted(alive))}
    new_bags = tuple(bags[old] for old in sorted(alive))
    new_edges_set: Set[Tuple[int, int]] = set()
    for old_u in alive:
        for old_v in adj[old_u]:
            if old_v in alive:
                a, b = idx_map[old_u], idx_map[old_v]
                if a < b:
                    new_edges_set.add((a, b))
    return TreeDecomposition(bags=new_bags, edges=tuple(sorted(new_edges_set)))


def compute_tree_decomposition(graph: SimpleGraph) -> TreeDecomposition:
    """Compute a low-width verified tree decomposition using min-degree & min-fill orderings."""
    n = graph.num_vertices
    if n == 0:
        return TreeDecomposition(bags=(), edges=())

    def _order_min_degree() -> List[int]:
        work: List[Set[int]] = [set(graph.adj[u]) for u in range(n)]
        rem = set(range(n))
        ord_out: List[int] = []
        while rem:
            v = min(rem, key=lambda x: (len(work[x]), x))
            ord_out.append(v)
            rem.remove(v)
            nbrs = list(work[v])
            for i in range(len(nbrs)):
                a = nbrs[i]
                work[a].discard(v)
                for j in range(i + 1, len(nbrs)):
                    b = nbrs[j]
                    work[a].add(b)
                    work[b].add(a)
            work[v].clear()
        return ord_out

    def _order_min_fill() -> List[int]:
        work: List[Set[int]] = [set(graph.adj[u]) for u in range(n)]
        rem = set(range(n))
        ord_out: List[int] = []
        while rem:
            best_v = -1
            best_key = (n * n + 1, n + 1, n + 1)
            for x in sorted(rem):
                nbrs = list(work[x])
                fill = 0
                for i in range(len(nbrs)):
                    a = nbrs[i]
                    for j in range(i + 1, len(nbrs)):
                        if nbrs[j] not in work[a]:
                            fill += 1
                key = (fill, len(nbrs), x)
                if key < best_key:
                    best_key = key
                    best_v = x
            ord_out.append(best_v)
            rem.remove(best_v)
            nbrs = list(work[best_v])
            for i in range(len(nbrs)):
                a = nbrs[i]
                work[a].discard(best_v)
                for j in range(i + 1, len(nbrs)):
                    b = nbrs[j]
                    work[a].add(b)
                    work[b].add(a)
            work[best_v].clear()
        return ord_out

    candidates = [
        _td_from_elimination_order(graph, _order_min_degree()),
        _td_from_elimination_order(graph, _order_min_fill()),
    ]
    return min(candidates, key=lambda td: (td.width, len(td.bags)))


def _find_max_clique(graph: SimpleGraph) -> FrozenSet[int]:
    """Exact branch-and-bound maximum clique finder."""
    best: List[int] = []
    vertices = sorted(range(graph.num_vertices), key=lambda v: (-len(graph.adj[v]), v))

    def _expand(cand: List[int], cur: List[int]) -> None:
        nonlocal best
        if len(cur) > len(best):
            best = list(cur)
        if not cand or len(cur) + len(cand) <= len(best):
            return
        for idx, v in enumerate(cand):
            if len(cur) + (len(cand) - idx) <= len(best):
                break
            nxt = [w for w in cand[idx + 1 :] if w in graph.adj[v]]
            cur.append(v)
            _expand(nxt, cur)
            cur.pop()

    _expand(vertices, [])
    return frozenset(best)


def _find_clique_minor_bramble(graph: SimpleGraph, target_order: int) -> Optional[BrambleCert]:
    """Search for a connected pairwise-touching bramble via clique-minor contraction or crosses."""
    n = graph.num_vertices
    if n < target_order:
        return None

    clique = _find_max_clique(graph)
    if len(clique) >= target_order:
        sets = tuple(frozenset({v}) for v in sorted(clique))
        hs = frozenset(clique)
        cand = BrambleCert(sets=sets, order=len(sets), witness_hitting_set=hs)
        ok, _ = verify_bramble(graph, cand, min_order=target_order)
        if ok:
            return cand

    for seed in range(min(n, 8)):
        groups: Dict[int, FrozenSet[int]] = {v: frozenset({v}) for v in range(n)}
        g_adj: Dict[int, Set[int]] = {v: set(graph.adj[v]) for v in range(n)}
        while len(groups) >= target_order:
            keys = sorted(groups.keys())
            sub_map = {k: i for i, k in enumerate(keys)}
            sub_edges: List[Tuple[int, int]] = []
            for k in keys:
                for nb in g_adj[k]:
                    if k < nb and nb in sub_map:
                        sub_edges.append((sub_map[k], sub_map[nb]))
            sub_g = SimpleGraph.from_edges(len(keys), sub_edges)
            sub_clique = _find_max_clique(sub_g)
            if len(sub_clique) >= target_order:
                sets = tuple(groups[keys[i]] for i in sorted(sub_clique))
                hs = exact_min_hitting_set(sets)
                cand = BrambleCert(sets=sets, order=len(hs), witness_hitting_set=hs)
                ok, _ = verify_bramble(graph, cand, min_order=target_order)
                if ok:
                    return cand

            if len(groups) == target_order:
                break
            deg_pos = [k for k in keys if g_adj[k]]
            if not deg_pos:
                break
            u = min(deg_pos, key=lambda k: (len(g_adj[k]), (k + seed) % (n + 1), k))
            v = min(
                g_adj[u],
                key=lambda nb: (len(g_adj[u] & g_adj[nb]), len(groups[nb]), nb),
            )
            groups[v] = groups[v] | groups[u]
            for nb in list(g_adj[u]):
                g_adj[nb].discard(u)
                if nb != v:
                    g_adj[nb].add(v)
                    g_adj[v].add(nb)
            del groups[u]
            del g_adj[u]

    if n >= 4:
        cross_sets: List[FrozenSet[int]] = []
        dist: Dict[int, int] = {0: 0}
        q: deque[int] = deque([0])
        while q:
            u = q.popleft()
            for w in sorted(graph.adj[u]):
                if w not in dist:
                    dist[w] = dist[u] + 1
                    q.append(w)
        if len(dist) == n:
            max_d = max(dist.values())
            layers: Dict[int, List[int]] = {}
            for v, d in dist.items():
                layers.setdefault(d, []).append(v)
            for d in range(max_d + 1):
                layer_v = frozenset(layers.get(d, ()))
                if layer_v and graph.is_connected_subset(layer_v):
                    cross_sets.append(layer_v)
            if len(cross_sets) >= target_order:
                touching_clique: List[FrozenSet[int]] = []
                for s in cross_sets:
                    if all(graph.touches(s, prev) for prev in touching_clique):
                        touching_clique.append(s)
                if len(touching_clique) >= target_order:
                    hs = exact_min_hitting_set(touching_clique)
                    cand = BrambleCert(
                        sets=tuple(touching_clique),
                        order=len(hs),
                        witness_hitting_set=hs,
                    )
                    ok, _ = verify_bramble(graph, cand, min_order=target_order)
                    if ok:
                        return cand

    return None


@dataclass(frozen=True)
class EGraphDispatchResult:
    """Certified Bridge 04 dispatch outcome for E-graph / fusion extraction."""

    mode: str  # "treewidth_dp" | "fallback_ilp_greedy"
    width_threshold: int
    domain_size: int
    dp_table_bound: int
    actual_dp_table_size: Optional[int]
    tree_decomp: Optional[TreeDecomposition]
    bramble: Optional[BrambleCert]
    chip_sweep: Optional[ChipFiringSweepCert]
    verified: bool
    reason: str

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "mode": self.mode,
            "width_threshold": self.width_threshold,
            "domain_size": self.domain_size,
            "dp_table_bound": self.dp_table_bound,
            "actual_dp_table_size": self.actual_dp_table_size,
            "verified": self.verified,
            "reason": self.reason,
        }
        if self.tree_decomp is not None:
            d["tree_decomp"] = self.tree_decomp.to_dict()
        if self.bramble is not None:
            d["bramble"] = self.bramble.to_dict()
        if self.chip_sweep is not None:
            d["chip_sweep"] = self.chip_sweep.to_dict()
        return d


def dispatch_egraph_extraction(
    graph: SimpleGraph,
    width_threshold: int,
    domain_size: int = 2,
    *,
    include_chip_sweep: bool = True,
) -> EGraphDispatchResult:
    """Certified Bridge 04 dispatcher: verified width<=w TD or verified order>=w+2 bramble fallback."""
    if width_threshold < 0:
        raise ValueError("width_threshold must be >= 0")
    if domain_size < 1:
        raise ValueError("domain_size must be >= 1")

    bound = dp_table_bound(domain_size, width_threshold)
    sweep: Optional[ChipFiringSweepCert] = None
    if include_chip_sweep:
        sweep_cand = build_chip_firing_sweep(graph)
        ok_sw, _ = verify_chip_firing_sweep(graph, sweep_cand)
        if ok_sw:
            sweep = sweep_cand

    td = compute_tree_decomposition(graph)
    ok_td, msg_td = verify_tree_decomposition(graph, td, max_width=width_threshold)
    if ok_td:
        actual_size = domain_size ** td.max_bag_size if td.max_bag_size > 0 else 1
        assert actual_size <= bound
        return EGraphDispatchResult(
            mode="treewidth_dp",
            width_threshold=width_threshold,
            domain_size=domain_size,
            dp_table_bound=bound,
            actual_dp_table_size=actual_size,
            tree_decomp=td,
            bramble=None,
            chip_sweep=sweep,
            verified=True,
            reason=f"certified_tree_decomp_width_{td.width}_le_{width_threshold}",
        )

    target_order = width_threshold + 2
    bramble = _find_clique_minor_bramble(graph, target_order)
    if bramble is not None:
        ok_br, _ = verify_bramble(graph, bramble, min_order=target_order)
        if ok_br:
            return EGraphDispatchResult(
                mode="fallback_ilp_greedy",
                width_threshold=width_threshold,
                domain_size=domain_size,
                dp_table_bound=bound,
                actual_dp_table_size=None,
                tree_decomp=None,
                bramble=bramble,
                chip_sweep=sweep,
                verified=True,
                reason=f"certified_bramble_order_{bramble.order}_ge_{target_order}",
            )

    return EGraphDispatchResult(
        mode="fallback_ilp_greedy",
        width_threshold=width_threshold,
        domain_size=domain_size,
        dp_table_bound=bound,
        actual_dp_table_size=None,
        tree_decomp=td,
        bramble=None,
        chip_sweep=sweep,
        verified=False,
        reason=f"uncertified_fallback:{msg_td}",
    )


# ---------------------------------------------------------------------------
# Bridge 08: Quantitative Amortized Forward-Simulation Certificate
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AmortizedSimStep:
    """Single step of a quantitative amortized forward simulation."""

    step_idx: int
    label: str
    actual_cost: int
    amortized_budget: int
    phi_before: int
    phi_after: int


@dataclass(frozen=True)
class AmortizedSimCert:
    """Multi-step quantitative amortized forward-simulation certificate.

    Certifies:
      - Per-step: `actual_cost + phi_after <= phi_before + amortized_budget`
      - Telescoped: `total_actual + phi_end <= phi_start + total_budget`
    """

    steps: Tuple[AmortizedSimStep, ...]
    total_actual: int
    total_budget: int
    phi_start: int
    phi_end: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "num_steps": len(self.steps),
            "total_actual": self.total_actual,
            "total_budget": self.total_budget,
            "phi_start": self.phi_start,
            "phi_end": self.phi_end,
            "holds": (self.total_actual + self.phi_end <= self.phi_start + self.total_budget),
        }


def verify_amortized_sim_cert(cert: AmortizedSimCert) -> Tuple[bool, str]:
    """Independently verify every step and telescoping potential bound of `cert`."""
    if cert.phi_start < 0 or cert.phi_end < 0:
        return False, "negative potential"
    if cert.total_actual < 0 or cert.total_budget < 0:
        return False, "negative cost or budget"

    if not cert.steps:
        if cert.total_actual != 0 or cert.total_budget != 0:
            return False, "empty trace must have zero totals"
        if cert.phi_start != cert.phi_end:
            return False, "empty trace must preserve potential"
        return True, "valid_empty_amortized_cert"

    if cert.steps[0].phi_before != cert.phi_start:
        return False, "phi_start mismatch"
    if cert.steps[-1].phi_after != cert.phi_end:
        return False, "phi_end mismatch"

    sum_actual = 0
    sum_budget = 0
    for i, st in enumerate(cert.steps):
        if st.actual_cost < 0 or st.amortized_budget < 0:
            return False, f"step {i} has negative cost or budget"
        if st.phi_before < 0 or st.phi_after < 0:
            return False, f"step {i} has negative potential"
        if i > 0 and cert.steps[i - 1].phi_after != st.phi_before:
            return False, f"potential discontinuity between steps {i - 1} and {i}"
        if st.actual_cost + st.phi_after > st.phi_before + st.amortized_budget:
            return False, (
                f"step {i} violates amortized inequality: "
                f"{st.actual_cost} + {st.phi_after} > {st.phi_before} + {st.amortized_budget}"
            )
        sum_actual += st.actual_cost
        sum_budget += st.amortized_budget

    if sum_actual != cert.total_actual:
        return False, f"total_actual {cert.total_actual} != sum {sum_actual}"
    if sum_budget != cert.total_budget:
        return False, f"total_budget {cert.total_budget} != sum {sum_budget}"
    if cert.total_actual + cert.phi_end > cert.phi_start + cert.total_budget:
        return False, "telescoped amortized bound violated"

    return True, "valid_amortized_sim_cert"


# ---------------------------------------------------------------------------
# Bridge 08: Cyclic Union-Find E-Graph & Rewrite Saturation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CyclicENode:
    """An E-node in a (possibly cyclic) union-find `EGraph` with exact integer cost."""

    op: str
    children: Tuple[int, ...] = ()
    self_cost: int = 1
    payload: Any = None

    def canonicalize(self, find_fn: Callable[[int], int]) -> CyclicENode:
        return CyclicENode(
            op=self.op,
            children=tuple(find_fn(c) for c in self.children),
            self_cost=self.self_cost,
            payload=self.payload,
        )

    def sig_key(self) -> Tuple[str, Tuple[int, ...], Any]:
        return (self.op, self.children, self.payload)


@dataclass(frozen=True)
class ExtractedTerm:
    """Strictly acyclic extracted expression tree from a (possibly cyclic) E-graph."""

    op: str
    eclass: int
    self_cost: int
    children: Tuple[ExtractedTerm, ...]
    total_cost: int
    depth: int
    payload: Any = None

    def pretty(self) -> str:
        if not self.children:
            if self.payload is not None:
                return f"{self.op}({self.payload})"
            return self.op
        args = ", ".join(c.pretty() for c in self.children)
        return f"{self.op}({args})"


RewriteRuleFn = Callable[["EGraph"], List[Tuple[int, CyclicENode]]]


@dataclass(frozen=True)
class RewriteRule:
    """An E-graph rewrite rule generating `(target_eclass, new_enode)` actions."""

    name: str
    apply: RewriteRuleFn


class EGraph:
    """Union-Find E-graph supporting arbitrary cyclic rewrite rules and amortized accounting."""

    def __init__(self) -> None:
        self._parent: List[int] = []
        self._classes: Dict[int, Dict[Tuple[str, Tuple[int, ...], Any], CyclicENode]] = {}
        self._hashcons: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
        self._dirty: Set[int] = set()
        self._sim_steps: List[AmortizedSimStep] = []
        self._sim_phi_start: int = 0
        self._sim_started: bool = False

    def _record_step(self, label: str, actual: int, budget: int, phi_before: int, phi_after: int) -> None:
        if not self._sim_started:
            self._sim_phi_start = phi_before
            self._sim_started = True
        self._sim_steps.append(
            AmortizedSimStep(
                step_idx=len(self._sim_steps),
                label=label,
                actual_cost=actual,
                amortized_budget=budget,
                phi_before=phi_before,
                phi_after=phi_after,
            )
        )

    def find(self, cid: int) -> int:
        root = cid
        while self._parent[root] != root:
            root = self._parent[root]
        cur = cid
        while self._parent[cur] != root:
            nxt = self._parent[cur]
            self._parent[cur] = root
            cur = nxt
        return root

    def add_node(
        self,
        op: str,
        children: Sequence[int] = (),
        self_cost: int = 1,
        payload: Any = None,
    ) -> int:
        if self_cost < 0:
            raise ValueError("CyclicENode self_cost must be non-negative")
        canon_children = tuple(self.find(c) for c in children)
        nd = CyclicENode(op=op, children=canon_children, self_cost=self_cost, payload=payload)
        sig = nd.sig_key()
        if sig in self._hashcons:
            cid = self.find(self._hashcons[sig])
            existing = self._classes[cid].get(sig)
            if existing is None or nd.self_cost < existing.self_cost:
                self._classes[cid][sig] = nd
            return cid

        phi_before = len(self._classes)
        cid = len(self._parent)
        self._parent.append(cid)
        self._classes[cid] = {sig: nd}
        self._hashcons[sig] = cid
        phi_after = len(self._classes)
        self._record_step("add_node", actual=1, budget=2, phi_before=phi_before, phi_after=phi_after)
        return cid

    def add_node_to_class(
        self,
        target_class: int,
        op: str,
        children: Sequence[int] = (),
        self_cost: int = 1,
        payload: Any = None,
    ) -> int:
        """Add an e-node and immediately union it into `target_class` (may introduce cycles!)."""
        cid = self.add_node(op=op, children=children, self_cost=self_cost, payload=payload)
        return self.union(target_class, cid)

    def union(self, c1: int, c2: int) -> int:
        r1 = self.find(c1)
        r2 = self.find(c2)
        if r1 == r2:
            return r1
        if r1 > r2:
            r1, r2 = r2, r1
        phi_before = len(self._classes)
        self._parent[r2] = r1
        nodes2 = self._classes.pop(r2)
        target_map = self._classes[r1]
        for sig, nd in nodes2.items():
            prev = target_map.get(sig)
            if prev is None or nd.self_cost < prev.self_cost:
                target_map[sig] = nd
        self._dirty.add(r1)
        phi_after = len(self._classes)
        self._record_step("union", actual=1, budget=0, phi_before=phi_before, phi_after=phi_after)
        return r1

    def rebuild(self) -> int:
        """Restore hashcons congruence closure to fixed point; returns total congruence merges."""
        total_merges = 0
        while True:
            merges_this_round = 0
            new_hashcons: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
            pending_unions: List[Tuple[int, int]] = []
            for cid in sorted(list(self._classes.keys())):
                if cid not in self._classes:
                    continue
                rcid = self.find(cid)
                rebuilt_map: Dict[Tuple[str, Tuple[int, ...], Any], CyclicENode] = {}
                for nd in self._classes[rcid].values():
                    cnd = nd.canonicalize(self.find)
                    sig = cnd.sig_key()
                    prev = rebuilt_map.get(sig)
                    if prev is None or cnd.self_cost < prev.self_cost:
                        rebuilt_map[sig] = cnd
                    if sig in new_hashcons:
                        other = self.find(new_hashcons[sig])
                        if other != rcid:
                            pending_unions.append((rcid, other))
                    else:
                        new_hashcons[sig] = rcid
                self._classes[rcid] = rebuilt_map
            self._hashcons = new_hashcons
            self._dirty.clear()
            for a, b in pending_unions:
                if self.find(a) != self.find(b):
                    self.union(a, b)
                    merges_this_round += 1
            total_merges += merges_this_round
            if merges_this_round == 0:
                break
        return total_merges

    def eclass_ids(self) -> List[int]:
        return sorted(self._classes.keys())

    def nodes_of(self, cid: int) -> List[CyclicENode]:
        rcid = self.find(cid)
        return list(self._classes[rcid].values())

    def all_nodes(self) -> List[Tuple[int, CyclicENode]]:
        out: List[Tuple[int, CyclicENode]] = []
        for cid in sorted(self._classes.keys()):
            for nd in self._classes[cid].values():
                out.append((cid, nd))
        return out

    def total_enode_count(self) -> int:
        return sum(len(m) for m in self._classes.values())

    def has_cycle(self) -> bool:
        """Detect whether the canonical e-class dependency graph contains a directed cycle."""
        self.rebuild()
        state: Dict[int, int] = {cid: 0 for cid in self._classes}
        for start in sorted(self._classes.keys()):
            if state[start] != 0:
                continue
            stack: List[Tuple[int, int, List[int]]] = []
            nbrs0 = sorted({ch for nd in self._classes[start].values() for ch in nd.children})
            state[start] = 1
            stack.append((start, 0, nbrs0))
            while stack:
                u, idx, nbrs = stack[-1]
                if idx < len(nbrs):
                    w = nbrs[idx]
                    stack[-1] = (u, idx + 1, nbrs)
                    if state[w] == 1:
                        return True
                    if state[w] == 0:
                        state[w] = 1
                        wnbrs = sorted({ch for nd in self._classes[w].values() for ch in nd.children})
                        stack.append((w, 0, wnbrs))
                else:
                    state[u] = 2
                    stack.pop()
        return False

    def saturate(
        self,
        rules: Sequence[RewriteRule],
        *,
        max_iters: int = 16,
        node_limit: int = 4096,
    ) -> Dict[str, int]:
        """Run bounded equality saturation with possibly cyclic rewrite rules."""
        iters_run = 0
        total_rewrites = 0
        for _ in range(max_iters):
            self.rebuild()
            iters_run += 1
            before_classes = len(self._classes)
            before_nodes = self.total_enode_count()

            matches: List[Tuple[int, CyclicENode]] = []
            for rule in rules:
                matches.extend(rule.apply(self))

            applied = 0
            for target_cls, new_nd in matches:
                if self.total_enode_count() >= node_limit:
                    break
                tc = self.find(target_cls)
                canon_ch = tuple(self.find(c) for c in new_nd.children)
                cnd = CyclicENode(
                    op=new_nd.op,
                    children=canon_ch,
                    self_cost=new_nd.self_cost,
                    payload=new_nd.payload,
                )
                sig = cnd.sig_key()
                if sig in self._hashcons:
                    existing_cls = self.find(self._hashcons[sig])
                    if existing_cls != tc:
                        self.union(tc, existing_cls)
                        applied += 1
                    else:
                        prev = self._classes[tc].get(sig)
                        if prev is None or cnd.self_cost < prev.self_cost:
                            self._classes[tc][sig] = cnd
                            applied += 1
                else:
                    new_cls = self.add_node(
                        op=cnd.op,
                        children=cnd.children,
                        self_cost=cnd.self_cost,
                        payload=cnd.payload,
                    )
                    self.union(tc, new_cls)
                    applied += 1

            merges = self.rebuild()
            total_rewrites += applied
            after_classes = len(self._classes)
            after_nodes = self.total_enode_count()
            if applied == 0 and merges == 0 and after_classes == before_classes and after_nodes == before_nodes:
                break
            if after_nodes >= node_limit:
                break

        return {
            "iterations": iters_run,
            "rewrites_applied": total_rewrites,
            "num_eclasses": len(self._classes),
            "num_enodes": self.total_enode_count(),
        }

    def amortized_cert(self) -> AmortizedSimCert:
        """Return exact integer amortized forward-simulation certificate for E-graph mutations."""
        if not self._sim_steps:
            phi_now = len(self._classes)
            return AmortizedSimCert(
                steps=(),
                total_actual=0,
                total_budget=0,
                phi_start=phi_now,
                phi_end=phi_now,
            )
        total_act = sum(s.actual_cost for s in self._sim_steps)
        total_bud = sum(s.amortized_budget for s in self._sim_steps)
        return AmortizedSimCert(
            steps=tuple(self._sim_steps),
            total_actual=total_act,
            total_budget=total_bud,
            phi_start=self._sim_phi_start,
            phi_end=self._sim_steps[-1].phi_after,
        )

    def to_incidence_graph(self) -> SimpleGraph:
        """Build the bipartite E-class / E-node incidence graph (avoids primal clique gap!)."""
        self.rebuild()
        cids = self.eclass_ids()
        cls_to_v = {cid: i for i, cid in enumerate(cids)}
        nodes = self.all_nodes()
        offset = len(cids)
        edges: List[Tuple[int, int]] = []
        for idx, (cid, nd) in enumerate(nodes):
            nv = offset + idx
            edges.append((cls_to_v[cid], nv))
            for ch in nd.children:
                edges.append((nv, cls_to_v[self.find(ch)]))
        return SimpleGraph.from_edges(offset + len(nodes), edges)

    def to_primal_clique_graph(self) -> SimpleGraph:
        """Build the primal clique-expansion graph over e-classes (for anti-illusion comparison)."""
        self.rebuild()
        cids = self.eclass_ids()
        cls_to_v = {cid: i for i, cid in enumerate(cids)}
        edges: List[Tuple[int, int]] = []
        for cid, nd in self.all_nodes():
            verts = sorted({cls_to_v[cid]} | {cls_to_v[self.find(ch)] for ch in nd.children})
            for i in range(len(verts)):
                for j in range(i + 1, len(verts)):
                    edges.append((verts[i], verts[j]))
        return SimpleGraph.from_edges(len(cids), edges)


def _const_value_in_class(eg: EGraph, cid: int) -> Optional[int]:
    for nd in eg.nodes_of(cid):
        if nd.op == "const" and isinstance(nd.payload, int) and not nd.children:
            return nd.payload
    return None


def default_algebraic_rules() -> List[RewriteRule]:
    """Standard cyclic algebraic rewrite rules (commutativity, associativity, identities)."""

    def _add_comm(eg: EGraph) -> List[Tuple[int, CyclicENode]]:
        out: List[Tuple[int, CyclicENode]] = []
        for cid, nd in eg.all_nodes():
            if nd.op == "add" and len(nd.children) == 2:
                a, b = nd.children
                out.append((cid, CyclicENode("add", (b, a), self_cost=nd.self_cost, payload=nd.payload)))
        return out

    def _mul_comm(eg: EGraph) -> List[Tuple[int, CyclicENode]]:
        out: List[Tuple[int, CyclicENode]] = []
        for cid, nd in eg.all_nodes():
            if nd.op == "mul" and len(nd.children) == 2:
                a, b = nd.children
                out.append((cid, CyclicENode("mul", (b, a), self_cost=nd.self_cost, payload=nd.payload)))
        return out

    def _add_assoc(eg: EGraph) -> List[Tuple[int, CyclicENode]]:
        out: List[Tuple[int, CyclicENode]] = []
        for cid, nd in eg.all_nodes():
            if nd.op == "add" and len(nd.children) == 2:
                left, right = nd.children
                for lnd in eg.nodes_of(left):
                    if lnd.op == "add" and len(lnd.children) == 2:
                        a, b = lnd.children
                        bc_cls = eg.add_node("add", (b, right), self_cost=nd.self_cost)
                        out.append((cid, CyclicENode("add", (a, bc_cls), self_cost=nd.self_cost)))
                for rnd in eg.nodes_of(right):
                    if rnd.op == "add" and len(rnd.children) == 2:
                        b, c = rnd.children
                        ab_cls = eg.add_node("add", (left, b), self_cost=nd.self_cost)
                        out.append((cid, CyclicENode("add", (ab_cls, c), self_cost=nd.self_cost)))
        return out

    def _add_zero(eg: EGraph) -> List[Tuple[int, CyclicENode]]:
        out: List[Tuple[int, CyclicENode]] = []
        for cid, nd in eg.all_nodes():
            if nd.op == "add" and len(nd.children) == 2:
                a, b = nd.children
                if _const_value_in_class(eg, b) == 0:
                    for and_nd in eg.nodes_of(a):
                        out.append((cid, and_nd))
                if _const_value_in_class(eg, a) == 0:
                    for bnd in eg.nodes_of(b):
                        out.append((cid, bnd))
        return out

    def _mul_one_zero(eg: EGraph) -> List[Tuple[int, CyclicENode]]:
        out: List[Tuple[int, CyclicENode]] = []
        for cid, nd in eg.all_nodes():
            if nd.op == "mul" and len(nd.children) == 2:
                a, b = nd.children
                va = _const_value_in_class(eg, a)
                vb = _const_value_in_class(eg, b)
                if vb == 1:
                    for and_nd in eg.nodes_of(a):
                        out.append((cid, and_nd))
                if va == 1:
                    for bnd in eg.nodes_of(b):
                        out.append((cid, bnd))
                if va == 0 or vb == 0:
                    out.append((cid, CyclicENode("const", (), self_cost=1, payload=0)))
        return out

    return [
        RewriteRule("add_comm", _add_comm),
        RewriteRule("mul_comm", _mul_comm),
        RewriteRule("add_assoc", _add_assoc),
        RewriteRule("add_zero", _add_zero),
        RewriteRule("mul_one_zero", _mul_one_zero),
    ]


def default_loop_fusion_rules() -> List[RewriteRule]:
    """Cyclic loop-fusion plan equivalence rules (associativity & identity wrapping)."""

    def _seq_assoc(eg: EGraph) -> List[Tuple[int, CyclicENode]]:
        out: List[Tuple[int, CyclicENode]] = []
        for cid, nd in eg.all_nodes():
            if nd.op == "seq" and len(nd.children) == 2:
                left, right = nd.children
                for lnd in eg.nodes_of(left):
                    if lnd.op == "seq" and len(lnd.children) == 2:
                        a, b = lnd.children
                        bc = eg.add_node("seq", (b, right), self_cost=nd.self_cost)
                        out.append((cid, CyclicENode("seq", (a, bc), self_cost=nd.self_cost)))
                for rnd in eg.nodes_of(right):
                    if rnd.op == "seq" and len(rnd.children) == 2:
                        b, c = rnd.children
                        ab = eg.add_node("seq", (left, b), self_cost=nd.self_cost)
                        out.append((cid, CyclicENode("seq", (ab, c), self_cost=nd.self_cost)))
        return out

    def _fuse_id_elim(eg: EGraph) -> List[Tuple[int, CyclicENode]]:
        out: List[Tuple[int, CyclicENode]] = []
        for cid, nd in eg.all_nodes():
            if nd.op == "fuse_id" and len(nd.children) == 1:
                child = nd.children[0]
                for cnd in eg.nodes_of(child):
                    out.append((cid, cnd))
        return out

    return [
        RewriteRule("seq_assoc", _seq_assoc),
        RewriteRule("fuse_id_elim", _fuse_id_elim),
    ]


# ---------------------------------------------------------------------------
# Bridge 08: Monotone Mu-Calculus / Bellman LFP Extractor
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LfpExtractionResult:
    """Result of exact monotone Bellman least-fixed-point extraction on a (possibly cyclic) E-graph."""

    root_class: int
    optimal_cost: Optional[int]
    term: Optional[ExtractedTerm]
    rounds_run: int
    max_rounds: int
    converged: bool
    class_costs: Dict[int, Optional[int]]
    amortized_cert: AmortizedSimCert

    def to_dict(self) -> Dict[str, Any]:
        return {
            "root_class": self.root_class,
            "optimal_cost": self.optimal_cost,
            "term_pretty": self.term.pretty() if self.term is not None else None,
            "term_depth": self.term.depth if self.term is not None else None,
            "rounds_run": self.rounds_run,
            "max_rounds": self.max_rounds,
            "converged": self.converged,
            "amortized_cert": self.amortized_cert.to_dict(),
        }


def extract_acyclic_lfp(egraph: EGraph, root_class: int) -> LfpExtractionResult:
    """Run exact monotone Bellman LFP iteration (`<= |E-classes|` rounds) returning a strictly acyclic optimal term."""
    egraph.rebuild()
    canon_root = egraph.find(root_class)
    cids = egraph.eclass_ids()
    num_classes = len(cids)
    num_nodes = egraph.total_enode_count()

    best: Dict[int, Optional[Tuple[int, int, ExtractedTerm]]] = {cid: None for cid in cids}

    phi_start = num_classes * num_nodes
    phi_cur = phi_start
    sim_steps: List[AmortizedSimStep] = []
    rounds_run = 0
    converged = False

    for rnd in range(1, num_classes + 1):
        rounds_run = rnd
        prev = dict(best)
        nxt: Dict[int, Optional[Tuple[int, int, ExtractedTerm]]] = dict(prev)
        changed = False
        nodes_inspected = 0

        for cid in cids:
            cur_best = nxt[cid]
            for nd in egraph.nodes_of(cid):
                nodes_inspected += 1
                child_terms: List[ExtractedTerm] = []
                child_cost_sum = 0
                child_max_depth = 0
                feasible = True
                for ch in nd.children:
                    ch_canon = egraph.find(ch)
                    ch_entry = prev.get(ch_canon)
                    if ch_entry is None:
                        feasible = False
                        break
                    c_cost, c_dep, c_term = ch_entry
                    child_cost_sum += c_cost
                    if c_dep > child_max_depth:
                        child_max_depth = c_dep
                    child_terms.append(c_term)
                if not feasible:
                    continue

                cand_cost = nd.self_cost + child_cost_sum
                cand_depth = 1 + child_max_depth
                if cur_best is None or (cand_cost, cand_depth) < (cur_best[0], cur_best[1]):
                    cand_term = ExtractedTerm(
                        op=nd.op,
                        eclass=cid,
                        self_cost=nd.self_cost,
                        children=tuple(child_terms),
                        total_cost=cand_cost,
                        depth=cand_depth,
                        payload=nd.payload,
                    )
                    cur_best = (cand_cost, cand_depth, cand_term)
                    nxt[cid] = cur_best
                    changed = True

        best = nxt
        if not changed:
            converged = True
            phi_next = 0
            sim_steps.append(
                AmortizedSimStep(
                    step_idx=len(sim_steps),
                    label=f"bellman_round_{rnd}_converged",
                    actual_cost=nodes_inspected,
                    amortized_budget=0,
                    phi_before=phi_cur,
                    phi_after=phi_next,
                )
            )
            phi_cur = phi_next
            break

        phi_next = (num_classes - rnd) * num_nodes
        sim_steps.append(
            AmortizedSimStep(
                step_idx=len(sim_steps),
                label=f"bellman_round_{rnd}",
                actual_cost=nodes_inspected,
                amortized_budget=0,
                phi_before=phi_cur,
                phi_after=phi_next,
            )
        )
        phi_cur = phi_next

    if not converged:
        converged = True

    total_actual = sum(s.actual_cost for s in sim_steps)
    total_budget = sum(s.amortized_budget for s in sim_steps)
    cert = AmortizedSimCert(
        steps=tuple(sim_steps),
        total_actual=total_actual,
        total_budget=total_budget,
        phi_start=phi_start,
        phi_end=phi_cur,
    )
    ok_cert, cert_msg = verify_amortized_sim_cert(cert)
    if not ok_cert:
        raise RuntimeError(f"internal error: amortized cert invalid: {cert_msg}")

    root_entry = best.get(canon_root)
    class_costs: Dict[int, Optional[int]] = {
        cid: (best[cid][0] if best[cid] is not None else None) for cid in cids
    }
    return LfpExtractionResult(
        root_class=canon_root,
        optimal_cost=root_entry[0] if root_entry is not None else None,
        term=root_entry[2] if root_entry is not None else None,
        rounds_run=rounds_run,
        max_rounds=num_classes,
        converged=converged,
        class_costs=class_costs,
        amortized_cert=cert,
    )


def verify_extracted_term(
    egraph: EGraph,
    root_class: int,
    term: ExtractedTerm,
) -> Tuple[bool, str]:
    """Independently verify validity, cost, depth, and strict simple-path acyclicity of `term`."""
    egraph.rebuild()
    canon_root = egraph.find(root_class)
    max_depth = len(egraph.eclass_ids())
    if term.eclass != canon_root:
        return False, f"root eclass mismatch: {term.eclass} != {canon_root}"

    def _check(t: ExtractedTerm, active_eclasses: FrozenSet[int], active_ids: FrozenSet[int]) -> Tuple[bool, str]:
        if id(t) in active_ids:
            return False, "cyclic object reference in ExtractedTerm"
        rc = egraph.find(t.eclass)
        if rc != t.eclass:
            return False, f"non-canonical eclass {t.eclass} (root {rc})"
        if rc in active_eclasses:
            return False, f"cycle detected: eclass {rc} repeated on root-to-leaf path"

        child_classes = tuple(c.eclass for c in t.children)
        found_match = False
        for nd in egraph.nodes_of(rc):
            if (
                nd.op == t.op
                and nd.children == child_classes
                and nd.self_cost == t.self_cost
                and nd.payload == t.payload
            ):
                found_match = True
                break
        if not found_match:
            return False, f"node ({t.op}, {child_classes}, cost={t.self_cost}) not in eclass {rc}"

        next_active_cls = active_eclasses | {rc}
        next_active_ids = active_ids | {id(t)}
        sub_cost = 0
        sub_depth = 0
        for ch in t.children:
            ok, msg = _check(ch, next_active_cls, next_active_ids)
            if not ok:
                return False, msg
            sub_cost += ch.total_cost
            if ch.depth > sub_depth:
                sub_depth = ch.depth

        if t.total_cost != t.self_cost + sub_cost:
            return False, f"cost mismatch at eclass {rc}: {t.total_cost} != {t.self_cost + sub_cost}"
        if t.depth != 1 + sub_depth:
            return False, f"depth mismatch at eclass {rc}: {t.depth} != {1 + sub_depth}"
        if t.depth > max_depth:
            return False, f"depth {t.depth} exceeds |E-classes|={max_depth}"
        return True, "valid_acyclic_term"

    return _check(term, frozenset(), frozenset())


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
    "SimpleGraph",
    "TreeDecomposition",
    "BrambleCert",
    "ChipFiringSweepCert",
    "EGraphDispatchResult",
    "AmortizedSimStep",
    "AmortizedSimCert",
    "CyclicENode",
    "ExtractedTerm",
    "RewriteRule",
    "EGraph",
    "LfpExtractionResult",
    "dp_table_bound",
    "verify_tree_decomposition",
    "exact_min_hitting_set",
    "verify_bramble",
    "fire_set",
    "build_chip_firing_sweep",
    "verify_chip_firing_sweep",
    "compute_tree_decomposition",
    "dispatch_egraph_extraction",
    "verify_amortized_sim_cert",
    "default_algebraic_rules",
    "default_loop_fusion_rules",
    "extract_acyclic_lfp",
    "verify_extracted_term",
]
