"""Pure-integer optimization passes harvested from google/souper, google/netkat,
and google/highway.

Constraints:
- Pure Python stdlib only.
- Strictly zero floating-point literals, zero ``float`` calls, and zero true
  division (``ast.Div``); use integer floor division (``//``) only.
"""

from __future__ import annotations

from dataclasses import dataclass
import itertools
import os
import platform
from typing import Dict, List, Optional, Sequence, Tuple, Union as TypingUnion


# =============================================================================
# 1. Souper-style bit-exact superoptimization IR, rewrites, & equiv checker
# =============================================================================

def bv_mask(width: int) -> int:
    """Return the bitmask ``2^width - 1`` for a positive bitwidth."""
    if width <= 0:
        raise ValueError(f"bitwidth must be positive, got {width}")
    return (1 << width) - 1


def bv_to_signed(value: int, width: int) -> int:
    """Interpret the low ``width`` bits of ``value`` as two's complement."""
    masked = value & bv_mask(width)
    sign_bit = 1 << (width - 1)
    if masked & sign_bit:
        return masked - (1 << width)
    return masked


@dataclass(frozen=True)
class BvConst:
    value: int
    width: int = 64

    def __post_init__(self) -> None:
        mask = bv_mask(self.width)
        object.__setattr__(self, "value", self.value & mask)


@dataclass(frozen=True)
class BvVar:
    name: str
    width: int = 64

    def __post_init__(self) -> None:
        bv_mask(self.width)


@dataclass(frozen=True)
class BvUnary:
    op: str
    operand: "BvExpr"
    width: int = 64

    def __post_init__(self) -> None:
        bv_mask(self.width)


@dataclass(frozen=True)
class BvBinary:
    op: str
    lhs: "BvExpr"
    rhs: "BvExpr"
    width: int = 64

    def __post_init__(self) -> None:
        bv_mask(self.width)


BvExpr = TypingUnion[BvConst, BvVar, BvUnary, BvBinary]


def _is_const(expr: BvExpr, val: Optional[int] = None) -> bool:
    if not isinstance(expr, BvConst):
        return False
    if val is None:
        return True
    return expr.value == (val & bv_mask(expr.width))


def _is_pow2_int(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def _log2_exact(n: int) -> int:
    return n.bit_length() - 1


def _bv_popcount(value: int, width: int) -> int:
    return (value & bv_mask(width)).bit_count()


def bv_eval(expr: BvExpr, env: Dict[str, int]) -> int:
    """Evaluate a bitvector expression modulo ``2^width``."""
    mask = bv_mask(expr.width)
    if isinstance(expr, BvConst):
        return expr.value & mask
    if isinstance(expr, BvVar):
        return env[expr.name] & mask
    if isinstance(expr, BvUnary):
        v = bv_eval(expr.operand, env)
        op = expr.op
        if op == "neg":
            return (-v) & mask
        if op == "not":
            return (~v) & mask
        if op == "popcount":
            return _bv_popcount(v, expr.operand.width) & mask
        raise ValueError(f"unsupported unary op: {op}")
    if isinstance(expr, BvBinary):
        l = bv_eval(expr.lhs, env)
        r = bv_eval(expr.rhs, env)
        op = expr.op
        if op == "add":
            return (l + r) & mask
        if op == "sub":
            return (l - r) & mask
        if op == "mul":
            return (l * r) & mask
        if op == "and":
            return (l & r) & mask
        if op == "or":
            return (l | r) & mask
        if op == "xor":
            return (l ^ r) & mask
        if op == "shl":
            if r >= expr.width:
                return 0
            return (l << r) & mask
        if op == "lshr":
            if r >= expr.width:
                return 0
            return (l >> r) & mask
        if op == "ashr":
            s = bv_to_signed(l, expr.width)
            shift = r if r < expr.width else expr.width - 1
            return (s >> shift) & mask
        if op == "udiv":
            if r == 0:
                return mask
            return (l // r) & mask
        if op == "urem":
            if r == 0:
                return l & mask
            return (l % r) & mask
        if op == "eq":
            return 1 if l == r else 0
        if op == "ne":
            return 1 if l != r else 0
        if op == "ult":
            return 1 if l < r else 0
        if op == "ule":
            return 1 if l <= r else 0
        raise ValueError(f"unsupported binary op: {op}")
    raise TypeError(f"unsupported BvExpr: {type(expr).__name__}")


def bv_free_vars(expr: BvExpr) -> Tuple[str, ...]:
    """Return sorted unique variable names referenced by ``expr``."""
    names: set[str] = set()

    def _walk(node: BvExpr) -> None:
        if isinstance(node, BvVar):
            names.add(node.name)
        elif isinstance(node, BvUnary):
            _walk(node.operand)
        elif isinstance(node, BvBinary):
            _walk(node.lhs)
            _walk(node.rhs)

    _walk(expr)
    return tuple(sorted(names))


def bv_width_retarget(expr: BvExpr, width: int) -> BvExpr:
    """Clone ``expr`` with every node retargeted to ``width`` bits."""
    mask = bv_mask(width)
    if isinstance(expr, BvConst):
        return BvConst(expr.value & mask, width)
    if isinstance(expr, BvVar):
        return BvVar(expr.name, width)
    if isinstance(expr, BvUnary):
        return BvUnary(expr.op, bv_width_retarget(expr.operand, width), width)
    if isinstance(expr, BvBinary):
        return BvBinary(
            expr.op,
            bv_width_retarget(expr.lhs, width),
            bv_width_retarget(expr.rhs, width),
            width,
        )
    raise TypeError(f"unsupported BvExpr: {type(expr).__name__}")


def _eval_const_unary(op: str, val: int, operand_width: int, width: int) -> int:
    mask = bv_mask(width)
    v = val & bv_mask(operand_width)
    if op == "neg":
        return (-v) & mask
    if op == "not":
        return (~v) & mask
    if op == "popcount":
        return _bv_popcount(v, operand_width) & mask
    raise ValueError(f"unsupported unary op: {op}")


def _eval_const_binary(op: str, l: int, r: int, width: int) -> Optional[int]:
    mask = bv_mask(width)
    l &= mask
    r &= mask
    if op == "add":
        return (l + r) & mask
    if op == "sub":
        return (l - r) & mask
    if op == "mul":
        return (l * r) & mask
    if op == "and":
        return (l & r) & mask
    if op == "or":
        return (l | r) & mask
    if op == "xor":
        return (l ^ r) & mask
    if op == "shl":
        return 0 if r >= width else (l << r) & mask
    if op == "lshr":
        return 0 if r >= width else (l >> r) & mask
    if op == "ashr":
        s = bv_to_signed(l, width)
        shift = r if r < width else width - 1
        return (s >> shift) & mask
    if op == "udiv":
        return None if r == 0 else (l // r) & mask
    if op == "urem":
        return None if r == 0 else (l % r) & mask
    if op == "eq":
        return 1 if l == r else 0
    if op == "ne":
        return 1 if l != r else 0
    if op == "ult":
        return 1 if l < r else 0
    if op == "ule":
        return 1 if l <= r else 0
    raise ValueError(f"unsupported binary op: {op}")


def souper_rewrite_node(expr: BvExpr) -> Tuple[BvExpr, Optional[str]]:
    """Apply a single root-level bit-exact Souper rewrite rule if applicable."""
    w = expr.width
    mask = bv_mask(w)

    if isinstance(expr, BvUnary):
        op = expr.op
        inner = expr.operand
        # Constant folding
        if isinstance(inner, BvConst):
            return BvConst(_eval_const_unary(op, inner.value, inner.width, w), w), "const_fold_unary"
        # Double negation / bitwise not
        if op == "neg" and isinstance(inner, BvUnary) and inner.op == "neg":
            return inner.operand, "double_neg"
        if op == "not" and isinstance(inner, BvUnary) and inner.op == "not":
            return inner.operand, "double_not"
        # -(~x) -> x + 1
        if op == "neg" and isinstance(inner, BvUnary) and inner.op == "not":
            return BvBinary("add", inner.operand, BvConst(1, w), w), "neg_not_to_add_one"
        # ~(x - 1) -> -x
        if op == "not" and isinstance(inner, BvBinary) and inner.op == "sub" and _is_const(inner.rhs, 1):
            return BvUnary("neg", inner.lhs, w), "not_sub_one_to_neg"
        # De Morgan: ~(~x | ~y) -> x & y, ~(~x & ~y) -> x | y
        if op == "not" and isinstance(inner, BvBinary):
            if (
                inner.op == "or"
                and isinstance(inner.lhs, BvUnary)
                and inner.lhs.op == "not"
                and isinstance(inner.rhs, BvUnary)
                and inner.rhs.op == "not"
            ):
                return BvBinary("and", inner.lhs.operand, inner.rhs.operand, w), "demorgan_nor_not"
            if (
                inner.op == "and"
                and isinstance(inner.lhs, BvUnary)
                and inner.lhs.op == "not"
                and isinstance(inner.rhs, BvUnary)
                and inner.rhs.op == "not"
            ):
                return BvBinary("or", inner.lhs.operand, inner.rhs.operand, w), "demorgan_nand_not"
        return expr, None

    if not isinstance(expr, BvBinary):
        return expr, None

    op = expr.op
    a = expr.lhs
    b = expr.rhs

    # Constant folding mod 2^W
    if isinstance(a, BvConst) and isinstance(b, BvConst):
        folded = _eval_const_binary(op, a.value, b.value, w)
        if folded is not None:
            return BvConst(folded, w), "const_fold_binary"

    # --- Bitwise AND rules ---
    if op == "and":
        if a == b:
            return a, "and_self"
        if _is_const(a, 0) or _is_const(b, 0):
            return BvConst(0, w), "and_zero"
        if _is_const(a, mask):
            return b, "and_ones"
        if _is_const(b, mask):
            return a, "and_ones"
        if (isinstance(b, BvUnary) and b.op == "not" and b.operand == a) or (
            isinstance(a, BvUnary) and a.op == "not" and a.operand == b
        ):
            return BvConst(0, w), "and_not_self"
        # Absorption: x & (x | y) -> x
        if isinstance(b, BvBinary) and b.op == "or" and (b.lhs == a or b.rhs == a):
            return a, "absorb_and_or"
        if isinstance(a, BvBinary) and a.op == "or" and (a.lhs == b or a.rhs == b):
            return b, "absorb_and_or"
        # Idempotent clear-lowest-set-bit: (x & (x - 1)) & x -> x & (x - 1)
        if isinstance(a, BvBinary) and a.op == "and" and (a.lhs == b or a.rhs == b):
            return a, "and_idempotent_nested"
        if isinstance(b, BvBinary) and b.op == "and" and (b.lhs == a or b.rhs == a):
            return b, "and_idempotent_nested"
        # Mask folding: (x & c1) & c2 -> x & (c1 & c2)
        if isinstance(a, BvBinary) and a.op == "and" and isinstance(a.rhs, BvConst) and isinstance(b, BvConst):
            return BvBinary("and", a.lhs, BvConst(a.rhs.value & b.value, w), w), "and_mask_fold"
        if isinstance(b, BvBinary) and b.op == "and" and isinstance(b.rhs, BvConst) and isinstance(a, BvConst):
            return BvBinary("and", b.lhs, BvConst(b.rhs.value & a.value, w), w), "and_mask_fold"
        # Shift-mask folding: (x << k) & c -> 0 if c only touches bits < k
        if isinstance(a, BvBinary) and a.op == "shl" and isinstance(a.rhs, BvConst) and isinstance(b, BvConst):
            k = a.rhs.value
            if k >= w or ((b.value >> k) == 0):
                return BvConst(0, w), "shl_and_low_zero"
        if isinstance(b, BvBinary) and b.op == "shl" and isinstance(b.rhs, BvConst) and isinstance(a, BvConst):
            k = b.rhs.value
            if k >= w or ((a.value >> k) == 0):
                return BvConst(0, w), "shl_and_low_zero"
        # Shift-mask redundant mask: (x >>u k) & c -> x >>u k when c covers all surviving bits
        if isinstance(a, BvBinary) and a.op == "lshr" and isinstance(a.rhs, BvConst) and isinstance(b, BvConst):
            k = a.rhs.value
            surviving = 0 if k >= w else (mask >> k)
            if (b.value & surviving) == surviving:
                return a, "lshr_and_redundant_mask"
        if isinstance(b, BvBinary) and b.op == "lshr" and isinstance(b.rhs, BvConst) and isinstance(a, BvConst):
            k = b.rhs.value
            surviving = 0 if k >= w else (mask >> k)
            if (a.value & surviving) == surviving:
                return b, "lshr_and_redundant_mask"

    # --- Bitwise OR rules ---
    if op == "or":
        if a == b:
            return a, "or_self"
        if _is_const(a, 0):
            return b, "or_zero"
        if _is_const(b, 0):
            return a, "or_zero"
        if _is_const(a, mask) or _is_const(b, mask):
            return BvConst(mask, w), "or_ones"
        if (isinstance(b, BvUnary) and b.op == "not" and b.operand == a) or (
            isinstance(a, BvUnary) and a.op == "not" and a.operand == b
        ):
            return BvConst(mask, w), "or_not_self"
        # Absorption: x | (x & y) -> x
        if isinstance(b, BvBinary) and b.op == "and" and (b.lhs == a or b.rhs == a):
            return a, "absorb_or_and"
        if isinstance(a, BvBinary) and a.op == "and" and (a.lhs == b or a.rhs == b):
            return b, "absorb_or_and"
        # Mask folding: (x | c1) | c2 -> x | (c1 | c2)
        if isinstance(a, BvBinary) and a.op == "or" and isinstance(a.rhs, BvConst) and isinstance(b, BvConst):
            return BvBinary("or", a.lhs, BvConst(a.rhs.value | b.value, w), w), "or_mask_fold"
        if isinstance(b, BvBinary) and b.op == "or" and isinstance(b.rhs, BvConst) and isinstance(a, BvConst):
            return BvBinary("or", b.lhs, BvConst(b.rhs.value | a.value, w), w), "or_mask_fold"

    # --- Bitwise XOR rules ---
    if op == "xor":
        if a == b:
            return BvConst(0, w), "xor_self"
        if _is_const(a, 0):
            return b, "xor_zero"
        if _is_const(b, 0):
            return a, "xor_zero"
        if _is_const(a, mask):
            return BvUnary("not", b, w), "xor_ones"
        if _is_const(b, mask):
            return BvUnary("not", a, w), "xor_ones"
        if (isinstance(b, BvUnary) and b.op == "not" and b.operand == a) or (
            isinstance(a, BvUnary) and a.op == "not" and a.operand == b
        ):
            return BvConst(mask, w), "xor_not_self"
        # (x | y) ^ (x & y) -> x ^ y
        if (
            isinstance(a, BvBinary)
            and isinstance(b, BvBinary)
            and a.op == "or"
            and b.op == "and"
            and ((a.lhs == b.lhs and a.rhs == b.rhs) or (a.lhs == b.rhs and a.rhs == b.lhs))
        ):
            return BvBinary("xor", a.lhs, a.rhs, w), "or_xor_and_to_xor"
        if (
            isinstance(a, BvBinary)
            and isinstance(b, BvBinary)
            and a.op == "and"
            and b.op == "or"
            and ((a.lhs == b.lhs and a.rhs == b.rhs) or (a.lhs == b.rhs and a.rhs == b.lhs))
        ):
            return BvBinary("xor", a.lhs, a.rhs, w), "or_xor_and_to_xor"
        # Mask folding: (x ^ c1) ^ c2 -> x ^ (c1 ^ c2)
        if isinstance(a, BvBinary) and a.op == "xor" and isinstance(a.rhs, BvConst) and isinstance(b, BvConst):
            return BvBinary("xor", a.lhs, BvConst(a.rhs.value ^ b.value, w), w), "xor_mask_fold"
        if isinstance(b, BvBinary) and b.op == "xor" and isinstance(b.rhs, BvConst) and isinstance(a, BvConst):
            return BvBinary("xor", b.lhs, BvConst(b.rhs.value ^ a.value, w), w), "xor_mask_fold"

    # --- Addition rules ---
    if op == "add":
        if _is_const(a, 0):
            return b, "add_zero"
        if _is_const(b, 0):
            return a, "add_zero"
        # (~x) + 1 -> -x
        if isinstance(a, BvUnary) and a.op == "not" and _is_const(b, 1):
            return BvUnary("neg", a.operand, w), "not_add_one_to_neg"
        if isinstance(b, BvUnary) and b.op == "not" and _is_const(a, 1):
            return BvUnary("neg", b.operand, w), "not_add_one_to_neg"
        # x + (-y) -> x - y
        if isinstance(b, BvUnary) and b.op == "neg":
            return BvBinary("sub", a, b.operand, w), "add_neg_to_sub"
        if isinstance(a, BvUnary) and a.op == "neg":
            return BvBinary("sub", b, a.operand, w), "add_neg_to_sub"
        # (x + ~y) + 1 -> x - y
        if isinstance(a, BvBinary) and a.op == "add" and _is_const(b, 1):
            if isinstance(a.rhs, BvUnary) and a.rhs.op == "not":
                return BvBinary("sub", a.lhs, a.rhs.operand, w), "add_twos_comp_to_sub"
            if isinstance(a.lhs, BvUnary) and a.lhs.op == "not":
                return BvBinary("sub", a.rhs, a.lhs.operand, w), "add_twos_comp_to_sub"
        # x + (~y + 1) -> x - y
        if isinstance(b, BvBinary) and b.op == "add" and _is_const(b.rhs, 1):
            if isinstance(b.lhs, BvUnary) and b.lhs.op == "not":
                return BvBinary("sub", a, b.lhs.operand, w), "add_twos_comp_to_sub"
        # (x & y) + (x | y) -> x + y
        if (
            isinstance(a, BvBinary)
            and isinstance(b, BvBinary)
            and ((a.op == "and" and b.op == "or") or (a.op == "or" and b.op == "and"))
            and ((a.lhs == b.lhs and a.rhs == b.rhs) or (a.lhs == b.rhs and a.rhs == b.lhs))
        ):
            return BvBinary("add", a.lhs, a.rhs, w), "and_add_or_to_add"
        # (x ^ y) + ((x & y) << 1) -> x + y
        for lhs_cand, rhs_cand in ((a, b), (b, a)):
            if (
                isinstance(lhs_cand, BvBinary)
                and lhs_cand.op == "xor"
                and isinstance(rhs_cand, BvBinary)
                and rhs_cand.op == "shl"
                and _is_const(rhs_cand.rhs, 1)
                and isinstance(rhs_cand.lhs, BvBinary)
                and rhs_cand.lhs.op == "and"
                and (
                    (lhs_cand.lhs == rhs_cand.lhs.lhs and lhs_cand.rhs == rhs_cand.lhs.rhs)
                    or (lhs_cand.lhs == rhs_cand.lhs.rhs and lhs_cand.rhs == rhs_cand.lhs.lhs)
                )
            ):
                return BvBinary("add", lhs_cand.lhs, lhs_cand.rhs, w), "xor_add_carry_to_add"

    # --- Subtraction rules ---
    if op == "sub":
        if a == b:
            return BvConst(0, w), "sub_self"
        if _is_const(b, 0):
            return a, "sub_zero"
        if _is_const(a, 0):
            return BvUnary("neg", b, w), "zero_sub"
        # (x | y) - (x ^ y) -> x & y
        if (
            isinstance(a, BvBinary)
            and isinstance(b, BvBinary)
            and a.op == "or"
            and b.op == "xor"
            and ((a.lhs == b.lhs and a.rhs == b.rhs) or (a.lhs == b.rhs and a.rhs == b.lhs))
        ):
            return BvBinary("and", a.lhs, a.rhs, w), "or_sub_xor_to_and"

    # --- Multiplication rules ---
    if op == "mul":
        if _is_const(a, 0) or _is_const(b, 0):
            return BvConst(0, w), "mul_zero"
        if _is_const(a, 1):
            return b, "mul_one"
        if _is_const(b, 1):
            return a, "mul_one"
        if isinstance(b, BvConst) and _is_pow2_int(b.value):
            return BvBinary("shl", a, BvConst(_log2_exact(b.value), w), w), "mul_pow2_to_shl"
        if isinstance(a, BvConst) and _is_pow2_int(a.value):
            return BvBinary("shl", b, BvConst(_log2_exact(a.value), w), w), "mul_pow2_to_shl"

    # --- Shift rules ---
    if op in ("shl", "lshr", "ashr"):
        if _is_const(b, 0):
            return a, "shift_zero"
        if _is_const(a, 0):
            return BvConst(0, w), "zero_shift"
        if op == "shl" and isinstance(b, BvConst) and b.value >= w:
            return BvConst(0, w), "shl_overshift"
        if op == "lshr" and isinstance(b, BvConst) and b.value >= w:
            return BvConst(0, w), "lshr_overshift"
        # (x << k1) << k2 -> x << (k1 + k2)
        if op == "shl" and isinstance(a, BvBinary) and a.op == "shl":
            if isinstance(a.rhs, BvConst) and isinstance(b, BvConst):
                total = a.rhs.value + b.value
                if total >= w:
                    return BvConst(0, w), "shl_shl_fold"
                return BvBinary("shl", a.lhs, BvConst(total, w), w), "shl_shl_fold"
        # (x >>u k1) >>u k2 -> x >>u (k1 + k2)
        if op == "lshr" and isinstance(a, BvBinary) and a.op == "lshr":
            if isinstance(a.rhs, BvConst) and isinstance(b, BvConst):
                total = a.rhs.value + b.value
                if total >= w:
                    return BvConst(0, w), "lshr_lshr_fold"
                return BvBinary("lshr", a.lhs, BvConst(total, w), w), "lshr_lshr_fold"
        # (x << k) >>u k -> x & (mask >> k)
        if op == "lshr" and isinstance(a, BvBinary) and a.op == "shl":
            if isinstance(a.rhs, BvConst) and isinstance(b, BvConst) and a.rhs.value == b.value:
                k = b.value
                if k >= w:
                    return BvConst(0, w), "shl_lshr_to_mask"
                return BvBinary("and", a.lhs, BvConst(mask >> k, w), w), "shl_lshr_to_mask"
        # (x & c) >>u k -> 0 when (c >> k) == 0
        if op == "lshr" and isinstance(a, BvBinary) and a.op == "and" and isinstance(b, BvConst):
            k = b.value
            if isinstance(a.rhs, BvConst) and (k >= w or (a.rhs.value >> k) == 0):
                return BvConst(0, w), "and_mask_lshr_zero"
            if isinstance(a.lhs, BvConst) and (k >= w or (a.lhs.value >> k) == 0):
                return BvConst(0, w), "and_mask_lshr_zero"

    # --- Comparison rules ---
    if op == "eq" and a == b:
        return BvConst(1, w), "eq_self"
    if op == "ne" and a == b:
        return BvConst(0, w), "ne_self"
    if op == "ult" and a == b:
        return BvConst(0, w), "ult_self"
    if op == "ule" and a == b:
        return BvConst(1, w), "ule_self"

    return expr, None


def _souper_step_bottom_up(expr: BvExpr) -> Tuple[BvExpr, Optional[str]]:
    if isinstance(expr, (BvConst, BvVar)):
        return expr, None
    if isinstance(expr, BvUnary):
        new_inner, rule = _souper_step_bottom_up(expr.operand)
        if rule is not None:
            return BvUnary(expr.op, new_inner, expr.width), rule
        return souper_rewrite_node(expr)
    if isinstance(expr, BvBinary):
        new_lhs, rule = _souper_step_bottom_up(expr.lhs)
        if rule is not None:
            return BvBinary(expr.op, new_lhs, expr.rhs, expr.width), rule
        new_rhs, rule = _souper_step_bottom_up(expr.rhs)
        if rule is not None:
            return BvBinary(expr.op, expr.lhs, new_rhs, expr.width), rule
        return souper_rewrite_node(expr)
    return expr, None


def souper_optimize(expr: BvExpr, max_iters: int = 64) -> Tuple[BvExpr, List[str]]:
    """Run Souper bit-exact rewrites to a fixed point (or ``max_iters``)."""
    cur = expr
    applied: List[str] = []
    for _ in range(max_iters):
        nxt, rule = _souper_step_bottom_up(cur)
        if rule is None or nxt == cur:
            break
        applied.append(rule)
        cur = nxt
    return cur, applied


def souper_recognize_idiom(expr: BvExpr) -> Optional[str]:
    """Recognize classic bit-manipulation / popcount / pow2 idioms."""
    if isinstance(expr, BvBinary):
        if (
            expr.op == "and"
            and isinstance(expr.rhs, BvBinary)
            and expr.rhs.op == "sub"
            and expr.rhs.lhs == expr.lhs
            and _is_const(expr.rhs.rhs, 1)
        ):
            return "clear_lowest_set_bit"
        if (
            expr.op == "and"
            and isinstance(expr.rhs, BvUnary)
            and expr.rhs.op == "neg"
            and expr.rhs.operand == expr.lhs
        ):
            return "isolate_lowest_set_bit"
        if (
            expr.op == "xor"
            and isinstance(expr.rhs, BvBinary)
            and expr.rhs.op == "sub"
            and expr.rhs.lhs == expr.lhs
            and _is_const(expr.rhs.rhs, 1)
        ):
            return "mask_trailing_zeros_and_lsb"
        if (
            expr.op == "or"
            and isinstance(expr.rhs, BvBinary)
            and expr.rhs.op == "sub"
            and expr.rhs.lhs == expr.lhs
            and _is_const(expr.rhs.rhs, 1)
        ):
            return "fill_trailing_zeros"
        if expr.op == "eq" and _is_const(expr.rhs, 0):
            if souper_recognize_idiom(expr.lhs) == "clear_lowest_set_bit":
                return "is_pow2_or_zero"
        if expr.op == "eq" and _is_const(expr.lhs, 0):
            if souper_recognize_idiom(expr.rhs) == "clear_lowest_set_bit":
                return "is_pow2_or_zero"
        if expr.op == "and":
            for l, r in ((expr.lhs, expr.rhs), (expr.rhs, expr.lhs)):
                if (
                    isinstance(l, BvBinary)
                    and l.op == "ne"
                    and (_is_const(l.rhs, 0) or _is_const(l.lhs, 0))
                    and souper_recognize_idiom(r) == "is_pow2_or_zero"
                ):
                    return "is_pow2"
    if isinstance(expr, BvUnary) and expr.op == "popcount":
        return "popcount"
    return None


def souper_check_equiv(
    lhs: BvExpr,
    rhs: BvExpr,
    width: int = 4,
) -> Tuple[bool, Optional[Dict[str, int]]]:
    """Exhaustively verify ``lhs == rhs`` modulo ``2^width`` over all inputs."""
    l_w = bv_width_retarget(lhs, width)
    r_w = bv_width_retarget(rhs, width)
    vars_sorted = tuple(sorted(set(bv_free_vars(l_w)) | set(bv_free_vars(r_w))))
    domain = range(1 << width)
    for values in itertools.product(domain, repeat=len(vars_sorted)):
        env = dict(zip(vars_sorted, values))
        if bv_eval(l_w, env) != bv_eval(r_w, env):
            return False, env
    return True, None


# =============================================================================
# 2. NetKAT-style Kleene packet-pipeline optimizer & AF_XDP lowering
# =============================================================================

XDP_ABORTED = 0
XDP_DROP = 1
XDP_PASS = 2
XDP_TX = 3
XDP_REDIRECT = 4

XDP_ACTION_NAMES: Dict[int, str] = {
    XDP_ABORTED: "XDP_ABORTED",
    XDP_DROP: "XDP_DROP",
    XDP_PASS: "XDP_PASS",
    XDP_TX: "XDP_TX",
    XDP_REDIRECT: "XDP_REDIRECT",
}

Packet = Dict[str, int]


@dataclass(frozen=True)
class Drop:
    pass


@dataclass(frozen=True)
class Pass:
    pass


@dataclass(frozen=True)
class Filter:
    field: str
    value: int


@dataclass(frozen=True)
class Modify:
    field: str
    value: int


@dataclass(frozen=True)
class Seq:
    left: "NetKatExpr"
    right: "NetKatExpr"


@dataclass(frozen=True)
class Union:
    left: "NetKatExpr"
    right: "NetKatExpr"


@dataclass(frozen=True)
class XdpAction:
    action: int
    queue_id: int = 0


NetKatExpr = TypingUnion[Drop, Pass, Filter, Modify, Seq, Union, XdpAction]


@dataclass(frozen=True)
class XdpOutcome:
    packet: Tuple[Tuple[str, int], ...]
    action: int
    queue_id: int = 0


def _pkt_to_tuple(pkt: Packet) -> Tuple[Tuple[str, int], ...]:
    return tuple(sorted(pkt.items()))


def _tuple_to_pkt(items: Tuple[Tuple[str, int], ...]) -> Packet:
    return dict(items)


def netkat_eval(expr: NetKatExpr, pkt: Packet) -> Tuple[XdpOutcome, ...]:
    """Evaluate a NetKAT expression on an integer packet header dict."""
    if isinstance(expr, Drop):
        return ()
    if isinstance(expr, Pass):
        return (XdpOutcome(_pkt_to_tuple(pkt), XDP_PASS, 0),)
    if isinstance(expr, Filter):
        if pkt.get(expr.field, 0) == expr.value:
            return (XdpOutcome(_pkt_to_tuple(pkt), XDP_PASS, 0),)
        return ()
    if isinstance(expr, Modify):
        updated = dict(pkt)
        updated[expr.field] = expr.value
        return (XdpOutcome(_pkt_to_tuple(updated), XDP_PASS, 0),)
    if isinstance(expr, XdpAction):
        if expr.action == XDP_DROP:
            return ()
        return (XdpOutcome(_pkt_to_tuple(pkt), expr.action, expr.queue_id),)
    if isinstance(expr, Seq):
        first = netkat_eval(expr.left, pkt)
        seen: Dict[XdpOutcome, None] = {}
        for out in first:
            if out.action != XDP_PASS:
                seen[out] = None
            else:
                for nxt in netkat_eval(expr.right, _tuple_to_pkt(out.packet)):
                    seen[nxt] = None
        return tuple(seen.keys())
    if isinstance(expr, Union):
        seen_u: Dict[XdpOutcome, None] = {}
        for out in netkat_eval(expr.left, pkt):
            seen_u[out] = None
        for out in netkat_eval(expr.right, pkt):
            seen_u[out] = None
        return tuple(seen_u.keys())
    raise TypeError(f"unsupported NetKatExpr: {type(expr).__name__}")


def _flatten_seq(expr: NetKatExpr) -> List[NetKatExpr]:
    if isinstance(expr, Seq):
        return _flatten_seq(expr.left) + _flatten_seq(expr.right)
    return [expr]


def _flatten_union(expr: NetKatExpr) -> List[NetKatExpr]:
    if isinstance(expr, Union):
        return _flatten_union(expr.left) + _flatten_union(expr.right)
    return [expr]


def _rebuild_seq(items: Sequence[NetKatExpr]) -> NetKatExpr:
    if not items:
        return Pass()
    acc = items[0]
    for item in items[1:]:
        acc = Seq(acc, item)
    return acc


def _rebuild_union(items: Sequence[NetKatExpr]) -> NetKatExpr:
    if not items:
        return Drop()
    acc = items[0]
    for item in items[1:]:
        acc = Union(acc, item)
    return acc


def _netkat_key(expr: NetKatExpr) -> Tuple[int, object]:
    if isinstance(expr, Drop):
        return (0, ())
    if isinstance(expr, Pass):
        return (1, ())
    if isinstance(expr, Filter):
        return (2, (expr.field, expr.value))
    if isinstance(expr, Modify):
        return (3, (expr.field, expr.value))
    if isinstance(expr, XdpAction):
        return (4, (expr.action, expr.queue_id))
    if isinstance(expr, Seq):
        return (5, (_netkat_key(expr.left), _netkat_key(expr.right)))
    if isinstance(expr, Union):
        return (6, (_netkat_key(expr.left), _netkat_key(expr.right)))
    return (99, repr(expr))


def _optimize_seq_chain(items: List[NetKatExpr]) -> NetKatExpr:
    # Filter out Pass, short-circuit on Drop or terminal XdpAction.
    cleaned: List[NetKatExpr] = []
    for item in items:
        if isinstance(item, Drop):
            return Drop()
        if isinstance(item, Pass):
            continue
        if isinstance(item, XdpAction):
            if item.action == XDP_DROP:
                return Drop()
            if item.action == XDP_PASS and item.queue_id == 0:
                continue
            cleaned.append(item)
            break  # dead code after terminal XDP action
        cleaned.append(item)

    if not cleaned:
        return Pass()

    # Track sequential filter/modify knowledge per field.
    # For pure sequences of Filter/Modify (up to an optional terminal XdpAction or Union):
    i = 0
    while i < len(cleaned):
        if isinstance(cleaned[i], (Filter, Modify)):
            # Gather maximal contiguous run of Filter/Modify.
            j = i
            while j < len(cleaned) and isinstance(cleaned[j], (Filter, Modify)):
                j += 1
            run = cleaned[i:j]
            required: Dict[str, int] = {}
            written: Dict[str, int] = {}
            for node in run:
                if isinstance(node, Filter):
                    if node.field in written:
                        if written[node.field] != node.value:
                            return Drop()
                        # Redundant filter after matching modify
                    else:
                        if node.field in required and required[node.field] != node.value:
                            return Drop()
                        required[node.field] = node.value
                elif isinstance(node, Modify):
                    if node.field in written:
                        written[node.field] = node.value
                    elif node.field in required and required[node.field] == node.value:
                        # Redundant modify: field already equals value
                        pass
                    else:
                        written[node.field] = node.value

            new_run: List[NetKatExpr] = []
            for f in sorted(required):
                new_run.append(Filter(f, required[f]))
            for f in sorted(written):
                new_run.append(Modify(f, written[f]))
            cleaned[i:j] = new_run
            i += len(new_run)
        else:
            i += 1

    return _rebuild_seq(cleaned)


def _netkat_opt_once(expr: NetKatExpr) -> NetKatExpr:
    if isinstance(expr, (Drop, Pass, Filter, Modify)):
        return expr
    if isinstance(expr, XdpAction):
        if expr.action == XDP_DROP:
            return Drop()
        return expr
    if isinstance(expr, Seq):
        flat = [_netkat_opt_once(p) for p in _flatten_seq(expr)]
        return _optimize_seq_chain(flat)
    if isinstance(expr, Union):
        branches = _flatten_union(expr)
        dedup: Dict[NetKatExpr, None] = {}
        for br in branches:
            opt_br = _netkat_opt_once(br)
            if isinstance(opt_br, Drop):
                continue
            dedup[opt_br] = None
        if not dedup:
            return Drop()
        ordered = sorted(dedup.keys(), key=_netkat_key)
        return _rebuild_union(ordered)
    raise TypeError(f"unsupported NetKatExpr: {type(expr).__name__}")


def netkat_optimize(expr: NetKatExpr, max_iters: int = 32) -> NetKatExpr:
    """Optimize a NetKAT packet pipeline using Kleene algebra laws."""
    cur = expr
    for _ in range(max_iters):
        nxt = _netkat_opt_once(cur)
        if nxt == cur:
            break
        cur = nxt
    return cur


@dataclass(frozen=True)
class XdpRuleEntry:
    match_fields: Tuple[Tuple[str, int], ...]
    modifications: Tuple[Tuple[str, int], ...]
    action: int
    queue_id: int = 0

    def matches(self, pkt: Packet) -> bool:
        for field, val in self.match_fields:
            if pkt.get(field, 0) != val:
                return False
        return True


@dataclass(frozen=True)
class XdpActionTable:
    entries: Tuple[XdpRuleEntry, ...]
    default_action: int = XDP_DROP


def _expand_dnf(expr: NetKatExpr) -> List[NetKatExpr]:
    """Distribute Seq over Union to produce a list of sequential pipeline rules."""
    if isinstance(expr, Drop):
        return []
    if isinstance(expr, Union):
        out: List[NetKatExpr] = []
        for br in _flatten_union(expr):
            out.extend(_expand_dnf(br))
        return out
    if isinstance(expr, Seq):
        left_branches = _expand_dnf(expr.left)
        if not left_branches:
            return []
        right_branches = _expand_dnf(expr.right)
        if not right_branches:
            return []
        out_s: List[NetKatExpr] = []
        for lb in left_branches:
            for rb in right_branches:
                out_s.append(_optimize_seq_chain(_flatten_seq(lb) + _flatten_seq(rb)))
        return [b for b in out_s if not isinstance(b, Drop)]
    return [expr]


def netkat_lower_to_af_xdp(
    expr: NetKatExpr,
    default_action: int = XDP_DROP,
) -> XdpActionTable:
    """Optimize ``expr`` and lower surviving paths to an AF_XDP action table."""
    opt = netkat_optimize(expr)
    dnf = _expand_dnf(opt)
    entries: List[XdpRuleEntry] = []
    seen: set[XdpRuleEntry] = set()

    for path in dnf:
        norm = netkat_optimize(path)
        if isinstance(norm, Drop):
            continue
        items = _flatten_seq(norm)
        matches: Dict[str, int] = {}
        mods: Dict[str, int] = {}
        action = XDP_PASS
        queue_id = 0
        for item in items:
            if isinstance(item, Filter):
                matches[item.field] = item.value
            elif isinstance(item, Modify):
                mods[item.field] = item.value
            elif isinstance(item, XdpAction):
                action = item.action
                queue_id = item.queue_id
                break
        if action == XDP_DROP:
            continue
        entry = XdpRuleEntry(
            match_fields=tuple(sorted(matches.items())),
            modifications=tuple(sorted(mods.items())),
            action=action,
            queue_id=queue_id,
        )
        if entry not in seen:
            seen.add(entry)
            entries.append(entry)

    return XdpActionTable(entries=tuple(entries), default_action=default_action)


def af_xdp_eval_table(table: XdpActionTable, pkt: Packet) -> Tuple[Packet, int, int]:
    """Execute a lowered AF_XDP table deterministically (first match wins)."""
    for entry in table.entries:
        if entry.matches(pkt):
            out = dict(pkt)
            for field, val in entry.modifications:
                out[field] = val
            return out, entry.action, entry.queue_id
    return dict(pkt), table.default_action, 0


# =============================================================================
# 3. Highway-style multi-ISA SIMD dispatch table (pure integer metadata)
# =============================================================================

ARCH_X86_64 = "x86_64"
ARCH_AARCH64 = "aarch64"
ARCH_UNKNOWN = "unknown"

# x86_64 integer capability bitmasks
X86_SSE42 = 1 << 0
X86_AVX2 = 1 << 1
X86_FMA = 1 << 2
X86_AVX512F = 1 << 3
X86_AVX512BW = 1 << 4
X86_AVX512VNNI = 1 << 5

# aarch64 integer capability bitmasks
ARM_NEON = 1 << 0
ARM_DOTPROD = 1 << 1
ARM_CRC = 1 << 2
ARM_SVE2 = 1 << 3


@dataclass(frozen=True)
class IsaCapability:
    arch: str
    flags: int
    cache_line_bytes: int = 64
    page_bytes: int = 4096


@dataclass(frozen=True)
class SimdTarget:
    name: str
    arch: str
    required_flags: int
    lane_bits: int
    vector_bytes: int
    rank: int


@dataclass(frozen=True)
class HighwayDispatchTable:
    arch: str
    targets: Tuple[SimdTarget, ...]


HIGHWAY_X86_64_TABLE = HighwayDispatchTable(
    arch=ARCH_X86_64,
    targets=(
        SimdTarget(
            name="avx512_vnni",
            arch=ARCH_X86_64,
            required_flags=X86_AVX512F | X86_AVX512BW | X86_AVX512VNNI,
            lane_bits=512,
            vector_bytes=64,
            rank=40,
        ),
        SimdTarget(
            name="avx2_fma",
            arch=ARCH_X86_64,
            required_flags=X86_AVX2 | X86_FMA,
            lane_bits=256,
            vector_bytes=32,
            rank=30,
        ),
        SimdTarget(
            name="sse42",
            arch=ARCH_X86_64,
            required_flags=X86_SSE42,
            lane_bits=128,
            vector_bytes=16,
            rank=20,
        ),
        SimdTarget(
            name="scalar",
            arch=ARCH_X86_64,
            required_flags=0,
            lane_bits=64,
            vector_bytes=8,
            rank=10,
        ),
    ),
)

HIGHWAY_AARCH64_TABLE = HighwayDispatchTable(
    arch=ARCH_AARCH64,
    targets=(
        SimdTarget(
            name="sve2",
            arch=ARCH_AARCH64,
            required_flags=ARM_SVE2,
            lane_bits=256,
            vector_bytes=32,
            rank=40,
        ),
        SimdTarget(
            name="neon_dotprod_crc",
            arch=ARCH_AARCH64,
            required_flags=ARM_NEON | ARM_DOTPROD | ARM_CRC,
            lane_bits=128,
            vector_bytes=16,
            rank=30,
        ),
        SimdTarget(
            name="neon",
            arch=ARCH_AARCH64,
            required_flags=ARM_NEON,
            lane_bits=128,
            vector_bytes=16,
            rank=20,
        ),
        SimdTarget(
            name="scalar",
            arch=ARCH_AARCH64,
            required_flags=0,
            lane_bits=64,
            vector_bytes=8,
            rank=10,
        ),
    ),
)

HIGHWAY_SCALAR_TARGET = SimdTarget(
    name="scalar",
    arch=ARCH_UNKNOWN,
    required_flags=0,
    lane_bits=64,
    vector_bytes=8,
    rank=10,
)

HIGHWAY_DEFAULT_TABLES: Dict[str, HighwayDispatchTable] = {
    ARCH_X86_64: HIGHWAY_X86_64_TABLE,
    ARCH_AARCH64: HIGHWAY_AARCH64_TABLE,
}


def normalize_arch(machine: str) -> str:
    m = machine.lower()
    if m in ("x86_64", "amd64", "x64"):
        return ARCH_X86_64
    if m in ("aarch64", "arm64"):
        return ARCH_AARCH64
    return ARCH_UNKNOWN


def highway_dispatch_fallback_chain(
    cap: IsaCapability,
    table: Optional[HighwayDispatchTable] = None,
) -> Tuple[SimdTarget, ...]:
    """Return all supported targets ordered from highest rank to scalar."""
    tbl = table if table is not None else HIGHWAY_DEFAULT_TABLES.get(cap.arch)
    if tbl is None:
        return (HIGHWAY_SCALAR_TARGET,)
    eligible = [
        t
        for t in tbl.targets
        if (cap.flags & t.required_flags) == t.required_flags
    ]
    eligible.sort(key=lambda t: (-t.rank, -t.vector_bytes, t.name))
    if not eligible:
        return (HIGHWAY_SCALAR_TARGET,)
    return tuple(eligible)


def highway_select_target(
    cap: IsaCapability,
    table: Optional[HighwayDispatchTable] = None,
) -> SimdTarget:
    """Deterministically select the highest-ranked supported SIMD target."""
    return highway_dispatch_fallback_chain(cap, table)[0]


def highway_dispatch_index(
    cap: IsaCapability,
    table: Optional[HighwayDispatchTable] = None,
) -> int:
    """Return the index of the selected target in ``table.targets`` (or -1)."""
    tbl = table if table is not None else HIGHWAY_DEFAULT_TABLES.get(cap.arch)
    if tbl is None:
        return -1
    chosen = highway_select_target(cap, tbl)
    for idx, t in enumerate(tbl.targets):
        if t == chosen:
            return idx
    return -1


def _detect_page_bytes() -> int:
    try:
        val = int(os.sysconf("SC_PAGE_SIZE"))
        if val > 0:
            return val
    except (AttributeError, OSError, ValueError):
        pass
    return 4096


def _parse_cpuinfo_flags() -> set[str]:
    try:
        with open("/proc/cpuinfo", "r", encoding="utf-8", errors="ignore") as fh:
            for line in fh:
                lower = line.lower()
                if lower.startswith("flags") or lower.startswith("features"):
                    parts = lower.split(":", 1)
                    if len(parts) == 2:
                        return set(parts[1].split())
    except OSError:
        pass
    return set()


def highway_detect_host_capability() -> IsaCapability:
    """Best-effort pure-stdlib runtime ISA capability probe."""
    arch = normalize_arch(platform.machine())
    tokens = _parse_cpuinfo_flags()
    flags = 0
    if arch == ARCH_X86_64:
        if "sse4_2" in tokens:
            flags |= X86_SSE42
        if "avx2" in tokens:
            flags |= X86_AVX2
        if "fma" in tokens:
            flags |= X86_FMA
        if "avx512f" in tokens:
            flags |= X86_AVX512F
        if "avx512bw" in tokens:
            flags |= X86_AVX512BW
        if "avx512_vnni" in tokens:
            flags |= X86_AVX512VNNI
    elif arch == ARCH_AARCH64:
        if "asimd" in tokens or "neon" in tokens:
            flags |= ARM_NEON
        if "asimddp" in tokens:
            flags |= ARM_DOTPROD
        if "crc32" in tokens:
            flags |= ARM_CRC
        if "sve2" in tokens:
            flags |= ARM_SVE2
    return IsaCapability(
        arch=arch,
        flags=flags,
        cache_line_bytes=64,
        page_bytes=_detect_page_bytes(),
    )
