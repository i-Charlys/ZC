"""Border Lifter: Converts legacy Python text expressions ONCE at the boundary
into self-certifying binary `ZcCapsule` payloads accepted by the Lean 4.36.0
generated validator (`csrc/zcvid_capsule_validator_gen.h`).

Inside the sovereign runtime, dead ASCII text is abolished: only sealed binary
DAGs + algebraic law bitmasks + capability masks travel across boundaries.
"""

from __future__ import annotations

import ast
import struct
from typing import List, Tuple

CAPSULE_MAGIC = 0x5A434350
CAPSULE_VERSION = 1
HDR_BYTES = 64
NODE_BYTES = 16
MAX_NODES = 256
SEAL_OFF = 48

OP_ARG_X = 0
OP_ARG_Y = 1
OP_CONST_I64 = 2
OP_ADD = 3
OP_SUB = 4
OP_MUL = 5
OP_POW_CONST = 6
OP_REPEAT_MUL = 7

LAW_ASSOC = 1 << 0
LAW_COMM = 1 << 1
LAW_DISTRIB = 1 << 2
LAW_PURE = 1 << 3
LAW_POD = 1 << 4
LAW_ABELIAN = 1 << 5

CAP_ARITH = 1 << 0
CAP_FIBER = 1 << 1
CAP_POW_ASSOC = 1 << 2
CAP_DUALMAP_RX = 1 << 3


def fnv1a64_capsule(data: bytes | bytearray) -> int:
    h = 14695981039346656037
    mask = (1 << 64) - 1
    for i, b in enumerate(data):
        if SEAL_OFF <= i < SEAL_OFF + 8:
            b = 0
        h ^= b
        h = (h * 1099511628211) & mask
    return h


def pack_capsule_from_python_expr(
    expr_src: str,
    *,
    mod_prime: int = 0,
    req_caps: int = CAP_ARITH | CAP_FIBER | CAP_DUALMAP_RX,
) -> bytes:
    """Compile a pure Python expression over `(x, y)` into a sealed `ZcCapsule`."""
    tree = ast.parse(expr_src, mode="eval")
    nodes: List[Tuple[int, int, int, int]] = []
    law_mask = LAW_ASSOC | LAW_COMM | LAW_DISTRIB | LAW_PURE | LAW_POD | LAW_ABELIAN
    used_pow = False

    def emit(node: ast.AST) -> int:
        nonlocal used_pow
        if len(nodes) >= MAX_NODES:
            raise ValueError("capsule exceeds MAX_NODES=256")
        if isinstance(node, ast.Name):
            if node.id == "x":
                nodes.append((OP_ARG_X, 0, 0, 0))
                return len(nodes) - 1
            if node.id == "y":
                nodes.append((OP_ARG_Y, 0, 0, 0))
                return len(nodes) - 1
            raise ValueError(f"forbidden free symbol at capsule border: {node.id!r}")
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool) or not isinstance(node.value, int):
                raise ValueError(f"only exact integer constants allowed at border, got {node.value!r}")
            nodes.append((OP_CONST_I64, 0, 0, int(node.value)))
            return len(nodes) - 1
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            z = emit(ast.Constant(value=0))
            a = emit(node.operand)
            nodes.append((OP_SUB, z, a, 0))
            return len(nodes) - 1
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Pow):
                lhs = emit(node.left)
                used_pow = True
                if isinstance(node.right, ast.Constant) and isinstance(node.right.value, int) and not isinstance(node.right.value, bool) and node.right.value >= 0:
                    nodes.append((OP_POW_CONST, lhs, 0, int(node.right.value)))
                    return len(nodes) - 1
                rhs = emit(node.right)
                nodes.append((OP_REPEAT_MUL, lhs, rhs, 0))
                return len(nodes) - 1
            lhs = emit(node.left)
            rhs = emit(node.right)
            if isinstance(node.op, ast.Add):
                nodes.append((OP_ADD, lhs, rhs, 0))
            elif isinstance(node.op, ast.Sub):
                nodes.append((OP_SUB, lhs, rhs, 0))
            elif isinstance(node.op, ast.Mult):
                nodes.append((OP_MUL, lhs, rhs, 0))
            else:
                raise ValueError(f"unsupported operator at capsule border: {type(node.op).__name__}")
            return len(nodes) - 1
        raise ValueError(f"forbidden dynamic AST construct at capsule border: {type(node).__name__}")

    root_idx = emit(tree.body)
    caps = req_caps | (CAP_POW_ASSOC if used_pow else 0)
    hdr = struct.pack(
        "<IHHHHIIIQQQQQ",
        CAPSULE_MAGIC,
        CAPSULE_VERSION,
        len(nodes),
        root_idx,
        0,
        law_mask,
        caps,
        256,
        mod_prime,
        max(64, len(nodes)),
        0,
        0,
        0,
    )
    assert len(hdr) == HDR_BYTES
    body = bytearray()
    for op, lhs, rhs, imm in nodes:
        body.extend(struct.pack("<BBHHHq", op, 0, lhs, rhs, 0, imm))
    raw = bytearray(hdr) + body
    seal = fnv1a64_capsule(raw)
    struct.pack_into("<Q", raw, SEAL_OFF, seal)
    return bytes(raw)
