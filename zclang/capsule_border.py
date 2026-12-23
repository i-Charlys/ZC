"""Border Lifter (v2): Converts legacy Python expressions AND complete functions
(affine loops, Faulhaber poly loops, arithmetic loops, dynamic string repeat,
and Shape SoA object field accesses) ONCE at the boundary into self-certifying
binary `ZcCapsule` v2 payloads accepted by the Lean 4.36.0 generated validator
(`csrc/zcvid_capsule_validator_gen.h`).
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
MAX_DATA_POOL = 4096
SEAL_OFF = 48

OP_ARG_X = 0
OP_ARG_Y = 1
OP_CONST_I64 = 2
OP_ADD = 3
OP_SUB = 4
OP_MUL = 5
OP_POW_CONST = 6
OP_REPEAT_MUL = 7
OP_LOOP_SUM = 8
OP_LOOP_AFFINE = 9
OP_LOOP_POLY_SUM = 10
OP_STR_CONST = 11
OP_STR_REPEAT = 12
OP_OBJ_GET_FIELD = 13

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
CAP_DYN_OBJ = 1 << 4
CAP_LOOP = 1 << 5

_SHAPE_FIELDS = {"x": 0, "y": 1, "z": 2}


def fnv1a64_capsule(data: bytes | bytearray) -> int:
    h = 14695981039346656037
    mask = (1 << 64) - 1
    for i, b in enumerate(data):
        if SEAL_OFF <= i < SEAL_OFF + 8:
            b = 0
        h ^= b
        h = (h * 1099511628211) & mask
    return h


def _finalize_capsule(
    nodes: List[Tuple[int, int, int, int]],
    root_idx: int,
    data_pool: bytes,
    law_mask: int,
    req_caps: int,
    mod_prime: int,
) -> bytes:
    if len(data_pool) > MAX_DATA_POOL:
        raise ValueError("data pool exceeds MAX_DATA_POOL=4096")
    hdr = struct.pack(
        "<IHHHHIIIQQIIQQ",
        CAPSULE_MAGIC,
        CAPSULE_VERSION,
        len(nodes),
        root_idx,
        0,
        law_mask,
        req_caps,
        256,
        mod_prime,
        max(64, len(nodes)),
        len(data_pool),
        0,
        0,
        0,
    )
    assert len(hdr) == HDR_BYTES
    body = bytearray()
    for op, lhs, rhs, imm in nodes:
        body.extend(struct.pack("<BBHHHq", op, 0, lhs, rhs, 0, imm))
    raw = bytearray(hdr) + body + bytearray(data_pool)
    seal = fnv1a64_capsule(raw)
    struct.pack_into("<Q", raw, SEAL_OFF, seal)
    return bytes(raw)


def _pack_affine_ab(a: int, b: int) -> int:
    ua = a & 0xFFFFFFFF
    ub = b & 0xFFFFFFFF
    u64 = ua | (ub << 32)
    return struct.unpack("<q", struct.pack("<Q", u64))[0]


def _is_int_const(n: ast.AST) -> bool:
    return isinstance(n, ast.Constant) and isinstance(n.value, int) and not isinstance(n.value, bool)


def _compile_expr_into(
    tree: ast.AST,
    nodes: List[Tuple[int, int, int, int]],
    data_pool: bytearray,
    param_map: dict[str, int],
    *,
    shape_slot: int = 0,
) -> Tuple[int, int]:
    """Emit AST expression into `nodes`/`data_pool`, returning `(root_idx, extra_caps)`."""
    extra_caps = 0

    def emit(node: ast.AST) -> int:
        nonlocal extra_caps
        if len(nodes) >= MAX_NODES:
            raise ValueError("capsule exceeds MAX_NODES=256")
        if isinstance(node, ast.Name):
            if node.id not in param_map:
                raise ValueError(f"forbidden free symbol at capsule border: {node.id!r}")
            nodes.append((param_map[node.id], 0, 0, 0))
            return len(nodes) - 1
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "obj":
            if node.attr not in _SHAPE_FIELDS:
                raise ValueError(f"unsupported dynamic Shape field: {node.attr!r}")
            extra_caps |= CAP_DYN_OBJ
            nodes.append((OP_OBJ_GET_FIELD, shape_slot, _SHAPE_FIELDS[node.attr], 0))
            return len(nodes) - 1
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                raise ValueError(f"bool constant not allowed: {node.value!r}")
            if isinstance(node.value, int):
                nodes.append((OP_CONST_I64, 0, 0, int(node.value)))
                return len(nodes) - 1
            if isinstance(node.value, str):
                raw_s = node.value.encode("utf-8")
                if len(data_pool) + len(raw_s) > MAX_DATA_POOL:
                    raise ValueError("string constant exceeds capsule data pool")
                off = len(data_pool)
                data_pool.extend(raw_s)
                extra_caps |= CAP_DYN_OBJ
                nodes.append((OP_STR_CONST, off, len(raw_s), 0))
                return len(nodes) - 1
            raise ValueError(f"unsupported constant at border: {node.value!r}")
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            z = emit(ast.Constant(value=0))
            a = emit(node.operand)
            nodes.append((OP_SUB, z, a, 0))
            return len(nodes) - 1
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Mult):
                # Detect string repetition `"zc" * x` or `x * "zc"`
                if isinstance(node.left, ast.Constant) and isinstance(node.left.value, str):
                    s_id = emit(node.left)
                    c_id = emit(node.right)
                    extra_caps |= CAP_DYN_OBJ | CAP_POW_ASSOC
                    nodes.append((OP_STR_REPEAT, s_id, c_id, 0))
                    return len(nodes) - 1
                if isinstance(node.right, ast.Constant) and isinstance(node.right.value, str):
                    s_id = emit(node.right)
                    c_id = emit(node.left)
                    extra_caps |= CAP_DYN_OBJ | CAP_POW_ASSOC
                    nodes.append((OP_STR_REPEAT, s_id, c_id, 0))
                    return len(nodes) - 1
            if isinstance(node.op, ast.Pow):
                lhs = emit(node.left)
                extra_caps |= CAP_POW_ASSOC
                if _is_int_const(node.right) and int(node.right.value) >= 0:  # type: ignore[arg-type]
                    nodes.append((OP_POW_CONST, lhs, 0, int(node.right.value)))  # type: ignore[arg-type]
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

    root = emit(tree)
    return root, extra_caps


def pack_capsule_from_python_expr(
    expr_src: str,
    *,
    mod_prime: int = 0,
    req_caps: int = CAP_ARITH | CAP_FIBER | CAP_DUALMAP_RX,
    shape_slot: int = 0,
) -> bytes:
    """Compile a pure Python expression over `(x, y)` / `obj.{x,y,z}` / strings into a `ZcCapsule` v2."""
    tree = ast.parse(expr_src, mode="eval")
    nodes: List[Tuple[int, int, int, int]] = []
    pool = bytearray()
    root_idx, extra_caps = _compile_expr_into(
        tree.body,
        nodes,
        pool,
        {"x": OP_ARG_X, "y": OP_ARG_Y},
        shape_slot=shape_slot,
    )
    law_mask = LAW_ASSOC | LAW_COMM | LAW_DISTRIB | LAW_PURE | LAW_POD | LAW_ABELIAN
    return _finalize_capsule(nodes, root_idx, bytes(pool), law_mask, req_caps | extra_caps, mod_prime)


def pack_capsule_from_python_fn(
    py_src: str,
    *,
    mod_prime: int = 0,
    shape_slot: int = 0,
) -> bytes:
    """Lift a complete untyped Python function (expr, affine/poly/mul loop, str repeat, Shape SoA)
    into a sealed binary `ZcCapsule` v2."""
    mod = ast.parse(py_src)
    if len(mod.body) != 1 or not isinstance(mod.body[0], ast.FunctionDef):
        raise ValueError("expected exactly 1 top-level function definition")
    fn = mod.body[0]
    params = [a.arg for a in fn.args.args]
    param_map: dict[str, int] = {}
    for p in params:
        if p == "obj":
            continue
        if len(param_map) == 0:
            param_map[p] = OP_ARG_X
        elif len(param_map) == 1:
            param_map[p] = OP_ARG_Y
        else:
            raise ValueError(f"too many scalar parameters at capsule border: {params}")

    law_mask = LAW_ASSOC | LAW_COMM | LAW_DISTRIB | LAW_PURE | LAW_POD | LAW_ABELIAN
    base_caps = CAP_ARITH | CAP_FIBER | CAP_DUALMAP_RX
    nodes: List[Tuple[int, int, int, int]] = []
    pool = bytearray()

    # Case 1: Single return expression (supports arith, strings, `"zc" * x`, `obj.x`)
    if len(fn.body) == 1 and isinstance(fn.body[0], ast.Return) and fn.body[0].value is not None:
        root_idx, extra_caps = _compile_expr_into(
            fn.body[0].value, nodes, pool, param_map, shape_slot=shape_slot
        )
        return _finalize_capsule(nodes, root_idx, bytes(pool), law_mask, base_caps | extra_caps, mod_prime)

    # Case 2: 3-stmt loop `acc = init; for idx in range(cnt): acc = body; return acc`
    if len(fn.body) == 3:
        s0, s1, s2 = fn.body
        if (
            isinstance(s0, ast.Assign) and len(s0.targets) == 1 and isinstance(s0.targets[0], ast.Name)
            and isinstance(s1, ast.For) and isinstance(s1.target, ast.Name) and len(s1.body) == 1
            and isinstance(s1.iter, ast.Call) and isinstance(s1.iter.func, ast.Name)
            and s1.iter.func.id == "range" and len(s1.iter.args) == 1
            and isinstance(s1.body[0], ast.Assign) and len(s1.body[0].targets) == 1
            and isinstance(s1.body[0].targets[0], ast.Name)
            and isinstance(s2, ast.Return) and isinstance(s2.value, ast.Name)
        ):
            acc = s0.targets[0].id
            idx_var = s1.target.id
            if s1.body[0].targets[0].id == acc and s2.value.id == acc:
                rhs = s1.body[0].value
                cnt_node, cnt_caps = _compile_expr_into(s1.iter.args[0], nodes, pool, param_map, shape_slot=shape_slot)

                # 2a) Repeat multiply: `acc = 1; for _ in range(n): acc = acc * x` -> O(log N)
                if (
                    _is_int_const(s0.value) and int(s0.value.value) == 1  # type: ignore[arg-type]
                    and isinstance(rhs, ast.BinOp) and isinstance(rhs.op, ast.Mult)
                    and isinstance(rhs.left, ast.Name) and rhs.left.id == acc
                ):
                    base_node, b_caps = _compile_expr_into(rhs.right, nodes, pool, param_map, shape_slot=shape_slot)
                    nodes.append((OP_REPEAT_MUL, base_node, cnt_node, 0))
                    return _finalize_capsule(
                        nodes, len(nodes) - 1, bytes(pool), law_mask,
                        base_caps | cnt_caps | b_caps | CAP_POW_ASSOC, mod_prime
                    )

                # 2b) Affine loop: `acc = init; for _ in range(n): acc = a * acc + b` -> O(log N)
                if (
                    isinstance(rhs, ast.BinOp) and isinstance(rhs.op, ast.Add)
                    and _is_int_const(rhs.right)
                    and isinstance(rhs.left, ast.BinOp) and isinstance(rhs.left.op, ast.Mult)
                    and ((isinstance(rhs.left.left, ast.Name) and rhs.left.left.id == acc and _is_int_const(rhs.left.right))
                         or (isinstance(rhs.left.right, ast.Name) and rhs.left.right.id == acc and _is_int_const(rhs.left.left)))
                ):
                    a_val = int(rhs.left.right.value) if _is_int_const(rhs.left.right) else int(rhs.left.left.value)  # type: ignore[attr-defined]
                    b_val = int(rhs.right.value)  # type: ignore[arg-type]
                    init_node, i_caps = _compile_expr_into(s0.value, nodes, pool, param_map, shape_slot=shape_slot)
                    nodes.append((OP_LOOP_AFFINE, cnt_node, init_node, _pack_affine_ab(a_val, b_val)))
                    return _finalize_capsule(
                        nodes, len(nodes) - 1, bytes(pool), law_mask,
                        base_caps | cnt_caps | i_caps | CAP_LOOP | CAP_POW_ASSOC, mod_prime
                    )

                # 2c) Constant additive loop: `acc = init; for _ in range(n): acc = acc + step` -> O(1)
                if (
                    _is_int_const(s0.value)
                    and isinstance(rhs, ast.BinOp) and isinstance(rhs.op, ast.Add)
                    and isinstance(rhs.left, ast.Name) and rhs.left.id == acc
                    and not (isinstance(rhs.right, ast.Name) and rhs.right.id == idx_var)
                ):
                    # Try degree-2 Faulhaber: `acc = 0; for i in range(n): acc = acc + i * i`
                    if (
                        int(s0.value.value) == 0  # type: ignore[arg-type]
                        and isinstance(rhs.right, ast.BinOp) and isinstance(rhs.right.op, ast.Mult)
                        and isinstance(rhs.right.left, ast.Name) and rhs.right.left.id == idx_var
                        and isinstance(rhs.right.right, ast.Name) and rhs.right.right.id == idx_var
                    ):
                        nodes.append((OP_CONST_I64, 0, 0, 1))
                        c1 = len(nodes) - 1
                        nodes.append((OP_LOOP_POLY_SUM, cnt_node, c1, 2))
                        return _finalize_capsule(
                            nodes, len(nodes) - 1, bytes(pool), law_mask,
                            base_caps | cnt_caps | CAP_LOOP, mod_prime
                        )
                    step_node, s_caps = _compile_expr_into(rhs.right, nodes, pool, param_map, shape_slot=shape_slot)
                    nodes.append((OP_LOOP_SUM, cnt_node, step_node, int(s0.value.value)))  # type: ignore[arg-type]
                    return _finalize_capsule(
                        nodes, len(nodes) - 1, bytes(pool), law_mask,
                        base_caps | cnt_caps | s_caps | CAP_LOOP, mod_prime
                    )

                # 2d) Linear Faulhaber loop: `acc = 0; for i in range(n): acc = acc + i` -> O(1)
                if (
                    _is_int_const(s0.value) and int(s0.value.value) == 0  # type: ignore[arg-type]
                    and isinstance(rhs, ast.BinOp) and isinstance(rhs.op, ast.Add)
                    and isinstance(rhs.left, ast.Name) and rhs.left.id == acc
                    and isinstance(rhs.right, ast.Name) and rhs.right.id == idx_var
                ):
                    nodes.append((OP_CONST_I64, 0, 0, 1))
                    c1 = len(nodes) - 1
                    nodes.append((OP_LOOP_POLY_SUM, cnt_node, c1, 1))
                    return _finalize_capsule(
                        nodes, len(nodes) - 1, bytes(pool), law_mask,
                        base_caps | cnt_caps | CAP_LOOP, mod_prime
                    )

    raise ValueError("unsupported Python function shape at capsule border (no unbounded while/eval/import allowed)")


def pack_capsule_v3_from_border_python(
    fn_src: str,
    fn_name: Optional[str] = None,
    *,
    mod_prime: int = 0,
) -> bytes:
    """Unified v2->v3 border bridge delegating to `zclang.capsule_v3.pack_capsule_v3_from_python_fn`."""
    from zclang.capsule_v3 import pack_capsule_v3_from_python_fn

    if fn_name is not None:
        tree = ast.parse(fn_src)
        defs = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
        if defs != [fn_name]:
            raise ValueError(f"expected single function {fn_name!r}, found {defs!r}")
    return pack_capsule_v3_from_python_fn(fn_src, mod_prime=mod_prime)
