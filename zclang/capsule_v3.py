"""ZcCapsule v3 (Hierarchical RVSDG) Encoder, E-Graph Cert Bridge & Canonical ZC Lens.

Pure Python 3 stdlib only. Exact integer arithmetic throughout — ZERO floats, ZERO `/`.

Matches `lean4/ZcvidCapsuleV3Gen.lean` / `csrc/zcvid_capsule_v3_gen.h` byte-for-byte:
  - Header: 80 bytes (MAGIC="ZCV3", VERSION=3, FNV-1a 64-bit seal at offset 64)
  - Regions: 16 bytes each (LAMBDA, GAMMA_THEN, GAMMA_ELSE, THETA_BODY)
  - Nodes: 24 bytes each (23 RVSDG ops, 64-bit RegionID memory masks, #[silicon_op] effects)
  - Data pool: <= 16384 bytes (stores ELF `link_section` metadata)
"""

from __future__ import annotations

import ast
import re
import struct
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

from zclang.egraph_opt import (
    IRTerm,
    ir_add,
    ir_and,
    ir_const,
    ir_mul,
    ir_or,
    ir_shl,
    ir_sub,
    ir_var,
    ir_xor,
    optimize_term,
    verify_egraph_cert,
)

# ---------------------------------------------------------------------------
# Canonical Wire Constants (exact match with ZcvidCapsuleV3Gen.lean)
# ---------------------------------------------------------------------------

CAP3_MAGIC = 0x5A435633  # "ZCV3"
CAP3_VERSION = 3
CAP3_HDR_BYTES = 80
CAP3_REGION_BYTES = 16
CAP3_NODE_BYTES = 24
CAP3_MAX_REGIONS = 64
CAP3_MAX_NODES = 1024
CAP3_MAX_DATA_POOL = 16384
CAP3_MAX_PARAMS = 8
CAP3_MAX_MEM_REGIONS = 16
CAP3_SEAL_OFF = 64
CAP3_REGION_SHIFT = 36
CAP3_NO_PARENT = 0xFF
CAP3_NO_AUX_NODE = 0xFFFF

REG_LAMBDA = 0
REG_GAMMA_THEN = 1
REG_GAMMA_ELSE = 2
REG_THETA_BODY = 3

OP_PARAM = 0
OP_CONST_I64 = 1
OP_ADD = 2
OP_SUB = 3
OP_MUL = 4
OP_XOR = 5
OP_SHL = 6
OP_AND = 7
OP_OR = 8
OP_SHR = 9
OP_CMP_LT = 10
OP_CMP_LE = 11
OP_CMP_EQ = 12
OP_CMP_GT = 13
OP_GAMMA = 14
OP_THETA = 15
OP_LOOP_ACC = 16
OP_LOOP_IDX = 17
OP_LOOP_AFFINE_CLOSED = 18
OP_MEM_LOAD = 19
OP_MEM_STORE = 20
OP_SILICON_OP = 21
OP_LAMBDA_CALL = 22

LAW_ASSOC = 1 << 0
LAW_COMM = 1 << 1
LAW_DISTRIB = 1 << 2
LAW_PURE = 1 << 3
LAW_POD = 1 << 4
LAW_ABELIAN = 1 << 5
LAW_MONOID = 1 << 6
LAW_DBSP = 1 << 7
LAW_EXCLUSIVE = 1 << 8

PERM_ARITH = 1 << 0
PERM_FIBER = 1 << 1
PERM_POW_ASSOC = 1 << 2
PERM_DUALMAP_RX = 1 << 3
PERM_LOOP_THETA = 1 << 4
PERM_BRANCH_GAMMA = 1 << 5
PERM_MEM_REGION = 1 << 6
PERM_SILICON_OP = 1 << 7
PERM_EGRAPH_CERT = 1 << 8
PERM_UNBOUNDED_GAS = 1 << 9

EFF_MMIO = 1 << 0
EFF_DMA = 1 << 1
EFF_IRQ = 1 << 2
EFF_PAGETABLE = 1 << 3
EFF_BARRIER = 1 << 4
EFF_ATOMIC = 1 << 5
EFF_OPAQUE_ASM = 1 << 6

FLAG_UNBOUNDED_GAS = 1 << 0
FLAG_EGRAPH_VERIFIED = 1 << 1
FLAG_RUST_MIR_PROVEN = 1 << 2
FLAG_CLANG_AST_RESTRICT = 1 << 3
TAP_ID_SHIFT = 4
TAP_ZC_PY = 0
TAP_CLANG_AST = 1
TAP_RUST_MIR = 2
TAP_EGRAPH = 3

CAP3_ALL_SAFE_PERMS = (
    PERM_ARITH
    | PERM_FIBER
    | PERM_POW_ASSOC
    | PERM_DUALMAP_RX
    | PERM_LOOP_THETA
    | PERM_BRANCH_GAMMA
    | PERM_MEM_REGION
    | PERM_SILICON_OP
    | PERM_EGRAPH_CERT
)

_FNV64_OFFSET = 14695981039346656037
_FNV64_PRIME = 1099511628211
_U64_MASK = (1 << 64) - 1


def fnv1a64_bytes(data: bytes | bytearray, *, zero_range: Optional[Tuple[int, int]] = None) -> int:
    h = _FNV64_OFFSET
    lo, hi = zero_range if zero_range is not None else (-1, -1)
    for i, b in enumerate(data):
        if lo <= i < hi:
            b = 0
        h ^= b
        h = (h * _FNV64_PRIME) & _U64_MASK
    return h


def pack_affine_ab(a: int, b: int) -> int:
    ua = a & 0xFFFFFFFF
    ub = b & 0xFFFFFFFF
    u64 = ua | (ub << 32)
    return struct.unpack("<q", struct.pack("<Q", u64))[0]


def unpack_affine_ab(packed: int) -> Tuple[int, int]:
    u64 = struct.unpack("<Q", struct.pack("<q", packed))[0]
    a32 = struct.unpack("<i", struct.pack("<I", u64 & 0xFFFFFFFF))[0]
    b32 = struct.unpack("<i", struct.pack("<I", (u64 >> 32) & 0xFFFFFFFF))[0]
    return int(a32), int(b32)


def _to_i64(v: int) -> int:
    u = v & _U64_MASK
    return struct.unpack("<q", struct.pack("<Q", u))[0]


# ---------------------------------------------------------------------------
# E-Graph Certification Bridge (calls egraph_opt.py with O(k) offline check)
# ---------------------------------------------------------------------------


def optimize_ir_with_egraph(
    term: IRTerm,
    *,
    bitwidth: int = 64,
    prev_hash: int = 0,
) -> Tuple[IRTerm, int, int]:
    """Optimize `term` via `AEGraph`, verify its FMCAD 2022 certificate linearly,
    and fold the proof trace hash into `prev_hash`.

    Returns `(optimized_term, combined_cert_hash_u64, step_count)`.
    """
    cert = optimize_term(term, bitwidth=bitwidth)
    ok, reason = verify_egraph_cert(cert)
    if not ok:
        raise ValueError(f"egraph certificate verification failed: {reason}")
    parts = [f"v3:{bitwidth}:{cert.source.to_sexpr()}=>{cert.target.to_sexpr()}"]
    for st in cert.steps:
        parts.append(f"{st.rule_id}|{st.lean_theorem}|{st.lhs.to_sexpr()}|{st.rhs.to_sexpr()}|{st.path}")
    raw = "\n".join(parts).encode("utf-8")
    step_hash = fnv1a64_bytes(raw)
    combined = fnv1a64_bytes(struct.pack("<QQ", prev_hash & _U64_MASK, step_hash))
    if combined == 0:
        combined = 1
    return cert.target, combined, len(cert.steps)


def emit_ir_term_into_builder(
    builder: "CapsuleV3Builder",
    region_idx: int,
    term: IRTerm,
    var_refs: Dict[str, "NodeRef"],
) -> "NodeRef":
    if term.op == "const":
        assert term.value is not None
        return builder.add_node(region_idx, OP_CONST_I64, imm=_to_i64(term.value))
    if term.op == "var":
        assert term.name is not None
        if term.name not in var_refs:
            raise ValueError(f"unresolved egraph var ref `{term.name}`")
        return var_refs[term.name]
    if term.op == "neg":
        z = builder.add_node(region_idx, OP_CONST_I64, imm=0)
        a = emit_ir_term_into_builder(builder, region_idx, term.args[0], var_refs)
        return builder.add_node(region_idx, OP_SUB, lhs=z, rhs=a)
    op_map = {
        "add": OP_ADD,
        "sub": OP_SUB,
        "mul": OP_MUL,
        "xor": OP_XOR,
        "shl": OP_SHL,
        "and": OP_AND,
        "or": OP_OR,
    }
    if term.op not in op_map or len(term.args) != 2:
        raise ValueError(f"unsupported IRTerm op `{term.op}` for ZcCapsule v3")
    lhs = emit_ir_term_into_builder(builder, region_idx, term.args[0], var_refs)
    rhs = emit_ir_term_into_builder(builder, region_idx, term.args[1], var_refs)
    return builder.add_node(region_idx, op_map[term.op], lhs=lhs, rhs=rhs)


# ---------------------------------------------------------------------------
# Hierarchical Builder (`NodeRef` indirection -> contiguous flat layout)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class NodeRef:
    region: int
    local_idx: int


@dataclass
class _NodeDraft:
    op: int
    region_id: int
    lhs: int | NodeRef
    rhs: int | NodeRef
    aux: int
    imm: int
    node_flags: int


@dataclass
class _RegionDraft:
    kind: int
    parent_region: int
    mem_rw_mask: int
    mem_ro_mask: int
    rank_witness: int
    nodes: List[_NodeDraft]
    result_node: Optional[NodeRef] = None
    aux_node: Optional[NodeRef] = None


class CapsuleV3Builder:
    """Safe builder for hierarchical `ZcCapsule v3` RVSDG binaries."""

    def __init__(
        self,
        *,
        param_count: int = 0,
        mem_region_count: int = 0,
        law_mask: int = LAW_PURE,
        req_caps: int = PERM_ARITH,
        silicon_effect_mask: int = 0,
        aara_budget_bytes: int = 256,
        mod_prime: int = 0,
        step_budget: int = 1000000,
        tap_id: int = TAP_ZC_PY,
    ) -> None:
        if not (0 <= param_count <= CAP3_MAX_PARAMS):
            raise ValueError(f"param_count {param_count} out of range 0..{CAP3_MAX_PARAMS}")
        if not (0 <= mem_region_count <= CAP3_MAX_MEM_REGIONS):
            raise ValueError(f"mem_region_count {mem_region_count} out of range")
        self.param_count = param_count
        self.mem_region_count = mem_region_count
        self.law_mask = law_mask
        self.req_caps = req_caps
        self.silicon_effect_mask = silicon_effect_mask
        self.aara_budget_bytes = aara_budget_bytes
        self.mod_prime = mod_prime
        self.step_budget = step_budget
        self.flags = (tap_id & 0xF) << TAP_ID_SHIFT
        self.egraph_cert_hash = 0
        self.egraph_steps = 0
        self.data_pool = bytearray()
        self.link_section_off = 0
        self.link_section_len = 0
        self.regions: List[_RegionDraft] = []

    def begin_region(
        self,
        kind: int,
        parent_region: int = CAP3_NO_PARENT,
        *,
        mem_rw_mask: int = 0,
        mem_ro_mask: int = 0,
        rank_witness: int = 0,
    ) -> int:
        ridx = len(self.regions)
        if ridx >= CAP3_MAX_REGIONS:
            raise ValueError(f"exceeds CAP3_MAX_REGIONS={CAP3_MAX_REGIONS}")
        if kind != REG_LAMBDA and not (0 <= parent_region < ridx):
            raise ValueError(f"invalid parent_region {parent_region} for region {ridx}")
        if kind == REG_LAMBDA:
            parent_region = CAP3_NO_PARENT
        self.regions.append(
            _RegionDraft(
                kind=kind,
                parent_region=parent_region,
                mem_rw_mask=mem_rw_mask,
                mem_ro_mask=mem_ro_mask,
                rank_witness=rank_witness,
                nodes=[],
            )
        )
        return ridx

    def add_node(
        self,
        region_idx: int,
        op: int,
        *,
        region_id: int = 0,
        lhs: int | NodeRef = 0,
        rhs: int | NodeRef = 0,
        aux: int = 0,
        imm: int = 0,
        node_flags: int = 0,
    ) -> NodeRef:
        rg = self.regions[region_idx]
        total_nodes = sum(len(r.nodes) for r in self.regions)
        if total_nodes >= CAP3_MAX_NODES:
            raise ValueError(f"exceeds CAP3_MAX_NODES={CAP3_MAX_NODES}")
        local_idx = len(rg.nodes)
        rg.nodes.append(
            _NodeDraft(
                op=op,
                region_id=region_id,
                lhs=lhs,
                rhs=rhs,
                aux=aux,
                imm=_to_i64(imm),
                node_flags=node_flags,
            )
        )
        return NodeRef(region=region_idx, local_idx=local_idx)

    def end_region(
        self,
        region_idx: int,
        result_node: NodeRef,
        *,
        aux_node: Optional[NodeRef] = None,
    ) -> None:
        rg = self.regions[region_idx]
        if result_node.region != region_idx:
            z = self.add_node(region_idx, OP_CONST_I64, imm=0)
            result_node = self.add_node(region_idx, OP_ADD, lhs=result_node, rhs=z)
        if aux_node is not None and aux_node.region != region_idx:
            z = self.add_node(region_idx, OP_CONST_I64, imm=0)
            aux_node = self.add_node(region_idx, OP_ADD, lhs=aux_node, rhs=z)
        rg.result_node = result_node
        rg.aux_node = aux_node

    def set_link_section(self, section_name: str) -> None:
        if not section_name:
            return
        raw = section_name.encode("utf-8")
        if len(self.data_pool) + len(raw) > CAP3_MAX_DATA_POOL:
            raise ValueError("link_section exceeds CAP3_MAX_DATA_POOL")
        self.link_section_off = len(self.data_pool)
        self.link_section_len = len(raw)
        self.data_pool.extend(raw)

    def record_egraph_cert(self, cert_hash: int, step_count: int) -> None:
        if cert_hash == 0:
            cert_hash = 1
        self.egraph_cert_hash = cert_hash & _U64_MASK
        self.egraph_steps += step_count
        self.flags |= FLAG_EGRAPH_VERIFIED
        self.req_caps |= PERM_EGRAPH_CERT

    def record_silicon_effect(self, effect_mask: int) -> None:
        self.req_caps |= PERM_SILICON_OP
        self.silicon_effect_mask |= effect_mask & 0xFFFFFFFF

    def finalize(self, entry_region: int = 0) -> bytes:
        rcount = len(self.regions)
        if rcount == 0:
            raise ValueError("capsule v3 requires at least 1 region")
        starts: List[int] = []
        cursor = 0
        for rg in self.regions:
            if not rg.nodes:
                raise ValueError("every RVSDG region must contain at least 1 node")
            starts.append(cursor)
            cursor += len(rg.nodes)
        ncount = cursor

        def resolve(v: int | NodeRef) -> int:
            if isinstance(v, NodeRef):
                return starts[v.region] + v.local_idx
            return int(v)

        hdr = struct.pack(
            "<IHHHHHHIIIIQQIIQQII",
            CAP3_MAGIC,
            CAP3_VERSION,
            rcount,
            ncount,
            entry_region,
            self.param_count,
            self.mem_region_count,
            self.law_mask & 0xFFFFFFFF,
            self.req_caps & 0xFFFFFFFF,
            self.silicon_effect_mask & 0xFFFFFFFF,
            self.aara_budget_bytes & 0xFFFFFFFF,
            self.mod_prime & _U64_MASK,
            self.step_budget & _U64_MASK,
            len(self.data_pool),
            self.flags & 0xFFFFFFFF,
            self.egraph_cert_hash & _U64_MASK,
            0,
            self.link_section_off,
            self.link_section_len,
        )
        assert len(hdr) == CAP3_HDR_BYTES

        reg_bytes = bytearray()
        node_bytes = bytearray()
        for ridx, rg in enumerate(self.regions):
            res_ref = rg.result_node if rg.result_node is not None else NodeRef(ridx, len(rg.nodes) - 1)
            res_flat = starts[res_ref.region] + res_ref.local_idx
            aux_flat = CAP3_NO_AUX_NODE
            if rg.aux_node is not None:
                aux_flat = starts[rg.aux_node.region] + rg.aux_node.local_idx
            reg_bytes.extend(
                struct.pack(
                    "<BBHHHHHHH",
                    rg.kind,
                    rg.parent_region,
                    starts[ridx],
                    len(rg.nodes),
                    res_flat,
                    aux_flat,
                    rg.mem_rw_mask,
                    rg.mem_ro_mask,
                    rg.rank_witness,
                )
            )
            for nd in rg.nodes:
                node_bytes.extend(
                    struct.pack(
                        "<BBHHHqII",
                        nd.op,
                        nd.region_id,
                        resolve(nd.lhs),
                        resolve(nd.rhs),
                        nd.aux,
                        nd.imm,
                        ridx,
                        nd.node_flags & 0xFFFFFFFF,
                    )
                )

        raw = bytearray(hdr) + reg_bytes + node_bytes + bytearray(self.data_pool)
        seal = fnv1a64_bytes(raw, zero_range=(CAP3_SEAL_OFF, CAP3_SEAL_OFF + 8))
        struct.pack_into("<Q", raw, CAP3_SEAL_OFF, seal)
        return bytes(raw)


# ---------------------------------------------------------------------------
# Wire Decoder (for inspection, testing & bidirectional ZC lens)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DecodedCap3:
    magic: int
    version: int
    region_count: int
    node_count: int
    entry_region: int
    param_count: int
    mem_region_count: int
    law_mask: int
    req_caps: int
    silicon_effect_mask: int
    aara_budget_bytes: int
    mod_prime: int
    step_budget: int
    data_pool_bytes: int
    flags: int
    egraph_cert_hash: int
    witness_hash: int
    link_section: str
    regions: Tuple[Tuple[int, int, int, int, int, int, int, int, int], ...]
    nodes: Tuple[Tuple[int, int, int, int, int, int, int, int], ...]


def decode_capsule_v3(blob: bytes) -> DecodedCap3:
    if len(blob) < CAP3_HDR_BYTES:
        raise ValueError("truncated ZcCapsule v3")
    fields = struct.unpack_from("<IHHHHHHIIIIQQIIQQII", blob, 0)
    (
        magic,
        ver,
        rcnt,
        ncnt,
        entry,
        pcnt,
        mcnt,
        law_mask,
        req_caps,
        eff_mask,
        aara_b,
        mod_p,
        step_b,
        pool_b,
        flags,
        eg_hash,
        wit_hash,
        sec_off,
        sec_len,
    ) = fields
    if magic != CAP3_MAGIC or ver != CAP3_VERSION:
        raise ValueError(f"invalid v3 header magic={hex(magic)} version={ver}")
    regs_off = CAP3_HDR_BYTES
    nodes_off = regs_off + rcnt * CAP3_REGION_BYTES
    pool_off = nodes_off + ncnt * CAP3_NODE_BYTES
    if len(blob) != pool_off + pool_b:
        raise ValueError("length mismatch")
    regs = tuple(
        struct.unpack_from("<BBHHHHHHH", blob, regs_off + r * CAP3_REGION_BYTES)
        for r in range(rcnt)
    )
    nodes = tuple(
        struct.unpack_from("<BBHHHqII", blob, nodes_off + i * CAP3_NODE_BYTES)
        for i in range(ncnt)
    )
    link_sec = ""
    if sec_len > 0:
        link_sec = blob[pool_off + sec_off : pool_off + sec_off + sec_len].decode("utf-8")
    return DecodedCap3(
        magic=magic,
        version=ver,
        region_count=rcnt,
        node_count=ncnt,
        entry_region=entry,
        param_count=pcnt,
        mem_region_count=mcnt,
        law_mask=law_mask,
        req_caps=req_caps,
        silicon_effect_mask=eff_mask,
        aara_budget_bytes=aara_b,
        mod_prime=mod_p,
        step_budget=step_b,
        data_pool_bytes=pool_b,
        flags=flags,
        egraph_cert_hash=eg_hash,
        witness_hash=wit_hash,
        link_section=link_sec,
        regions=regs,
        nodes=nodes,
    )


# ---------------------------------------------------------------------------
# Python AST -> ZcCapsule v3 Border Lifter (if/else -> gamma, for -> theta/affine)
# ---------------------------------------------------------------------------


def _is_int_const(node: ast.AST) -> bool:
    return isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool)


def _match_affine_step(stmt: ast.stmt, acc_name: str) -> Optional[Tuple[int, int]]:
    """Match `acc = a * acc + b` or `acc = acc * a + b` with integer constants `a, b`."""
    if not (isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name)):
        return None
    if stmt.targets[0].id != acc_name:
        return None
    rhs = stmt.value
    if not (isinstance(rhs, ast.BinOp) and isinstance(rhs.op, ast.Add) and _is_int_const(rhs.right)):
        return None
    b_val = int(rhs.right.value)  # type: ignore[attr-defined]
    mul = rhs.left
    if not (isinstance(mul, ast.BinOp) and isinstance(mul.op, ast.Mult)):
        return None
    if isinstance(mul.left, ast.Name) and mul.left.id == acc_name and _is_int_const(mul.right):
        return int(mul.right.value), b_val  # type: ignore[attr-defined]
    if isinstance(mul.right, ast.Name) and mul.right.id == acc_name and _is_int_const(mul.left):
        return int(mul.left.value), b_val  # type: ignore[attr-defined]
    return None


def _py_expr_to_ir(node: ast.AST, allowed_vars: set[str]) -> Optional[IRTerm]:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return ir_const(int(node.value))
    if isinstance(node, ast.Name) and node.id in allowed_vars:
        return ir_var(node.id)
    if isinstance(node, ast.BinOp):
        l = _py_expr_to_ir(node.left, allowed_vars)
        r = _py_expr_to_ir(node.right, allowed_vars)
        if l is None or r is None:
            return None
        if isinstance(node.op, ast.Add):
            return ir_add(l, r)
        if isinstance(node.op, ast.Sub):
            return ir_sub(l, r)
        if isinstance(node.op, ast.Mult):
            return ir_mul(l, r)
        if isinstance(node.op, ast.BitXor):
            return ir_xor(l, r)
        if isinstance(node.op, ast.LShift):
            return ir_shl(l, r)
        if isinstance(node.op, ast.BitAnd):
            return ir_and(l, r)
        if isinstance(node.op, ast.BitOr):
            return ir_or(l, r)
    return None


def pack_capsule_v3_from_python_fn(
    py_src: str,
    *,
    mem_params: Optional[Dict[str, Tuple[int, bool]]] = None,
    mod_prime: int = 0,
    step_budget: int = 1000000000,
    link_section: str = "",
) -> bytes:
    """Lift a structured Python function into a sealed binary `ZcCapsule v3`."""
    tree = ast.parse(py_src)
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        raise ValueError("expected exactly 1 top-level Python function")
    fn = tree.body[0]
    mem_map = mem_params or {}

    scalar_params: Dict[str, int] = {}
    rw_mask = 0
    ro_mask = 0
    for arg in fn.args.args:
        if arg.arg in mem_map:
            rid, writable = mem_map[arg.arg]
            if writable:
                rw_mask |= 1 << rid
            else:
                ro_mask |= 1 << rid
        else:
            scalar_params[arg.arg] = len(scalar_params)

    law_mask = LAW_PURE | LAW_ASSOC | LAW_COMM | LAW_DISTRIB | LAW_MONOID
    if rw_mask and ro_mask:
        law_mask |= LAW_EXCLUSIVE
    req_caps = PERM_ARITH | PERM_FIBER | (PERM_MEM_REGION if mem_map else 0)

    b = CapsuleV3Builder(
        param_count=len(scalar_params),
        mem_region_count=(max((rid for rid, _ in mem_map.values()), default=-1) + 1) if mem_map else 0,
        law_mask=law_mask,
        req_caps=req_caps,
        mod_prime=mod_prime,
        step_budget=step_budget,
        tap_id=TAP_ZC_PY,
    )
    if link_section:
        b.set_link_section(link_section)

    root = b.begin_region(REG_LAMBDA, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
    env: Dict[str, NodeRef] = {}
    for pname, pidx in scalar_params.items():
        env[pname] = b.add_node(root, OP_PARAM, lhs=pidx)

    def emit_expr(reg: int, expr: ast.AST, cur_env: Dict[str, NodeRef]) -> NodeRef:
        if mod_prime == 0:
            ir = _py_expr_to_ir(expr, set(cur_env.keys()))
            if ir is not None and not isinstance(expr, (ast.Name, ast.Constant)):
                opt, chash, steps = optimize_ir_with_egraph(ir, bitwidth=64, prev_hash=b.egraph_cert_hash)
                if steps > 0:
                    b.record_egraph_cert(chash, steps)
                return emit_ir_term_into_builder(b, reg, opt, cur_env)
        if isinstance(expr, ast.Constant) and isinstance(expr.value, int) and not isinstance(expr.value, bool):
            return b.add_node(reg, OP_CONST_I64, imm=int(expr.value))
        if isinstance(expr, ast.Name):
            if expr.id not in cur_env:
                raise ValueError(f"unknown variable `{expr.id}` in Python capsule v3")
            return cur_env[expr.id]
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
            z = b.add_node(reg, OP_CONST_I64, imm=0)
            a = emit_expr(reg, expr.operand, cur_env)
            return b.add_node(reg, OP_SUB, lhs=z, rhs=a)
        if isinstance(expr, ast.Subscript) and isinstance(expr.value, ast.Name) and expr.value.id in mem_map:
            rid, _w = mem_map[expr.value.id]
            idx_ref = emit_expr(reg, expr.slice, cur_env)
            return b.add_node(reg, OP_MEM_LOAD, region_id=rid, lhs=idx_ref)
        if isinstance(expr, ast.BinOp):
            l = emit_expr(reg, expr.left, cur_env)
            r = emit_expr(reg, expr.right, cur_env)
            bop = {
                ast.Add: OP_ADD,
                ast.Sub: OP_SUB,
                ast.Mult: OP_MUL,
                ast.BitXor: OP_XOR,
                ast.LShift: OP_SHL,
                ast.BitAnd: OP_AND,
                ast.BitOr: OP_OR,
                ast.RShift: OP_SHR,
            }.get(type(expr.op))
            if bop is None:
                raise ValueError(f"unsupported Python binop `{type(expr.op).__name__}`")
            return b.add_node(reg, bop, lhs=l, rhs=r)
        if isinstance(expr, ast.Compare) and len(expr.ops) == 1 and len(expr.comparators) == 1:
            l = emit_expr(reg, expr.left, cur_env)
            r = emit_expr(reg, expr.comparators[0], cur_env)
            cop = {
                ast.Lt: OP_CMP_LT,
                ast.LtE: OP_CMP_LE,
                ast.Eq: OP_CMP_EQ,
                ast.Gt: OP_CMP_GT,
            }.get(type(expr.ops[0]))
            if cop is None:
                raise ValueError(f"unsupported Python comparison `{type(expr.ops[0]).__name__}`")
            return b.add_node(reg, cop, lhs=l, rhs=r)
        raise ValueError(f"unsupported Python expr `{type(expr).__name__}`")

    def emit_stmts(reg: int, stmts: Sequence[ast.stmt], cur_env: Dict[str, NodeRef]) -> Optional[NodeRef]:
        ret_ref: Optional[NodeRef] = None
        for st in stmts:
            if isinstance(st, ast.Assign) and len(st.targets) == 1:
                tgt = st.targets[0]
                if isinstance(tgt, ast.Name):
                    cur_env[tgt.id] = emit_expr(reg, st.value, cur_env)
                elif isinstance(tgt, ast.Subscript) and isinstance(tgt.value, ast.Name) and tgt.value.id in mem_map:
                    rid, writable = mem_map[tgt.value.id]
                    if not writable:
                        raise ValueError(f"write to read-only memory region `{tgt.value.id}`")
                    idx_ref = emit_expr(reg, tgt.slice, cur_env)
                    val_ref = emit_expr(reg, st.value, cur_env)
                    ret_ref = b.add_node(reg, OP_MEM_STORE, region_id=rid, lhs=idx_ref, rhs=val_ref)
                else:
                    raise ValueError("unsupported assignment target")
            elif isinstance(st, ast.If):
                pred = emit_expr(reg, st.test, cur_env)
                b.req_caps |= PERM_BRANCH_GAMMA
                then_reg = b.begin_region(REG_GAMMA_THEN, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
                then_env = dict(cur_env)
                then_ret = emit_stmts(then_reg, st.body, then_env)
                if then_ret is None:
                    then_ret = b.add_node(then_reg, OP_CONST_I64, imm=0)
                b.end_region(then_reg, then_ret)

                else_reg = b.begin_region(REG_GAMMA_ELSE, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
                else_env = dict(cur_env)
                else_ret = emit_stmts(else_reg, st.orelse, else_env) if st.orelse else None
                if else_ret is None:
                    else_ret = b.add_node(else_reg, OP_CONST_I64, imm=0)
                b.end_region(else_reg, else_ret)

                gamma_ref = b.add_node(reg, OP_GAMMA, lhs=pred, rhs=then_reg, aux=else_reg)
                ret_ref = gamma_ref
                # If a local var (e.g. `acc`) was assigned in either branch, bind its gamma output
                for k in list(cur_env.keys()):
                    if then_env.get(k) != cur_env[k] or else_env.get(k) != cur_env[k]:
                        cur_env[k] = gamma_ref
            elif isinstance(st, ast.For) and isinstance(st.target, ast.Name):
                if not (
                    isinstance(st.iter, ast.Call)
                    and isinstance(st.iter.func, ast.Name)
                    and st.iter.func.id == "range"
                    and len(st.iter.args) == 1
                ):
                    raise ValueError("only bounded `for _ in range(n)` supported")
                cnt_ref = emit_expr(reg, st.iter.args[0], cur_env)
                b.req_caps |= PERM_LOOP_THETA
                if len(st.body) == 1:
                    matched_acc: Optional[Tuple[str, int, int]] = None
                    for cand in cur_env:
                        aff = _match_affine_step(st.body[0], cand)
                        if aff is not None:
                            matched_acc = (cand, aff[0], aff[1])
                            break
                    if matched_acc is not None:
                        acc_name, a_val, b_val = matched_acc
                        b.req_caps |= PERM_POW_ASSOC
                        b.law_mask |= LAW_ASSOC
                        cur_env[acc_name] = b.add_node(
                            reg,
                            OP_LOOP_AFFINE_CLOSED,
                            lhs=cnt_ref,
                            rhs=cur_env[acc_name],
                            imm=pack_affine_ab(a_val, b_val),
                        )
                        continue
                # General bounded theta body updating first matching assigned var
                target_var = None
                if len(st.body) == 1 and isinstance(st.body[0], ast.Assign) and len(st.body[0].targets) == 1:
                    if isinstance(st.body[0].targets[0], ast.Name) and st.body[0].targets[0].id in cur_env:
                        target_var = st.body[0].targets[0].id
                if target_var is None:
                    raise ValueError("unsupported general loop body shape")
                body_reg = b.begin_region(
                    REG_THETA_BODY, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask, rank_witness=1
                )
                body_env = dict(cur_env)
                body_env[target_var] = b.add_node(body_reg, OP_LOOP_ACC)
                body_env[st.target.id] = b.add_node(body_reg, OP_LOOP_IDX)
                new_acc = emit_expr(body_reg, st.body[0].value, body_env)  # type: ignore[attr-defined]
                b.end_region(body_reg, new_acc)
                cur_env[target_var] = b.add_node(reg, OP_THETA, lhs=cur_env[target_var], rhs=cnt_ref, aux=body_reg)
            elif isinstance(st, ast.Return):
                if st.value is None:
                    ret_ref = b.add_node(reg, OP_CONST_I64, imm=0)
                else:
                    ret_ref = emit_expr(reg, st.value, cur_env)
            else:
                raise ValueError(f"unsupported Python statement `{type(st).__name__}`")
        return ret_ref

    final_ref = emit_stmts(root, fn.body, env)
    if final_ref is None:
        final_ref = b.add_node(root, OP_CONST_I64, imm=0)
    b.end_region(root, final_ref)
    return b.finalize(entry_region=root)


# ---------------------------------------------------------------------------
# Bidirectional Syntax Lens (Inversion 4): Binary ZcCapsule v3 -> Canonical .zc
# ---------------------------------------------------------------------------


def render_capsule_v3_as_zc(blob: bytes, *, fn_name: str = "capsule_entry") -> str:
    """Project a sealed binary `ZcCapsule v3` back into canonical ZC source (`--strict-syntax` & `fmt --check`)."""
    dec = decode_capsule_v3(blob)
    lines: List[str] = []

    helper_lambdas = [
        ridx for ridx, rg in enumerate(dec.regions)
        if rg[0] == REG_LAMBDA and ridx != dec.entry_region
    ]

    def emit_region(
        reg_idx: int,
        indent: str,
        acc_expr: str = "0i64",
        idx_expr: str = "0i64",
        *,
        is_helper: bool = False,
    ) -> str:
        rg = dec.regions[reg_idx]
        start = rg[2]
        cnt = rg[3]
        res_node = rg[4]
        def _has_param1(r_idx: int) -> bool:
            rg = dec.regions[r_idx]
            for j in range(rg[2], rg[2] + rg[3]):
                if dec.nodes[j][0] == OP_PARAM and dec.nodes[j][2] == 1:
                    return True
            return False

        for i in range(start, start + cnt):
            op, rid, lhs, rhs, aux, imm, _own, nflags = dec.nodes[i]
            v = f"v{i}"
            if op == OP_PARAM:
                lines.append(f"{indent}{v}: i64 := p{lhs}")
            elif op == OP_CONST_I64:
                lines.append(f"{indent}{v}: i64 := {imm}i64")
            elif op == OP_LOOP_ACC:
                lines.append(f"{indent}{v}: i64 := {acc_expr}")
            elif op == OP_LOOP_IDX:
                lines.append(f"{indent}{v}: i64 := {idx_expr}")
            elif op == OP_ADD:
                lines.append(f"{indent}{v}: i64 := v{lhs} + v{rhs}")
            elif op == OP_SUB:
                lines.append(f"{indent}{v}: i64 := v{lhs} - v{rhs}")
            elif op == OP_MUL:
                lines.append(f"{indent}{v}: i64 := v{lhs} * v{rhs}")
            elif op == OP_XOR:
                lines.append(f"{indent}{v}: i64 := v{lhs} ^ v{rhs}")
            elif op == OP_SHL:
                lines.append(f"{indent}{v}: i64 := v{lhs} << (v{rhs} & 63i64)")
            elif op == OP_AND:
                lines.append(f"{indent}{v}: i64 := v{lhs} & v{rhs}")
            elif op == OP_OR:
                lines.append(f"{indent}{v}: i64 := v{lhs} | v{rhs}")
            elif op == OP_SHR:
                lines.append(f"{indent}{v}: i64 := v{lhs} >> (v{rhs} & 63i64)")
            elif op == OP_CMP_LT:
                lines.append(f"{indent}{v}: i64 := 0i64")
                lines.append(f"{indent}if v{lhs} < v{rhs} {{")
                lines.append(f"{indent}    {v} = 1i64")
                lines.append(f"{indent}}}")
            elif op == OP_CMP_LE:
                lines.append(f"{indent}{v}: i64 := 0i64")
                lines.append(f"{indent}if v{lhs} <= v{rhs} {{")
                lines.append(f"{indent}    {v} = 1i64")
                lines.append(f"{indent}}}")
            elif op == OP_CMP_EQ:
                lines.append(f"{indent}{v}: i64 := 0i64")
                lines.append(f"{indent}if v{lhs} == v{rhs} {{")
                lines.append(f"{indent}    {v} = 1i64")
                lines.append(f"{indent}}}")
            elif op == OP_CMP_GT:
                lines.append(f"{indent}{v}: i64 := 0i64")
                lines.append(f"{indent}if v{lhs} > v{rhs} {{")
                lines.append(f"{indent}    {v} = 1i64")
                lines.append(f"{indent}}}")
            elif op == OP_GAMMA:
                lines.append(f"{indent}{v}: i64 := 0i64")
                lines.append(f"{indent}if v{lhs} != 0i64 {{")
                t_res = emit_region(rhs, indent + "    ", acc_expr, idx_expr, is_helper=is_helper)
                lines.append(f"{indent}    {v} = {t_res}")
                lines.append(f"{indent}}} else {{")
                e_res = emit_region(aux, indent + "    ", acc_expr, idx_expr, is_helper=is_helper)
                lines.append(f"{indent}    {v} = {e_res}")
                lines.append(f"{indent}}}")
            elif op == OP_THETA:
                lines.append(f"{indent}{v}: i64 := v{lhs}")
                lines.append(f"{indent}it_{i}: i64 := 0i64")
                lines.append(f"{indent}while it_{i} < v{rhs} {{")
                b_res = emit_region(aux, indent + "    ", v, f"it_{i}", is_helper=is_helper)
                lines.append(f"{indent}    {v} = {b_res}")
                lines.append(f"{indent}    it_{i} = it_{i} + 1i64")
                lines.append(f"{indent}}}")
            elif op == OP_LOOP_AFFINE_CLOSED:
                a_val, b_val = unpack_affine_ab(imm)
                lines.append(f"{indent}{v}: i64 := v{rhs}")
                lines.append(f"{indent}af_e_{i}: i64 := v{lhs}")
                lines.append(f"{indent}af_m0_{i}: i64 := {a_val}i64")
                lines.append(f"{indent}af_m1_{i}: i64 := {b_val}i64")
                lines.append(f"{indent}af_r0_{i}: i64 := 1i64")
                lines.append(f"{indent}af_r1_{i}: i64 := 0i64")
                lines.append(f"{indent}while af_e_{i} > 0i64 {{")
                lines.append(f"{indent}    if (af_e_{i} & 1i64) != 0i64 {{")
                lines.append(f"{indent}        af_t0_{i}: i64 := af_r0_{i} * af_m0_{i}")
                lines.append(f"{indent}        af_t1_{i}: i64 := af_r0_{i} * af_m1_{i} + af_r1_{i}")
                lines.append(f"{indent}        af_r0_{i} = af_t0_{i}")
                lines.append(f"{indent}        af_r1_{i} = af_t1_{i}")
                lines.append(f"{indent}    }}")
                lines.append(f"{indent}    af_e_{i} = af_e_{i} >> 1i64")
                lines.append(f"{indent}    if af_e_{i} > 0i64 {{")
                lines.append(f"{indent}        af_s0_{i}: i64 := af_m0_{i} * af_m0_{i}")
                lines.append(f"{indent}        af_s1_{i}: i64 := af_m0_{i} * af_m1_{i} + af_m1_{i}")
                lines.append(f"{indent}        af_m0_{i} = af_s0_{i}")
                lines.append(f"{indent}        af_m1_{i} = af_s1_{i}")
                lines.append(f"{indent}    }}")
                lines.append(f"{indent}}}")
                lines.append(f"{indent}{v} = af_r0_{i} * v{rhs} + af_r1_{i}")
            elif op == OP_MEM_LOAD:
                lines.append(f"{indent}{v}: i64 := r{rid}[v{lhs}]")
            elif op == OP_MEM_STORE:
                lines.append(f"{indent}r{rid}[v{lhs}] = v{rhs}")
                lines.append(f"{indent}{v}: i64 := v{rhs}")
            elif op == OP_SILICON_OP:
                if (nflags & 1) != 0:
                    lines.append(f"{indent}{v}: i64 := v{lhs}")
                else:
                    lines.append(f"{indent}{v}: i64 := {imm}i64")
            elif op == OP_LAMBDA_CALL:
                if (nflags & 1) != 0:
                    lines.append(f"{indent}{v}: i64 := _cap3_fn_{aux}(v{lhs}, v{rhs})")
                else:
                    lines.append(f"{indent}{v}: i64 := _cap3_fn_{aux}(v{lhs})")
            else:
                lines.append(f"{indent}{v}: i64 := 0i64")
        return f"v{res_node}"

    for hidx in helper_lambdas:
        hrg = dec.regions[hidx]
        has_p1 = any(
            dec.nodes[j][0] == OP_PARAM and dec.nodes[j][2] == 1
            for j in range(hrg[2], hrg[2] + hrg[3])
        )
        hsig = "p0: i64, p1: i64" if has_p1 else "p0: i64"
        lines.append(f"fn _cap3_fn_{hidx}({hsig}) -> i64 {{")
        hres = emit_region(hidx, "    ", is_helper=True)
        lines.append(f"    return {hres}")
        lines.append("}")
        lines.append("")

    if dec.link_section:
        lines.append(f'#[link_section(section = "{dec.link_section}")]')
    params_sig: List[str] = [f"p{i}: i64" for i in range(dec.param_count)]
    for m in range(dec.mem_region_count):
        params_sig.append(f"r{m}: i64[]")
    lines.append(f"fn {fn_name}({', '.join(params_sig)}) -> i64 {{")
    res_name = emit_region(dec.entry_region, "    ")
    lines.append(f"    return {res_name}")
    lines.append("}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# ZC Source Frontend Chart -> ZcCapsule v3 (4th language on the Pullback Atlas)
# ---------------------------------------------------------------------------


def pack_capsule_v3_from_zc_fn(
    zc_src: str,
    fn_name: str,
    *,
    mod_prime: int = 0,
    step_budget: int = 1000000000,
) -> bytes:
    """Lift a canonical `.zc` function (incl. helpers, slices, `#[link_section]`, `if/else`,
    and bounded `while` loops) directly into a sealed binary `ZcCapsule v3`."""
    from zclang.parser import parse_source

    prog = parse_source(zc_src, "<capsule.zc>")
    return pack_capsule_v3_from_ast_program(prog, fn_name, mod_prime=mod_prime, step_budget=step_budget)


def pack_capsule_v3_from_ast_program(
    prog: object,
    fn_name: str,
    *,
    mod_prime: int = 0,
    step_budget: int = 1000000000,
) -> bytes:
    """Lift a function directly from an already-parsed ZC AST `Program` (zero re-parse)."""
    from zclang.ast import (
        AssignStmt,
        BinExpr,
        Block,
        CallExpr,
        ExprStmt,
        FnDef,
        IdentExpr,
        IfExpr,
        IndexExpr,
        LetStmt,
        LitExpr,
        ReturnStmt,
        SliceType,
        UnaryExpr,
        WhileStmt,
    )

    fn_defs: Dict[str, FnDef] = {}
    for item in getattr(prog, "items"):
        if isinstance(item, FnDef):
            fn_defs[item.name] = item
    if fn_name not in fn_defs:
        raise ValueError(f"ZC function `{fn_name}` not found")
    target_fn = fn_defs[fn_name]

    def _collect_writes(node: object, writes: set[str]) -> None:
        if isinstance(node, AssignStmt) and isinstance(node.target, IndexExpr):
            if isinstance(node.target.target, IdentExpr):
                writes.add(node.target.target.name)
        if hasattr(node, "stmts"):
            for s in getattr(node, "stmts"):
                _collect_writes(s, writes)
        if hasattr(node, "body"):
            _collect_writes(getattr(node, "body"), writes)
        if isinstance(node, IfExpr):
            _collect_writes(node.then_block, writes)
            if node.else_branch is not None:
                _collect_writes(node.else_branch, writes)
        if isinstance(node, ExprStmt):
            _collect_writes(node.expr, writes)

    def _collect_callees(node: object, out_order: List[str], seen: set[str]) -> None:
        if isinstance(node, CallExpr) and isinstance(node.callee, IdentExpr):
            cn = node.callee.name
            if cn in fn_defs and cn != fn_name and cn not in seen:
                seen.add(cn)
                _collect_callees(fn_defs[cn].body, out_order, seen)
                out_order.append(cn)
            for a in node.args:
                _collect_callees(a, out_order, seen)
            return
        if isinstance(node, Block):
            for s in node.stmts:
                _collect_callees(s, out_order, seen)
            if node.tail_expr is not None:
                _collect_callees(node.tail_expr, out_order, seen)
        elif isinstance(node, LetStmt) and node.init is not None:
            _collect_callees(node.init, out_order, seen)
        elif isinstance(node, AssignStmt):
            _collect_callees(node.target, out_order, seen)
            _collect_callees(node.value, out_order, seen)
        elif isinstance(node, ReturnStmt) and node.value is not None:
            _collect_callees(node.value, out_order, seen)
        elif isinstance(node, ExprStmt):
            _collect_callees(node.expr, out_order, seen)
        elif isinstance(node, IfExpr):
            _collect_callees(node.cond, out_order, seen)
            _collect_callees(node.then_block, out_order, seen)
            if node.else_branch is not None:
                _collect_callees(node.else_branch, out_order, seen)
        elif isinstance(node, WhileStmt):
            _collect_callees(node.cond, out_order, seen)
            _collect_callees(node.body, out_order, seen)
        elif isinstance(node, BinExpr):
            _collect_callees(node.left, out_order, seen)
            _collect_callees(node.right, out_order, seen)
        elif isinstance(node, UnaryExpr):
            _collect_callees(node.operand, out_order, seen)
        elif isinstance(node, IndexExpr):
            _collect_callees(node.target, out_order, seen)
            _collect_callees(node.index, out_order, seen)

    def _zc_expr_to_ir(expr: object, allowed: set[str]) -> Optional[IRTerm]:
        if isinstance(expr, LitExpr) and expr.kind == "int" and isinstance(expr.value, int):
            return ir_const(expr.value)
        if isinstance(expr, IdentExpr) and expr.name in allowed:
            return ir_var(expr.name)
        if isinstance(expr, BinExpr):
            l = _zc_expr_to_ir(expr.left, allowed)
            r = _zc_expr_to_ir(expr.right, allowed)
            if l is None or r is None:
                return None
            mp = {
                "+": ir_add,
                "-": ir_sub,
                "*": ir_mul,
                "^": ir_xor,
                "<<": ir_shl,
                "&": ir_and,
                "|": ir_or,
            }
            if expr.op in mp:
                return mp[expr.op](l, r)
        return None

    def _zc_match_affine(stmt: object, acc_name: str) -> Optional[Tuple[int, int]]:
        if not (isinstance(stmt, AssignStmt) and isinstance(stmt.target, IdentExpr)):
            return None
        if stmt.target.name != acc_name or not isinstance(stmt.value, BinExpr):
            return None
        rhs = stmt.value
        if rhs.op != "+" or not (isinstance(rhs.right, LitExpr) and rhs.right.kind == "int"):
            return None
        b_val = int(rhs.right.value)  # type: ignore[arg-type]
        if not (isinstance(rhs.left, BinExpr) and rhs.left.op == "*"):
            return None
        ml, mr = rhs.left.left, rhs.left.right
        if isinstance(ml, IdentExpr) and ml.name == acc_name and isinstance(mr, LitExpr) and mr.kind == "int":
            return int(mr.value), b_val  # type: ignore[arg-type]
        if isinstance(mr, IdentExpr) and mr.name == acc_name and isinstance(ml, LitExpr) and ml.kind == "int":
            return int(ml.value), b_val  # type: ignore[arg-type]
        return None

    link_section = ""
    for at in target_fn.attrs:
        if at.name == "link_section" and at.args:
            val = at.args[0].value
            if isinstance(val, str):
                link_section = val

    written_slices: set[str] = set()
    _collect_writes(target_fn.body, written_slices)
    helper_order: List[str] = []
    _collect_callees(target_fn.body, helper_order, set())

    scalar_params: Dict[str, int] = {}
    mem_map: Dict[str, Tuple[int, bool]] = {}
    rw_mask = 0
    ro_mask = 0
    ptr_count = 0
    for p in target_fn.params:
        if isinstance(p.type_expr, SliceType):
            rid = ptr_count
            ptr_count += 1
            writable = p.name in written_slices
            mem_map[p.name] = (rid, writable)
            if writable:
                rw_mask |= 1 << rid
            else:
                ro_mask |= 1 << rid
        else:
            scalar_params[p.name] = len(scalar_params)

    law_mask = LAW_PURE | LAW_ASSOC | LAW_COMM | LAW_DISTRIB | LAW_MONOID
    if rw_mask and ro_mask:
        law_mask |= LAW_EXCLUSIVE
    req_caps = PERM_ARITH | PERM_FIBER | (PERM_MEM_REGION if ptr_count > 0 else 0)

    b = CapsuleV3Builder(
        param_count=len(scalar_params),
        mem_region_count=ptr_count,
        law_mask=law_mask,
        req_caps=req_caps,
        mod_prime=mod_prime,
        step_budget=step_budget,
        tap_id=TAP_ZC_PY,
    )
    if link_section:
        b.set_link_section(link_section)

    compiled_helpers: Dict[str, Tuple[int, int]] = {}

    def emit_expr(reg: int, expr: object, cur_env: Dict[str, NodeRef]) -> NodeRef:
        if mod_prime == 0 and isinstance(expr, BinExpr):
            ir = _zc_expr_to_ir(expr, set(cur_env.keys()))
            if ir is not None:
                opt, chash, steps = optimize_ir_with_egraph(ir, bitwidth=64, prev_hash=b.egraph_cert_hash)
                if steps > 0:
                    b.record_egraph_cert(chash, steps)
                return emit_ir_term_into_builder(b, reg, opt, cur_env)
        if isinstance(expr, IfExpr):
            return emit_if(reg, expr, cur_env)
        if isinstance(expr, LitExpr) and expr.kind == "int" and isinstance(expr.value, int):
            return b.add_node(reg, OP_CONST_I64, imm=expr.value)
        if isinstance(expr, IdentExpr):
            if expr.name not in cur_env:
                raise ValueError(f"unknown ZC identifier `{expr.name}` in capsule v3")
            return cur_env[expr.name]
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            z = b.add_node(reg, OP_CONST_I64, imm=0)
            return b.add_node(reg, OP_SUB, lhs=z, rhs=emit_expr(reg, expr.operand, cur_env))
        if isinstance(expr, IndexExpr) and isinstance(expr.target, IdentExpr) and expr.target.name in mem_map:
            rid, _w = mem_map[expr.target.name]
            return b.add_node(reg, OP_MEM_LOAD, region_id=rid, lhs=emit_expr(reg, expr.index, cur_env))
        if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr):
            cn = expr.callee.name
            if cn in compiled_helpers:
                hreg, harity = compiled_helpers[cn]
                if harity == 1 and len(expr.args) == 1:
                    return b.add_node(reg, OP_LAMBDA_CALL, lhs=emit_expr(reg, expr.args[0], cur_env), aux=hreg)
                if harity == 2 and len(expr.args) == 2:
                    a0 = emit_expr(reg, expr.args[0], cur_env)
                    a1 = emit_expr(reg, expr.args[1], cur_env)
                    return b.add_node(reg, OP_LAMBDA_CALL, lhs=a0, rhs=a1, aux=hreg, node_flags=1)
            raise ValueError(f"unsupported ZC call `{cn}` in capsule v3")
        if isinstance(expr, BinExpr):
            l = emit_expr(reg, expr.left, cur_env)
            r = emit_expr(reg, expr.right, cur_env)
            op_mp = {
                "+": OP_ADD,
                "-": OP_SUB,
                "*": OP_MUL,
                "^": OP_XOR,
                "<<": OP_SHL,
                "&": OP_AND,
                "|": OP_OR,
                ">>": OP_SHR,
                "<": OP_CMP_LT,
                "<=": OP_CMP_LE,
                "==": OP_CMP_EQ,
                ">": OP_CMP_GT,
            }
            if expr.op not in op_mp:
                raise ValueError(f"unsupported ZC binop `{expr.op}`")
            return b.add_node(reg, op_mp[expr.op], lhs=l, rhs=r)
        raise ValueError(f"unsupported ZC expr `{type(expr).__name__}`")

    def emit_if(reg: int, node: IfExpr, cur_env: Dict[str, NodeRef]) -> NodeRef:
        pred = emit_expr(reg, node.cond, cur_env)
        b.req_caps |= PERM_BRANCH_GAMMA
        then_reg = b.begin_region(REG_GAMMA_THEN, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
        then_env = dict(cur_env)
        t_ret = emit_block(then_reg, node.then_block, then_env)
        if t_ret is None:
            t_ret = b.add_node(then_reg, OP_CONST_I64, imm=0)
        b.end_region(then_reg, t_ret)

        else_reg = b.begin_region(REG_GAMMA_ELSE, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
        else_env = dict(cur_env)
        if isinstance(node.else_branch, Block):
            e_ret = emit_block(else_reg, node.else_branch, else_env)
        elif isinstance(node.else_branch, IfExpr):
            e_ret = emit_if(else_reg, node.else_branch, else_env)
        else:
            e_ret = None
        if e_ret is None:
            e_ret = b.add_node(else_reg, OP_CONST_I64, imm=0)
        b.end_region(else_reg, e_ret)
        return b.add_node(reg, OP_GAMMA, lhs=pred, rhs=then_reg, aux=else_reg)

    def emit_block(reg: int, blk: Block, cur_env: Dict[str, NodeRef]) -> Optional[NodeRef]:
        ret_ref: Optional[NodeRef] = None
        for st in blk.stmts:
            if isinstance(st, LetStmt) and hasattr(st.bind, "name"):
                vname = getattr(st.bind, "name")
                cur_env[vname] = emit_expr(reg, st.init, cur_env) if st.init is not None else b.add_node(reg, OP_CONST_I64, imm=0)
            elif isinstance(st, AssignStmt):
                if isinstance(st.target, IdentExpr):
                    cur_env[st.target.name] = emit_expr(reg, st.value, cur_env)
                elif isinstance(st.target, IndexExpr) and isinstance(st.target.target, IdentExpr) and st.target.target.name in mem_map:
                    rid, writable = mem_map[st.target.target.name]
                    if not writable:
                        raise ValueError(f"write to read-only slice `{st.target.target.name}`")
                    ret_ref = b.add_node(
                        reg,
                        OP_MEM_STORE,
                        region_id=rid,
                        lhs=emit_expr(reg, st.target.index, cur_env),
                        rhs=emit_expr(reg, st.value, cur_env),
                    )
                else:
                    raise ValueError("unsupported ZC assign target")
            elif isinstance(st, WhileStmt):
                if not (isinstance(st.cond, BinExpr) and st.cond.op == "<" and isinstance(st.cond.left, IdentExpr)):
                    raise ValueError("ZC capsule while loop requires `i < n`")
                idx_nm = st.cond.left.name
                cnt_ref = emit_expr(reg, st.cond.right, cur_env)
                b.req_caps |= PERM_LOOP_THETA
                body_stmts = [
                    bs for bs in st.body.stmts
                    if not (
                        isinstance(bs, AssignStmt)
                        and isinstance(bs.target, IdentExpr)
                        and bs.target.name == idx_nm
                    )
                ]
                acc_nm: Optional[str] = None
                for bs in body_stmts:
                    if isinstance(bs, AssignStmt) and isinstance(bs.target, IdentExpr) and bs.target.name in cur_env:
                        acc_nm = bs.target.name
                if acc_nm is None:
                    raise ValueError("ZC capsule while loop requires accumulator variable")
                if len(body_stmts) == 1:
                    aff = _zc_match_affine(body_stmts[0], acc_nm)
                    if aff is not None:
                        b.req_caps |= PERM_POW_ASSOC
                        b.law_mask |= LAW_ASSOC
                        cur_env[acc_nm] = b.add_node(
                            reg,
                            OP_LOOP_AFFINE_CLOSED,
                            lhs=cnt_ref,
                            rhs=cur_env[acc_nm],
                            imm=pack_affine_ab(aff[0], aff[1]),
                        )
                        continue
                body_reg = b.begin_region(
                    REG_THETA_BODY, reg, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask, rank_witness=1
                )
                body_env = dict(cur_env)
                body_env[acc_nm] = b.add_node(body_reg, OP_LOOP_ACC)
                body_env[idx_nm] = b.add_node(body_reg, OP_LOOP_IDX)
                for bs in body_stmts:
                    if isinstance(bs, LetStmt) and hasattr(bs.bind, "name"):
                        body_env[getattr(bs.bind, "name")] = emit_expr(body_reg, bs.init, body_env) if bs.init is not None else b.add_node(body_reg, OP_CONST_I64, imm=0)
                    elif isinstance(bs, AssignStmt) and isinstance(bs.target, IdentExpr):
                        body_env[bs.target.name] = emit_expr(body_reg, bs.value, body_env)
                    elif isinstance(bs, AssignStmt) and isinstance(bs.target, IndexExpr) and isinstance(bs.target.target, IdentExpr):
                        rid, _w = mem_map[bs.target.target.name]
                        b.add_node(
                            body_reg,
                            OP_MEM_STORE,
                            region_id=rid,
                            lhs=emit_expr(body_reg, bs.target.index, body_env),
                            rhs=emit_expr(body_reg, bs.value, body_env),
                        )
                b.end_region(body_reg, body_env[acc_nm])
                cur_env[acc_nm] = b.add_node(reg, OP_THETA, lhs=cur_env[acc_nm], rhs=cnt_ref, aux=body_reg)
            elif isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
                ret_ref = emit_if(reg, st.expr, cur_env)
            elif isinstance(st, ReturnStmt):
                ret_ref = emit_expr(reg, st.value, cur_env) if st.value is not None else b.add_node(reg, OP_CONST_I64, imm=0)
            else:
                raise ValueError(f"unsupported ZC stmt `{type(st).__name__}` in capsule v3")
        if blk.tail_expr is not None:
            ret_ref = emit_expr(reg, blk.tail_expr, cur_env)
        return ret_ref

    for hname in helper_order:
        hfn = fn_defs[hname]
        if len(hfn.params) not in (1, 2):
            raise ValueError(f"ZC helper `{hname}` must take 1 or 2 scalar params")
        hreg = b.begin_region(REG_LAMBDA, mem_rw_mask=0, mem_ro_mask=0)
        henv: Dict[str, NodeRef] = {
            hp.name: b.add_node(hreg, OP_PARAM, lhs=hp_idx)
            for hp_idx, hp in enumerate(hfn.params)
        }
        hret = emit_block(hreg, hfn.body, henv)
        if hret is None:
            hret = b.add_node(hreg, OP_CONST_I64, imm=0)
        b.end_region(hreg, hret)
        compiled_helpers[hname] = (hreg, len(hfn.params))

    root = b.begin_region(REG_LAMBDA, mem_rw_mask=rw_mask, mem_ro_mask=ro_mask)
    env: Dict[str, NodeRef] = {pn: b.add_node(root, OP_PARAM, lhs=pidx) for pn, pidx in scalar_params.items()}
    final_ref = emit_block(root, target_fn.body, env)
    if final_ref is None:
        final_ref = b.add_node(root, OP_CONST_I64, imm=0)
    b.end_region(root, final_ref)
    return b.finalize(entry_region=root)


# ---------------------------------------------------------------------------
# Sovereign Codebase Audit Gate (`bin/zc capsule audit`)
# ---------------------------------------------------------------------------


def run_sovereign_codebase_audit(zc_root: object) -> Dict[str, object]:
    """Audit live reachability from `driver.py`, zero-float/Div purity of sovereign modules,
    and repository layout health."""
    from pathlib import Path

    root = Path(str(zc_root))
    zclang_dir = root.joinpath("zclang")
    py_files = sorted(zclang_dir.glob("*.py"))
    mod_names = {p.stem for p in py_files}
    imports: Dict[str, List[str]] = {}
    line_counts: Dict[str, int] = {}
    sovereign_core = ("capsule_v3", "tap_clang_ast", "tap_rust_mir", "silicon_dialect", "egraph_opt", "binary_tap")
    float_div_violations: Dict[str, List[str]] = {}

    for pf in py_files:
        src = pf.read_text(encoding="utf-8", errors="replace")
        mod = pf.stem
        line_counts[mod] = len(src.splitlines())
        tree = ast.parse(src, filename=str(pf))
        imps: set[str] = set()
        viols: List[str] = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for a in node.names:
                    if a.name.startswith("zclang."):
                        imps.add(a.name.split(".")[1])
            elif isinstance(node, ast.ImportFrom):
                if node.module and node.module.startswith("zclang."):
                    imps.add(node.module.split(".")[1])
                elif node.level >= 1 and node.module:
                    imps.add(node.module.split(".")[0])
            elif mod in sovereign_core:
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    viols.append(f"float:{getattr(node, 'lineno', 0)}")
                elif isinstance(node, ast.Div):
                    viols.append(f"div:{getattr(node, 'lineno', 0)}")
        imports[mod] = sorted(m for m in imps if m in mod_names and m != mod)
        if viols:
            float_div_violations[mod] = viols

    seen = {"driver"}
    q = ["driver"]
    while q:
        cur = q.pop(0)
        for nxt in imports.get(cur, []):
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)

    sovereign_orphans = [m for m in sovereign_core if m not in seen]
    core_seeds = [m for m in ("lexer", "parser", "typecheck", "codegen_c11") if m in mod_names]
    core_seen = set(core_seeds)
    cq = list(core_seeds)
    while cq:
        cur = cq.pop(0)
        for nxt in imports.get(cur, []):
            if nxt not in core_seen:
                core_seen.add(nxt)
                cq.append(nxt)
    core_required = {"capsule_v3", "egraph_opt", "silicon_dialect"}
    core_compile_reaches_sovereign = core_required.issubset(core_seen)

    all_mods = sorted(mod_names - {"__init__", "__main__"})
    core_compiler_mods = sorted(m for m in all_mods if m in core_seen)
    cli_wired_mods = sorted(m for m in all_mods if m in seen and m not in core_seen)
    experimental_standalone_mods = sorted(m for m in all_mods if m not in seen)
    unreachable_all = experimental_standalone_mods

    from zclang.silicon_dialect import SOVEREIGN_CSRC_CATALOG

    csrc_headers = sorted(p.name for p in root.joinpath("csrc").glob("*.h"))
    csrc_unregistered = sorted(h for h in csrc_headers if h not in SOVEREIGN_CSRC_CATALOG)
    csrc_stale = sorted(h for h in SOVEREIGN_CSRC_CATALOG if h not in set(csrc_headers))
    codegen_src = zclang_dir.joinpath("codegen_c11.py").read_text(encoding="utf-8", errors="replace")
    sov_stdlib = root.joinpath("stdlib", "std", "sovereign.zc")
    csrc_sovereign_stack_wired = ('"zc_cold_cage.h"' in codegen_src) and sov_stdlib.is_file()
    zc1_path = root.joinpath("compiler_zc", "zc1.zc")
    zc1_src = zc1_path.read_text(encoding="utf-8", errors="replace") if zc1_path.is_file() else ""
    selfhost_zc1_emits_capsule_v3 = (
        ("zc1_sov_blob_" in zc1_src)
        and ("zc_cap3_compile_native" in zc1_src)
        and ('\\"zc_cold_cage.h\\"' in zc1_src or '"zc_cold_cage.h"' in zc1_src)
    )
    selfhost_zc1_full_v3_parity = (
        selfhost_zc1_emits_capsule_v3
        and ("CAP3_OP_LAMBDA_CALL" in zc1_src)
        and ("CAP3_OP_SILICON_OP" in zc1_src)
        and ("CAP3_FLAG_EGRAPH_VERIFIED" in zc1_src)
    )
    elf_capsule_section_wired = (
        ('".zc.capsule"' in codegen_src or '\\".zc.capsule\\"' in codegen_src)
        and ('\\".zc.capsule\\"' in zc1_src or '".zc.capsule"' in zc1_src)
    )

    # Anti-isolation gates across CMake/csrc, stdlib, and zclang tests
    cmake_path = root.joinpath("CMakeLists.txt")
    cmake_txt = cmake_path.read_text(encoding="utf-8", errors="replace") if cmake_path.is_file() else ""
    csrc_dir = root.joinpath("csrc")
    c_tests = sorted(p.stem for p in csrc_dir.glob("test_*.c"))
    csrc_cmake_missing_tests = [
        t for t in c_tests if re.search(rf"\b{re.escape(t)}\b", cmake_txt) is None
    ]

    hdr_set = set(csrc_headers)
    hdr_edges: Dict[str, List[str]] = {}
    for hname in csrc_headers:
        htxt = csrc_dir.joinpath(hname).read_text(encoding="utf-8", errors="replace")
        hdr_edges[hname] = [h2 for h2 in csrc_headers if h2 != hname and f'"{h2}"' in htxt]
    c_test_texts = "\n".join(
        p.read_text(encoding="utf-8", errors="replace")
        for p in list(csrc_dir.glob("test_*.c")) + list(csrc_dir.glob("zclang_std_shim.c"))
    )
    covered_hdrs = {hname for hname in csrc_headers if f'"{hname}"' in c_test_texts}
    hq = list(covered_hdrs)
    while hq:
        cur_h = hq.pop()
        for nxt_h in hdr_edges.get(cur_h, []):
            if nxt_h not in covered_hdrs and nxt_h in hdr_set:
                covered_hdrs.add(nxt_h)
                hq.append(nxt_h)
    csrc_untested_headers = sorted(hdr_set - covered_hdrs)

    ref_parts: List[str] = []
    for sub_name in ("tests", "python", "examples", "projects", "compiler_zc"):
        sub_dir = root.joinpath(sub_name)
        if not sub_dir.is_dir():
            continue
        for rp in sub_dir.rglob("*"):
            if not rp.is_file() or rp.suffix not in (".py", ".zc", ".c"):
                continue
            if "build" in rp.parts or "__pycache__" in rp.parts:
                continue
            ref_parts.append(rp.read_text(encoding="utf-8", errors="replace"))
    ref_corpus = "\n".join(ref_parts)
    std_dir = root.joinpath("stdlib")
    stdlib_untested_modules: List[str] = []
    if std_dir.is_dir():
        for sp in sorted(std_dir.rglob("*.zc")):
            rel_std = sp.relative_to(std_dir).as_posix()
            stem_std = rel_std[:-3]
            short_std = stem_std[4:] if stem_std.startswith("std/") else stem_std
            if f"std/{short_std}" not in ref_corpus and f'"{short_std}"' not in ref_corpus:
                stdlib_untested_modules.append(rel_std)

    test_py_parts: List[str] = []
    for sub_name in ("tests", "python"):
        sub_dir = root.joinpath(sub_name)
        if not sub_dir.is_dir():
            continue
        for tp in sorted(sub_dir.glob("*.py")):
            test_py_parts.append(tp.read_text(encoding="utf-8", errors="replace"))
    test_py_corpus = "\n".join(test_py_parts)
    zclang_untested_modules = sorted(
        m for m in all_mods if re.search(rf"\b{re.escape(m)}\b", test_py_corpus) is None
    )

    return {
        "ok": (
            len(sovereign_orphans) == 0
            and len(float_div_violations) == 0
            and core_compile_reaches_sovereign
            and len(csrc_unregistered) == 0
            and len(csrc_stale) == 0
            and csrc_sovereign_stack_wired
            and selfhost_zc1_emits_capsule_v3
            and selfhost_zc1_full_v3_parity
            and elf_capsule_section_wired
            and len(csrc_cmake_missing_tests) == 0
            and len(csrc_untested_headers) == 0
            and len(stdlib_untested_modules) == 0
            and len(zclang_untested_modules) == 0
        ),
        "zclang_module_count": len(all_mods),
        "zclang_total_lines": sum(line_counts.values()),
        "driver_reachable_count": len(seen & set(all_mods)),
        "core_compile_reachable_count": len(core_seen & set(all_mods)),
        "core_compile_reaches_sovereign": core_compile_reaches_sovereign,
        "core_compiler_count": len(core_compiler_mods),
        "cli_wired_count": len(cli_wired_mods),
        "experimental_standalone_count": len(experimental_standalone_mods),
        "module_tiers": {
            "core_compiler": core_compiler_mods,
            "cli_wired": cli_wired_mods,
            "experimental_standalone": experimental_standalone_mods,
        },
        "sovereign_core_modules": list(sovereign_core),
        "sovereign_orphans": sovereign_orphans,
        "sovereign_float_or_div_violations": float_div_violations,
        "other_unreachable_modules": unreachable_all,
        "csrc_header_count": len(csrc_headers),
        "csrc_registered_count": len(csrc_headers) - len(csrc_unregistered),
        "csrc_unregistered_headers": csrc_unregistered,
        "csrc_stale_catalog_entries": csrc_stale,
        "csrc_sovereign_stack_wired": csrc_sovereign_stack_wired,
        "selfhost_zc1_emits_capsule_v3": selfhost_zc1_emits_capsule_v3,
        "selfhost_zc1_full_v3_parity": selfhost_zc1_full_v3_parity,
        "elf_capsule_section_wired": elf_capsule_section_wired,
        "csrc_cmake_missing_tests": csrc_cmake_missing_tests,
        "csrc_untested_headers": csrc_untested_headers,
        "stdlib_untested_modules": stdlib_untested_modules,
        "zclang_untested_modules": zclang_untested_modules,
    }
