#!/usr/bin/env python3
"""
Exact Python stdlib Verification Suite for Brique 5:
  Certified Compilation Layout -> Flat Byte-Array Machine
  (CompCert-Style Forward Simulation, Alignment, Zero Stack Overflow,
   Zero UAF & C11 Strict-Aliasing Safety)

Strict constraints:
  - Python standard library ONLY (zero numpy, zero third-party packages).
  - Exact arbitrary-precision `int` and `fractions.Fraction` ONLY (zero float decisions).
  - Byte-for-byte ABI mirror of `lean4/ZcvidCertifiedFlatComp.lean` and
    `csrc/zcvid_certified_flat_comp.h`.
"""

from __future__ import annotations

import random
import sys
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

# =============================================================================
# 0. Exact ABI Constants (identical to Lean 4 & C11)
# =============================================================================

FLAT_ALIGN = 8
FRAME_HDR_BYTES = 16
TREE_NODE_BYTES = 24
GRAPH_NODE_BYTES = 24
CLO_REC_BYTES = 24
FRAME_HDR_MAGIC = 0x5A434635
REL_NULL_I32 = -(1 << 31)
MAX_FLAT_CAP = 1 << 30
MAX_GRAPH_NODES = 1 << 24

EFF_UNINIT = 0
EFF_FRAME_HDR = 1
EFF_TREE_NODE = 2
EFF_GRAPH_NODE = 3
EFF_CLO_REC = 4


# =============================================================================
# 1. Exact Little-Endian Byte Codec & Relative Byte Offset Algebra
# =============================================================================

def encode_u32_le(v: int) -> bytes:
    assert 0 <= v < (1 << 32)
    return v.to_bytes(4, "little", signed=False)


def decode_u32_le(buf: bytearray, off: int) -> int:
    return int.from_bytes(buf[off : off + 4], "little", signed=False)


def encode_i32_le(v: int) -> bytes:
    assert -(1 << 31) <= v < (1 << 31)
    return v.to_bytes(4, "little", signed=True)


def decode_i32_le(buf: bytearray, off: int) -> int:
    return int.from_bytes(buf[off : off + 4], "little", signed=True)


def encode_i64_le(v: int) -> bytes:
    assert -(1 << 63) <= v < (1 << 63)
    return v.to_bytes(8, "little", signed=True)


def decode_i64_le(buf: bytearray, off: int) -> int:
    return int.from_bytes(buf[off : off + 8], "little", signed=True)


def encode_byte_rel(src: int, dst: Optional[int]) -> int:
    if dst is None:
        return REL_NULL_I32
    assert 0 <= src <= MAX_FLAT_CAP and 0 <= dst <= MAX_FLAT_CAP
    diff = dst - src
    assert diff != REL_NULL_I32 and -(1 << 31) < diff < (1 << 31)
    return diff


def decode_byte_rel(src: int, rel: int, cap: int) -> Tuple[bool, Optional[int]]:
    if rel == REL_NULL_I32:
        return True, None
    target = src + rel
    if target < 0 or target > cap:
        return False, None
    return True, target


# =============================================================================
# 2. Exact Flat Byte-Array Memory (`FlatMem`) with Byte-Level `EffTag` Metadata
# =============================================================================

@dataclass(frozen=True)
class ByteMeta:
    tag: int = EFF_UNINIT
    region_id: int = 0
    obj_start: int = 0
    obj_size: int = 0


class FlatMemError(Exception):
    def __init__(self, code: str, msg: str = ""):
        super().__init__(f"{code}: {msg}" if msg else code)
        self.code = code


class FlatMem:
    def __init__(self, cap: int):
        assert 0 <= cap <= MAX_FLAT_CAP and cap % FLAT_ALIGN == 0
        self.cap = cap
        self.bytes = bytearray(cap)
        self.eff: List[ByteMeta] = [ByteMeta() for _ in range(cap)]
        self.sp = 0
        self.peak_sp = 0
        self.frames: List[Tuple[int, int]] = []  # (base, region_id)

    def check_safe_access(self, off: int, sz: int, tag: int) -> None:
        if tag == EFF_UNINIT or sz <= 0:
            raise FlatMemError("INVALID_ARG")
        if off % FLAT_ALIGN != 0 or sz % FLAT_ALIGN != 0:
            raise FlatMemError("MISALIGNED")
        if off < 0 or off + sz > self.cap:
            raise FlatMemError("STACK_OVERFLOW")
        if off + sz > self.sp:
            raise FlatMemError("UAF")
        for p in range(off, off + sz):
            bm = self.eff[p]
            if bm.tag == EFF_UNINIT or bm.region_id >= len(self.frames):
                raise FlatMemError("UAF")
            if bm.tag != tag or bm.obj_start != off or bm.obj_size != sz:
                raise FlatMemError("STRICT_ALIAS")

    def _stamp(self, off: int, sz: int, tag: int, rid: int) -> None:
        bm = ByteMeta(tag=tag, region_id=rid, obj_start=off, obj_size=sz)
        for p in range(off, off + sz):
            self.eff[p] = bm

    def push_frame(self) -> None:
        if self.sp + FRAME_HDR_BYTES > self.cap:
            raise FlatMemError("STACK_OVERFLOW")
        base = self.sp
        rid = len(self.frames)
        self.bytes[base : base + 4] = encode_u32_le(base)
        self.bytes[base + 4 : base + 8] = encode_u32_le(rid)
        self.bytes[base + 8 : base + 12] = encode_u32_le(FRAME_HDR_MAGIC)
        self.bytes[base + 12 : base + 16] = encode_u32_le(0)
        self._stamp(base, FRAME_HDR_BYTES, EFF_FRAME_HDR, rid)
        self.frames.append((base, rid))
        self.sp += FRAME_HDR_BYTES
        if self.sp > self.peak_sp:
            self.peak_sp = self.sp

    def pop_frame(self) -> None:
        if not self.frames:
            raise FlatMemError("INVALID_ARG")
        base, rid = self.frames[-1]
        self.check_safe_access(base, FRAME_HDR_BYTES, EFF_FRAME_HDR)
        if (
            decode_u32_le(self.bytes, base) != base
            or decode_u32_le(self.bytes, base + 4) != rid
            or decode_u32_le(self.bytes, base + 8) != FRAME_HDR_MAGIC
            or decode_u32_le(self.bytes, base + 12) != 0
        ):
            raise FlatMemError("CORRUPT_MAGIC")
        uninit = ByteMeta()
        for p in range(base, self.sp):
            self.eff[p] = uninit
        self.sp = base
        self.frames.pop()

    def alloc_obj(self, tag: int, sz: int) -> int:
        if tag == EFF_UNINIT or sz <= 0:
            raise FlatMemError("INVALID_ARG")
        if sz % FLAT_ALIGN != 0:
            raise FlatMemError("MISALIGNED")
        if not self.frames:
            raise FlatMemError("REGION_ESCAPE")
        if self.sp + sz > self.cap:
            raise FlatMemError("STACK_OVERFLOW")
        off = self.sp
        rid = len(self.frames) - 1
        self._stamp(off, sz, tag, rid)
        self.sp += sz
        if self.sp > self.peak_sp:
            self.peak_sp = self.sp
        return off


# =============================================================================
# 3. High-Level Source Semantics (HTree, HClos, HGraph, SrcProg)
# =============================================================================

@dataclass(frozen=True)
class HLeaf:
    val: int


@dataclass(frozen=True)
class HNode:
    val: int
    left: "HTree"
    right: "HTree"


HTree = HLeaf | HNode


def tree_node_count(t: HTree) -> int:
    if isinstance(t, HLeaf):
        return 1
    return 1 + tree_node_count(t.left) + tree_node_count(t.right)


def tree_map_eval(f, t: HTree) -> int:
    if isinstance(t, HLeaf):
        return f(t.val)
    return f(t.val) + 2 * tree_map_eval(f, t.left) + 3 * tree_map_eval(f, t.right)


@dataclass(frozen=True)
class HClos:
    tag: str  # "id", "addK", "mulK", "subFrom", "comp", "condPos"
    imm: int = 0
    c0: Optional["HClos"] = None
    c1: Optional["HClos"] = None


def clos_node_count(c: HClos) -> int:
    if c.tag in ("comp", "condPos"):
        assert c.c0 is not None and c.c1 is not None
        return 1 + clos_node_count(c.c0) + clos_node_count(c.c1)
    return 1


def eval_clos_src(c: HClos, x: int) -> int:
    if c.tag == "id":
        return x
    if c.tag == "addK":
        return x + c.imm
    if c.tag == "mulK":
        return x * c.imm
    if c.tag == "subFrom":
        return c.imm - x
    if c.tag == "comp":
        assert c.c0 is not None and c.c1 is not None
        return eval_clos_src(c.c0, eval_clos_src(c.c1, x))
    if c.tag == "condPos":
        assert c.c0 is not None and c.c1 is not None
        return eval_clos_src(c.c0, x) if x > 0 else eval_clos_src(c.c1, x)
    raise ValueError(c.tag)


@dataclass(frozen=True)
class HGraph:
    nodes: Tuple[Tuple[int, Optional[int], Optional[int]], ...]  # (val, left, right)

    def wf(self) -> bool:
        n = len(self.nodes)
        for _v, l, r in self.nodes:
            if l is not None and not (0 <= l < n):
                return False
            if r is not None and not (0 <= r < n):
                return False
        return True

    def bfs_map_reach_sum(self, root: int, f) -> int:
        n = len(self.nodes)
        if not (0 <= root < n):
            return 0
        seen = {root}
        q = deque([root])
        total = 0
        while q:
            u = q.popleft()
            val, l, r = self.nodes[u]
            total += f(val)
            for nb in (l, r):
                if nb is not None and nb not in seen:
                    seen.add(nb)
                    q.append(nb)
        return total


# =============================================================================
# 4. Flat Byte-Array Emission & Checked Flat Evaluators (Exact Lean 4 Mirror)
# =============================================================================

def emit_tree_flat(m: FlatMem, t: HTree) -> int:
    if isinstance(t, HLeaf):
        off = m.alloc_obj(EFF_TREE_NODE, TREE_NODE_BYTES)
        m.bytes[off : off + 4] = encode_u32_le(0)
        m.bytes[off + 4 : off + 8] = encode_i32_le(REL_NULL_I32)
        m.bytes[off + 8 : off + 12] = encode_i32_le(REL_NULL_I32)
        m.bytes[off + 12 : off + 16] = encode_u32_le(0)
        m.bytes[off + 16 : off + 24] = encode_i64_le(t.val)
        return off
    l_off = emit_tree_flat(m, t.left)
    r_off = emit_tree_flat(m, t.right)
    off = m.alloc_obj(EFF_TREE_NODE, TREE_NODE_BYTES)
    m.bytes[off : off + 4] = encode_u32_le(1)
    m.bytes[off + 4 : off + 8] = encode_i32_le(encode_byte_rel(off, l_off))
    m.bytes[off + 8 : off + 12] = encode_i32_le(encode_byte_rel(off, r_off))
    m.bytes[off + 12 : off + 16] = encode_u32_le(0)
    m.bytes[off + 16 : off + 24] = encode_i64_le(t.val)
    return off


CLO_TAG_ID = {"id": 0, "addK": 1, "mulK": 2, "subFrom": 3, "comp": 4, "condPos": 5}


def emit_clos_flat(m: FlatMem, c: HClos) -> int:
    if c.tag in ("comp", "condPos"):
        assert c.c0 is not None and c.c1 is not None
        o0 = emit_clos_flat(m, c.c0)
        o1 = emit_clos_flat(m, c.c1)
        off = m.alloc_obj(EFF_CLO_REC, CLO_REC_BYTES)
        m.bytes[off : off + 4] = encode_u32_le(CLO_TAG_ID[c.tag])
        m.bytes[off + 4 : off + 8] = encode_i32_le(encode_byte_rel(off, o0))
        m.bytes[off + 8 : off + 12] = encode_i32_le(encode_byte_rel(off, o1))
        m.bytes[off + 12 : off + 16] = encode_u32_le(0)
        m.bytes[off + 16 : off + 24] = encode_i64_le(0)
        return off
    off = m.alloc_obj(EFF_CLO_REC, CLO_REC_BYTES)
    m.bytes[off : off + 4] = encode_u32_le(CLO_TAG_ID[c.tag])
    m.bytes[off + 4 : off + 8] = encode_i32_le(REL_NULL_I32)
    m.bytes[off + 8 : off + 12] = encode_i32_le(REL_NULL_I32)
    m.bytes[off + 12 : off + 16] = encode_u32_le(0)
    m.bytes[off + 16 : off + 24] = encode_i64_le(0 if c.tag == "id" else c.imm)
    return off


def emit_graph_flat(m: FlatMem, g: HGraph) -> int:
    if not g.wf():
        raise FlatMemError("BAD_GRAPH")
    if not m.frames:
        raise FlatMemError("REGION_ESCAPE")
    base = m.sp
    for u, (val, l, r) in enumerate(g.nodes):
        off = m.alloc_obj(EFF_GRAPH_NODE, GRAPH_NODE_BYTES)
        assert off == base + u * GRAPH_NODE_BYTES
        l_dst = None if l is None else base + l * GRAPH_NODE_BYTES
        r_dst = None if r is None else base + r * GRAPH_NODE_BYTES
        m.bytes[off : off + 4] = encode_i32_le(encode_byte_rel(off, l_dst))
        m.bytes[off + 4 : off + 8] = encode_i32_le(encode_byte_rel(off, r_dst))
        m.bytes[off + 8 : off + 12] = encode_u32_le(0)
        m.bytes[off + 12 : off + 16] = encode_u32_le(0)
        m.bytes[off + 16 : off + 24] = encode_i64_le(val)
    return base


def eval_clos_flat(m: FlatMem, root_off: int, x: int) -> int:
    work = [root_off]
    cur = x
    while work:
        off = work.pop()
        m.check_safe_access(off, CLO_REC_BYTES, EFF_CLO_REC)
        tag = decode_u32_le(m.bytes, off)
        imm = decode_i64_le(m.bytes, off + 16)
        if tag == 0:
            pass
        elif tag == 1:
            cur = cur + imm
        elif tag == 2:
            cur = cur * imm
        elif tag == 3:
            cur = imm - cur
        elif tag in (4, 5):
            ok0, f_off = decode_byte_rel(off, decode_i32_le(m.bytes, off + 4), m.cap)
            ok1, g_off = decode_byte_rel(off, decode_i32_le(m.bytes, off + 8), m.cap)
            assert ok0 and ok1 and f_off is not None and g_off is not None
            if tag == 4:
                work.append(f_off)
                work.append(g_off)
            else:
                work.append(f_off if cur > 0 else g_off)
        else:
            raise FlatMemError("CORRUPT_TAG")
    return cur


def eval_tree_flat(m: FlatMem, root_off: int, clo_off: Optional[int] = None) -> int:
    m.check_safe_access(root_off, TREE_NODE_BYTES, EFF_TREE_NODE)
    tag = decode_u32_le(m.bytes, root_off)
    val = decode_i64_le(m.bytes, root_off + 16)
    fv = eval_clos_flat(m, clo_off, val) if clo_off is not None else val
    if tag == 0:
        return fv
    assert tag == 1
    ok_l, l_off = decode_byte_rel(root_off, decode_i32_le(m.bytes, root_off + 4), m.cap)
    ok_r, r_off = decode_byte_rel(root_off, decode_i32_le(m.bytes, root_off + 8), m.cap)
    assert ok_l and ok_r and l_off is not None and r_off is not None
    return fv + 2 * eval_tree_flat(m, l_off, clo_off) + 3 * eval_tree_flat(m, r_off, clo_off)


def eval_graph_flat_sw(
    m: FlatMem, base: int, num_nodes: int, root: int, clo_off: Optional[int] = None
) -> Tuple[int, int]:
    """Pure byte-level O(1)-stack Schorr-Waite traversal returning (sum, steps_used)."""
    if num_nodes < 0 or num_nodes > MAX_GRAPH_NODES:
        raise FlatMemError("BAD_GRAPH")
    if base % FLAT_ALIGN != 0:
        raise FlatMemError("MISALIGNED")
    end_off = base + num_nodes * GRAPH_NODE_BYTES
    if base < 0 or end_off > m.cap:
        raise FlatMemError("STACK_OVERFLOW")
    if end_off > m.sp:
        raise FlatMemError("UAF")
    if clo_off is not None:
        m.check_safe_access(clo_off, CLO_REC_BYTES, EFF_CLO_REC)
    for u in range(num_nodes):
        off = base + u * GRAPH_NODE_BYTES
        m.check_safe_access(off, GRAPH_NODE_BYTES, EFF_GRAPH_NODE)
        if decode_u32_le(m.bytes, off + 8) != 0:
            raise FlatMemError("CORRUPT_OFFSET")

    def _in_slice(off: int) -> bool:
        return base <= off < end_off and (off - base) % GRAPH_NODE_BYTES == 0

    def _unwind_and_clear(cur_o: Optional[int], prv_o: Optional[int]) -> None:
        st = 0
        while prv_o is not None and st < num_nodes + 1:
            st += 1
            if not _in_slice(prv_o):
                break
            fl = decode_u32_le(m.bytes, prv_o + 8)
            tg = (fl >> 1) & 1
            if tg == 0:
                ok_p, old_p = decode_byte_rel(prv_o, decode_i32_le(m.bytes, prv_o), m.cap)
                if not ok_p:
                    break
                m.bytes[prv_o : prv_o + 4] = encode_i32_le(encode_byte_rel(prv_o, cur_o))
            else:
                ok_p, old_p = decode_byte_rel(prv_o, decode_i32_le(m.bytes, prv_o + 4), m.cap)
                if not ok_p:
                    break
                m.bytes[prv_o + 4 : prv_o + 8] = encode_i32_le(encode_byte_rel(prv_o, cur_o))
            m.bytes[prv_o + 8 : prv_o + 12] = encode_u32_le(fl & 1)
            cur_o = prv_o
            prv_o = old_p
        for u_i in range(num_nodes):
            o_i = base + u_i * GRAPH_NODE_BYTES
            m.bytes[o_i + 8 : o_i + 12] = encode_u32_le(0)

    curr: Optional[int] = (base + root * GRAPH_NODE_BYTES) if (0 <= root < num_nodes) else None
    prev: Optional[int] = None
    acc = 0
    steps = 0
    max_steps = 3 * num_nodes

    while steps < max_steps:
        do_swing_or_pop = False
        if curr is not None:
            try:
                m.check_safe_access(curr, GRAPH_NODE_BYTES, EFF_GRAPH_NODE)
            except FlatMemError:
                _unwind_and_clear(curr, prev)
                raise
            if not _in_slice(curr):
                _unwind_and_clear(curr, prev)
                raise FlatMemError("CORRUPT_OFFSET")
            flags = decode_u32_le(m.bytes, curr + 8)
            if (flags & 1) == 0:
                val = decode_i64_le(m.bytes, curr + 16)
                acc += eval_clos_flat(m, clo_off, val) if clo_off is not None else val
                ok_l, next_l = decode_byte_rel(curr, decode_i32_le(m.bytes, curr), m.cap)
                if not ok_l:
                    _unwind_and_clear(curr, prev)
                    raise FlatMemError("CORRUPT_OFFSET")
                m.bytes[curr : curr + 4] = encode_i32_le(encode_byte_rel(curr, prev))
                m.bytes[curr + 8 : curr + 12] = encode_u32_le(1)
                prev = curr
                curr = next_l
                steps += 1
                continue
            do_swing_or_pop = True
        else:
            do_swing_or_pop = True

        if do_swing_or_pop:
            if prev is None:
                break
            m.check_safe_access(prev, GRAPH_NODE_BYTES, EFF_GRAPH_NODE)
            if not _in_slice(prev):
                _unwind_and_clear(curr, prev)
                raise FlatMemError("CORRUPT_OFFSET")
            pflags = decode_u32_le(m.bytes, prev + 8)
            pmark = pflags & 1
            ptag = (pflags >> 1) & 1
            p_lrel = decode_i32_le(m.bytes, prev)
            p_rrel = decode_i32_le(m.bytes, prev + 4)
            if ptag == 0:
                ok0, old_prev = decode_byte_rel(prev, p_lrel, m.cap)
                ok1, next_r = decode_byte_rel(prev, p_rrel, m.cap)
                if not (ok0 and ok1):
                    _unwind_and_clear(curr, prev)
                    raise FlatMemError("CORRUPT_OFFSET")
                m.bytes[prev : prev + 4] = encode_i32_le(encode_byte_rel(prev, curr))
                m.bytes[prev + 4 : prev + 8] = encode_i32_le(encode_byte_rel(prev, old_prev))
                m.bytes[prev + 8 : prev + 12] = encode_u32_le(pmark | 2)
                curr = next_r
            else:
                ok0, old_prev = decode_byte_rel(prev, p_rrel, m.cap)
                if not ok0:
                    _unwind_and_clear(curr, prev)
                    raise FlatMemError("CORRUPT_OFFSET")
                m.bytes[prev + 4 : prev + 8] = encode_i32_le(encode_byte_rel(prev, curr))
                m.bytes[prev + 8 : prev + 12] = encode_u32_le(pmark)
                curr = prev
                prev = old_prev
            steps += 1

    if prev is not None:
        _unwind_and_clear(curr, prev)
        raise FlatMemError("CYCLE_OR_FUEL")
    for u in range(num_nodes):
        off = base + u * GRAPH_NODE_BYTES
        m.check_safe_access(off, GRAPH_NODE_BYTES, EFF_GRAPH_NODE)
        m.bytes[off + 8 : off + 12] = encode_u32_le(0)
    return acc, steps


# =============================================================================
# 5. Certified Source Language, Static WF + Non-Monotone Budget & Flat VM
# =============================================================================

@dataclass(frozen=True)
class SrcProg:
    kind: str
    args: tuple


def prog_budget(p: SrcProg) -> Tuple[int, int]:
    """Exact mirror of Lean 4 `progBudget : SrcProg -> Nat x Nat` -> (hwm, net)."""
    k, a = p.kind, p.args
    if k in ("retConst", "addReg", "subReg", "evalTree", "evalTreeMap",
             "evalGraphReach", "evalGraphMap", "evalClosApply"):
        return (0, 0)
    if k == "allocTree":
        b = TREE_NODE_BYTES * tree_node_count(a[1])
        return (b, b)
    if k == "allocGraph":
        b = GRAPH_NODE_BYTES * len(a[1].nodes)
        return (b, b)
    if k == "allocClos":
        b = CLO_REC_BYTES * clos_node_count(a[1])
        return (b, b)
    if k == "seq":
        h1, n1 = prog_budget(a[0])
        h2, n2 = prog_budget(a[1])
        return (max(h1, n1 + h2), n1 + n2)
    if k == "ifPos":
        h1, n1 = prog_budget(a[1])
        h2, n2 = prog_budget(a[2])
        return (max(h1, h2), max(n1, n2))
    if k == "letRegion":
        hb, _nb = prog_budget(a[0])
        return (FRAME_HDR_BYTES + hb, 0)
    raise ValueError(k)


def naive_monotone_bytes(p: SrcProg) -> int:
    """Naive worst-case byte sum assuming zero stack reuse (for Fraction reuse ratios)."""
    k, a = p.kind, p.args
    if k == "allocTree":
        return TREE_NODE_BYTES * tree_node_count(a[1])
    if k == "allocGraph":
        return GRAPH_NODE_BYTES * len(a[1].nodes)
    if k == "allocClos":
        return CLO_REC_BYTES * clos_node_count(a[1])
    if k == "seq":
        return naive_monotone_bytes(a[0]) + naive_monotone_bytes(a[1])
    if k == "ifPos":
        return max(naive_monotone_bytes(a[1]), naive_monotone_bytes(a[2]))
    if k == "letRegion":
        return FRAME_HDR_BYTES + naive_monotone_bytes(a[0])
    return 0


def check_src_wf(
    p: SrcProg, depth: int, ctx: Tuple[Dict[int, int], Dict[int, int], Dict[int, int]]
) -> Tuple[Dict[int, int], Dict[int, int], Dict[int, int]]:
    t_ctx, g_ctx, c_ctx = dict(ctx[0]), dict(ctx[1]), dict(ctx[2])
    k, a = p.kind, p.args
    if k in ("retConst", "addReg", "subReg"):
        return (t_ctx, g_ctx, c_ctx)
    if k == "allocTree":
        if depth == 0:
            raise FlatMemError("REGION_ESCAPE")
        if a[0] in t_ctx:
            raise FlatMemError("SLOT_IN_USE")
        t_ctx[a[0]] = depth - 1
        return (t_ctx, g_ctx, c_ctx)
    if k == "allocGraph":
        if depth == 0:
            raise FlatMemError("REGION_ESCAPE")
        if a[0] in g_ctx:
            raise FlatMemError("SLOT_IN_USE")
        if not a[1].wf():
            raise FlatMemError("BAD_GRAPH")
        g_ctx[a[0]] = depth - 1
        return (t_ctx, g_ctx, c_ctx)
    if k == "allocClos":
        if depth == 0:
            raise FlatMemError("REGION_ESCAPE")
        if a[0] in c_ctx:
            raise FlatMemError("SLOT_IN_USE")
        c_ctx[a[0]] = depth - 1
        return (t_ctx, g_ctx, c_ctx)
    if k == "evalTree":
        if a[1] not in t_ctx or t_ctx[a[1]] >= depth:
            raise FlatMemError("UNBOUND_SLOT")
        return (t_ctx, g_ctx, c_ctx)
    if k == "evalTreeMap":
        if a[1] not in t_ctx or t_ctx[a[1]] >= depth or a[2] not in c_ctx or c_ctx[a[2]] >= depth:
            raise FlatMemError("UNBOUND_SLOT")
        return (t_ctx, g_ctx, c_ctx)
    if k == "evalGraphReach":
        if a[1] not in g_ctx or g_ctx[a[1]] >= depth:
            raise FlatMemError("UNBOUND_SLOT")
        return (t_ctx, g_ctx, c_ctx)
    if k == "evalGraphMap":
        if a[1] not in g_ctx or g_ctx[a[1]] >= depth or a[2] not in c_ctx or c_ctx[a[2]] >= depth:
            raise FlatMemError("UNBOUND_SLOT")
        return (t_ctx, g_ctx, c_ctx)
    if k == "evalClosApply":
        if a[1] not in c_ctx or c_ctx[a[1]] >= depth:
            raise FlatMemError("UNBOUND_SLOT")
        return (t_ctx, g_ctx, c_ctx)
    if k == "seq":
        ctx1 = check_src_wf(a[0], depth, (t_ctx, g_ctx, c_ctx))
        return check_src_wf(a[1], depth, ctx1)
    if k == "ifPos":
        check_src_wf(a[1], depth, (t_ctx, g_ctx, c_ctx))
        check_src_wf(a[2], depth, (t_ctx, g_ctx, c_ctx))
        return (t_ctx, g_ctx, c_ctx)
    if k == "letRegion":
        check_src_wf(a[0], depth + 1, (t_ctx, g_ctx, c_ctx))
        return (t_ctx, g_ctx, c_ctx)
    raise ValueError(k)


def eval_src(
    p: SrcProg,
    regs: Dict[int, int],
    trees: Dict[int, HTree],
    graphs: Dict[int, HGraph],
    clos: Dict[int, HClos],
) -> None:
    k, a = p.kind, p.args
    if k == "retConst":
        regs[a[0]] = a[1]
    elif k == "addReg":
        regs[a[0]] = regs.get(a[1], 0) + regs.get(a[2], 0)
    elif k == "subReg":
        regs[a[0]] = regs.get(a[1], 0) - regs.get(a[2], 0)
    elif k == "allocTree":
        trees[a[0]] = a[1]
    elif k == "allocGraph":
        graphs[a[0]] = a[1]
    elif k == "allocClos":
        clos[a[0]] = a[1]
    elif k == "evalTree":
        regs[a[0]] = tree_map_eval(lambda x: x, trees[a[1]])
    elif k == "evalTreeMap":
        c = clos[a[2]]
        regs[a[0]] = tree_map_eval(lambda x: eval_clos_src(c, x), trees[a[1]])
    elif k == "evalGraphReach":
        regs[a[0]] = graphs[a[1]].bfs_map_reach_sum(a[2], lambda x: x)
    elif k == "evalGraphMap":
        c = clos[a[2]]
        regs[a[0]] = graphs[a[1]].bfs_map_reach_sum(a[3], lambda x: eval_clos_src(c, x))
    elif k == "evalClosApply":
        regs[a[0]] = eval_clos_src(clos[a[1]], regs.get(a[2], 0))
    elif k == "seq":
        eval_src(a[0], regs, trees, graphs, clos)
        eval_src(a[1], regs, trees, graphs, clos)
    elif k == "ifPos":
        t_snap, g_snap, c_snap = dict(trees), dict(graphs), dict(clos)
        branch = a[1] if regs.get(a[0], 0) > 0 else a[2]
        eval_src(branch, regs, dict(t_snap), dict(g_snap), dict(c_snap))
    elif k == "letRegion":
        eval_src(a[0], regs, dict(trees), dict(graphs), dict(clos))
    else:
        raise ValueError(k)


def compile_prog(p: SrcProg) -> List[tuple]:
    k, a = p.kind, p.args
    if k == "retConst":
        return [("CONST", a[0], a[1])]
    if k == "addReg":
        return [("ADD", a[0], a[1], a[2])]
    if k == "subReg":
        return [("SUB", a[0], a[1], a[2])]
    if k == "allocTree":
        return [("EMIT_TREE", a[0], a[1])]
    if k == "allocGraph":
        return [("EMIT_GRAPH", a[0], a[1])]
    if k == "allocClos":
        return [("EMIT_CLOS", a[0], a[1])]
    if k == "evalTree":
        return [("TREE_EVAL", a[0], a[1])]
    if k == "evalTreeMap":
        return [("TREE_MAP", a[0], a[1], a[2])]
    if k == "evalGraphReach":
        return [("GRAPH_REACH", a[0], a[1], a[2])]
    if k == "evalGraphMap":
        return [("GRAPH_MAP", a[0], a[1], a[2], a[3])]
    if k == "evalClosApply":
        return [("CLOS_APPLY", a[0], a[1], a[2])]
    if k == "seq":
        return compile_prog(a[0]) + compile_prog(a[1])
    if k == "ifPos":
        ct = compile_prog(a[1])
        ce = compile_prog(a[2])
        return [("JMP_IF_NOT_POS", a[0], len(ct) + 1)] + ct + [("JMP", len(ce))] + ce
    if k == "letRegion":
        return [("PUSH_FRAME",)] + compile_prog(a[0]) + [("POP_FRAME",)]
    raise ValueError(k)


def run_vm(code: List[tuple], cap: int) -> Tuple[FlatMem, Dict[int, int]]:
    m = FlatMem(cap)
    regs: Dict[int, int] = {}
    t_slots: Dict[int, Tuple[int, int]] = {}        # slot -> (root_off, rid)
    g_slots: Dict[int, Tuple[int, int, int]] = {}   # slot -> (base, n, rid)
    c_slots: Dict[int, Tuple[int, int]] = {}        # slot -> (root_off, rid)
    t_revoked: set = set()
    g_revoked: set = set()
    c_revoked: set = set()
    pc = 0
    while pc < len(code):
        ins = code[pc]
        op = ins[0]
        if op == "PUSH_FRAME":
            m.push_frame()
            pc += 1
        elif op == "POP_FRAME":
            m.pop_frame()
            depth = len(m.frames)
            for s in [k for k, v in t_slots.items() if v[1] >= depth]:
                del t_slots[s]
                t_revoked.add(s)
            for s in [k for k, v in g_slots.items() if v[2] >= depth]:
                del g_slots[s]
                g_revoked.add(s)
            for s in [k for k, v in c_slots.items() if v[1] >= depth]:
                del c_slots[s]
                c_revoked.add(s)
            pc += 1
        elif op == "CONST":
            regs[ins[1]] = ins[2]
            pc += 1
        elif op == "ADD":
            regs[ins[1]] = regs.get(ins[2], 0) + regs.get(ins[3], 0)
            pc += 1
        elif op == "SUB":
            regs[ins[1]] = regs.get(ins[2], 0) - regs.get(ins[3], 0)
            pc += 1
        elif op == "EMIT_TREE":
            t_slots[ins[1]] = (emit_tree_flat(m, ins[2]), len(m.frames) - 1)
            t_revoked.discard(ins[1])
            pc += 1
        elif op == "EMIT_GRAPH":
            g_slots[ins[1]] = (emit_graph_flat(m, ins[2]), len(ins[2].nodes), len(m.frames) - 1)
            g_revoked.discard(ins[1])
            pc += 1
        elif op == "EMIT_CLOS":
            c_slots[ins[1]] = (emit_clos_flat(m, ins[2]), len(m.frames) - 1)
            c_revoked.discard(ins[1])
            pc += 1
        elif op == "TREE_EVAL":
            if ins[2] not in t_slots:
                raise FlatMemError("UAF" if ins[2] in t_revoked else "UNBOUND_SLOT")
            regs[ins[1]] = eval_tree_flat(m, t_slots[ins[2]][0], None)
            pc += 1
        elif op == "TREE_MAP":
            if ins[2] not in t_slots:
                raise FlatMemError("UAF" if ins[2] in t_revoked else "UNBOUND_SLOT")
            if ins[3] not in c_slots:
                raise FlatMemError("UAF" if ins[3] in c_revoked else "UNBOUND_SLOT")
            regs[ins[1]] = eval_tree_flat(m, t_slots[ins[2]][0], c_slots[ins[3]][0])
            pc += 1
        elif op == "GRAPH_REACH":
            if ins[2] not in g_slots:
                raise FlatMemError("UAF" if ins[2] in g_revoked else "UNBOUND_SLOT")
            base, n, _rid = g_slots[ins[2]]
            snap = bytes(m.bytes)
            s, steps = eval_graph_flat_sw(m, base, n, ins[3], None)
            assert steps <= 3 * n
            assert bytes(m.bytes) == snap
            regs[ins[1]] = s
            pc += 1
        elif op == "GRAPH_MAP":
            if ins[2] not in g_slots:
                raise FlatMemError("UAF" if ins[2] in g_revoked else "UNBOUND_SLOT")
            if ins[3] not in c_slots:
                raise FlatMemError("UAF" if ins[3] in c_revoked else "UNBOUND_SLOT")
            base, n, _rid = g_slots[ins[2]]
            snap = bytes(m.bytes)
            s, steps = eval_graph_flat_sw(m, base, n, ins[4], c_slots[ins[3]][0])
            assert steps <= 3 * n
            assert bytes(m.bytes) == snap
            regs[ins[1]] = s
            pc += 1
        elif op == "CLOS_APPLY":
            if ins[2] not in c_slots:
                raise FlatMemError("UAF" if ins[2] in c_revoked else "UNBOUND_SLOT")
            regs[ins[1]] = eval_clos_flat(m, c_slots[ins[2]][0], regs.get(ins[3], 0))
            pc += 1
        elif op == "JMP_IF_NOT_POS":
            if regs.get(ins[1], 0) > 0:
                pc += 1
            else:
                pc += 1 + ins[2]
        elif op == "JMP":
            pc += 1 + ins[1]
        else:
            raise ValueError(op)
    return m, regs


# =============================================================================
# Test Suites
# =============================================================================

def suite_1_byte_codec_and_rel_offsets() -> None:
    buf = bytearray(64)
    for v in (0, 1, 255, 0x12345678, 0x80000000, (1 << 32) - 1):
        buf[0:4] = encode_u32_le(v)
        assert decode_u32_le(buf, 0) == v
    for v in (0, 1, -1, -24, 24, -(1 << 31), -(1 << 31) + 1, (1 << 31) - 1):
        buf[8:12] = encode_i32_le(v)
        assert decode_i32_le(buf, 8) == v
    for v in (0, 1, -1, -(1 << 63), -(1 << 63) + 1, (1 << 63) - 1, 0x0102030405060708):
        buf[16:24] = encode_i64_le(v)
        assert decode_i64_le(buf, 16) == v

    rng = random.Random(20260501)
    # Self-loop & relocation shift invariance
    assert encode_byte_rel(40, 40) == 0 and encode_byte_rel(40, 40) != REL_NULL_I32
    assert encode_byte_rel(40, None) == REL_NULL_I32
    for _ in range(500):
        src = rng.randrange(0, 1 << 20, 8)
        dst = rng.randrange(0, 1 << 20, 8)
        delta = rng.randrange(0, 1 << 18, 8)
        r0 = encode_byte_rel(src, dst)
        r1 = encode_byte_rel(src + delta, dst + delta)
        assert r0 == r1
        ok, dec = decode_byte_rel(src + delta, r0, MAX_FLAT_CAP)
        assert ok and dec == dst + delta
    print("  [PASS] Suite 1: Byte Codec & Signed int32_t Relative Offset Algebra (500 shift-invariance trials)")


def enumerate_trees(num_leaves: int, val_seed: int = 1) -> List[HTree]:
    if num_leaves == 1:
        return [HLeaf(val_seed)]
    out: List[HTree] = []
    for k in range(1, num_leaves):
        lefts = enumerate_trees(k, val_seed)
        rights = enumerate_trees(num_leaves - k, val_seed + k)
        for l in lefts:
            for r in rights:
                out.append(HNode(val_seed + num_leaves, l, r))
    return out


def suite_2_exhaustive_catalan_trees_and_closures() -> None:
    # Witness closure: comp (addK 5) (condPos (mulK 2) (subFrom 10))
    c_wit = HClos(
        "comp",
        c0=HClos("addK", 5),
        c1=HClos("condPos", c0=HClos("mulK", 2), c1=HClos("subFrom", 10)),
    )
    total_trees = 0
    for leaves in range(1, 8):
        trees = enumerate_trees(leaves)
        total_trees += len(trees)
        for t in trees:
            nc = tree_node_count(t)
            cc = clos_node_count(c_wit)
            delta = 64
            cap = FRAME_HDR_BYTES + TREE_NODE_BYTES * nc + CLO_REC_BYTES * cc + delta
            m = FlatMem(cap)
            m.push_frame()
            t_off = emit_tree_flat(m, t)
            c_off = emit_clos_flat(m, c_wit)
            assert m.sp == FRAME_HDR_BYTES + TREE_NODE_BYTES * nc + CLO_REC_BYTES * cc

            assert eval_tree_flat(m, t_off, None) == tree_map_eval(lambda x: x, t)
            assert eval_tree_flat(m, t_off, c_off) == tree_map_eval(
                lambda x: eval_clos_src(c_wit, x), t
            )

            # Zero-fixup byte relocation by +delta!
            payload_len = TREE_NODE_BYTES * nc + CLO_REC_BYTES * cc
            m2 = FlatMem(cap)
            m2.push_frame()
            m2.bytes[FRAME_HDR_BYTES + delta : FRAME_HDR_BYTES + delta + payload_len] = (
                m.bytes[FRAME_HDR_BYTES : FRAME_HDR_BYTES + payload_len]
            )
            m2.sp = FRAME_HDR_BYTES + delta + payload_len
            for i in range(nc):
                m2._stamp(FRAME_HDR_BYTES + delta + i * TREE_NODE_BYTES, TREE_NODE_BYTES, EFF_TREE_NODE, 0)
            for i in range(cc):
                m2._stamp(
                    FRAME_HDR_BYTES + delta + nc * TREE_NODE_BYTES + i * CLO_REC_BYTES,
                    CLO_REC_BYTES,
                    EFF_CLO_REC,
                    0,
                )
            assert eval_tree_flat(m2, t_off + delta, c_off + delta) == tree_map_eval(
                lambda x: eval_clos_src(c_wit, x), t
            )
    assert total_trees == 197  # C_0 + C_1 + ... + C_6 = 1+1+2+5+14+42+132
    print(f"  [PASS] Suite 2: Exhaustive Catalan Trees L=1..7 ({total_trees} topologies) x Closures + Zero-Fixup Relocation")


def suite_3_random_directed_graphs_schorr_waite() -> None:
    rng = random.Random(20260503)
    c_wit = HClos(
        "comp",
        c0=HClos("addK", 5),
        c1=HClos("condPos", c0=HClos("mulK", 2), c1=HClos("subFrom", 10)),
    )
    cc = clos_node_count(c_wit)
    total_steps = 0
    for trial in range(500):
        n = rng.randint(0, 35)
        nodes = []
        for u in range(n):
            val = rng.randint(-50, 50)
            l = None if rng.randrange(4) == 0 else rng.randrange(0, n)
            r = None if rng.randrange(4) == 0 else rng.randrange(0, n)
            if trial % 10 == 0 and n > 0:
                l = u  # force self-loop!
            nodes.append((val, l, r))
        g = HGraph(tuple(nodes))
        root = rng.randrange(0, max(1, n + 2))
        delta = 48
        cap = FRAME_HDR_BYTES + GRAPH_NODE_BYTES * n + CLO_REC_BYTES * cc + delta
        m = FlatMem(cap)
        m.push_frame()
        base = emit_graph_flat(m, g)
        c_off = emit_clos_flat(m, c_wit)
        snap = bytes(m.bytes)

        s_plain, st1 = eval_graph_flat_sw(m, base, n, root, None)
        assert st1 <= 3 * n
        assert s_plain == g.bfs_map_reach_sum(root, lambda x: x)
        assert bytes(m.bytes) == snap  # 100% bit-exact restoration!

        s_map, st2 = eval_graph_flat_sw(m, base, n, root, c_off)
        assert st2 <= 3 * n
        assert s_map == g.bfs_map_reach_sum(root, lambda x: eval_clos_src(c_wit, x))
        assert bytes(m.bytes) == snap  # 100% bit-exact restoration!
        total_steps += st1 + st2

        # Relocation invariance on every 5th graph
        if trial % 5 == 0 and n > 0:
            m2 = FlatMem(cap)
            m2.push_frame()
            gbytes = GRAPH_NODE_BYTES * n
            m2.bytes[FRAME_HDR_BYTES + delta : FRAME_HDR_BYTES + delta + gbytes] = (
                m.bytes[base : base + gbytes]
            )
            m2.sp = FRAME_HDR_BYTES + delta + gbytes
            for u in range(n):
                m2._stamp(FRAME_HDR_BYTES + delta + u * GRAPH_NODE_BYTES, GRAPH_NODE_BYTES, EFF_GRAPH_NODE, 0)
            s_rel, _ = eval_graph_flat_sw(m2, FRAME_HDR_BYTES + delta, n, root, None)
            assert s_rel == s_plain
    print(f"  [PASS] Suite 3: 500 Random Directed Graphs (DAGs/Cycles/Self-Loops) Schorr-Waite Bit-Exact Restoration ({total_steps} total steps)")


def rand_tree(rng: random.Random, max_depth: int) -> HTree:
    if max_depth <= 0 or rng.randrange(10) < 4:
        return HLeaf(rng.randint(-15, 15))
    return HNode(rng.randint(-15, 15), rand_tree(rng, max_depth - 1), rand_tree(rng, max_depth - 1))


def rand_clos(rng: random.Random, max_depth: int) -> HClos:
    if max_depth <= 0 or rng.randrange(20) < 9:
        tag = rng.choice(["id", "addK", "mulK", "subFrom"])
        imm = rng.randint(-4, 4) if tag == "mulK" else rng.randint(-20, 20)
        return HClos(tag, imm)
    tag = rng.choice(["comp", "condPos"])
    return HClos(tag, c0=rand_clos(rng, max_depth - 1), c1=rand_clos(rng, max_depth - 1))


def rand_graph(rng: random.Random) -> HGraph:
    n = rng.randint(1, 10)
    nodes = tuple(
        (
            rng.randint(-20, 20),
            None if rng.randrange(10) < 3 else rng.randrange(0, n),
            None if rng.randrange(10) < 3 else rng.randrange(0, n),
        )
        for _ in range(n)
    )
    return HGraph(nodes)


def suite_4_random_programs_and_adversarial() -> None:
    rng = random.Random(20260504)
    reuse_ratios: List[Fraction] = []
    for _ in range(200):
        # Generate sequential + nested regions + conditional branching!
        t1 = rand_tree(rng, 3)
        c1 = rand_clos(rng, 2)
        g1 = rand_graph(rng)
        c2 = rand_clos(rng, 2)
        cond_val = rng.randint(-5, 5)

        reg1 = SrcProg(
            "letRegion",
            (
                SrcProg(
                    "seq",
                    (
                        SrcProg("allocTree", (0, t1)),
                        SrcProg(
                            "seq",
                            (
                                SrcProg("allocClos", (0, c1)),
                                SrcProg(
                                    "seq",
                                    (
                                        SrcProg("evalTree", (0, 0)),
                                        SrcProg("evalTreeMap", (1, 0, 0)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        reg2 = SrcProg(
            "letRegion",
            (
                SrcProg(
                    "seq",
                    (
                        SrcProg("allocGraph", (0, g1)),
                        SrcProg(
                            "seq",
                            (
                                SrcProg("allocClos", (0, c2)),
                                SrcProg("evalGraphMap", (2, 0, 0, 0)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        prog = SrcProg(
            "seq",
            (
                SrcProg("retConst", (5, cond_val)),
                SrcProg(
                    "seq",
                    (
                        reg1,
                        SrcProg(
                            "seq",
                            (
                                SrcProg("ifPos", (5, reg2, SrcProg("subReg", (2, 1, 0)))),
                                SrcProg("addReg", (3, 1, 2)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        check_src_wf(prog, 0, ({}, {}, {}))
        hwm, net = prog_budget(prog)
        assert net == 0
        naive = naive_monotone_bytes(prog)
        reuse_ratios.append(Fraction(hwm, naive))
        assert hwm < naive  # Strict stack reuse on EVERY sequential region program!

        src_regs: Dict[int, int] = {}
        eval_src(prog, src_regs, {}, {}, {})
        code = compile_prog(prog)
        m, vm_regs = run_vm(code, hwm)
        assert m.sp == 0 and len(m.frames) == 0 and m.peak_sp <= hwm
        for r in (0, 1, 2, 3, 5):
            assert vm_regs.get(r, 0) == src_regs.get(r, 0)

        # Sharp OOM at peak_sp - 8
        assert m.peak_sp >= FRAME_HDR_BYTES
        try:
            run_vm(code, m.peak_sp - FLAT_ALIGN)
            raise AssertionError("Expected STACK_OVERFLOW at peak_sp - 8")
        except FlatMemError as exc:
            assert exc.code == "STACK_OVERFLOW"

    min_ratio = min(reuse_ratios)
    max_ratio = max(reuse_ratios)
    assert max_ratio < Fraction(1, 1)

    # 100 adversarial safety checks (UAF, Strict-Aliasing, Misalignment, Region Escape, Slot Reuse)
    adv_checked = 0
    for i in range(20):
        m = FlatMem(256)
        # 1. Region escape
        try:
            m.alloc_obj(EFF_TREE_NODE, 24)
            raise AssertionError("Expected REGION_ESCAPE")
        except FlatMemError as e:
            assert e.code == "REGION_ESCAPE"
        adv_checked += 1

        m.push_frame()
        off = m.alloc_obj(EFF_TREE_NODE, 24)
        # 2. Misaligned read
        try:
            m.check_safe_access(off + (i % 7) + 1, 24, EFF_TREE_NODE)
            raise AssertionError("Expected MISALIGNED")
        except FlatMemError as e:
            assert e.code == "MISALIGNED"
        adv_checked += 1

        # 3. Strict-aliasing punning (wrong EffTag)
        try:
            m.check_safe_access(off, 24, EFF_GRAPH_NODE)
            raise AssertionError("Expected STRICT_ALIAS")
        except FlatMemError as e:
            assert e.code == "STRICT_ALIAS"
        adv_checked += 1

        # 4. Strict-aliasing sub-span mismatch
        try:
            m.check_safe_access(off, 16, EFF_TREE_NODE)
            raise AssertionError("Expected STRICT_ALIAS")
        except FlatMemError as e:
            assert e.code == "STRICT_ALIAS"
        adv_checked += 1

        # 5. UAF after pop
        m.pop_frame()
        try:
            m.check_safe_access(off, 24, EFF_TREE_NODE)
            raise AssertionError("Expected UAF")
        except FlatMemError as e:
            assert e.code == "UAF"
        adv_checked += 1

    assert adv_checked == 100
    print(
        f"  [PASS] Suite 4: 200 Random Nested-Region Programs (100% evalSrc==runVM, sharp OOM, reuse ratio [{min_ratio}, {max_ratio}]) + 100 Adversarial Checks"
    )


def suite_5_lean4_certified_witnesses() -> None:
    w_tree = HNode(10, HNode(3, HLeaf(1), HLeaf(2)), HLeaf(4))
    w_clos = HClos(
        "comp",
        c0=HClos("addK", 5),
        c1=HClos("condPos", c0=HClos("mulK", 2), c1=HClos("subFrom", 10)),
    )
    w_graph = HGraph(((10, 1, 2), (20, 3, 2), (-5, 3, 0), (7, 3, None), (999, 4, None)))

    assert tree_map_eval(lambda x: x, w_tree) == 44
    assert tree_map_eval(lambda x: eval_clos_src(w_clos, x), w_tree) == 168
    assert w_graph.bfs_map_reach_sum(0, lambda x: x) == 32
    assert w_graph.bfs_map_reach_sum(0, lambda x: eval_clos_src(w_clos, x)) == 109

    prog_tree = SrcProg(
        "letRegion",
        (
            SrcProg(
                "seq",
                (
                    SrcProg("allocTree", (0, w_tree)),
                    SrcProg(
                        "seq",
                        (
                            SrcProg("allocClos", (0, w_clos)),
                            SrcProg(
                                "seq",
                                (
                                    SrcProg("evalTree", (0, 0)),
                                    SrcProg(
                                        "seq",
                                        (
                                            SrcProg("evalTreeMap", (1, 0, 0)),
                                            SrcProg("addReg", (2, 0, 1)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    prog_graph = SrcProg(
        "letRegion",
        (
            SrcProg(
                "seq",
                (
                    SrcProg("allocGraph", (0, w_graph)),
                    SrcProg(
                        "seq",
                        (
                            SrcProg("allocClos", (0, w_clos)),
                            SrcProg(
                                "seq",
                                (
                                    SrcProg("evalGraphReach", (5, 0, 0)),
                                    SrcProg(
                                        "seq",
                                        (
                                            SrcProg("evalGraphMap", (3, 0, 0, 0)),
                                            SrcProg("addReg", (6, 5, 3)),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
    prog_reuse = SrcProg(
        "seq",
        (prog_tree, SrcProg("seq", (prog_graph, SrcProg("addReg", (4, 2, 3))))),
    )

    check_src_wf(prog_reuse, 0, ({}, {}, {}))
    hwm, net = prog_budget(prog_reuse)
    naive = naive_monotone_bytes(prog_reuse)
    assert hwm == 256 and net == 0 and naive == 512
    assert Fraction(hwm, naive) == Fraction(1, 2)

    code = compile_prog(prog_reuse)
    m, regs = run_vm(code, 256)
    assert m.sp == 0 and m.peak_sp == 256
    assert regs[0] == 44 and regs[1] == 168 and regs[2] == 212
    assert regs[5] == 32 and regs[3] == 109 and regs[6] == 141
    assert regs[4] == 321

    # Sharp OOM at 248 B
    try:
        run_vm(code, 248)
        raise AssertionError("Expected STACK_OVERFLOW at 248 B")
    except FlatMemError as e:
        assert e.code == "STACK_OVERFLOW"

    # Witness 4: Unbalanced ifPos directly in outer region + slot reuse (exact Lean 4 parity: 280 B, r4=25/-8)
    for cond_val, exp_r1, exp_r4, exp_peak in ((5, 44, 25, 280), (-3, 11, -8, 160)):
        prog_if = SrcProg(
            "letRegion",
            (
                SrcProg(
                    "seq",
                    (
                        SrcProg("retConst", (0, cond_val)),
                        SrcProg(
                            "seq",
                            (
                                SrcProg(
                                    "ifPos",
                                    (
                                        0,
                                        SrcProg(
                                            "seq",
                                            (
                                                SrcProg("allocTree", (0, w_tree)),
                                                SrcProg("evalTree", (1, 0)),
                                            ),
                                        ),
                                        SrcProg("retConst", (1, 11)),
                                    ),
                                ),
                                SrcProg(
                                    "seq",
                                    (
                                        SrcProg("allocTree", (0, HLeaf(7))),
                                        SrcProg(
                                            "seq",
                                            (
                                                SrcProg("allocClos", (0, w_clos)),
                                                SrcProg(
                                                    "seq",
                                                    (
                                                        SrcProg("evalTree", (2, 0)),
                                                        SrcProg(
                                                            "seq",
                                                            (
                                                                SrcProg("evalClosApply", (3, 0, 2)),
                                                                SrcProg("subReg", (4, 1, 3)),
                                                            ),
                                                        ),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        check_src_wf(prog_if, 0, ({}, {}, {}))
        assert prog_budget(prog_if) == (280, 0)
        s_regs: Dict[int, int] = {}
        eval_src(prog_if, s_regs, {}, {}, {})
        m_if, v_regs = run_vm(compile_prog(prog_if), 280)
        assert m_if.sp == 0 and m_if.peak_sp == exp_peak
        assert v_regs[1] == exp_r1 and v_regs[2] == 7 and v_regs[3] == 19 and v_regs[4] == exp_r4
        assert v_regs[4] == s_regs[4]

    # Cross-graph isolation: corrupted edge in Graph A pointing into adjacent Graph B must NOT corrupt Graph B!
    m_iso = FlatMem(256)
    m_iso.push_frame()
    gA = HGraph(((10, 1, None), (20, None, None)))
    gB = HGraph(((777, None, None),))
    bA = emit_graph_flat(m_iso, gA)
    bB = emit_graph_flat(m_iso, gB)
    m_iso.bytes[bA : bA + 4] = encode_i32_le(encode_byte_rel(bA, bB))
    snap_iso = bytes(m_iso.bytes)
    try:
        eval_graph_flat_sw(m_iso, bA, 2, 0, None)
        raise AssertionError("Expected CORRUPT_OFFSET on cross-graph edge")
    except FlatMemError as e:
        assert e.code == "CORRUPT_OFFSET"
    assert bytes(m_iso.bytes) == snap_iso
    sB, _ = eval_graph_flat_sw(m_iso, bB, 1, 0, None)
    assert sB == 777

    # ABA UAF rejection in VM
    aba_code = [
        ("PUSH_FRAME",),
        ("EMIT_TREE", 0, HLeaf(111)),
        ("POP_FRAME",),
        ("PUSH_FRAME",),
        ("EMIT_TREE", 1, HLeaf(999)),
        ("TREE_EVAL", 0, 0),
    ]
    try:
        run_vm(aba_code, 256)
        raise AssertionError("Expected UAF on ABA dead slot")
    except FlatMemError as e:
        assert e.code == "UAF"

    print("  [PASS] Suite 5: Exact Lean 4 Certified Witnesses Parity (44/168/212, 32/109/141, 321 in 256 B = 1/2 naive, OOM at 248 B, Unbalanced ifPos 280 B, Cross-Graph Isolation & ABA UAF)")


def main() -> int:
    print("=== Brique 5: Certified Flat Compilation Exact Python Verification (stdlib only, 0 floats) ===")
    suite_1_byte_codec_and_rel_offsets()
    suite_2_exhaustive_catalan_trees_and_closures()
    suite_3_random_directed_graphs_schorr_waite()
    suite_4_random_programs_and_adversarial()
    suite_5_lean4_certified_witnesses()
    print("ALL BRIQUE 5 PYTHON SUITES PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
