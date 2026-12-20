"""100% library-agnostic C-to-Flat-Linear-Memory ZC lifter (`c_lift_flat.py`).

Think of this as `C -> linear byte-addressable IR -> pure ZC`:
- Zero library-specific or function-specific heuristics.
- Zero `raw {}`, zero `extern "C"`, zero dynamic heap (`malloc`/`free` are
  first-fit/coalescing inside `_ZcFlatMem.data`, storing a 16-byte `{size, free}`
  header so `realloc(ptr, new_size)` works for ANY C pointer without size witnesses).
- Every C pointer (`void*`, `char*`, `T**`, `struct*`, `&local`, heap block,
  string literal) is uniformly a `u64` byte address (`0u64 == NULL`).
- Every `struct`, `union`, and multidimensional array has an exact byte layout
  (`sizeof`, `alignof`, `offsetof`) computed purely from the C AST.
- Scalar locals whose address is not taken stay in fast ZC register variables.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
import re
from typing import Dict, List, Optional, Sequence, Set, Tuple

from zclang.c_lift_ast import (
    CAddrOfLabel,
    CAssign,
    CBinOp,
    CBlock,
    CBreak,
    CCall,
    CCast,
    CCharLit,
    CComma,
    CContinue,
    CDoWhile,
    CEmptyStmt,
    CEnumDecl,
    CExpr,
    CExprStmt,
    CField,
    CFloatLit,
    CFor,
    CFuncDecl,
    CGoto,
    CGotoExpr,
    CIdent,
    CIf,
    CIndex,
    CInitList,
    CIntLit,
    CLabel,
    CLiftUnit,
    CMember,
    COffsetof,
    CReturn,
    CSizeof,
    CStmt,
    CStmtExpr,
    CStrLit,
    CStructDecl,
    CSwitch,
    CTernary,
    CType,
    CUnaryOp,
    CUnionDecl,
    CVarDecl,
    CWhile,
)
from zclang.c_lift_parser import parse_c_file, parse_c_source
from zclang.formatter import format_source


class CLiftError(Exception):
    def __init__(self, message: str, filename: str = "<input>") -> None:
        super().__init__(f"{filename}: {message}")

_RESERVED_ZC = frozenset({
    "fn", "let", "mut", "const", "struct", "enum", "if", "else", "for", "in",
    "while", "switch", "match", "break", "continue", "stop", "next", "return",
    "import", "true", "false", "uninit", "raw", "extern", "requires", "ensures",
    "invariant", "as", "ptr", "pub", "type", "impl", "trait", "self", "Self",
})


def _safe_id(name: str) -> str:
    if name in _RESERVED_ZC or name.startswith("_zc_"):
        return f"c_{name}"
    return name


def _align_up(val: int, align: int) -> int:
    if align <= 1:
        return val
    rem = val % align
    return val if rem == 0 else val + (align - rem)


def _walk_stmts(stmt: Optional[CStmt]) -> List[CStmt]:
    out: List[CStmt] = []
    if stmt is None:
        return out
    stack: List[CStmt] = [stmt]
    while stack:
        s = stack.pop()
        out.append(s)
        if isinstance(s, CBlock):
            stack.extend(reversed(s.stmts))
        elif isinstance(s, CIf):
            if s.else_branch is not None:
                stack.append(s.else_branch)
            stack.append(s.then_branch)
        elif isinstance(s, (CWhile, CDoWhile)):
            stack.append(s.body)
        elif isinstance(s, CFor):
            stack.append(s.body)
            if isinstance(s.init, CStmt):
                stack.append(s.init)
        elif isinstance(s, CSwitch):
            for c in reversed(s.cases):
                stack.extend(reversed(c.stmts))
        elif isinstance(s, CLabel) and s.stmt is not None:
            stack.append(s.stmt)
    return out


def _walk_exprs(stmt: Optional[CStmt]) -> List[CExpr]:
    out: List[CExpr] = []

    def _visit(e: Optional[CExpr]) -> None:
        if e is None:
            return
        out.append(e)
        if isinstance(e, CUnaryOp):
            _visit(e.operand)
        elif isinstance(e, CBinOp):
            _visit(e.left)
            _visit(e.right)
        elif isinstance(e, CAssign):
            _visit(e.target)
            _visit(e.value)
        elif isinstance(e, CCast):
            _visit(e.expr)
        elif isinstance(e, CCall):
            _visit(e.callee)
            for a in e.args:
                _visit(a)
        elif isinstance(e, CMember):
            _visit(e.base)
        elif isinstance(e, CIndex):
            _visit(e.base)
            _visit(e.index)
        elif isinstance(e, CTernary):
            _visit(e.cond)
            _visit(e.then_expr)
            _visit(e.else_expr)
        elif isinstance(e, CComma):
            for sub in e.exprs:
                _visit(sub)
        elif isinstance(e, CInitList):
            for it in e.items:
                _visit(it)
        elif isinstance(e, CSizeof) and e.expr is not None:
            _visit(e.expr)
        elif isinstance(e, CStmtExpr):
            for st in _walk_stmts(e.block):
                _visit_stmt(st)

    def _visit_stmt(st: CStmt) -> None:
        if isinstance(st, CVarDecl):
            _visit(st.init)
        elif isinstance(st, CExprStmt):
            _visit(st.expr)
        elif isinstance(st, CReturn):
            _visit(st.value)
        elif isinstance(st, CIf):
            _visit(st.cond)
        elif isinstance(st, (CWhile, CDoWhile)):
            _visit(st.cond)
        elif isinstance(st, CFor):
            if isinstance(st.init, CExpr):
                _visit(st.init)
            _visit(st.cond)
            _visit(st.step)
        elif isinstance(st, CSwitch):
            _visit(st.expr)

    for st in _walk_stmts(stmt):
        _visit_stmt(st)
    return out


class FlatLayout:
    """Exact C ABI byte layout engine (`sizeof`, `alignof`, `offsetof`)."""

    def __init__(self, unit: CLiftUnit) -> None:
        self.structs: Dict[str, CStructDecl] = {}
        for s in unit.structs:
            if not s.is_forward or s.name not in self.structs:
                self.structs[s.name] = s
        self.unions: Dict[str, CUnionDecl] = {}
        for u in unit.unions:
            if not u.is_forward or u.name not in self.unions:
                self.unions[u.name] = u
        self.enum_consts: Dict[str, int] = {}
        for mc in unit.macro_consts:
            if isinstance(mc.value, int):
                self.enum_consts[mc.name] = mc.value
        for ed in unit.enums:
            val = 0
            for item in ed.items:
                nm, ev = item.name, item.value
                if ev is not None:
                    c = self.eval_const(ev)
                    if c is not None:
                        val = c
                self.enum_consts[nm] = val
                val += 1

    def eval_const(self, expr: Optional[CExpr]) -> Optional[int]:
        if expr is None:
            return None
        if isinstance(expr, CIntLit):
            return expr.value
        if isinstance(expr, CCharLit):
            return expr.value
        if isinstance(expr, CIdent):
            return self.enum_consts.get(expr.name)
        if isinstance(expr, CUnaryOp):
            v = self.eval_const(expr.operand)
            if v is None:
                return None
            if expr.op == "-":
                return -v
            if expr.op == "+":
                return v
            if expr.op == "~":
                return ~v
            if expr.op == "!":
                return 0 if v else 1
        if isinstance(expr, CBinOp):
            l = self.eval_const(expr.left)
            r = self.eval_const(expr.right)
            if l is None or r is None:
                return None
            if expr.op == "+":
                return l + r
            if expr.op == "-":
                return l - r
            if expr.op == "*":
                return l * r
            if expr.op == "<<":
                return l << r
            if expr.op == ">>":
                return l >> r
            if expr.op == "&":
                return l & r
            if expr.op == "|":
                return l | r
            if expr.op == "^":
                return l ^ r
        if isinstance(expr, CSizeof):
            if expr.target_type is not None:
                return self.sizeof_type(expr.target_type)
        if isinstance(expr, CCast):
            return self.eval_const(expr.expr)
        return None

    def scalar_zc_type(self, ty: CType) -> str:
        if ty.is_pointer or ty.is_array:
            return "u64"
        if ty.kind == "void":
            return "void"
        if ty.kind == "enum":
            return "i32"
        if ty.kind == "bool":
            return "bool"
        if ty.kind in ("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"):
            return ty.kind
        if ty.kind in ("struct", "union"):
            return "u64"
        return "i64"

    def align_of(self, ty: CType) -> int:
        if ty.array_dims:
            return self.align_of(replace(ty, array_dims=ty.array_dims[1:]))
        if ty.ptr_depth > 0:
            return 8
        if ty.kind in ("i8", "u8", "bool"):
            return 1
        if ty.kind in ("i16", "u16"):
            return 2
        if ty.kind in ("i32", "u32", "f32", "enum"):
            return 4
        if ty.kind in ("i64", "u64", "f64", "i128", "u128"):
            return 8
        if ty.kind in ("struct", "union"):
            fields = self._fields_of(ty)
            if not fields:
                return 8
            return max((self.align_of(f.type) for f in fields), default=1)
        return 8

    def _fields_of(self, ty: CType) -> Tuple[CField, ...]:
        if ty.inline_fields:
            return ty.inline_fields
        if ty.kind == "struct" and ty.name and ty.name in self.structs:
            return self.structs[ty.name].fields
        if ty.kind == "union" and ty.name and ty.name in self.unions:
            return self.unions[ty.name].fields
        return ()

    def sizeof_type(self, ty: CType) -> int:
        if ty.array_dims:
            total = 1
            for d in ty.array_dims:
                if d is None:
                    return 0
                total *= d
            return total * self.sizeof_type(replace(ty, array_dims=()))
        if ty.ptr_depth > 0:
            return 8
        if ty.kind in ("i8", "u8", "bool", "void"):
            return 1
        if ty.kind in ("i16", "u16"):
            return 2
        if ty.kind in ("i32", "u32", "f32", "enum"):
            return 4
        if ty.kind in ("i64", "u64", "f64"):
            return 8
        if ty.kind in ("i128", "u128"):
            return 16
        if ty.kind == "union":
            fields = self._fields_of(ty)
            if not fields:
                return 8
            sz = max((self.sizeof_type(f.type) for f in fields), default=1)
            al = max((self.align_of(f.type) for f in fields), default=1)
            return _align_up(sz, al)
        if ty.kind == "struct":
            sz, _al, _entries = self._compute_struct_layout(ty)
            return sz
        return 8

    def _compute_struct_layout(self, ty: CType) -> Tuple[int, int, Dict[str, Tuple[int, CType, Optional[int], Optional[int]]]]:
        """Compute System V ABI struct layout including packed bitfields."""
        fields = self._fields_of(ty)
        if not fields:
            return 8, 8, {}
        entries: Dict[str, Tuple[int, CType, Optional[int], Optional[int]]] = {}
        bit_cursor = 0
        max_al = 1
        for f in fields:
            fa = self.align_of(f.type)
            fs = self.sizeof_type(f.type)
            if fa > max_al:
                max_al = fa
            if f.bitfield_width is not None:
                w = f.bitfield_width
                unit_bits = max(1, fs) * 8
                if w == 0:
                    bit_cursor = _align_up(bit_cursor, unit_bits)
                    continue
                unit_start = (bit_cursor // unit_bits) * unit_bits
                if bit_cursor + w > unit_start + unit_bits:
                    bit_cursor = unit_start + unit_bits
                    unit_start = bit_cursor
                byte_off = unit_start // 8
                bit_off = bit_cursor - unit_start
                if f.name:
                    entries[f.name] = (byte_off, f.type, bit_off, w)
                bit_cursor += w
            else:
                byte_off = _align_up((bit_cursor + 7) // 8, fa)
                if f.name:
                    entries[f.name] = (byte_off, f.type, None, None)
                if f.is_anonymous and f.type.kind in ("struct", "union"):
                    sub_fields = self._fields_of(f.type)
                    for sf in sub_fields:
                        sub_bf = self.bitfield_info(f.type, sf.name)
                        if sub_bf is not None and sf.name:
                            entries[sf.name] = (byte_off + sub_bf[0], sub_bf[1], sub_bf[2], sub_bf[3])
                bit_cursor = (byte_off + fs) * 8
        total_sz = _align_up((bit_cursor + 7) // 8, max_al)
        return total_sz, max_al, entries

    def bitfield_info(self, ty: CType, field_name: str) -> Optional[Tuple[int, CType, Optional[int], Optional[int]]]:
        """Return `(byte_offset, field_ctype, bit_offset, bit_width)` for `field_name`."""
        fields = self._fields_of(ty)
        if not fields:
            return None
        if ty.kind == "union":
            for f in fields:
                if f.name == field_name:
                    bw = f.bitfield_width
                    bo = 0 if bw is not None else None
                    return 0, f.type, bo, bw
                if f.is_anonymous and f.type.kind in ("struct", "union"):
                    sub = self.bitfield_info(f.type, field_name)
                    if sub is not None:
                        return sub
            return None
        _sz, _al, entries = self._compute_struct_layout(ty)
        return entries.get(field_name)

    def field_info(self, ty: CType, field_name: str) -> Optional[Tuple[int, CType]]:
        """Return `(byte_offset, field_ctype)` for `field_name` in struct/union `ty`."""
        info = self.bitfield_info(ty, field_name)
        if info is None:
            return None
        return info[0], info[1]


_FLAT_MEM_RUNTIME = """
struct _ZcFlatMem {
    data: u8[524288],
    sp: u64,
    heap_ptr: u64,
    heap_end: u64,
}

fn _zc_flat_alloca(m: &_ZcFlatMem, size: u64, align: u64) -> u64 {
    a: u64 := (align > 1u64) ? align : 1u64
    aligned: u64 := m.sp
    if (a & (a -% 1u64)) == 0u64 {
        mask: u64 := a -% 1u64
        aligned = (m.sp +% mask) & (~mask)
    } else {
        rem: u64 := m.sp % a
        aligned = (rem == 0u64) ? m.sp : (m.sp +% (a -% rem))
    }
    sz: u64 := (size > 0u64) ? size : 1u64
    if aligned < m.sp || sz > 196608u64 || aligned > (196608u64 -% sz) {
        _zc_flat_trap()
    }
    m.sp = aligned +% sz
    return aligned
}

fn _zc_flat_malloc(m: &_ZcFlatMem, size: u64) -> u64 {
    req: u64 := (size > 0u64) ? size : 1u64
    rem: u64 := req % 16u64
    asz: u64 := (rem == 0u64) ? req : (req +% (16u64 -% rem))
    if asz < req {
        return 0u64
    }
    cur: u64 := 196608u64
    for _fl_i in 0..8192 {
        if cur >= m.heap_ptr {
            stop
        }
        bsz: u64 := read_u64_le(m.data, i64(cur))
        in_use: u64 := read_u64_le(m.data, i64(cur +% 8u64))
        if bsz == 0u64 {
            stop
        }
        if in_use == 0u64 && bsz >= asz {
            write_u64_le(m.data, i64(cur +% 8u64), 1u64)
            return cur +% 16u64
        }
        cur = cur +% 16u64 +% bsz
    }
    if (m.heap_ptr +% 16u64 +% asz) > m.heap_end || (m.heap_ptr +% 16u64 +% asz) < m.heap_ptr {
        return 0u64
    }
    hdr: u64 := m.heap_ptr
    write_u64_le(m.data, i64(hdr), asz)
    write_u64_le(m.data, i64(hdr +% 8u64), 1u64)
    m.heap_ptr = hdr +% 16u64 +% asz
    return hdr +% 16u64
}

fn _zc_flat_calloc(m: &_ZcFlatMem, nmemb: u64, size: u64) -> u64 {
    if nmemb != 0u64 && size > (m.heap_end / nmemb) {
        return 0u64
    }
    tot: u64 := nmemb *% size
    p: u64 := _zc_flat_malloc(m, tot)
    if p == 0u64 {
        return 0u64
    }
    for i in 0u64..tot {
        m.data[p +% i] = 0u8
    }
    return p
}

fn _zc_flat_free(m: &_ZcFlatMem, paddr: u64) {
    if paddr == 0u64 {
        return
    }
    if paddr < 196624u64 || paddr >= m.heap_ptr {
        _zc_flat_trap()
        return
    }
    hdr: u64 := paddr -% 16u64
    // Validate paddr matches an exact active block header (catch interior/double frees)
    found: bool := false
    vcur: u64 := 196608u64
    for _vf_i in 0..8192 {
        if vcur >= m.heap_ptr {
            stop
        }
        vbsz: u64 := read_u64_le(m.data, i64(vcur))
        vin_use: u64 := read_u64_le(m.data, i64(vcur +% 8u64))
        if vbsz == 0u64 {
            stop
        }
        if vcur == hdr {
            if vin_use != 0u64 {
                found = true
            }
            stop
        }
        vcur = vcur +% 16u64 +% vbsz
    }
    if !found {
        _zc_flat_trap()
        return
    }
    write_u64_le(m.data, i64(hdr +% 8u64), 0u64)
    // Coalesce consecutive free blocks and rewind heap_ptr when the tail is free
    cur: u64 := 196608u64
    last_used_end: u64 := 196608u64
    for _cf_i in 0..8192 {
        if cur >= m.heap_ptr {
            stop
        }
        bsz: u64 := read_u64_le(m.data, i64(cur))
        in_use: u64 := read_u64_le(m.data, i64(cur +% 8u64))
        if bsz == 0u64 {
            stop
        }
        nxt: u64 := cur +% 16u64 +% bsz
        if in_use == 0u64 {
            for _cm_j in 0..8192 {
                if nxt >= m.heap_ptr {
                    stop
                }
                nsz: u64 := read_u64_le(m.data, i64(nxt))
                nin_use: u64 := read_u64_le(m.data, i64(nxt +% 8u64))
                if nsz == 0u64 || nin_use != 0u64 {
                    stop
                }
                bsz = bsz +% 16u64 +% nsz
                write_u64_le(m.data, i64(cur), bsz)
                nxt = nxt +% 16u64 +% nsz
            }
        } else {
            last_used_end = nxt
        }
        cur = nxt
    }
    m.heap_ptr = last_used_end
}

fn _zc_flat_realloc(m: &_ZcFlatMem, paddr: u64, new_size: u64) -> u64 {
    if paddr == 0u64 {
        return _zc_flat_malloc(m, new_size)
    }
    if new_size == 0u64 {
        _zc_flat_free(m, paddr)
        return 0u64
    }
    hdr: u64 := paddr -% 16u64
    old_sz: u64 := read_u64_le(m.data, i64(hdr))
    if new_size <= old_sz {
        return paddr
    }
    if (paddr +% old_sz) == m.heap_ptr {
        rem: u64 := new_size % 16u64
        asz: u64 := (rem == 0u64) ? new_size : (new_size +% (16u64 -% rem))
        if asz >= new_size && (hdr +% 16u64 +% asz) >= hdr && (hdr +% 16u64 +% asz) <= m.heap_end {
            write_u64_le(m.data, i64(hdr), asz)
            m.heap_ptr = hdr +% 16u64 +% asz
            return paddr
        }
    }
    dst: u64 := _zc_flat_malloc(m, new_size)
    if dst == 0u64 {
        return 0u64
    }
    n: u64 := (old_sz < new_size) ? old_sz : new_size
    for i in 0u64..n {
        m.data[dst +% i] = m.data[paddr +% i]
    }
    _zc_flat_free(m, paddr)
    return dst
}

fn _zc_flat_memcpy(m: &_ZcFlatMem, dst: u64, src: u64, n: u64) -> u64 {
    for i in 0u64..n {
        m.data[dst +% i] = m.data[src +% i]
    }
    return dst
}

fn _zc_flat_memmove(m: &_ZcFlatMem, dst: u64, src: u64, n: u64) -> u64 {
    if dst <= src {
        for i in 0u64..n {
            m.data[dst +% i] = m.data[src +% i]
        }
    } else {
        for k in 0u64..n {
            idx: u64 := (n -% 1u64) -% k
            m.data[dst +% idx] = m.data[src +% idx]
        }
    }
    return dst
}

fn _zc_flat_memset(m: &_ZcFlatMem, dst: u64, val: u8, n: u64) -> u64 {
    for i in 0u64..n {
        m.data[dst +% i] = val
    }
    return dst
}

fn _zc_flat_memcmp(m: &_ZcFlatMem, a: u64, b: u64, n: u64) -> i32 {
    for i in 0u64..n {
        va: u8 := m.data[a +% i]
        vb: u8 := m.data[b +% i]
        if va != vb {
            return i32(va) - i32(vb)
        }
    }
    return 0i32
}

fn _zc_flat_strlen(m: &_ZcFlatMem, s: u64) -> u64 {
    for i in 0u64..65536u64 {
        if m.data[s +% i] == 0u8 {
            return i
        }
    }
    return 0u64
}

fn _zc_flat_strcmp(m: &_ZcFlatMem, a: u64, b: u64) -> i32 {
    for i in 0u64..65536u64 {
        ca: u8 := m.data[a +% i]
        cb: u8 := m.data[b +% i]
        if ca != cb || ca == 0u8 {
            return i32(ca) - i32(cb)
        }
    }
    return 0i32
}

fn _zc_flat_strncmp(m: &_ZcFlatMem, a: u64, b: u64, n: u64) -> i32 {
    for i in 0u64..n {
        ca: u8 := m.data[a +% i]
        cb: u8 := m.data[b +% i]
        if ca != cb || ca == 0u8 {
            return i32(ca) - i32(cb)
        }
    }
    return 0i32
}

fn _zc_flat_strcpy(m: &_ZcFlatMem, dst: u64, src: u64) -> u64 {
    for i in 0u64..65536u64 {
        ch: u8 := m.data[src +% i]
        m.data[dst +% i] = ch
        if ch == 0u8 {
            stop
        }
    }
    return dst
}

fn _zc_flat_strncpy(m: &_ZcFlatMem, dst: u64, src: u64, n: u64) -> u64 {
    ended: bool := false
    for i in 0u64..n {
        if !ended {
            ch: u8 := m.data[src +% i]
            m.data[dst +% i] = ch
            if ch == 0u8 {
                ended = true
            }
        } else {
            m.data[dst +% i] = 0u8
        }
    }
    return dst
}

fn _zc_flat_strchr(m: &_ZcFlatMem, s: u64, c: i32) -> u64 {
    target: u8 := u8(c)
    for i in 0u64..65536u64 {
        ch: u8 := m.data[s +% i]
        if ch == target {
            return s +% i
        }
        if ch == 0u8 {
            stop
        }
    }
    return 0u64
}

fn _zc_flat_trap() {
    _t: u8[1] := [0u8]
    _idx: u64 := 1u64
    _t[_idx] = 1u8
}

fn _zc_flat_floor(x: f64) -> f64 {
    if x != x { return x }
    if x >= 4503599627370496.0 || x <= -4503599627370496.0 { return x }
    t: i64 := i64(x)
    d: f64 := f64(t)
    if d > x { return d - 1.0 }
    return d
}

fn _zc_flat_strtod(m: &_ZcFlatMem, nptr: u64, endptr: u64) -> f64 {
    i: u64 := 0u64
    for _ws in 0..65536 {
        c: u8 := m.data[nptr +% i]
        if c != 32u8 && c != 9u8 && c != 10u8 && c != 13u8 && c != 11u8 && c != 12u8 {
            stop
        }
        i = i +% 1u64
    }
    neg: bool := false
    if m.data[nptr +% i] == 45u8 {
        neg = true
        i = i +% 1u64
    } else if m.data[nptr +% i] == 43u8 {
        i = i +% 1u64
    }
    c0: u8 := m.data[nptr +% i]
    c0l: u8 := (c0 >= 65u8 && c0 <= 90u8) ? (c0 + 32u8) : c0
    c1: u8 := m.data[nptr +% i +% 1u64]
    c1l: u8 := (c1 >= 65u8 && c1 <= 90u8) ? (c1 + 32u8) : c1
    c2: u8 := m.data[nptr +% i +% 2u64]
    c2l: u8 := (c2 >= 65u8 && c2 <= 90u8) ? (c2 + 32u8) : c2
    if c0l == 105u8 && c1l == 110u8 && c2l == 102u8 {
        i = i +% 3u64
        c3: u8 := m.data[nptr +% i]
        c3l: u8 := (c3 >= 65u8 && c3 <= 90u8) ? (c3 + 32u8) : c3
        c4: u8 := m.data[nptr +% i +% 1u64]
        c4l: u8 := (c4 >= 65u8 && c4 <= 90u8) ? (c4 + 32u8) : c4
        c5: u8 := m.data[nptr +% i +% 2u64]
        c5l: u8 := (c5 >= 65u8 && c5 <= 90u8) ? (c5 + 32u8) : c5
        c6: u8 := m.data[nptr +% i +% 3u64]
        c6l: u8 := (c6 >= 65u8 && c6 <= 90u8) ? (c6 + 32u8) : c6
        c7: u8 := m.data[nptr +% i +% 4u64]
        c7l: u8 := (c7 >= 65u8 && c7 <= 90u8) ? (c7 + 32u8) : c7
        if c3l == 105u8 && c4l == 110u8 && c5l == 105u8 && c6l == 116u8 && c7l == 121u8 {
            i = i +% 5u64
        }
        if endptr != 0u64 { write_u64_le(m.data, i64(endptr), nptr +% i) }
        return (neg) ? (-1.0 / 0.0) : (1.0 / 0.0)
    }
    if c0l == 110u8 && c1l == 97u8 && c2l == 110u8 {
        i = i +% 3u64
        if endptr != 0u64 { write_u64_le(m.data, i64(endptr), nptr +% i) }
        return 0.0 / 0.0
    }
    if c0 == 48u8 && (c1 == 120u8 || c1 == 88u8) {
        i = i +% 2u64
        hval: f64 := 0.0
        hdigs: i64 := 0i64
        for _h1 in 0..1024 {
            c: u8 := m.data[nptr +% i]
            d: i32 := -1i32
            if c >= 48u8 && c <= 57u8 { d = i32(c - 48u8) }
            else if c >= 97u8 && c <= 102u8 { d = i32(c - 87u8) }
            else if c >= 65u8 && c <= 70u8 { d = i32(c - 55u8) }
            if d < 0i32 { stop }
            hval = hval * 16.0 + f64(d)
            hdigs = hdigs + 1i64
            i = i +% 1u64
        }
        if m.data[nptr +% i] == 46u8 {
            i = i +% 1u64
            hscale: f64 := 0.0625
            for _h2 in 0..1024 {
                c: u8 := m.data[nptr +% i]
                d: i32 := -1i32
                if c >= 48u8 && c <= 57u8 { d = i32(c - 48u8) }
                else if c >= 97u8 && c <= 102u8 { d = i32(c - 87u8) }
                else if c >= 65u8 && c <= 70u8 { d = i32(c - 55u8) }
                if d < 0i32 { stop }
                hval = hval + f64(d) * hscale
                hscale = hscale * 0.0625
                hdigs = hdigs + 1i64
                i = i +% 1u64
            }
        }
        if hdigs == 0i64 {
            if endptr != 0u64 { write_u64_le(m.data, i64(endptr), nptr) }
            return 0.0
        }
        cp: u8 := m.data[nptr +% i]
        if cp == 112u8 || cp == 80u8 {
            pi: u64 := i +% 1u64
            pneg: bool := false
            if m.data[nptr +% pi] == 45u8 {
                pneg = true
                pi = pi +% 1u64
            } else if m.data[nptr +% pi] == 43u8 {
                pi = pi +% 1u64
            }
            pexp: i64 := 0i64
            pdig: i64 := 0i64
            for _h3 in 0..64 {
                c: u8 := m.data[nptr +% pi]
                if c < 48u8 || c > 57u8 { stop }
                if pexp < 2000i64 { pexp = pexp * 10i64 + i64(c - 48u8) }
                pdig = pdig + 1i64
                pi = pi +% 1u64
            }
            if pdig > 0i64 {
                i = pi
                for _hp in 0..2048 {
                    if pexp <= 0i64 { stop }
                    if pneg { hval = hval * 0.5 } else { hval = hval * 2.0 }
                    pexp = pexp - 1i64
                }
            }
        }
        if endptr != 0u64 { write_u64_le(m.data, i64(endptr), nptr +% i) }
        return (neg) ? (-hval) : hval
    }
    val: f64 := 0.0
    digits: i64 := 0i64
    for _d1 in 0..1024 {
        c: u8 := m.data[nptr +% i]
        if c < 48u8 || c > 57u8 { stop }
        val = val * 10.0 + f64(c - 48u8)
        digits = digits + 1i64
        i = i +% 1u64
    }
    if m.data[nptr +% i] == 46u8 {
        i = i +% 1u64
        scale: f64 := 0.1
        for _d2 in 0..1024 {
            c: u8 := m.data[nptr +% i]
            if c < 48u8 || c > 57u8 { stop }
            val = val + f64(c - 48u8) * scale
            scale = scale * 0.1
            digits = digits + 1i64
            i = i +% 1u64
        }
    }
    if digits == 0i64 {
        if endptr != 0u64 { write_u64_le(m.data, i64(endptr), nptr) }
        return 0.0
    }
    c_e: u8 := m.data[nptr +% i]
    if c_e == 101u8 || c_e == 69u8 {
        ei: u64 := i +% 1u64
        eneg: bool := false
        if m.data[nptr +% ei] == 45u8 {
            eneg = true
            ei = ei +% 1u64
        } else if m.data[nptr +% ei] == 43u8 {
            ei = ei +% 1u64
        }
        exp_v: i64 := 0i64
        edig: i64 := 0i64
        for _d3 in 0..64 {
            c: u8 := m.data[nptr +% ei]
            if c < 48u8 || c > 57u8 { stop }
            if exp_v < 1000i64 { exp_v = exp_v * 10i64 + i64(c - 48u8) }
            edig = edig + 1i64
            ei = ei +% 1u64
        }
        if edig > 0i64 {
            i = ei
            for _ep in 0..1024 {
                if exp_v <= 0i64 { stop }
                if eneg { val = val * 0.1 } else { val = val * 10.0 }
                exp_v = exp_v - 1i64
            }
        }
    }
    if endptr != 0u64 {
        write_u64_le(m.data, i64(endptr), nptr +% i)
    }
    return (neg) ? (-val) : val
}

fn _zc_flat_fmt_f64(buf: &FmtBuf, val_in: f64, prec: i64, is_g: bool) -> bool {
    if val_in != val_in {
        return fmt_push_bytes(buf, b"nan")
    }
    v: f64 := val_in
    if v < 0.0 {
        _ := fmt_push_byte(buf, 45u8)
        v = -v
    }
    if (v - v) != 0.0 {
        return fmt_push_bytes(buf, b"inf")
    }
    if v == 0.0 {
        _ := fmt_push_byte(buf, 48u8)
        if !is_g && prec > 0i64 {
            _ := fmt_push_byte(buf, 46u8)
            for _zi in 0..prec {
                _ := fmt_push_byte(buf, 48u8)
            }
        }
        return true
    }
    p: i64 := prec
    if p < 1i64 && is_g { p = 1i64 }
    if p > 15i64 { p = 15i64 }
    if is_g {
        // Compute base-10 exponent
        exp10: i64 := 0i64
        s: f64 := v
        for _ei in 0..320 {
            if s < 10.0 { stop }
            s = s * 0.1
            exp10 = exp10 + 1i64
        }
        for _ei2 in 0..320 {
            if s >= 1.0 { stop }
            s = s * 10.0
            exp10 = exp10 - 1i64
        }
        if exp10 >= -4i64 && exp10 < p {
            frac_d: i64 := p - 1i64 - exp10
            if frac_d < 0i64 { frac_d = 0i64 }
            // Round v at frac_d decimal places
            scale: f64 := 1.0
            for _si in 0..frac_d { scale = scale * 10.0 }
            rounded: f64 := v * scale + 0.5
            ip_f: f64 := _zc_flat_floor(rounded / scale)
            ip: u64 := u64(ip_f)
            _ := fmt_push_u64(buf, ip)
            if frac_d > 0i64 {
                rem_f: f64 := rounded - ip_f * scale
                rem: u64 := u64(_zc_flat_floor(rem_f))
                if rem > 0u64 {
                    _ := fmt_push_byte(buf, 46u8)
                    // Emit frac_d digits, trimming trailing zeros
                    digs: [u8; 20] := [0u8; 20]
                    cur: u64 := rem
                    for _di in 0..frac_d {
                        idx: i64 := frac_d - 1i64 - _di
                        digs[idx] = u8(48u64 + (cur % 10u64))
                        cur = cur / 10u64
                    }
                    last_nz: i64 := frac_d - 1i64
                    for _ti in 0..frac_d {
                        if digs[last_nz] != 48u8 { stop }
                        last_nz = last_nz - 1i64
                    }
                    for _oi in 0..(last_nz + 1i64) {
                        _ := fmt_push_byte(buf, digs[_oi])
                    }
                }
            }
            return true
        }
    }
    // Fixed %f or fallback scientific
    ip_f2: f64 := _zc_flat_floor(v)
    _ := fmt_push_u64(buf, u64(ip_f2))
    frac_d2: i64 := prec
    if frac_d2 > 0i64 {
        scale2: f64 := 1.0
        for _si2 in 0..frac_d2 { scale2 = scale2 * 10.0 }
        rem2: u64 := u64(_zc_flat_floor((v - ip_f2) * scale2 + 0.5))
        _ := fmt_push_byte(buf, 46u8)
        digs2: [u8; 20] := [0u8; 20]
        cur2: u64 := rem2
        for _di2 in 0..frac_d2 {
            idx2: i64 := frac_d2 - 1i64 - _di2
            digs2[idx2] = u8(48u64 + (cur2 % 10u64))
            cur2 = cur2 / 10u64
        }
        for _oi2 in 0..frac_d2 {
            _ := fmt_push_byte(buf, digs2[_oi2])
        }
    }
    return true
}

fn _zc_ld_u8(m: &_ZcFlatMem, addr: u64) -> u8 { return m.data[addr] }
fn _zc_ld_i8(m: &_ZcFlatMem, addr: u64) -> i8 { return i8(m.data[addr]) }
fn _zc_ld_u16(m: &_ZcFlatMem, addr: u64) -> u16 { return read_u16_le(m.data, i64(addr)) }
fn _zc_ld_i16(m: &_ZcFlatMem, addr: u64) -> i16 { return i16(read_u16_le(m.data, i64(addr))) }
fn _zc_ld_u32(m: &_ZcFlatMem, addr: u64) -> u32 { return read_u32_le(m.data, i64(addr)) }
fn _zc_ld_i32(m: &_ZcFlatMem, addr: u64) -> i32 { return i32(read_u32_le(m.data, i64(addr))) }
fn _zc_ld_u64(m: &_ZcFlatMem, addr: u64) -> u64 { return read_u64_le(m.data, i64(addr)) }
fn _zc_ld_i64(m: &_ZcFlatMem, addr: u64) -> i64 { return i64(read_u64_le(m.data, i64(addr))) }

fn _zc_st_u8(m: &_ZcFlatMem, addr: u64, v: u8) { m.data[addr] = v }
fn _zc_st_i8(m: &_ZcFlatMem, addr: u64, v: i8) { m.data[addr] = u8(v) }
fn _zc_st_u16(m: &_ZcFlatMem, addr: u64, v: u16) { write_u16_le(m.data, i64(addr), v) }
fn _zc_st_i16(m: &_ZcFlatMem, addr: u64, v: i16) { write_u16_le(m.data, i64(addr), u16(v)) }
fn _zc_st_u32(m: &_ZcFlatMem, addr: u64, v: u32) { write_u32_le(m.data, i64(addr), v) }
fn _zc_st_i32(m: &_ZcFlatMem, addr: u64, v: i32) { write_u32_le(m.data, i64(addr), u32(v)) }
fn _zc_st_u64(m: &_ZcFlatMem, addr: u64, v: u64) { write_u64_le(m.data, i64(addr), v) }
fn _zc_st_i64(m: &_ZcFlatMem, addr: u64, v: i64) { write_u64_le(m.data, i64(addr), u64(v)) }

fn _zc_ld_f32(m: &_ZcFlatMem, addr: u64) -> f32 {
    bits: u32 := read_u32_le(m.data, i64(addr))
    sign: bool := ((bits >> 31u32) & 1u32) != 0u32
    exp: i32 := i32((bits >> 23u32) & 0xffu32)
    mant: u32 := bits & 0x7fffffu32
    if exp == 255i32 {
        if mant != 0u32 { return 0.0f32 / 0.0f32 }
        return (sign) ? (-1.0f32 / 0.0f32) : (1.0f32 / 0.0f32)
    }
    if exp == 0i32 {
        if mant == 0u32 { return (sign) ? (-0.0f32) : 0.0f32 }
        v_sub: f64 := f64(mant) * 1.1920928955078125e-7
        for _i in 0..126 { v_sub = v_sub * 0.5 }
        return f32((sign) ? (-v_sub) : v_sub)
    }
    v: f64 := 1.0 + f64(mant) * 1.1920928955078125e-7
    e: i32 := exp - 127i32
    if e > 0i32 {
        for _i in 0..e { v = v * 2.0 }
    } else if e < 0i32 {
        for _i in 0..(-e) { v = v * 0.5 }
    }
    return f32((sign) ? (-v) : v)
}

fn _zc_st_f32(m: &_ZcFlatMem, addr: u64, v_in: f32) {
    if v_in != v_in {
        write_u32_le(m.data, i64(addr), 0x7fc00000u32)
        return
    }
    if v_in == 0.0f32 {
        zbits: u32 := ((1.0f32 / v_in) < 0.0f32) ? 0x80000000u32 : 0u32
        write_u32_le(m.data, i64(addr), zbits)
        return
    }
    sign: u32 := (v_in < 0.0f32) ? 0x80000000u32 : 0u32
    v: f64 := f64((v_in < 0.0f32) ? (-v_in) : v_in)
    if (v - v) != 0.0 {
        write_u32_le(m.data, i64(addr), sign | 0x7f800000u32)
        return
    }
    exp: i32 := 127i32
    for _i in 0..160 {
        if v < 2.0 { stop }
        v = v * 0.5
        exp = exp + 1i32
    }
    for _i2 in 0..160 {
        if v >= 1.0 { stop }
        v = v * 2.0
        exp = exp - 1i32
    }
    if exp >= 255i32 {
        write_u32_le(m.data, i64(addr), sign | 0x7f800000u32)
        return
    }
    if exp <= 0i32 {
        sh: i32 := 1i32 - exp
        if sh > 24i32 {
            write_u32_le(m.data, i64(addr), sign)
            return
        }
        vs: f64 := v
        for _si in 0..sh { vs = vs * 0.5 }
        smant: u32 := u32(vs * 8388608.0 + 0.5)
        write_u32_le(m.data, i64(addr), sign | smant)
        return
    }
    mant: u32 := u32((v - 1.0) * 8388608.0 + 0.5)
    if mant >= 0x800000u32 {
        mant = 0u32
        exp = exp + 1i32
    }
    write_u32_le(m.data, i64(addr), sign | (u32(exp) << 23u32) | mant)
}

fn _zc_ld_f64(m: &_ZcFlatMem, addr: u64) -> f64 {
    bits: u64 := read_u64_le(m.data, i64(addr))
    sign: bool := ((bits >> 63u64) & 1u64) != 0u64
    exp: i32 := i32((bits >> 52u64) & 0x7ffu64)
    mant: u64 := bits & 0xfffffffffffffu64
    if exp == 2047i32 {
        if mant != 0u64 { return 0.0 / 0.0 }
        return (sign) ? (-1.0 / 0.0) : (1.0 / 0.0)
    }
    if exp == 0i32 {
        if mant == 0u64 { return (sign) ? (-0.0) : 0.0 }
        v_sub: f64 := f64(mant) * 2.220446049250313e-16
        for _i in 0..1022 { v_sub = v_sub * 0.5 }
        return (sign) ? (-v_sub) : v_sub
    }
    v: f64 := 1.0 + f64(mant) * 2.220446049250313e-16
    e: i32 := exp - 1023i32
    if e > 0i32 {
        for _i in 0..e { v = v * 2.0 }
    } else if e < 0i32 {
        for _i in 0..(-e) { v = v * 0.5 }
    }
    return (sign) ? (-v) : v
}

fn _zc_st_f64(m: &_ZcFlatMem, addr: u64, v_in: f64) {
    if v_in != v_in {
        write_u64_le(m.data, i64(addr), 0x7ff8000000000000u64)
        return
    }
    if v_in == 0.0 {
        zbits: u64 := ((1.0 / v_in) < 0.0) ? 0x8000000000000000u64 : 0u64
        write_u64_le(m.data, i64(addr), zbits)
        return
    }
    sign: u64 := (v_in < 0.0) ? 0x8000000000000000u64 : 0u64
    v: f64 := (v_in < 0.0) ? (-v_in) : v_in
    if (v - v) != 0.0 {
        write_u64_le(m.data, i64(addr), sign | 0x7ff0000000000000u64)
        return
    }
    exp: i32 := 1023i32
    for _i in 0..1100 {
        if v < 2.0 { stop }
        v = v * 0.5
        exp = exp + 1i32
    }
    for _i2 in 0..1100 {
        if v >= 1.0 { stop }
        v = v * 2.0
        exp = exp - 1i32
    }
    if exp >= 2047i32 {
        write_u64_le(m.data, i64(addr), sign | 0x7ff0000000000000u64)
        return
    }
    if exp <= 0i32 {
        sh: i32 := 1i32 - exp
        if sh > 53i32 {
            write_u64_le(m.data, i64(addr), sign)
            return
        }
        vs: f64 := v
        for _si in 0..sh { vs = vs * 0.5 }
        smant: u64 := u64(vs * 4503599627370496.0 + 0.5)
        write_u64_le(m.data, i64(addr), sign | smant)
        return
    }
    mant: u64 := u64((v - 1.0) * 4503599627370496.0 + 0.5)
    if mant >= 0x10000000000000u64 {
        mant = 0u64
        exp = exp + 1i32
    }
    write_u64_le(m.data, i64(addr), sign | (u64(exp) << 52u64) | mant)
}

fn _zc_flat_ceil(x: f64) -> f64 {
    return -_zc_flat_floor(-x)
}

fn _zc_flat_trunc(x: f64) -> f64 {
    return (x < 0.0) ? (-_zc_flat_floor(-x)) : _zc_flat_floor(x)
}

fn _zc_flat_fmod(x: f64, y: f64) -> f64 {
    if y == 0.0 { return 0.0 / 0.0 }
    return x - _zc_flat_trunc(x / y) * y
}

fn _zc_flat_sqrt(x: f64) -> f64 {
    if x < 0.0 { return 0.0 / 0.0 }
    if x == 0.0 { return 0.0 }
    g: f64 := x
    if g < 1.0 { g = 1.0 }
    for _i in 0..64 {
        g = 0.5 * (g + x / g)
    }
    return g
}

fn _zc_flat_exp(x_in: f64) -> f64 {
    if x_in > 709.0 { return 1.0 / 0.0 }
    if x_in < -709.0 { return 0.0 }
    k: f64 := _zc_flat_floor(x_in * 1.4426950408889634 + 0.5)
    r: f64 := x_in - k * 0.6931471805599453
    term: f64 := 1.0
    sum: f64 := 1.0
    for _i in 1..25 {
        term = term * r / f64(_i)
        sum = sum + term
    }
    ki: i64 := i64(k)
    if ki > 0i64 {
        for _j in 0..ki { sum = sum * 2.0 }
    } else if ki < 0i64 {
        for _j in 0..(-ki) { sum = sum * 0.5 }
    }
    return sum
}

fn _zc_flat_log(x_in: f64) -> f64 {
    if x_in <= 0.0 { return (x_in == 0.0) ? (-1.0 / 0.0) : (0.0 / 0.0) }
    x: f64 := x_in
    k: i64 := 0i64
    for _i in 0..1100 {
        if x < 1.4142135623730951 { stop }
        x = x * 0.5
        k = k + 1i64
    }
    for _i2 in 0..1100 {
        if x >= 0.7071067811865475 { stop }
        x = x * 2.0
        k = k - 1i64
    }
    y: f64 := (x - 1.0) / (x + 1.0)
    y2: f64 := y * y
    term: f64 := y
    sum: f64 := 0.0
    for _j in 0..24 {
        sum = sum + term / f64(2i64 * _j + 1i64)
        term = term * y2
    }
    return 2.0 * sum + f64(k) * 0.6931471805599453
}

fn _zc_flat_pow(base: f64, exp: f64) -> f64 {
    if exp == 0.0 { return 1.0 }
    if base == 1.0 { return 1.0 }
    if base == 0.0 { return 0.0 }
    if exp == 0.5 { return _zc_flat_sqrt(base) }
    if exp == 2.0 { return base * base }
    if base < 0.0 {
        t: f64 := _zc_flat_trunc(exp)
        if t == exp {
            r: f64 := _zc_flat_exp(exp * _zc_flat_log(-base))
            return ((i64(t) % 2i64) != 0i64) ? (-r) : r
        }
        return 0.0 / 0.0
    }
    return _zc_flat_exp(exp * _zc_flat_log(base))
}

fn _zc_flat_ldexp(x: f64, exp: i32) -> f64 {
    r: f64 := x
    if exp > 0i32 {
        for _i in 0..exp { r = r * 2.0 }
    } else if exp < 0i32 {
        for _i in 0..(-exp) { r = r * 0.5 }
    }
    return r
}

fn _zc_flat_sin(x_in: f64) -> f64 {
    pi2: f64 := 6.283185307179586
    x: f64 := _zc_flat_fmod(x_in, pi2)
    if x > 3.141592653589793 { x = x - pi2 }
    if x < -3.141592653589793 { x = x + pi2 }
    term: f64 := x
    sum: f64 := x
    x2: f64 := x * x
    for _i in 1..14 {
        term = -term * x2 / f64((2i64 * _i) * (2i64 * _i + 1i64))
        sum = sum + term
    }
    return sum
}

fn _zc_flat_cos(x_in: f64) -> f64 {
    return _zc_flat_sin(x_in + 1.5707963267948966)
}

fn _zc_flat_atan(x_in: f64) -> f64 {
    neg: bool := x_in < 0.0
    x: f64 := (neg) ? (-x_in) : x_in
    inv: bool := x > 1.0
    if inv { x = 1.0 / x }
    // Two half-angle reductions for fast convergence
    x = x / (1.0 + _zc_flat_sqrt(1.0 + x * x))
    x = x / (1.0 + _zc_flat_sqrt(1.0 + x * x))
    x2: f64 := x * x
    term: f64 := x
    sum: f64 := 0.0
    for _i in 0..16 {
        s: f64 := term / f64(2i64 * _i + 1i64)
        sum = ((_i % 2i64) == 0i64) ? (sum + s) : (sum - s)
        term = term * x2
    }
    res: f64 := sum * 4.0
    if inv { res = 1.5707963267948966 - res }
    return (neg) ? (-res) : res
}

fn _zc_flat_acos(x: f64) -> f64 {
    if x < -1.0 || x > 1.0 { return 0.0 / 0.0 }
    if x == 1.0 { return 0.0 }
    if x == -1.0 { return 3.141592653589793 }
    return 2.0 * _zc_flat_atan(_zc_flat_sqrt((1.0 - x) / (1.0 + x)))
}

fn _zc_flat_asin(x: f64) -> f64 {
    return 1.5707963267948966 - _zc_flat_acos(x)
}

fn _zc_flat_strtol(m: &_ZcFlatMem, nptr: u64, endptr: u64, base_in: i32) -> i64 {
    i: u64 := 0u64
    for _ws in 0..4096 {
        c: u8 := m.data[nptr +% i]
        if c != 32u8 && c != 9u8 && c != 10u8 && c != 13u8 { stop }
        i = i +% 1u64
    }
    neg: bool := false
    if m.data[nptr +% i] == 45u8 {
        neg = true
        i = i +% 1u64
    } else if m.data[nptr +% i] == 43u8 {
        i = i +% 1u64
    }
    base: i32 := base_in
    if base == 0i32 {
        if m.data[nptr +% i] == 48u8 {
            c2: u8 := m.data[nptr +% i +% 1u64]
            if c2 == 120u8 || c2 == 88u8 {
                base = 16i32
                i = i +% 2u64
            } else {
                base = 8i32
            }
        } else {
            base = 10i32
        }
    } else if base == 16i32 && m.data[nptr +% i] == 48u8 {
        c2: u8 := m.data[nptr +% i +% 1u64]
        if c2 == 120u8 || c2 == 88u8 { i = i +% 2u64 }
    }
    acc: u64 := 0u64
    digs: i64 := 0i64
    for _d in 0..1024 {
        c: u8 := m.data[nptr +% i]
        d: i32 := -1i32
        if c >= 48u8 && c <= 57u8 { d = i32(c - 48u8) }
        else if c >= 97u8 && c <= 122u8 { d = i32(c - 87u8) }
        else if c >= 65u8 && c <= 90u8 { d = i32(c - 55u8) }
        if d < 0i32 || d >= base { stop }
        acc = acc * u64(base) + u64(d)
        digs = digs + 1i64
        i = i +% 1u64
    }
    if endptr != 0u64 {
        write_u64_le(m.data, i64(endptr), (digs > 0i64) ? (nptr +% i) : nptr)
    }
    return (neg) ? (-i64(acc)) : i64(acc)
}
""".strip()

_IDENT_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_]*)\b")
_BUILTIN_ALLOC_TAGS = (("malloc", 1000001), ("calloc", 1000002), ("realloc", 1000003), ("free", 1000004))


def _split_runtime_blocks(src: str) -> List[Tuple[str, str]]:
    """Split `_FLAT_MEM_RUNTIME` into ordered `(name, block_source)` top-level definitions."""
    blocks: List[Tuple[str, str]] = []
    cur_name: Optional[str] = None
    cur_lines: List[str] = []
    for line in src.splitlines():
        m = re.match(r"^(?:struct|fn)\s+([A-Za-z_][A-Za-z0-9_]*)\b", line)
        if m:
            if cur_name is not None:
                blocks.append((cur_name, "\n".join(cur_lines).rstrip()))
            cur_name = m.group(1)
            cur_lines = [line]
        elif cur_name is not None:
            cur_lines.append(line)
    if cur_name is not None:
        blocks.append((cur_name, "\n".join(cur_lines).rstrip()))
    return blocks


def _prune_flat_runtime(user_code: str) -> str:
    """Emit only the transitive closure of `_FLAT_MEM_RUNTIME` defs referenced by `user_code`."""
    blocks = _split_runtime_blocks(_FLAT_MEM_RUNTIME)
    by_name = {nm: blk for nm, blk in blocks}
    needed: Set[str] = set()
    work: List[str] = [tok for tok in _IDENT_RE.findall(user_code) if tok in by_name]
    while work:
        nm = work.pop()
        if nm in needed:
            continue
        needed.add(nm)
        for dep in _IDENT_RE.findall(by_name[nm]):
            if dep in by_name and dep not in needed:
                work.append(dep)
    return "\n\n".join(blk for nm, blk in blocks if nm in needed)


@dataclass
class _VarSlot:
    zc_name: str
    zc_type: str
    c_type: CType
    in_mem: bool = False  # True => `zc_name` holds a `u64` address in `_ZcFlatMem`


def _compute_sccs(nodes: Sequence[str], adj: Dict[str, Set[str]]) -> List[List[str]]:
    idx_counter = [0]
    indices: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    stack: List[str] = []
    on_stack: Set[str] = set()
    sccs: List[List[str]] = []

    def _strongconnect(v: str) -> None:
        indices[v] = idx_counter[0]
        lowlink[v] = idx_counter[0]
        idx_counter[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in indices:
                _strongconnect(w)
                if lowlink[w] < lowlink[v]:
                    lowlink[v] = lowlink[w]
            elif w in on_stack:
                if indices[w] < lowlink[v]:
                    lowlink[v] = indices[w]
        if lowlink[v] == indices[v]:
            comp: List[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for n in nodes:
        if n not in indices:
            _strongconnect(n)
    return sccs


class FlatLifter:
    """Agnostic C -> Flat Linear-Memory ZC emitter."""

    def __init__(self, unit: CLiftUnit) -> None:
        self.unit = unit
        self.layout = FlatLayout(unit)
        self.funcs: Dict[str, CFuncDecl] = {}
        self.func_order: List[str] = []
        for fn in unit.functions:
            if fn.body is not None:
                if fn.name not in self.funcs:
                    self.func_order.append(fn.name)
                self.funcs[fn.name] = fn
        self.fn_tags: Dict[str, int] = {name: i + 1 for i, name in enumerate(self.func_order)}
        for bname, btag in _BUILTIN_ALLOC_TAGS:
            if bname not in self.fn_tags:
                self.fn_tags[bname] = btag
        _builtin_names = {bn for bn, _ in _BUILTIN_ALLOC_TAGS}
        self.addr_taken_funcs: Set[str] = set()
        self.addr_taken_builtins: Set[str] = set()
        for fn in unit.functions:
            if fn.body is None:
                continue
            exprs = _walk_exprs(fn.body)
            direct_callees = {id(e.callee) for e in exprs if isinstance(e, CCall) and isinstance(e.callee, CIdent)}
            for e in exprs:
                if isinstance(e, CIdent) and id(e) not in direct_callees:
                    if e.name in self.funcs:
                        self.addr_taken_funcs.add(e.name)
                    elif e.name in _builtin_names:
                        self.addr_taken_builtins.add(e.name)
        for gv in unit.globals:
            if gv.init is not None:
                for e in _walk_exprs(CExprStmt(gv.init)):
                    if isinstance(e, CIdent):
                        if e.name in self.funcs:
                            self.addr_taken_funcs.add(e.name)
                        elif e.name in _builtin_names:
                            self.addr_taken_builtins.add(e.name)
        # Merge mutually-recursive SCCs of size >= 2 into single self-recursive dispatchers for AARA E5001
        call_adj: Dict[str, Set[str]] = {fn_nm: set() for fn_nm in self.func_order}
        for fn_nm in self.func_order:
            fn = self.funcs[fn_nm]
            if fn.body is None:
                continue
            for e in _walk_exprs(fn.body):
                if isinstance(e, CCall):
                    if isinstance(e.callee, CIdent) and e.callee.name in self.funcs:
                        call_adj[fn_nm].add(e.callee.name)
                    elif not isinstance(e.callee, CIdent) or e.callee.name not in self.funcs:
                        for cand in self.addr_taken_funcs:
                            if len(self.funcs[cand].params) == len(e.args) and cand != "main":
                                call_adj[fn_nm].add(cand)
        self.fn_to_scc: Dict[str, Tuple[str, int, List[str], str]] = {}
        self.scc_groups: List[Tuple[str, List[str], List[str], str]] = []
        self.self_rec_funcs: Set[str] = set()
        scc_idx = 0
        for comp in _compute_sccs(self.func_order, call_adj):
            is_self_rec = len(comp) == 1 and comp[0] in call_adj.get(comp[0], ())
            if len(comp) >= 2 or (is_self_rec and comp[0] in self.addr_taken_funcs):
                members = sorted(comp)
                scc_fn = f"_zc_scc_{scc_idx}"
                scc_idx += 1
                max_arity = max(len(self.funcs[m].params) for m in members)
                slot_types: List[str] = []
                for k in range(max_arity):
                    pts = {self.layout.scalar_zc_type(self.funcs[m].params[k].type) for m in members if len(self.funcs[m].params) > k}
                    slot_types.append(next(iter(pts)) if len(pts) == 1 else "u64")
                nv_rets = {self.layout.scalar_zc_type(self.funcs[m].ret_type) for m in members if self.layout.scalar_zc_type(self.funcs[m].ret_type) != "void"}
                scc_ret = next(iter(nv_rets)) if len(nv_rets) == 1 else ("void" if not nv_rets else "u64")
                self.scc_groups.append((scc_fn, members, slot_types, scc_ret))
                for tid, m in enumerate(members):
                    self.fn_to_scc[m] = (scc_fn, tid, slot_types, scc_ret)
            elif is_self_rec:
                self.self_rec_funcs.add(comp[0])
        self.str_pool: Dict[str, int] = {}
        self.static_cursor: int = 16
        self.globals: Dict[str, Tuple[int, CType]] = {}
        self.global_inits: List[str] = []
        self._fresh_id: int = 0
        self._fnptr_spec_cache: Dict[Tuple[str, Tuple[Tuple[int, str], ...]], str] = {}
        self._fnptr_spec_queue: List[Tuple[str, Tuple[Tuple[int, str], ...], str]] = []
        self._fnptr_param_cache: Dict[str, Set[int]] = {}

    def fnptr_param_indices(self, fname: str) -> Set[int]:
        if fname in self._fnptr_param_cache:
            return self._fnptr_param_cache[fname]
        res: Set[int] = set()
        fn = self.funcs.get(fname)
        if fn is not None and fn.body is not None:
            pnames = {p.name: i for i, p in enumerate(fn.params)}
            for e in _walk_exprs(fn.body):
                if isinstance(e, CCall):
                    cal = e.callee
                    while isinstance(cal, CUnaryOp) and cal.op == "*":
                        cal = cal.operand
                    if isinstance(cal, CIdent) and cal.name in pnames:
                        res.add(pnames[cal.name])
            for i, p in enumerate(fn.params):
                if p.type.kind == "func" or p.type.params is not None:
                    res.add(i)
        self._fnptr_param_cache[fname] = res
        return res

    def request_fnptr_spec(self, fname: str, bindings: Tuple[Tuple[int, str], ...]) -> str:
        key = (fname, bindings)
        if key in self._fnptr_spec_cache:
            return self._fnptr_spec_cache[key]
        if len(self._fnptr_spec_cache) >= 64:
            return _safe_id(fname)
        spec_name = f"_zcs_{_safe_id(fname)}_{len(self._fnptr_spec_cache)}"
        self._fnptr_spec_cache[key] = spec_name
        self._fnptr_spec_queue.append((fname, bindings, spec_name))
        return spec_name

    def fresh(self, prefix: str) -> str:
        self._fresh_id += 1
        return f"{prefix}_{self._fresh_id}"

    def intern_str(self, s: str) -> int:
        if s in self.str_pool:
            return self.str_pool[s]
        raw = s.encode("utf-8") + b"\x00"
        addr = self.static_cursor
        self.static_cursor = _align_up(addr + len(raw), 8)
        self.str_pool[s] = addr
        for i, b in enumerate(raw):
            self.global_inits.append(f"_m.data[{addr + i}u64] = {b}u8")
        return addr

    def lift(self) -> str:
        for gv in self.unit.globals:
            gty = gv.type
            if gty.array_dims and (gty.array_dims[0] is None or gty.array_dims[0] == 0):
                if isinstance(gv.init, CInitList):
                    gty = replace(gty, array_dims=(len(gv.init.items),) + gty.array_dims[1:])
                elif isinstance(gv.init, CStrLit):
                    gty = replace(gty, array_dims=(len(gv.init.value.encode("utf-8")) + 1,) + gty.array_dims[1:])
            sz = max(1, self.layout.sizeof_type(gty))
            al = max(1, self.layout.align_of(gty))
            addr = _align_up(self.static_cursor, al)
            self.static_cursor = _align_up(addr + sz, 8)
            self.globals[gv.name] = (addr, gty)
        # Ensure all string literals are interned before emitting `_zc_flat_init_globals`
        body_blocks: List[str] = []
        for scc_fn, members, slot_types, scc_ret in self.scc_groups:
            scc_params = ["_m: &_ZcFlatMem", "_zc_fuel: u64", "_scc_tag: u32"] + [
                f"_scc_a{k}: {st}" for k, st in enumerate(slot_types)
            ]
            scc_ret_sig = f" -> {scc_ret}" if scc_ret != "void" else ""
            scc_lines: List[str] = ["#[aara(n = _zc_fuel)]", f"fn {scc_fn}({', '.join(scc_params)}){scc_ret_sig} {{"]
            dummy_em = _FlatFnEmitter(self, self.funcs[members[0]])
            if scc_ret == "void":
                scc_lines.append("    if _zc_fuel == 0u64 { _zc_flat_trap(); return }")
            else:
                scc_lines.append(f"    if _zc_fuel == 0u64 {{ _zc_flat_trap(); return {dummy_em._zero_val(scc_ret)} }}")
            scc_lines.append("    switch _scc_tag {")
            for tid, m in enumerate(members):
                em = _FlatFnEmitter(self, self.funcs[m], scc_arm=(scc_fn, tid, slot_types, scc_ret))
                scc_lines.append(em.emit())
            scc_lines.append("        _ => {}")
            scc_lines.append("    }")
            if scc_ret != "void":
                scc_lines.append(f"    return {dummy_em._zero_val(scc_ret)}")
            scc_lines.append("}")
            body_blocks.append("\n".join(scc_lines))

        for fname in self.func_order:
            if fname in self.fn_to_scc:
                scc_fn, tid, slot_types, scc_ret = self.fn_to_scc[fname]
                fn = self.funcs[fname]
                dummy_em = _FlatFnEmitter(self, fn)
                w_params = ["_m: &_ZcFlatMem"] + [
                    f"{_safe_id(p.name)}: {self.layout.scalar_zc_type(p.type)}" for p in fn.params
                ]
                orig_ret = self.layout.scalar_zc_type(fn.ret_type)
                w_ret_sig = f" -> {orig_ret}" if orig_ret != "void" else ""
                c_args = ["_m", "4096u64", f"{tid}u32"]
                for k, st in enumerate(slot_types):
                    if k < len(fn.params):
                        pt = self.layout.scalar_zc_type(fn.params[k].type)
                        c_args.append(dummy_em._coerce(_safe_id(fn.params[k].name), pt, st))
                    else:
                        c_args.append(dummy_em._zero_val(st))
                call_s = f"{scc_fn}({', '.join(c_args)})"
                if orig_ret == "void":
                    body_blocks.append(f"fn {_safe_id(fname)}({', '.join(w_params)}) {{\n    {call_s}\n}}")
                else:
                    body_blocks.append(f"fn {_safe_id(fname)}({', '.join(w_params)}){w_ret_sig} {{\n    return {dummy_em._coerce(call_s, scc_ret, orig_ret)}\n}}")
            else:
                body_blocks.append(self._emit_function(self.funcs[fname]))

        while self._fnptr_spec_queue:
            sf_orig, sf_bindings, sf_name = self._fnptr_spec_queue.pop(0)
            orig_fn = self.funcs[sf_orig]
            cfp = {orig_fn.params[k].name: tgt for k, tgt in sf_bindings if k < len(orig_fn.params)}
            em = _FlatFnEmitter(self, orig_fn, const_fn_params=cfp, spec_name=sf_name)
            body_blocks.append(em.emit())

        if self.static_cursor > 196608:
            raise CLiftError(
                f"static globals and string literals ({self.static_cursor} bytes) exceed stack/static limit (196608 bytes)",
                self.unit.filename,
            )

        init_lines = [
            f"fn _zc_flat_init_globals(_m: &_ZcFlatMem) {{",
            f"    _m.sp = {self.static_cursor}u64",
        ]
        for ln in self.global_inits:
            init_lines.append(f"    {ln}")
        init_lines.append("}")

        user_code = "\n".join(init_lines) + "\n\n" + "\n\n".join(body_blocks)
        pruned_rt = _prune_flat_runtime(user_code)
        combined = pruned_rt + "\n" + user_code
        imports = ['import "std/io"']
        if "FmtBuf" in combined or "fmt_" in combined:
            imports.append('import "std/fmt"')

        parts = [
            f"// Lifted from `{self.unit.filename}` by `zc lift --flat` (Agnostic Linear-Memory ZC, zero raw blocks, zero malloc)",
            *imports,
            "",
            pruned_rt,
            "",
            user_code,
        ]
        return format_source("\n".join(parts))

    def _emit_function(self, fn: CFuncDecl) -> str:
        em = _FlatFnEmitter(self, fn)
        return em.emit()


class _FlatFnEmitter:
    def __init__(
        self,
        L: FlatLifter,
        fn: CFuncDecl,
        scc_arm: Optional[Tuple[str, int, List[str], str]] = None,
        const_fn_params: Optional[Dict[str, str]] = None,
        spec_name: Optional[str] = None,
    ) -> None:
        self.L = L
        self.fn = fn
        self.scc_arm = scc_arm
        self.const_fn_params: Dict[str, str] = dict(const_fn_params) if const_fn_params else {}
        self.spec_name: Optional[str] = spec_name
        self.vars: Dict[str, _VarSlot] = {}
        self.pre: List[str] = []
        self._ld_cache: Dict[Tuple[str, str], str] = {}
        self._ld_cache_on: bool = False
        self.ret_zc = scc_arm[3] if scc_arm is not None else L.layout.scalar_zc_type(fn.ret_type)
        self.addr_taken: Set[str] = set()
        self.sp_saved: Optional[str] = None
        self.switch_stack: List[str] = []
        self.loop_stack: List[str] = []
        self.label_pc: Dict[str, int] = {}
        self.goto_sm_lbl: Optional[str] = None
        if fn.body is not None:
            for e in _walk_exprs(fn.body):
                if isinstance(e, CUnaryOp) and e.op == "&":
                    op = e.operand
                    while isinstance(op, CCast):
                        op = op.expr
                    if isinstance(op, CIdent):
                        self.addr_taken.add(op.name)

    def emit(self) -> str:
        is_main = self.fn.name == "main"
        is_self_rec = (self.scc_arm is None) and (self.fn.name in self.L.self_rec_funcs)
        is_sret = (not is_main) and (self.scc_arm is None) and (self.fn.ret_type.kind in ("struct", "union") and self.fn.ret_type.ptr_depth == 0 and not self.fn.ret_type.array_dims)
        self.is_sret = is_sret
        params_out: List[str] = []
        if not is_main:
            params_out.append("_m: &_ZcFlatMem")
        if is_sret:
            params_out.append("_sret: u64")
        if is_self_rec:
            params_out.append("_zc_fuel: u64")
        mutated_params: Set[str] = set()
        if self.fn.body is not None:
            for e in _walk_exprs(self.fn.body):
                if isinstance(e, CAssign) and isinstance(e.target, CIdent):
                    mutated_params.add(e.target.name)
                elif isinstance(e, CUnaryOp) and e.op in ("++", "--") and isinstance(e.operand, CIdent):
                    mutated_params.add(e.operand.name)

        for p in self.fn.params:
            pz = _safe_id(p.name)
            pt = self.L.layout.scalar_zc_type(p.type)
            if p.name in mutated_params and p.name not in self.addr_taken:
                params_out.append(f"_pin_{pz}: {pt}")
            else:
                params_out.append(f"{pz}: {pt}")
            self.vars[p.name] = _VarSlot(zc_name=pz, zc_type=pt, c_type=p.type, in_mem=False)

        if self.scc_arm is not None:
            scc_fn, tag_id, slot_types, scc_ret = self.scc_arm
            indent = "            "
            lines: List[str] = [f"        {tag_id}u32 => {{"]
            self.m_arg = "_m"
            self.sp_saved = self.L.fresh("_sp0")
            lines.append(f"{indent}{self.sp_saved}: u64 := _m.sp")
            for k, p in enumerate(self.fn.params):
                pz = _safe_id(p.name)
                pt = self.L.layout.scalar_zc_type(p.type)
                lines.append(f"{indent}{pz}: {pt} := {self._coerce(f'_scc_a{k}', slot_types[k], pt)}")
        else:
            indent = "    "
            ret_sig = f" -> {self.ret_zc}" if self.ret_zc != "void" else ""
            fn_name = self.spec_name if self.spec_name is not None else ("main" if is_main else _safe_id(self.fn.name))
            lines = (["#[aara(n = _zc_fuel)]"] if is_self_rec else []) + [f"fn {fn_name}({', '.join(params_out)}){ret_sig} {{"]

            self.m_arg = "&_m" if is_main else "_m"
            if is_main:
                lines.append("    _m: _ZcFlatMem := _ZcFlatMem { data: [0u8; 524288], sp: 16u64, heap_ptr: 196608u64, heap_end: 524288u64 }")
                lines.append("    _zc_flat_init_globals(&_m)")
                for gv in self.L.unit.globals:
                    if gv.init is not None and gv.name in self.L.globals:
                        gaddr, gty = self.L.globals[gv.name]
                        self.pre = []
                        self._emit_init_into_mem(gaddr, gty, gv.init, lines, "    ")
            else:
                if is_self_rec:
                    if self.ret_zc == "void":
                        lines.append("    if _zc_fuel == 0u64 { _zc_flat_trap(); return }")
                    else:
                        lines.append(f"    if _zc_fuel == 0u64 {{ _zc_flat_trap(); return {self._zero_val(self.ret_zc)} }}")
                self.sp_saved = self.L.fresh("_sp0")
                lines.append(f"    {self.sp_saved}: u64 := _m.sp")

            for p in self.fn.params:
                is_byval_agg = p.type.kind in ("struct", "union") and p.type.ptr_depth == 0 and not p.type.array_dims
                if p.name in mutated_params and p.name not in self.addr_taken and not is_byval_agg:
                    pz = _safe_id(p.name)
                    pt = self.L.layout.scalar_zc_type(p.type)
                    lines.append(f"    {pz}: {pt} := _pin_{pz}")

        # Promote address-taken or by-value struct/union parameters into stack copy slots
        for p in self.fn.params:
            is_byval_agg = p.type.kind in ("struct", "union") and p.type.ptr_depth == 0 and not p.type.array_dims
            if p.name in self.addr_taken or is_byval_agg:
                pz = _safe_id(p.name)
                sz = max(1, self.L.layout.sizeof_type(p.type))
                al = max(1, self.L.layout.align_of(p.type))
                slot = self.L.fresh(f"_paddr_{pz}")
                lines.append(f"{indent}{slot}: u64 := _zc_flat_alloca(_m, {sz}u64, {al}u64)")
                self._emit_store_scalar(slot, p.type, pz, self.L.layout.scalar_zc_type(p.type), lines, indent)
                self.vars[p.name] = _VarSlot(zc_name=slot, zc_type="u64", c_type=p.type, in_mem=True)

        if self.fn.body is not None:
            all_stmts = _walk_stmts(self.fn.body)
            has_goto = any(isinstance(s, (CGoto, CGotoExpr)) for s in all_stmts)
            if has_goto:
                body_tmp: List[str] = []
                self._emit_body_with_goto_sm(self.fn.body.stmts, body_tmp)
                if indent != "    ":
                    for bl in body_tmp:
                        lines.append(f"        {bl}")
                else:
                    lines.extend(body_tmp)
            else:
                for st in self.fn.body.stmts:
                    for sl in self._emit_stmt(st):
                        lines.append(f"{indent}{sl}")

        if self.ret_zc == "void" and self.sp_saved is not None:
            lines.append(f"{indent}_m.sp = {self.sp_saved}")
        elif self.ret_zc != "void" and (not lines[-1].strip().startswith("return ")):
            if self.sp_saved is not None:
                lines.append(f"{indent}_m.sp = {self.sp_saved}")
            lines.append(f"{indent}return {self._zero_val(self.ret_zc)}")
        if self.sp_saved is not None and not any("_zc_flat_alloca" in ln for ln in lines):
            sp_decl = f"{self.sp_saved}: u64 := _m.sp"
            sp_rest = f"_m.sp = {self.sp_saved}"
            lines = [ln for ln in lines if ln.strip() not in (sp_decl, sp_rest)]
        lines.append("        }" if self.scc_arm is not None else "}")
        return "\n".join(lines)

    def _zero_val(self, zc_ty: str) -> str:
        if zc_ty == "bool":
            return "false"
        if zc_ty in ("f32", "f64"):
            return f"0.0{zc_ty}" if zc_ty == "f32" else "0.0"
        if zc_ty.startswith("u") or zc_ty.startswith("i"):
            return f"0{zc_ty}"
        return "0i64"

    def _coerce(self, val: str, src_ty: str, dst_ty: str) -> str:
        if src_ty == dst_ty or dst_ty == "void":
            return val
        if dst_ty == "bool":
            return f"({val} != {self._zero_val(src_ty)})"
        if src_ty == "bool":
            return f"(({val}) ? 1{dst_ty} : 0{dst_ty})" if dst_ty[0] in ("i", "u") else val
        if dst_ty in ("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"):
            return f"{dst_ty}({val})"
        return val

    @staticmethod
    def _expr_is_load_cse_safe(expr: Optional[CExpr]) -> bool:
        if expr is None:
            return False
        for e in _walk_exprs(CExprStmt(expr)):
            if isinstance(e, (CCall, CAssign, CTernary, CComma, CStmtExpr)):
                return False
            if isinstance(e, CUnaryOp) and e.op in ("++", "--", "post++", "post--"):
                return False
            if isinstance(e, CBinOp) and e.op in ("&&", "||"):
                return False
        return True

    def _match_counted_for(self, stmt: CFor) -> Optional[Tuple[str, CType, str, int, int]]:
        if not isinstance(stmt.init, CVarDecl) or stmt.init.is_static or stmt.init.init is None:
            return None
        vname = stmt.init.name
        if vname in self.addr_taken or vname in self.vars:
            return None
        cty = stmt.init.type
        if cty.ptr_depth != 0 or cty.array_dims:
            return None
        zc_ty = self.L.layout.scalar_zc_type(cty)
        if zc_ty not in ("i32", "i64", "u32", "u64"):
            return None
        lo = self.L.layout.eval_const(stmt.init.init)
        if lo is None or (zc_ty.startswith("u") and lo < 0):
            return None
        if not (isinstance(stmt.cond, CBinOp) and stmt.cond.op in ("<", "<=")):
            return None
        if not (isinstance(stmt.cond.left, CIdent) and stmt.cond.left.name == vname):
            return None
        hi = self.L.layout.eval_const(stmt.cond.right)
        if hi is None:
            return None
        end_v = hi if stmt.cond.op == "<" else hi + 1
        if end_v < lo or (end_v - lo) > 1048576:
            return None
        if zc_ty.startswith("u") and end_v < 0:
            return None
        # Step must be exact unit increment: v++, ++v, v += 1, or v = v + 1
        st = stmt.step
        is_inc = False
        if isinstance(st, CUnaryOp) and st.op in ("++", "post++") and isinstance(st.operand, CIdent) and st.operand.name == vname:
            is_inc = True
        elif isinstance(st, CAssign) and isinstance(st.target, CIdent) and st.target.name == vname:
            if st.op == "+=" and self.L.layout.eval_const(st.value) == 1:
                is_inc = True
            elif st.op == "=" and isinstance(st.value, CBinOp) and st.value.op == "+":
                l_id = isinstance(st.value.left, CIdent) and st.value.left.name == vname and self.L.layout.eval_const(st.value.right) == 1
                r_id = isinstance(st.value.right, CIdent) and st.value.right.name == vname and self.L.layout.eval_const(st.value.left) == 1
                is_inc = l_id or r_id
        if not is_inc:
            return None
        # Reject if body mutates or takes the address of `vname`
        if stmt.body is not None:
            for e in _walk_exprs(stmt.body):
                if isinstance(e, CAssign) and isinstance(e.target, CIdent) and e.target.name == vname:
                    return None
                if isinstance(e, CUnaryOp) and e.op in ("++", "--", "post++", "post--", "&") and isinstance(e.operand, CIdent) and e.operand.name == vname:
                    return None
        return (vname, cty, zc_ty, lo, end_v)

    def _emit_load_scalar(self, addr: str, ty: CType) -> Tuple[str, str]:
        if ty.ptr_depth == 0 and (ty.array_dims or ty.kind in ("struct", "union")):
            return addr, "u64"
        zc_ty = self.L.layout.scalar_zc_type(ty)
        if self._ld_cache_on and zc_ty in ("bool", "u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64"):
            ckey = (addr, zc_ty)
            hit = self._ld_cache.get(ckey)
            if hit is not None:
                return hit, zc_ty
            tmp = self.L.fresh("_ldc")
            if zc_ty == "bool":
                self.pre.append(f"{tmp}: bool := (_zc_ld_u8({self.m_arg}, {addr}) != 0u8)")
            else:
                self.pre.append(f"{tmp}: {zc_ty} := _zc_ld_{zc_ty}({self.m_arg}, {addr})")
            self._ld_cache[ckey] = tmp
            return tmp, zc_ty
        if zc_ty == "bool":
            return f"(_zc_ld_u8({self.m_arg}, {addr}) != 0u8)", "bool"
        if zc_ty in ("u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64"):
            return f"_zc_ld_{zc_ty}({self.m_arg}, {addr})", zc_ty
        return f"_zc_ld_u64({self.m_arg}, {addr})", "u64"

    def _emit_store_scalar(self, addr: str, ty: CType, val: str, val_ty: str, out: List[str], indent: str = "") -> None:
        zc_ty = self.L.layout.scalar_zc_type(ty)
        if zc_ty == "bool":
            cv = f"(({val}) ? 1u8 : 0u8)"
            out.append(f"{indent}_zc_st_u8({self.m_arg}, {addr}, {cv})")
            return
        if ty.kind in ("struct", "union") and ty.ptr_depth == 0 and not ty.array_dims:
            sz = max(1, self.L.layout.sizeof_type(ty))
            out.append(f"{indent}_ := _zc_flat_memcpy({self.m_arg}, {addr}, {self._coerce(val, val_ty, 'u64')}, {sz}u64)")
            return
        if zc_ty in ("u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "f32", "f64"):
            cv = self._coerce(val, val_ty, zc_ty)
            out.append(f"{indent}_zc_st_{zc_ty}({self.m_arg}, {addr}, {cv})")
            return
        out.append(f"{indent}_zc_st_u64({self.m_arg}, {addr}, {self._coerce(val, val_ty, 'u64')})")

    def _emit_bitfield_load(self, addr: str, ty: CType, bit_off: int, bit_w: int) -> Tuple[str, str]:
        zc_ty = self.L.layout.scalar_zc_type(ty)
        sz = max(1, self.L.layout.sizeof_type(ty))
        uty = "u8" if sz == 1 else ("u16" if sz == 2 else ("u32" if sz == 4 else "u64"))
        ubits = sz * 8
        raw = f"_zc_ld_{uty}({self.m_arg}, {addr})"
        mask = (1 << bit_w) - 1
        extracted = f"(({raw} >> {bit_off}{uty}) & {mask}{uty})"
        if zc_ty.startswith("i") and bit_w < ubits:
            shift = ubits - bit_w
            st = "i8" if sz == 1 else ("i16" if sz == 2 else ("i32" if sz == 4 else "i64"))
            return f"({zc_ty}(({st}({extracted} << {shift}{uty})) >> {shift}{st}))", zc_ty
        return self._coerce(extracted, uty, zc_ty), zc_ty

    def _emit_bitfield_store(self, addr: str, ty: CType, bit_off: int, bit_w: int, val: str, val_ty: str, out: List[str], indent: str = "") -> None:
        sz = max(1, self.L.layout.sizeof_type(ty))
        uty = "u8" if sz == 1 else ("u16" if sz == 2 else ("u32" if sz == 4 else "u64"))
        mask = (1 << bit_w) - 1
        shifted_mask = mask << bit_off
        full_mask = (1 << (sz * 8)) - 1
        inv_mask = full_mask ^ shifted_mask
        cur = f"_zc_ld_{uty}({self.m_arg}, {addr})"
        v_u = self._coerce(val, val_ty, uty)
        new_val = f"(({cur} & {inv_mask}{uty}) | (({v_u} & {mask}{uty}) << {bit_off}{uty}))"
        out.append(f"{indent}_zc_st_{uty}({self.m_arg}, {addr}, {new_val})")

    def _member_bitfield_info(self, expr: CMember) -> Optional[Tuple[str, CType, int, int]]:
        bt = self._infer_ctype(expr.base)
        if bt is None:
            return None
        st_ty = replace(bt, ptr_depth=bt.ptr_depth - 1) if (expr.is_arrow and bt.ptr_depth > 0) else bt
        bi = self.L.layout.bitfield_info(st_ty, expr.field)
        if bi is None or bi[2] is None or bi[3] is None:
            return None
        if expr.is_arrow or isinstance(expr.base, CCall):
            base_a, base_t = self._emit_expr(expr.base)
            base_a = self._coerce(base_a, base_t, "u64")
        else:
            base_a, _ = self._emit_addr(expr.base)
        off, fty, bit_off, bit_w = bi
        addr = f"({base_a} +% {off}u64)" if off else base_a
        return addr, fty, bit_off, bit_w

    def _resolve_struct_init_items(self, ty: CType, init: CInitList) -> List[Tuple[str, CExpr]]:
        fields = [f for f in self.L.layout._fields_of(ty) if f.name or f.bitfield_width is None]
        name_to_idx = {f.name: i for i, f in enumerate(fields) if f.name}
        pos_idx = 0
        out: List[Tuple[str, CExpr]] = []
        for idx, item in enumerate(init.items):
            desig = init.designators[idx] if idx < len(init.designators) else ""
            if desig.startswith("."):
                fname = desig[1:].split(".", 1)[0]
                if fname in name_to_idx:
                    pos_idx = name_to_idx[fname]
                    out.append((fname, item))
                    pos_idx += 1
                    continue
            if pos_idx < len(fields):
                fname = fields[pos_idx].name
                if fname:
                    out.append((fname, item))
                pos_idx += 1
        return out

    def _emit_init_into_mem(self, base_addr: int, ty: CType, init: CExpr, out: List[str], indent: str) -> None:
        if isinstance(init, CStrLit) and ty.array_dims and ty.ptr_depth == 0:
            raw = init.value.encode("utf-8") + b"\x00"
            max_n = self.L.layout.sizeof_type(ty)
            if max_n > 0:
                raw = raw[:max_n]
            for i, b in enumerate(raw):
                out.append(f"{indent}_zc_st_u8({self.m_arg}, {base_addr + i}u64, {b}u8)")
            return
        if isinstance(init, CInitList):
            if ty.array_dims:
                elem_ty = replace(ty, array_dims=())
                esz = self.L.layout.sizeof_type(elem_ty)
                if esz == 1 and elem_ty.ptr_depth == 0 and elem_ty.kind not in ("struct", "union", "bool"):
                    vals: List[Optional[int]] = [self.L.layout.eval_const(it) for it in init.items]
                    if vals and all(v is not None for v in vals):
                        raw = bytes((int(v) & 0xFF) for v in vals if v is not None)
                        off = 0
                        n_raw = len(raw)
                        while off + 8 <= n_raw:
                            w = int.from_bytes(raw[off:off + 8], "little")
                            if w != 0:
                                out.append(f"{indent}_zc_st_u64({self.m_arg}, {base_addr + off}u64, {w}u64)")
                            off += 8
                        while off < n_raw:
                            b = raw[off]
                            if b != 0:
                                out.append(f"{indent}_zc_st_u8({self.m_arg}, {base_addr + off}u64, {b}u8)")
                            off += 1
                        return
                for idx, item in enumerate(init.items):
                    if isinstance(item, CIntLit) and item.value == 0:
                        continue
                    self._emit_init_into_mem(base_addr + idx * esz, elem_ty, item, out, indent)
                return
            if ty.kind in ("struct", "union"):
                for fname, item in self._resolve_struct_init_items(ty, init):
                    bi = self.L.layout.bitfield_info(ty, fname)
                    if bi is not None:
                        off, fty, bit_off, bit_w = bi
                        if bit_off is not None and bit_w is not None:
                            self.pre = []
                            v, vt = self._emit_expr(item)
                            for pl in self.pre:
                                out.append(f"{indent}{pl}")
                            self.pre = []
                            self._emit_bitfield_store(f"{base_addr + off}u64", fty, bit_off, bit_w, v, vt, out, indent)
                        else:
                            self._emit_init_into_mem(base_addr + off, fty, item, out, indent)
                return
        v, vt = self._emit_expr(init)
        for p in self.pre:
            out.append(f"{indent}{p}")
        self.pre = []
        self._emit_store_scalar(f"{base_addr}u64", ty, v, vt, out, indent)

    def _infer_ctype(self, expr: CExpr) -> Optional[CType]:
        if isinstance(expr, CCast):
            return expr.target_type
        if isinstance(expr, CIdent):
            if expr.name in self.vars:
                return self.vars[expr.name].c_type
            if expr.name in self.L.globals:
                return self.L.globals[expr.name][1]
        if isinstance(expr, CMember):
            bt = self._infer_ctype(expr.base)
            if bt is not None:
                if expr.is_arrow and bt.is_pointer:
                    bt = bt.pointee()
                fi = self.L.layout.field_info(bt, expr.field)
                if fi is not None:
                    return fi[1]
        if isinstance(expr, CIndex):
            bt = self._infer_ctype(expr.base)
            if bt is not None:
                if bt.array_dims:
                    return replace(bt, array_dims=bt.array_dims[1:])
                if bt.ptr_depth > 0:
                    return replace(bt, ptr_depth=bt.ptr_depth - 1)
        if isinstance(expr, CUnaryOp) and expr.op == "*":
            bt = self._infer_ctype(expr.operand)
            if bt is not None:
                if bt.ptr_depth > 0:
                    return replace(bt, ptr_depth=bt.ptr_depth - 1)
                if bt.array_dims:
                    return replace(bt, array_dims=bt.array_dims[1:])
        if isinstance(expr, CUnaryOp) and expr.op == "&":
            bt = self._infer_ctype(expr.operand)
            if bt is not None:
                return replace(bt, ptr_depth=bt.ptr_depth + 1)
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent) and expr.callee.name in self.L.funcs:
            return self.L.funcs[expr.callee.name].ret_type
        return None

    def _emit_addr(self, expr: CExpr) -> Tuple[str, CType]:
        if isinstance(expr, CIdent):
            if expr.name in self.vars:
                v = self.vars[expr.name]
                if v.in_mem:
                    return v.zc_name, v.c_type
                raise CLiftError(f"cannot take address of register `{expr.name}`", filename=self.L.unit.filename)
            if expr.name in self.L.globals:
                gaddr, gty = self.L.globals[expr.name]
                return f"{gaddr}u64", gty
        if isinstance(expr, CUnaryOp) and expr.op == "*":
            av, at = self._emit_expr(expr.operand)
            pt = self._infer_ctype(expr.operand)
            if pt is not None and pt.ptr_depth > 0:
                elem = replace(pt, ptr_depth=pt.ptr_depth - 1)
            elif pt is not None and pt.array_dims:
                elem = replace(pt, array_dims=pt.array_dims[1:])
            else:
                elem = CType.prim("u8")
            return self._coerce(av, at, "u64"), elem
        if isinstance(expr, CMember):
            if expr.is_arrow:
                base_a, base_t = self._emit_expr(expr.base)
                base_a = self._coerce(base_a, base_t, "u64")
                bt = self._infer_ctype(expr.base)
                st_ty = replace(bt, ptr_depth=bt.ptr_depth - 1) if (bt is not None and bt.ptr_depth > 0) else (bt or CType.prim("u8"))
            elif isinstance(expr.base, CCall):
                base_a, base_t = self._emit_expr(expr.base)
                base_a = self._coerce(base_a, base_t, "u64")
                st_ty = self._infer_ctype(expr.base) or CType.prim("u8")
            else:
                base_a, st_ty = self._emit_addr(expr.base)
            fi = self.L.layout.field_info(st_ty, expr.field)
            if fi is None:
                raise CLiftError(f"unknown field `{expr.field}` in flat layout", filename=self.L.unit.filename)
            off, fty = fi
            return (f"({base_a} +% {off}u64)" if off else base_a), fty
        if isinstance(expr, CIndex):
            bt = self._infer_ctype(expr.base)
            is_reg_param = isinstance(expr.base, CIdent) and expr.base.name in self.vars and not self.vars[expr.base.name].in_mem
            if bt is not None and bt.array_dims and not is_reg_param:
                base_a, _ = self._emit_addr(expr.base)
                elem_ty = replace(bt, array_dims=bt.array_dims[1:])
            else:
                bv, bvt = self._emit_expr(expr.base)
                base_a = self._coerce(bv, bvt, "u64")
                if bt is not None and bt.array_dims:
                    elem_ty = replace(bt, array_dims=bt.array_dims[1:])
                elif bt is not None and bt.ptr_depth > 0:
                    elem_ty = replace(bt, ptr_depth=bt.ptr_depth - 1)
                else:
                    elem_ty = CType.prim("u8")
            iv, it = self._emit_expr(expr.index)
            esz = max(1, self.L.layout.sizeof_type(elem_ty))
            return f"({base_a} +% (u64({iv}) *% {esz}u64))", elem_ty
        raise CLiftError(f"unsupported lvalue `{type(expr).__name__}` in flat mode", filename=self.L.unit.filename)

    def _emit_stmt(self, stmt: CStmt) -> List[str]:
        self.pre = []
        if isinstance(stmt, CEmptyStmt):
            return []
        if isinstance(stmt, CBlock):
            saved_vars = dict(self.vars) if self.goto_sm_lbl is None else None
            out: List[str] = []
            for s in stmt.stmts:
                out.extend(self._emit_stmt(s))
            if saved_vars is not None:
                self.vars = saved_vars
            return out
        if isinstance(stmt, CVarDecl):
            ty = stmt.type
            if ty.array_dims and (ty.array_dims[0] is None or ty.array_dims[0] == 0):
                if isinstance(stmt.init, CInitList):
                    ty = replace(ty, array_dims=(len(stmt.init.items),) + ty.array_dims[1:])
                elif isinstance(stmt.init, CStrLit):
                    ty = replace(ty, array_dims=(len(stmt.init.value.encode("utf-8")) + 1,) + ty.array_dims[1:])
            sz = max(1, self.L.layout.sizeof_type(ty))
            al = max(1, self.L.layout.align_of(ty))
            if getattr(stmt, "is_static", False):
                addr = _align_up(self.L.static_cursor, al)
                self.L.static_cursor = _align_up(addr + sz, 8)
                self.vars[stmt.name] = _VarSlot(zc_name=f"{addr}u64", zc_type="u64", c_type=ty, in_mem=True)
                if stmt.init is not None:
                    saved_m = self.m_arg
                    saved_pre = self.pre
                    self.m_arg = "_m"
                    self.pre = []
                    self._emit_init_into_mem(addr, ty, stmt.init, self.L.global_inits, "")
                    self.m_arg = saved_m
                    self.pre = saved_pre
                return []
            already = stmt.name in self.vars
            if stmt.name in self.addr_taken or ty.array_dims or (ty.kind in ("struct", "union") and ty.ptr_depth == 0):
                addr_v = self.vars[stmt.name].zc_name if already else _safe_id(stmt.name)
                out = [] if already else [f"{addr_v}: u64 := _zc_flat_alloca({self.m_arg}, {sz}u64, {al}u64)"]
                self.vars[stmt.name] = _VarSlot(zc_name=addr_v, zc_type="u64", c_type=ty, in_mem=True)
                if stmt.init is not None:
                    self._emit_dyn_init(addr_v, ty, stmt.init, out)
                elif not already:
                    out.append(f"_ := _zc_flat_memset({self.m_arg}, {addr_v}, 0u8, {sz}u64)")
                return out
            zc_ty = self.L.layout.scalar_zc_type(ty)
            zv = self.vars[stmt.name].zc_name if already else _safe_id(stmt.name)
            self.vars[stmt.name] = _VarSlot(zc_name=zv, zc_type=zc_ty, c_type=ty, in_mem=False)
            if stmt.init is None:
                return [] if already else [f"{zv}: {zc_ty} := {self._zero_val(zc_ty)}"]
            use_cse = self._expr_is_load_cse_safe(stmt.init)
            if use_cse:
                self._ld_cache.clear()
                self._ld_cache_on = True
            try:
                iv, it = self._emit_expr(stmt.init)
            finally:
                self._ld_cache_on = False
                self._ld_cache.clear()
            out = list(self.pre)
            self.pre = []
            if already:
                out.append(f"{zv} = {self._coerce(iv, it, zc_ty)}")
            else:
                out.append(f"{zv}: {zc_ty} := {self._coerce(iv, it, zc_ty)}")
            return out
        if isinstance(stmt, CExprStmt):
            v, _ = self._emit_expr(stmt.expr)
            out = list(self.pre)
            self.pre = []
            if isinstance(stmt.expr, (CAssign, CCall, CUnaryOp)) and not out:
                out.append(f"_ := {v}")
            elif isinstance(stmt.expr, CCall) and not any(v in ln for ln in out):
                out.append(f"_ := {v}")
            return out
        if isinstance(stmt, CReturn):
            out: List[str] = []
            if stmt.value is not None:
                use_cse = self._expr_is_load_cse_safe(stmt.value)
                if use_cse:
                    self._ld_cache.clear()
                    self._ld_cache_on = True
                try:
                    rv, rt = self._emit_expr(stmt.value)
                finally:
                    self._ld_cache_on = False
                    self._ld_cache.clear()
                out.extend(self.pre)
                self.pre = []
                if self.ret_zc == "void":
                    out.append(f"_ := {rv}")
                    if self.sp_saved is not None:
                        out.append(f"_m.sp = {self.sp_saved}")
                    out.append("return")
                    return out
                ret_expr = self._coerce(rv, rt, self.ret_zc)
                if getattr(self, "is_sret", False):
                    sz = max(1, self.L.layout.sizeof_type(self.fn.ret_type))
                    out.append(f"_ := _zc_flat_memcpy(_m, _sret, {ret_expr}, {sz}u64)")
                    if self.sp_saved is not None:
                        out.append(f"_m.sp = {self.sp_saved}")
                    out.append("return _sret")
                    return out
                if self.sp_saved is not None:
                    tmp = self.L.fresh("_retv")
                    out.append(f"{tmp}: {self.ret_zc} := {ret_expr}")
                    out.append(f"_m.sp = {self.sp_saved}")
                    out.append(f"return {tmp}")
                else:
                    out.append(f"return {ret_expr}")
                return out
            if self.sp_saved is not None:
                out.append(f"_m.sp = {self.sp_saved}")
            out.append("return")
            return out
        if isinstance(stmt, CIf):
            cv, ct = self._emit_expr(stmt.cond)
            out = list(self.pre)
            self.pre = []
            out.append(f"if {self._coerce(cv, ct, 'bool')} {{")
            for sl in self._emit_stmt(stmt.then_branch):
                out.append(f"    {sl}")
            if stmt.else_branch is not None:
                out.append("} else {")
                for sl in self._emit_stmt(stmt.else_branch):
                    out.append(f"    {sl}")
            out.append("}")
            return out
        if isinstance(stmt, (CWhile, CDoWhile)):
            lv = self.L.fresh("_lp")
            lp_lbl = self.L.fresh("_lpl")
            lpsp = self.L.fresh("_lpsp")
            loop_inner: List[str] = []
            if isinstance(stmt, CWhile):
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                for p in self.pre:
                    loop_inner.append(f"    {p}")
                self.pre = []
                loop_inner.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ stop }}")
            self.switch_stack.append("")
            self.loop_stack.append(lp_lbl)
            for sl in self._emit_stmt(stmt.body):
                loop_inner.append(f"    {sl}")
            self.loop_stack.pop()
            self.switch_stack.pop()
            if isinstance(stmt, CDoWhile):
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                for p in self.pre:
                    loop_inner.append(f"    {p}")
                self.pre = []
                loop_inner.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ stop }}")
            needs_sp = any("_zc_flat_alloca" in sl for sl in loop_inner)
            out: List[str] = []
            if needs_sp:
                out.append(f"{lpsp}: u64 := _m.sp")
            out.append(f"{lp_lbl}: for {lv} in 0..1048577 {{")
            out.append(f"    if {lv} == 1048576 {{ _zc_flat_trap() }}")
            if needs_sp:
                out.append(f"    _m.sp = {lpsp}")
            out.extend(loop_inner)
            out.append("}")
            if needs_sp:
                out.append(f"_m.sp = {lpsp}")
            return out
        if isinstance(stmt, CFor):
            # Fast-path: canonical counted `for (T v = lo; v < hi; v++)` -> native ZC `for v in lo..hi`
            # (zero extra induction variable, zero fuel-trap branch, still AARA-proven bounded)
            counted = self._match_counted_for(stmt)
            if counted is not None:
                c_name, c_ty, zc_ty, lo_v, end_v = counted
                lp_lbl = self.L.fresh("_frl")
                lpsp = self.L.fresh("_frsp")
                zv = _safe_id(c_name)
                saved_var = self.vars.get(c_name)
                self.vars[c_name] = _VarSlot(zc_name=zv, zc_type=zc_ty, c_type=c_ty, in_mem=False)
                loop_inner = []
                self.switch_stack.append("")
                self.loop_stack.append(lp_lbl)
                for sl in self._emit_stmt(stmt.body):
                    loop_inner.append(f"    {sl}")
                self.loop_stack.pop()
                self.switch_stack.pop()
                if saved_var is None:
                    self.vars.pop(c_name, None)
                else:
                    self.vars[c_name] = saved_var
                needs_sp = any("_zc_flat_alloca" in sl for sl in loop_inner)
                out = []
                if needs_sp:
                    out.append(f"{lpsp}: u64 := _m.sp")
                out.append(f"{lp_lbl}: for {zv} in {lo_v}{zc_ty}..{end_v}{zc_ty} {{")
                if needs_sp:
                    out.append(f"    _m.sp = {lpsp}")
                out.extend(loop_inner)
                out.append("}")
                if needs_sp:
                    out.append("_m.sp = " + lpsp)
                return out
            out = []
            if isinstance(stmt.init, CStmt):
                out.extend(self._emit_stmt(stmt.init))
            elif isinstance(stmt.init, CExpr):
                out.extend(self._emit_stmt(CExprStmt(stmt.init)))
            lv = self.L.fresh("_fr")
            lp_lbl = self.L.fresh("_frl")
            lpsp = self.L.fresh("_frsp")
            has_cont = stmt.step is not None and stmt.body is not None and any(isinstance(s, CContinue) for s in _walk_stmts(stmt.body))
            ff = self.L.fresh("_ff") if has_cont else ""
            if has_cont:
                out.append(f"{ff}: bool := true")
            loop_inner = []
            if has_cont:
                loop_inner.append(f"    if !{ff} {{")
                for sl in self._emit_stmt(CExprStmt(stmt.step)):
                    loop_inner.append(f"        {sl}")
                loop_inner.append("    }")
                loop_inner.append(f"    {ff} = false")
            if stmt.cond is not None:
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                for p in self.pre:
                    loop_inner.append(f"    {p}")
                self.pre = []
                loop_inner.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ stop }}")
            self.switch_stack.append("")
            self.loop_stack.append(lp_lbl)
            for sl in self._emit_stmt(stmt.body):
                loop_inner.append(f"    {sl}")
            self.loop_stack.pop()
            self.switch_stack.pop()
            if stmt.step is not None and not has_cont:
                for sl in self._emit_stmt(CExprStmt(stmt.step)):
                    loop_inner.append(f"    {sl}")
            needs_sp = any("_zc_flat_alloca" in sl for sl in loop_inner)
            if needs_sp:
                out.append(f"{lpsp}: u64 := _m.sp")
            out.append(f"{lp_lbl}: for {lv} in 0..1048577 {{")
            out.append(f"    if {lv} == 1048576 {{ _zc_flat_trap() }}")
            if needs_sp:
                out.append(f"    _m.sp = {lpsp}")
            out.extend(loop_inner)
            out.append("}")
            if needs_sp:
                out.append("_m.sp = " + lpsp)
            return out
        if isinstance(stmt, CSwitch):
            sv, _ = self._emit_expr(stmt.expr)
            out = list(self.pre)
            self.pre = []
            sw_val = self.L.fresh("_swv")
            sw_fall = self.L.fresh("_swf")
            sw_lbl = self.L.fresh("_swl")
            out.append(f"{sw_val}: i64 := i64({sv})")
            out.append(f"{sw_fall}: bool := false")
            out.append(f"{sw_lbl}: for _sw_once in 0..1 {{")
            self.switch_stack.append(sw_lbl)
            # Emit non-default cases first, then default if present
            non_def = [c for c in stmt.cases if c.value is not None]
            defs = [c for c in stmt.cases if c.value is None]
            for c in non_def:
                cv, _ = self._emit_expr(c.value)
                cond_s = f"({sw_val} == i64({cv}))"
                out.append(f"    if {sw_fall} || ({cond_s}) {{")
                out.append(f"        {sw_fall} = true")
                saved_case = dict(self.vars) if self.goto_sm_lbl is None else None
                for st in c.stmts:
                    for sl in self._emit_stmt(st):
                        out.append(f"        {sl}")
                if saved_case is not None:
                    self.vars = saved_case
                out.append("    }")
            for c in defs:
                out.append(f"    if true {{")
                out.append(f"        {sw_fall} = true")
                saved_case = dict(self.vars) if self.goto_sm_lbl is None else None
                for st in c.stmts:
                    for sl in self._emit_stmt(st):
                        out.append(f"        {sl}")
                if saved_case is not None:
                    self.vars = saved_case
                out.append("    }")
            self.switch_stack.pop()
            out.append("}")
            return out
        if isinstance(stmt, CBreak):
            if self.switch_stack and self.switch_stack[-1]:
                return [f"stop {self.switch_stack[-1]}"]
            return ["stop"]
        if isinstance(stmt, CContinue):
            if self.switch_stack and self.switch_stack[-1] and self.loop_stack:
                return [f"next {self.loop_stack[-1]}"]
            return ["next"]
        if isinstance(stmt, CLabel):
            return self._emit_stmt(stmt.stmt) if stmt.stmt is not None else []
        if isinstance(stmt, CGoto):
            if self.goto_sm_lbl is not None and stmt.label in self.label_pc:
                return [f"_zc_pc = {self.label_pc[stmt.label]}i32", f"next {self.goto_sm_lbl}"]
            raise CLiftError(f"unresolved goto `{stmt.label}` in flat mode", filename=self.L.unit.filename)
        if isinstance(stmt, CGotoExpr):
            if self.goto_sm_lbl is not None:
                tv, _ = self._emit_expr(stmt.target)
                out = list(self.pre)
                self.pre = []
                out.append(f"_zc_pc = i32({tv})")
                out.append(f"next {self.goto_sm_lbl}")
                return out
            raise CLiftError("computed goto outside state machine", filename=self.L.unit.filename)
        raise CLiftError(f"unsupported statement `{type(stmt).__name__}` in flat mode", filename=self.L.unit.filename)

    def _emit_body_with_goto_sm(self, stmts: Sequence[CStmt], lines: List[str]) -> None:
        # 1. Assign PC to every CLabel and hoist all CVarDecl slots
        pc_next = 1
        for s in _walk_stmts(self.fn.body):
            if isinstance(s, CLabel) and s.name not in self.label_pc:
                self.label_pc[s.name] = pc_next
                pc_next += 1
        for s in _walk_stmts(self.fn.body):
            if isinstance(s, CVarDecl) and s.name not in self.vars:
                ty = s.type
                sz = max(1, self.L.layout.sizeof_type(ty))
                al = max(1, self.L.layout.align_of(ty))
                if s.name in self.addr_taken or ty.array_dims or ty.kind in ("struct", "union"):
                    addr_v = _safe_id(s.name)
                    lines.append(f"    {addr_v}: u64 := _zc_flat_alloca({self.m_arg}, {sz}u64, {al}u64)")
                    lines.append(f"    _ := _zc_flat_memset({self.m_arg}, {addr_v}, 0u8, {sz}u64)")
                    self.vars[s.name] = _VarSlot(zc_name=addr_v, zc_type="u64", c_type=ty, in_mem=True)
                else:
                    zc_ty = self.L.layout.scalar_zc_type(ty)
                    zv = _safe_id(s.name)
                    lines.append(f"    {zv}: {zc_ty} := {self._zero_val(zc_ty)}")
                    self.vars[s.name] = _VarSlot(zc_name=zv, zc_type=zc_ty, c_type=ty, in_mem=False)

        # 2. Split top-level stmts at CLabels into state blocks
        blocks: List[Tuple[int, List[CStmt]]] = [(0, [])]
        for st in stmts:
            if isinstance(st, CLabel):
                lpc = self.label_pc[st.name]
                blocks.append((lpc, [st.stmt] if st.stmt is not None else []))
            else:
                blocks[-1][1].append(st)

        sm_lbl = self.L.fresh("_zc_sm")
        self.goto_sm_lbl = sm_lbl
        lines.append("    _zc_pc: i32 := 0i32")
        lines.append(f"    {sm_lbl}: for _zc_step in 0..1048577 {{")
        lines.append("        if _zc_step == 1048576 { _zc_flat_trap() }")
        lines.append("        switch _zc_pc {")
        for idx, (bpc, bstms) in enumerate(blocks):
            next_pc = blocks[idx + 1][0] if idx + 1 < len(blocks) else -1
            lines.append(f"            {bpc}i32 => {{")
            for st in bstms:
                for sl in self._emit_stmt(st):
                    lines.append(f"                {sl}")
            lines.append(f"                _zc_pc = {next_pc}i32")
            lines.append("            }")
        lines.append(f"            _ => {{ stop {sm_lbl} }}")
        lines.append("        }")
        lines.append("    }")
        self.goto_sm_lbl = None

    def _emit_dyn_init(self, addr_expr: str, ty: CType, init: CExpr, out: List[str]) -> None:
        if isinstance(init, CStrLit) and ty.array_dims and ty.ptr_depth == 0:
            raw = init.value.encode("utf-8") + b"\x00"
            max_n = self.L.layout.sizeof_type(ty)
            if max_n > 0:
                raw = raw[:max_n]
            for i, b in enumerate(raw):
                out.append(f"_zc_st_u8({self.m_arg}, ({addr_expr} +% {i}u64), {b}u8)")
            return
        saved_pre = self.pre
        if isinstance(init, CInitList):
            if ty.array_dims:
                elem_ty = replace(ty, array_dims=())
                esz = self.L.layout.sizeof_type(elem_ty)
                for idx, item in enumerate(init.items):
                    self._emit_dyn_init(f"({addr_expr} +% {idx * esz}u64)", elem_ty, item, out)
                self.pre = saved_pre
                return
            if ty.kind in ("struct", "union"):
                for fname, item in self._resolve_struct_init_items(ty, init):
                    bi = self.L.layout.bitfield_info(ty, fname)
                    if bi is not None:
                        off, fty, bit_off, bit_w = bi
                        faddr = f"({addr_expr} +% {off}u64)"
                        if bit_off is not None and bit_w is not None:
                            self.pre = []
                            v, vt = self._emit_expr(item)
                            out.extend(self.pre)
                            self.pre = []
                            self._emit_bitfield_store(faddr, fty, bit_off, bit_w, v, vt, out)
                        else:
                            self._emit_dyn_init(faddr, fty, item, out)
                self.pre = saved_pre
                return
        self.pre = []
        v, vt = self._emit_expr(init)
        out.extend(self.pre)
        self.pre = saved_pre
        self._emit_store_scalar(addr_expr, ty, v, vt, out)

    def _emit_expr(self, expr: CExpr) -> Tuple[str, str]:
        if isinstance(expr, CIntLit):
            if expr.is_unsigned:
                return f"{expr.value}u64" if expr.value > 0xFFFFFFFF else f"{expr.value}u32", ("u64" if expr.value > 0xFFFFFFFF else "u32")
            return (f"{expr.value}i64", "i64") if (expr.value < -2147483648 or expr.value > 2147483647) else (f"{expr.value}i32", "i32")
        if isinstance(expr, CFloatLit):
            raw_f = expr.raw.rstrip("lLfF")
            if raw_f.startswith("."):
                raw_f = "0" + raw_f
            if raw_f.endswith("."):
                raw_f = raw_f + "0"
            raw_f = raw_f.replace(".e", ".0e").replace(".E", ".0E")
            if "." not in raw_f and "e" not in raw_f and "E" not in raw_f:
                raw_f = raw_f + ".0"
            return (f"{raw_f}f32", "f32") if expr.is_f32 else (raw_f, "f64")
        if isinstance(expr, CCharLit):
            return f"{expr.value}i32", "i32"
        if isinstance(expr, CStrLit):
            addr = self.L.intern_str(expr.value)
            return f"{addr}u64", "u64"
        if isinstance(expr, CIdent):
            if expr.name == "NULL":
                return "0u64", "u64"
            if expr.name in self.L.layout.enum_consts:
                return f"{self.L.layout.enum_consts[expr.name]}i32", "i32"
            if expr.name in self.L.fn_tags:
                return f"{self.L.fn_tags[expr.name]}u32", "u32"
            if expr.name in self.vars:
                v = self.vars[expr.name]
                if v.in_mem:
                    if v.c_type.array_dims:
                        return v.zc_name, "u64"
                    return self._emit_load_scalar(v.zc_name, v.c_type)
                return v.zc_name, v.zc_type
            if expr.name in self.L.globals:
                gaddr, gty = self.L.globals[expr.name]
                if gty.array_dims:
                    return f"{gaddr}u64", "u64"
                return self._emit_load_scalar(f"{gaddr}u64", gty)
            raise CLiftError(f"unknown identifier `{expr.name}` in flat mode", filename=self.L.unit.filename)
        if isinstance(expr, CCast):
            ev, et = self._emit_expr(expr.expr)
            dt = self.L.layout.scalar_zc_type(expr.target_type)
            return self._coerce(ev, et, dt), dt
        if isinstance(expr, CSizeof):
            if expr.target_type is not None:
                return f"{self.L.layout.sizeof_type(expr.target_type)}u64", "u64"
            ct = self._infer_ctype(expr.expr) if expr.expr is not None else None
            return f"{self.L.layout.sizeof_type(ct) if ct is not None else 8}u64", "u64"
        if isinstance(expr, COffsetof):
            fi = self.L.layout.field_info(expr.target_type, expr.field)
            if fi is None:
                raise CLiftError(f"offsetof unknown field `{expr.field}`", filename=self.L.unit.filename)
            return f"{fi[0]}u64", "u64"
        if isinstance(expr, CUnaryOp):
            if expr.op == "&":
                addr, _ = self._emit_addr(expr.operand)
                return addr, "u64"
            if expr.op == "*":
                addr, elem_ty = self._emit_addr(expr)
                if elem_ty.ptr_depth == 0 and (elem_ty.array_dims or elem_ty.kind in ("struct", "union")):
                    return addr, "u64"
                return self._emit_load_scalar(addr, elem_ty)
            if expr.op == "!":
                ev, et = self._emit_expr(expr.operand)
                return f"!({self._coerce(ev, et, 'bool')})", "bool"
            if expr.op == "-":
                ev, et = self._emit_expr(expr.operand)
                return (f"(0{et} -% {ev})", et) if et.startswith("u") else (f"(-{ev})", et)
            if expr.op == "~":
                ev, et = self._emit_expr(expr.operand)
                return f"(~{ev})", et
            if expr.op == "+":
                return self._emit_expr(expr.operand)
            if expr.op in ("++", "--"):
                step = 1
                if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars and not self.vars[expr.operand.name].in_mem:
                    v = self.vars[expr.operand.name]
                    if v.c_type.is_pointer:
                        step = max(1, self.L.layout.sizeof_type(v.c_type.pointee()))
                    op_s = ("+%" if expr.op == "++" else "-%") if v.zc_type.startswith("u") else ("+" if expr.op == "++" else "-")
                    if expr.is_postfix:
                        tmp = self.L.fresh("_post")
                        self.pre.append(f"{tmp}: {v.zc_type} := {v.zc_name}")
                        self.pre.append(f"{v.zc_name} = {v.zc_name} {op_s} {step}{v.zc_type}")
                        return tmp, v.zc_type
                    self.pre.append(f"{v.zc_name} = {v.zc_name} {op_s} {step}{v.zc_type}")
                    return v.zc_name, v.zc_type
                addr, ty = self._emit_addr(expr.operand)
                if ty.is_pointer:
                    step = max(1, self.L.layout.sizeof_type(ty.pointee()))
                old_v, old_t = self._emit_load_scalar(addr, ty)
                tmp = self.L.fresh("_mpost")
                self.pre.append(f"{tmp}: {old_t} := {old_v}")
                op_s = ("+%" if expr.op == "++" else "-%") if old_t.startswith("u") else ("+" if expr.op == "++" else "-")
                new_v = f"({tmp} {op_s} {step}{old_t})"
                self._emit_store_scalar(addr, ty, new_v, old_t, self.pre)
                return (tmp, old_t) if expr.is_postfix else (new_v, old_t)
        if isinstance(expr, (CMember, CIndex)):
            if isinstance(expr, CMember):
                bf = self._member_bitfield_info(expr)
                if bf is not None:
                    return self._emit_bitfield_load(bf[0], bf[1], bf[2], bf[3])
            addr, fty = self._emit_addr(expr)
            if fty.array_dims:
                return addr, "u64"
            return self._emit_load_scalar(addr, fty)
        if isinstance(expr, CAssign):
            rhs, rt = self._emit_expr(expr.value)
            if isinstance(expr.target, CMember):
                bf = self._member_bitfield_info(expr.target)
                if bf is not None:
                    baddr, bfty, bit_off, bit_w = bf
                    if expr.op == "=":
                        self._emit_bitfield_store(baddr, bfty, bit_off, bit_w, rhs, rt, self.pre)
                        return self._emit_bitfield_load(baddr, bfty, bit_off, bit_w)
                    cur, ct = self._emit_bitfield_load(baddr, bfty, bit_off, bit_w)
                    bop = expr.op[:-1]
                    new_e = f"({cur} {bop} {self._coerce(rhs, rt, ct)})"
                    self._emit_bitfield_store(baddr, bfty, bit_off, bit_w, new_e, ct, self.pre)
                    return new_e, ct
            if isinstance(expr.target, CIdent) and expr.target.name in self.vars and not self.vars[expr.target.name].in_mem:
                v = self.vars[expr.target.name]
                val = self._coerce(rhs, rt, v.zc_type)
                if expr.op == "=":
                    self.pre.append(f"{v.zc_name} = {val}")
                else:
                    bop = expr.op[:-1]
                    if v.c_type.is_pointer and bop in ("+", "-"):
                        step = max(1, self.L.layout.sizeof_type(v.c_type.pointee()))
                        self.pre.append(f"{v.zc_name} = {v.zc_name} {bop}% (u64({rhs}) *% {step}u64)")
                    else:
                        self.pre.append(f"{v.zc_name} = {v.zc_name} {bop} {val}")
                return v.zc_name, v.zc_type
            addr, lcty = self._emit_addr(expr.target)
            if expr.op == "=":
                self._emit_store_scalar(addr, lcty, rhs, rt, self.pre)
                return self._coerce(rhs, rt, self.L.layout.scalar_zc_type(lcty)), self.L.layout.scalar_zc_type(lcty)
            cur, ct = self._emit_load_scalar(addr, lcty)
            bop = expr.op[:-1]
            new_e = f"({cur} {bop} {self._coerce(rhs, rt, ct)})"
            self._emit_store_scalar(addr, lcty, new_e, ct, self.pre)
            return new_e, ct
        if isinstance(expr, CBinOp):
            if expr.op in ("&&", "||"):
                lv, lt = self._emit_expr(expr.left)
                lb = self._coerce(lv, lt, "bool")
                saved_pre = self.pre
                self.pre = []
                rv, rt = self._emit_expr(expr.right)
                rb = self._coerce(rv, rt, "bool")
                r_pre = self.pre
                self.pre = saved_pre
                if not r_pre:
                    return f"({lb} {expr.op} {rb})", "bool"
                sc = self.L.fresh("_sc")
                self.pre.append(f"{sc}: bool := {lb}")
                cond_sc = sc if expr.op == "&&" else f"!{sc}"
                self.pre.append(f"if {cond_sc} {{")
                for pl in r_pre:
                    self.pre.append(f"    {pl}")
                self.pre.append(f"    {sc} = {rb}")
                self.pre.append("}")
                return sc, "bool"
            lv, lt = self._emit_expr(expr.left)
            rv, rt = self._emit_expr(expr.right)
            if expr.op in ("+", "-"):
                lpt = self._infer_ctype(expr.left)
                rpt = self._infer_ctype(expr.right)
                l_is_ptr = lpt is not None and (lpt.is_pointer or lpt.array_dims)
                r_is_ptr = rpt is not None and (rpt.is_pointer or rpt.array_dims)
                if expr.op == "-" and l_is_ptr and r_is_ptr:
                    esz = max(1, self.L.layout.sizeof_type(replace(lpt, array_dims=()) if lpt.array_dims else lpt.pointee()))
                    return f"(i64({self._coerce(lv, lt, 'u64')} -% {self._coerce(rv, rt, 'u64')}) / {esz}i64)", "i64"
                if l_is_ptr:
                    esz = max(1, self.L.layout.sizeof_type(replace(lpt, array_dims=()) if lpt.array_dims else lpt.pointee()))
                    op_s = "+%" if expr.op == "+" else "-%"
                    return f"({self._coerce(lv, lt, 'u64')} {op_s} (u64({rv}) *% {esz}u64))", "u64"
                if r_is_ptr and expr.op == "+":
                    esz = max(1, self.L.layout.sizeof_type(replace(rpt, array_dims=()) if rpt.array_dims else rpt.pointee()))
                    return f"({self._coerce(rv, rt, 'u64')} +% (u64({lv}) *% {esz}u64))", "u64"
            if lt in ("bool", "u8", "i8", "u16", "i16"):
                lv, lt = self._coerce(lv, lt, "i32"), "i32"
            if rt in ("bool", "u8", "i8", "u16", "i16"):
                rv, rt = self._coerce(rv, rt, "i32"), "i32"
            _RANK = {"i32": 1, "u32": 2, "i64": 3, "u64": 4, "f32": 5, "f64": 6}
            if expr.op in ("<<", ">>"):
                return f"({lv} {expr.op} {self._coerce(rv, rt, lt)})", lt
            cty = lt if _RANK.get(lt, 0) >= _RANK.get(rt, 0) else rt
            if expr.op in ("==", "!=", "<", "<=", ">", ">="):
                return f"({self._coerce(lv, lt, cty)} {expr.op} {self._coerce(rv, rt, cty)})", "bool"
            if lt != rt:
                return f"({self._coerce(lv, lt, cty)} {expr.op} {self._coerce(rv, rt, cty)})", cty
            return f"({lv} {expr.op} {rv})", lt
        if isinstance(expr, CTernary):
            cv, ct = self._emit_expr(expr.cond)
            cb = self._coerce(cv, ct, "bool")
            saved_pre = self.pre
            self.pre = []
            tv, tt = self._emit_expr(expr.then_expr)
            t_pre = self.pre
            self.pre = []
            ev, et = self._emit_expr(expr.else_expr)
            e_pre = self.pre
            self.pre = saved_pre
            if not t_pre and not e_pre:
                return f"(({cb}) ? ({tv}) : ({self._coerce(ev, et, tt)}))", tt
            res_ty = tt if tt != "void" else et
            tmp = self.L.fresh("_tern")
            if res_ty != "void":
                self.pre.append(f"{tmp}: {res_ty} := {self._zero_val(res_ty)}")
            self.pre.append(f"if {cb} {{")
            for pl in t_pre:
                self.pre.append(f"    {pl}")
            if res_ty != "void":
                self.pre.append(f"    {tmp} = {self._coerce(tv, tt, res_ty)}")
            if e_pre or res_ty != "void":
                self.pre.append("} else {")
                for pl in e_pre:
                    self.pre.append(f"    {pl}")
                if res_ty != "void":
                    self.pre.append(f"    {tmp} = {self._coerce(ev, et, res_ty)}")
            self.pre.append("}")
            return (tmp, res_ty) if res_ty != "void" else ("0i32", "i32")
        if isinstance(expr, CComma) and expr.exprs:
            for sub in expr.exprs[:-1]:
                sv, _ = self._emit_expr(sub)
                if not self.pre or not any(sv in p for p in self.pre):
                    self.pre.append(f"_ := {sv}")
            return self._emit_expr(expr.exprs[-1])
        if isinstance(expr, CStmtExpr) and expr.block is not None:
            stmts = expr.block.stmts
            for st in stmts[:-1]:
                self.pre.extend(self._emit_stmt(st))
            if stmts and isinstance(stmts[-1], CExprStmt):
                return self._emit_expr(stmts[-1].expr)
            if stmts:
                self.pre.extend(self._emit_stmt(stmts[-1]))
            return "0i32", "i32"
        if isinstance(expr, CInitList):
            if expr.target_type is not None:
                sz = max(1, self.L.layout.sizeof_type(expr.target_type))
                al = max(1, self.L.layout.align_of(expr.target_type))
                slot = self.L.fresh("_clit")
                self.pre.append(f"{slot}: u64 := _zc_flat_alloca({self.m_arg}, {sz}u64, {al}u64)")
                self.pre.append(f"_ := _zc_flat_memset({self.m_arg}, {slot}, 0u8, {sz}u64)")
                init_lines: List[str] = []
                self._emit_dyn_init(slot, expr.target_type, expr, init_lines)
                self.pre.extend(init_lines)
                return slot, "u64"
            if len(expr.items) == 1:
                return self._emit_expr(expr.items[0])
            return "0i32", "i32"
        if isinstance(expr, CCall):
            return self._emit_call(expr)
        raise CLiftError(f"unsupported expression `{type(expr).__name__}` in flat mode", filename=self.L.unit.filename)

    def _emit_call(self, expr: CCall) -> Tuple[str, str]:
        if isinstance(expr.callee, CIdent):
            cname = expr.callee.name
            _MATH_LITS = {
                "__builtin_nanf": ("(0.0f32 / 0.0f32)", "f32"),
                "__builtin_nan": ("(0.0 / 0.0)", "f64"),
                "__builtin_inff": ("(1.0f32 / 0.0f32)", "f32"),
                "__builtin_inf": ("(1.0 / 0.0)", "f64"),
                "__builtin_huge_valf": ("(1.0f32 / 0.0f32)", "f32"),
                "__builtin_huge_val": ("(1.0 / 0.0)", "f64"),
            }
            if cname in _MATH_LITS:
                return _MATH_LITS[cname]
            if cname in ("__builtin_isnan", "isnan") and len(expr.args) == 1:
                av, _ = self._emit_expr(expr.args[0])
                return f"(if ({av}) != ({av}) {{ 1i32 }} else {{ 0i32 }})", "i32"
            if cname in ("__builtin_isinf", "__builtin_isinf_sign", "isinf") and len(expr.args) == 1:
                av, _ = self._emit_expr(expr.args[0])
                t = self.L.fresh("_inf")
                self.pre.append(f"{t}: f64 := f64({av})")
                return f"(if ({t} != {t}) || (({t} - {t}) == 0.0) {{ 0i32 }} else {{ if {t} < 0.0 {{ -1i32 }} else {{ 1i32 }} }})", "i32"
            if cname in ("__builtin_isfinite", "isfinite") and len(expr.args) == 1:
                av, _ = self._emit_expr(expr.args[0])
                t = self.L.fresh("_fin")
                self.pre.append(f"{t}: f64 := f64({av})")
                return f"(if (({t} - {t}) == 0.0) {{ 1i32 }} else {{ 0i32 }})", "i32"
            if cname in ("__builtin_signbit", "signbit") and len(expr.args) == 1:
                av, _ = self._emit_expr(expr.args[0])
                return f"(if f64({av}) < 0.0 {{ 1i32 }} else {{ 0i32 }})", "i32"
            if cname in ("floor", "floorf") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                r = f"_zc_flat_floor({self._coerce(av, at, 'f64')})"
                return (f"f32({r})", "f32") if cname == "floorf" else (r, "f64")
            if cname in ("ceil", "ceilf", "trunc", "truncf", "sqrt", "sqrtf", "exp", "expf", "log", "logf", "sin", "sinf", "cos", "cosf", "atan", "atanf", "acos", "acosf", "asin", "asinf") and len(expr.args) == 1:
                base_m = cname[:-1] if cname.endswith("f") else cname
                av, at = self._emit_expr(expr.args[0])
                r = f"_zc_flat_{base_m}({self._coerce(av, at, 'f64')})"
                return (f"f32({r})", "f32") if cname.endswith("f") else (r, "f64")
            if cname in ("pow", "powf", "fmod", "fmodf") and len(expr.args) == 2:
                base_m = cname[:-1] if cname.endswith("f") else cname
                av, at = self._emit_expr(expr.args[0])
                bv, bt = self._emit_expr(expr.args[1])
                r = f"_zc_flat_{base_m}({self._coerce(av, at, 'f64')}, {self._coerce(bv, bt, 'f64')})"
                return (f"f32({r})", "f32") if cname.endswith("f") else (r, "f64")
            if cname in ("ldexp", "ldexpf") and len(expr.args) == 2:
                av, at = self._emit_expr(expr.args[0])
                bv, bt = self._emit_expr(expr.args[1])
                r = f"_zc_flat_ldexp({self._coerce(av, at, 'f64')}, {self._coerce(bv, bt, 'i32')})"
                return (f"f32({r})", "f32") if cname.endswith("f") else (r, "f64")
            if cname in ("fmin", "fminf", "fmax", "fmaxf") and len(expr.args) == 2:
                fty = "f32" if cname.endswith("f") else "f64"
                av, at = self._emit_expr(expr.args[0])
                bv, bt = self._emit_expr(expr.args[1])
                ta = self.L.fresh("_fm1")
                tb = self.L.fresh("_fm2")
                self.pre.append(f"{ta}: {fty} := {self._coerce(av, at, fty)}")
                self.pre.append(f"{tb}: {fty} := {self._coerce(bv, bt, fty)}")
                op = "<" if cname.startswith("fmin") else ">"
                return f"(if {ta} {op} {tb} {{ {ta} }} else {{ {tb} }})", fty
            if cname == "strtod" and len(expr.args) == 2:
                sv, st = self._emit_expr(expr.args[0])
                ev, et = self._emit_expr(expr.args[1])
                return f"_zc_flat_strtod({self.m_arg}, {self._coerce(sv, st, 'u64')}, {self._coerce(ev, et, 'u64')})", "f64"
            if cname in ("strtol", "strtoul", "strtoll", "strtoull") and len(expr.args) == 3:
                sv, st = self._emit_expr(expr.args[0])
                ev, et = self._emit_expr(expr.args[1])
                bv, bt = self._emit_expr(expr.args[2])
                res = f"_zc_flat_strtol({self.m_arg}, {self._coerce(sv, st, 'u64')}, {self._coerce(ev, et, 'u64')}, {self._coerce(bv, bt, 'i32')})"
                if "u" in cname:
                    return f"u64({res})", "u64"
                return res, "i64"
            if cname in ("atoi", "atol", "atoll") and len(expr.args) == 1:
                sv, st = self._emit_expr(expr.args[0])
                res = f"_zc_flat_strtol({self.m_arg}, {self._coerce(sv, st, 'u64')}, 0u64, 10i32)"
                return (f"i32({res})", "i32") if cname == "atoi" else (res, "i64")
            if cname == "sprintf" and len(expr.args) >= 2 and isinstance(expr.args[1], CStrLit):
                return self._emit_sprintf(expr.args[0], None, expr.args[1].value, expr.args[2:])
            if cname == "snprintf" and len(expr.args) >= 3 and isinstance(expr.args[2], CStrLit):
                return self._emit_sprintf(expr.args[0], expr.args[1], expr.args[2].value, expr.args[3:])
            if cname == "__builtin_expect" and expr.args:
                return self._emit_expr(expr.args[0])
            if cname == "__builtin_unreachable":
                return "0i32", "i32"
            if cname == "assert" and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                self.pre.append(f"if !({self._coerce(av, at, 'bool')}) {{ _zc_flat_trap() }}")
                return "0i32", "i32"
            if cname == "__builtin_bswap16" and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                x = self._coerce(av, at, "u16")
                return f"((({x} & 0x00ffu16) << 8u16) | (({x} >> 8u16) & 0x00ffu16))", "u16"
            if cname == "__builtin_bswap32" and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                x = self._coerce(av, at, "u32")
                t = self.L.fresh("_bs32")
                self.pre.append(f"{t}: u32 := {x}")
                return f"((({t} & 0x000000ffu32) << 24u32) | (({t} & 0x0000ff00u32) << 8u32) | (({t} >> 8u32) & 0x0000ff00u32) | (({t} >> 24u32) & 0x000000ffu32))", "u32"
            if cname == "__builtin_bswap64" and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                x = self._coerce(av, at, "u64")
                t = self.L.fresh("_bs64")
                self.pre.append(f"{t}: u64 := {x}")
                return f"((({t} & 0xffu64) << 56u64) | ((({t} >> 8u64) & 0xffu64) << 48u64) | ((({t} >> 16u64) & 0xffu64) << 40u64) | ((({t} >> 24u64) & 0xffu64) << 32u64) | ((({t} >> 32u64) & 0xffu64) << 24u64) | ((({t} >> 40u64) & 0xffu64) << 16u64) | ((({t} >> 48u64) & 0xffu64) << 8u64) | (({t} >> 56u64) & 0xffu64))", "u64"
            if cname in ("__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                bits = 32 if cname == "__builtin_ctz" else 64
                uty = "u32" if bits == 32 else "u64"
                t = self.L.fresh("_ctz")
                c = self.L.fresh("_ctzc")
                i = self.L.fresh("_ctzi")
                self.pre.append(f"{t}: {uty} := {self._coerce(av, at, uty)}")
                self.pre.append(f"{c}: i32 := 0i32")
                self.pre.append(f"for {i} in 0..{bits} {{ if (({t} >> {uty}({i})) & 1{uty}) != 0{uty} {{ stop }} {c} = {c} + 1i32 }}")
                return c, "i32"
            if cname in ("__builtin_clz", "__builtin_clzl", "__builtin_clzll") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                bits = 32 if cname == "__builtin_clz" else 64
                uty = "u32" if bits == 32 else "u64"
                t = self.L.fresh("_clz")
                c = self.L.fresh("_clzc")
                i = self.L.fresh("_clzi")
                self.pre.append(f"{t}: {uty} := {self._coerce(av, at, uty)}")
                self.pre.append(f"{c}: i32 := 0i32")
                self.pre.append(f"for {i} in 0..{bits} {{ if (({t} >> {uty}({bits - 1} - {i})) & 1{uty}) != 0{uty} {{ stop }} {c} = {c} + 1i32 }}")
                return c, "i32"
            if cname in ("__builtin_popcount", "__builtin_popcountl", "__builtin_popcountll") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                bits = 32 if cname == "__builtin_popcount" else 64
                uty = "u32" if bits == 32 else "u64"
                t = self.L.fresh("_pop")
                c = self.L.fresh("_popc")
                i = self.L.fresh("_popi")
                self.pre.append(f"{t}: {uty} := {self._coerce(av, at, uty)}")
                self.pre.append(f"{c}: i32 := 0i32")
                self.pre.append(f"for {i} in 0..{bits} {{ if (({t} >> {uty}({i})) & 1{uty}) != 0{uty} {{ {c} = {c} + 1i32 }} }}")
                return c, "i32"
            if cname in ("__assert_fail", "__assert", "__assert_rtn", "_wassert"):
                self.pre.append("_zc_flat_trap()")
                return "0i32", "i32"
            if cname in ("abs", "__builtin_abs", "labs", "llabs") and len(expr.args) == 1:
                ity = "i32" if cname in ("abs", "__builtin_abs") else "i64"
                av, at = self._emit_expr(expr.args[0])
                t = self.L.fresh("_abs")
                self.pre.append(f"{t}: {ity} := {self._coerce(av, at, ity)}")
                return f"(if {t} < 0{ity} {{ -{t} }} else {{ {t} }})", ity
            if cname in ("fabs", "__builtin_fabs", "fabsf", "__builtin_fabsf") and len(expr.args) == 1:
                fty = "f32" if "f" in cname and cname != "fabs" else "f64"
                av, at = self._emit_expr(expr.args[0])
                t = self.L.fresh("_fabs")
                self.pre.append(f"{t}: {fty} := {self._coerce(av, at, fty)}")
                z = "0.0f32" if fty == "f32" else "0.0"
                return f"(if {t} < {z} {{ -{t} }} else {{ {t} }})", fty
            if cname in ("tolower", "toupper") and len(expr.args) == 1:
                av, at = self._emit_expr(expr.args[0])
                t = self.L.fresh("_ch")
                self.pre.append(f"{t}: i32 := {self._coerce(av, at, 'i32')}")
                if cname == "tolower":
                    return f"(if {t} >= 65i32 && {t} <= 90i32 {{ {t} + 32i32 }} else {{ {t} }})", "i32"
                return f"(if {t} >= 97i32 && {t} <= 122i32 {{ {t} - 32i32 }} else {{ {t} }})", "i32"
            if cname == "malloc" and len(expr.args) == 1:
                sv, st = self._emit_expr(expr.args[0])
                return f"_zc_flat_malloc({self.m_arg}, {self._coerce(sv, st, 'u64')})", "u64"
            if cname == "calloc" and len(expr.args) == 2:
                nv, nt = self._emit_expr(expr.args[0])
                sv, st = self._emit_expr(expr.args[1])
                return f"_zc_flat_calloc({self.m_arg}, {self._coerce(nv, nt, 'u64')}, {self._coerce(sv, st, 'u64')})", "u64"
            if cname == "realloc" and len(expr.args) == 2:
                pv, pt = self._emit_expr(expr.args[0])
                sv, st = self._emit_expr(expr.args[1])
                return f"_zc_flat_realloc({self.m_arg}, {self._coerce(pv, pt, 'u64')}, {self._coerce(sv, st, 'u64')})", "u64"
            if cname == "free" and len(expr.args) == 1:
                pv, pt = self._emit_expr(expr.args[0])
                self.pre.append(f"_zc_flat_free({self.m_arg}, {self._coerce(pv, pt, 'u64')})")
                return "0i32", "i32"
            if cname in ("memcpy", "__builtin_memcpy") and len(expr.args) == 3:
                d, dt = self._emit_expr(expr.args[0])
                s, st = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memcpy({self.m_arg}, {self._coerce(d, dt, 'u64')}, {self._coerce(s, st, 'u64')}, {self._coerce(n, nt, 'u64')})", "u64"
            if cname in ("memmove", "__builtin_memmove") and len(expr.args) == 3:
                d, dt = self._emit_expr(expr.args[0])
                s, st = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memmove({self.m_arg}, {self._coerce(d, dt, 'u64')}, {self._coerce(s, st, 'u64')}, {self._coerce(n, nt, 'u64')})", "u64"
            if cname in ("memset", "__builtin_memset") and len(expr.args) == 3:
                d, dt = self._emit_expr(expr.args[0])
                v, vt = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memset({self.m_arg}, {self._coerce(d, dt, 'u64')}, {self._coerce(v, vt, 'u8')}, {self._coerce(n, nt, 'u64')})", "u64"
            if cname in ("memcmp", "__builtin_memcmp") and len(expr.args) == 3:
                a, at = self._emit_expr(expr.args[0])
                b, bt = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_memcmp({self.m_arg}, {self._coerce(a, at, 'u64')}, {self._coerce(b, bt, 'u64')}, {self._coerce(n, nt, 'u64')})", "i32"
            if cname == "strlen" and len(expr.args) == 1:
                s, st = self._emit_expr(expr.args[0])
                return f"_zc_flat_strlen({self.m_arg}, {self._coerce(s, st, 'u64')})", "u64"
            if cname == "strcmp" and len(expr.args) == 2:
                a, at = self._emit_expr(expr.args[0])
                b, bt = self._emit_expr(expr.args[1])
                return f"_zc_flat_strcmp({self.m_arg}, {self._coerce(a, at, 'u64')}, {self._coerce(b, bt, 'u64')})", "i32"
            if cname == "strncmp" and len(expr.args) == 3:
                a, at = self._emit_expr(expr.args[0])
                b, bt = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_strncmp({self.m_arg}, {self._coerce(a, at, 'u64')}, {self._coerce(b, bt, 'u64')}, {self._coerce(n, nt, 'u64')})", "i32"
            if cname == "strcpy" and len(expr.args) == 2:
                d, dt = self._emit_expr(expr.args[0])
                s, st = self._emit_expr(expr.args[1])
                return f"_zc_flat_strcpy({self.m_arg}, {self._coerce(d, dt, 'u64')}, {self._coerce(s, st, 'u64')})", "u64"
            if cname == "strncpy" and len(expr.args) == 3:
                d, dt = self._emit_expr(expr.args[0])
                s, st = self._emit_expr(expr.args[1])
                n, nt = self._emit_expr(expr.args[2])
                return f"_zc_flat_strncpy({self.m_arg}, {self._coerce(d, dt, 'u64')}, {self._coerce(s, st, 'u64')}, {self._coerce(n, nt, 'u64')})", "u64"
            if cname == "strchr" and len(expr.args) == 2:
                s, st = self._emit_expr(expr.args[0])
                c, ct = self._emit_expr(expr.args[1])
                return f"_zc_flat_strchr({self.m_arg}, {self._coerce(s, st, 'u64')}, {self._coerce(c, ct, 'i32')})", "u64"
            if cname == "printf" and expr.args and isinstance(expr.args[0], CStrLit):
                return self._emit_printf(expr.args[0].value, expr.args[1:])
            if cname == "sscanf" and len(expr.args) >= 2 and isinstance(expr.args[1], CStrLit):
                return self._emit_sscanf(expr.args[0], expr.args[1].value, expr.args[2:])
            # Devirtualize calls through specialized constant function-pointer parameters
            if cname in self.const_fn_params:
                cname = self.const_fn_params[cname]
            if cname in self.L.funcs:
                callee = self.L.funcs[cname]
                if self.scc_arm is not None and cname in self.L.fn_to_scc and self.L.fn_to_scc[cname][0] == self.scc_arm[0]:
                    scc_fn, target_tid, slot_types, scc_ret = self.L.fn_to_scc[cname]
                    args_out = [self.m_arg, "(_zc_fuel - 1u64)", f"{target_tid}u32"]
                    for k, st in enumerate(slot_types):
                        if k < len(expr.args):
                            av, at = self._emit_expr(expr.args[k])
                            pt = self.L.layout.scalar_zc_type(callee.params[k].type) if k < len(callee.params) else at
                            args_out.append(self._coerce(self._coerce(av, at, pt), pt, st))
                        else:
                            args_out.append(self._zero_val(st))
                    orig_rt = self.L.layout.scalar_zc_type(callee.ret_type)
                    call_s = f"{scc_fn}({', '.join(args_out)})"
                    if orig_rt == "void":
                        self.pre.append(call_s)
                        return "0i32", "i32"
                    return self._coerce(call_s, scc_ret, orig_rt), orig_rt
                # Request closed-world specialization when passing constant function(s) to fn-ptr params
                call_zc_name = _safe_id(cname)
                if cname != "main" and cname not in self.L.fn_to_scc and cname not in self.L.self_rec_funcs:
                    fp_idxs = self.L.fnptr_param_indices(cname)
                    if fp_idxs:
                        spec_pairs: List[Tuple[int, str]] = []
                        for k in sorted(fp_idxs):
                            if k < len(expr.args):
                                a_k = expr.args[k]
                                while isinstance(a_k, CCast):
                                    a_k = a_k.expr
                                if isinstance(a_k, CUnaryOp) and a_k.op == "&" and isinstance(a_k.operand, CIdent):
                                    a_k = a_k.operand
                                if isinstance(a_k, CIdent):
                                    tgt = self.const_fn_params.get(a_k.name, a_k.name)
                                    if tgt in self.L.funcs and tgt != "main":
                                        spec_pairs.append((k, tgt))
                        if spec_pairs:
                            call_zc_name = self.L.request_fnptr_spec(cname, tuple(spec_pairs))
                args_out = [self.m_arg]
                if callee.ret_type.kind in ("struct", "union") and callee.ret_type.ptr_depth == 0 and not callee.ret_type.array_dims and cname not in self.L.fn_to_scc:
                    sr_sz = max(1, self.L.layout.sizeof_type(callee.ret_type))
                    sr_al = max(1, self.L.layout.align_of(callee.ret_type))
                    sr_var = self.L.fresh("_sret_buf")
                    self.pre.append(f"{sr_var}: u64 := _zc_flat_alloca({self.m_arg}, {sr_sz}u64, {sr_al}u64)")
                    args_out.append(sr_var)
                if cname in self.L.self_rec_funcs:
                    args_out.append("(_zc_fuel - 1u64)" if cname == self.fn.name else "4096u64")
                for ai, a in enumerate(expr.args):
                    av, at = self._emit_expr(a)
                    pt = self.L.layout.scalar_zc_type(callee.params[ai].type) if ai < len(callee.params) else at
                    args_out.append(self._coerce(av, at, pt))
                rt = self.L.layout.scalar_zc_type(callee.ret_type)
                call_s = f"{call_zc_name}({', '.join(args_out)})"
                if rt == "void":
                    self.pre.append(call_s)
                    return "0i32", "i32"
                return call_s, rt
        # Also devirtualize `(*fp)(...)` when `fp` is a specialized const_fn_param
        if isinstance(expr.callee, CUnaryOp) and expr.callee.op == "*" and isinstance(expr.callee.operand, CIdent):
            pn = expr.callee.operand.name
            if pn in self.const_fn_params and self.const_fn_params[pn] in self.L.funcs:
                return self._emit_call(CCall(callee=CIdent(self.const_fn_params[pn]), args=expr.args))
        # Indirect call via `u32` function tag
        tag_v, tag_t = self._emit_expr(expr.callee)
        tag_u32 = self._coerce(tag_v, tag_t, "u32")
        args_eval = [self._emit_expr(a) for a in expr.args]
        callee_ct = self._infer_ctype(expr.callee)
        want_ret = self.L.layout.scalar_zc_type(callee_ct.ret) if (callee_ct is not None and callee_ct.ret is not None) else None
        cands = [
            fn for fn in self.L.func_order
            if fn in self.L.addr_taken_funcs
            and len(self.L.funcs[fn].params) == len(expr.args) and fn != "main"
            and (want_ret is None or (self.L.layout.scalar_zc_type(self.L.funcs[fn].ret_type) == "void") == (want_ret == "void"))
        ]
        ret_zc = want_ret if want_ret is not None else (self.L.layout.scalar_zc_type(self.L.funcs[cands[0]].ret_type) if cands else "i32")
        tmp = self.L.fresh("_fndisp")
        builtin_arms: List[Tuple[int, str]] = []
        ab = self.L.addr_taken_builtins
        if len(args_eval) == 1 and ret_zc != "void" and "malloc" in ab:
            a0, t0 = args_eval[0]
            cs = f"_zc_flat_malloc({self.m_arg}, {self._coerce(a0, t0, 'u64')})"
            builtin_arms.append((1000001, f"{tmp} = {self._coerce(cs, 'u64', ret_zc)}"))
        if len(args_eval) == 2 and ret_zc != "void":
            a0, t0 = args_eval[0]
            a1, t1 = args_eval[1]
            if "calloc" in ab:
                cs_c = f"_zc_flat_calloc({self.m_arg}, {self._coerce(a0, t0, 'u64')}, {self._coerce(a1, t1, 'u64')})"
                builtin_arms.append((1000002, f"{tmp} = {self._coerce(cs_c, 'u64', ret_zc)}"))
            if "realloc" in ab:
                cs_r = f"_zc_flat_realloc({self.m_arg}, {self._coerce(a0, t0, 'u64')}, {self._coerce(a1, t1, 'u64')})"
                builtin_arms.append((1000003, f"{tmp} = {self._coerce(cs_r, 'u64', ret_zc)}"))
        if len(args_eval) == 1 and ret_zc == "void" and "free" in ab:
            a0, t0 = args_eval[0]
            builtin_arms.append((1000004, f"_zc_flat_free({self.m_arg}, {self._coerce(a0, t0, 'u64')})"))
        if not cands and not builtin_arms:
            self.pre.append(f"_ := {tag_u32}")
            return (self._zero_val(ret_zc), ret_zc) if ret_zc != "void" else ("0i32", "i32")
        if ret_zc != "void":
            self.pre.append(f"{tmp}: {ret_zc} := {self._zero_val(ret_zc)}")
        arm_entries: List[Tuple[int, str]] = []
        for fn_nm in cands:
            cf = self.L.funcs[fn_nm]
            if self.scc_arm is not None and fn_nm in self.L.fn_to_scc and self.L.fn_to_scc[fn_nm][0] == self.scc_arm[0]:
                scc_fn, target_tid, slot_types, scc_ret = self.L.fn_to_scc[fn_nm]
                c_args = [self.m_arg, "(_zc_fuel - 1u64)", f"{target_tid}u32"]
                for k, st in enumerate(slot_types):
                    if k < len(args_eval):
                        av, at = args_eval[k]
                        pt = self.L.layout.scalar_zc_type(cf.params[k].type)
                        c_args.append(self._coerce(self._coerce(av, at, pt), pt, st))
                    else:
                        c_args.append(self._zero_val(st))
                cs_raw = f"{scc_fn}({', '.join(c_args)})"
                cs = self._coerce(cs_raw, scc_ret, self.L.layout.scalar_zc_type(cf.ret_type)) if self.L.layout.scalar_zc_type(cf.ret_type) != "void" else cs_raw
                ap = ""
            else:
                c_args = [self.m_arg]
                if cf.ret_type.kind in ("struct", "union") and cf.ret_type.ptr_depth == 0 and not cf.ret_type.array_dims and fn_nm not in self.L.fn_to_scc:
                    sr_sz = max(1, self.L.layout.sizeof_type(cf.ret_type))
                    sr_al = max(1, self.L.layout.align_of(cf.ret_type))
                    sr_var = self.L.fresh("_isret_buf")
                    ap = f"{sr_var}: u64 := _zc_flat_alloca({self.m_arg}, {sr_sz}u64, {sr_al}u64); "
                    c_args.append(sr_var)
                else:
                    ap = ""
                for ai, (av, at) in enumerate(args_eval):
                    c_args.append(self._coerce(av, at, self.L.layout.scalar_zc_type(cf.params[ai].type)))
                cs = f"{_safe_id(fn_nm)}({', '.join(c_args)})"
            if ret_zc != "void":
                arm_entries.append((self.L.fn_tags[fn_nm], f"{ap}{tmp} = {self._coerce(cs, self.L.layout.scalar_zc_type(cf.ret_type), ret_zc)}"))
            else:
                arm_entries.append((self.L.fn_tags[fn_nm], f"{ap}{cs}"))
        arm_entries.extend(builtin_arms)
        if len(arm_entries) == 1:
            t_id, t_body = arm_entries[0]
            self.pre.append(f"if {tag_u32} == {t_id}u32 {{ {t_body} }}")
        else:
            self.pre.append(f"switch {tag_u32} {{")
            for t_id, t_body in arm_entries:
                self.pre.append(f"    {t_id}u32 => {{ {t_body} }}")
            self.pre.append("    _ => {}")
            self.pre.append("}")
        return (tmp, ret_zc) if ret_zc != "void" else ("0i32", "i32")

    def _emit_printf(self, fmt: str, args: Sequence[CExpr]) -> Tuple[str, str]:
        fb = self.L.fresh("_fb")
        self.pre.append(f"{fb} := fmt_new()")
        i = 0
        arg_idx = 0
        lit_buf: List[str] = []

        def _flush() -> None:
            if lit_buf:
                txt = "".join(lit_buf).replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
                self.pre.append(f'_ := fmt_push_bytes(&{fb}, b"{txt}")')
                lit_buf.clear()

        while i < len(fmt):
            if fmt[i] == "%" and i + 1 < len(fmt):
                _flush()
                j = i + 1
                while j < len(fmt) and fmt[j] in "0123456789.-+hlLz":
                    j += 1
                spec = fmt[j] if j < len(fmt) else ""
                if spec == "%":
                    lit_buf.append("%")
                    i = j + 1
                    continue
                if arg_idx < len(args):
                    av, at = self._emit_expr(args[arg_idx])
                    arg_idx += 1
                    if spec in ("d", "i"):
                        self.pre.append(f"_ := fmt_push_i64(&{fb}, i64({av}))")
                    elif spec == "u":
                        self.pre.append(f"_ := fmt_push_u64(&{fb}, u64({av}))")
                    elif spec in ("x", "X"):
                        width_s = "".join(ch for ch in fmt[i + 1 : j] if ch.isdigit())
                        min_d = int(width_s) if width_s else 1
                        self.pre.append(f"_ := fmt_push_hex(&{fb}, u64({av}), {min_d}i64)")
                    elif spec in ("f", "g", "e"):
                        f_spec = fmt[i + 1 : j]
                        prec = 6
                        if "." in f_spec:
                            p_str = "".join(ch for ch in f_spec.split(".", 1)[1] if ch.isdigit())
                            if p_str:
                                prec = int(p_str)
                        is_g = "true" if spec == "g" else "false"
                        self.pre.append(f"_ := _zc_flat_fmt_f64(&{fb}, f64({av}), {prec}i64, {is_g})")
                    elif spec == "c":
                        self.pre.append(f"_ := fmt_push_byte(&{fb}, u8({av}))")
                    elif spec == "s":
                        sa = self._coerce(av, at, "u64")
                        sl = self.L.fresh("_slen")
                        self.pre.append(f"{sl}: u64 := _zc_flat_strlen({self.m_arg}, {sa})")
                        self.pre.append(f"_ := fmt_push_bytes(&{fb}, _m.data[{sa}..({sa} +% {sl})])")
                i = j + 1
            else:
                lit_buf.append(fmt[i])
                i += 1
        _flush()
        self.pre.append(f"_ := stdout_write({fb}.data[0..{fb}.len])")
        return "0i32", "i32"

    def _emit_sprintf(self, dst_expr: CExpr, max_expr: Optional[CExpr], fmt: str, args: Sequence[CExpr]) -> Tuple[str, str]:
        dv, dt = self._emit_expr(dst_expr)
        daddr = self._coerce(dv, dt, "u64")
        fb = self.L.fresh("_sfb")
        self.pre.append(f"{fb} := fmt_new()")
        i = 0
        arg_idx = 0
        lit_buf: List[str] = []

        def _flush() -> None:
            if lit_buf:
                txt = "".join(lit_buf).replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
                self.pre.append(f'_ := fmt_push_bytes(&{fb}, b"{txt}")')
                lit_buf.clear()

        while i < len(fmt):
            if fmt[i] == "%" and i + 1 < len(fmt):
                _flush()
                j = i + 1
                while j < len(fmt) and fmt[j] in "0123456789.-+hlLz*":
                    if fmt[j] == "*" and arg_idx < len(args):
                        _w, _ = self._emit_expr(args[arg_idx])
                        arg_idx += 1
                    j += 1
                spec = fmt[j] if j < len(fmt) else ""
                if spec == "%":
                    lit_buf.append("%")
                    i = j + 1
                    continue
                if arg_idx < len(args):
                    av, at = self._emit_expr(args[arg_idx])
                    arg_idx += 1
                    if spec in ("d", "i"):
                        self.pre.append(f"_ := fmt_push_i64(&{fb}, i64({av}))")
                    elif spec == "u":
                        self.pre.append(f"_ := fmt_push_u64(&{fb}, u64({av}))")
                    elif spec in ("x", "X"):
                        width_s = "".join(ch for ch in fmt[i + 1 : j] if ch.isdigit())
                        min_d = int(width_s) if width_s else 1
                        self.pre.append(f"_ := fmt_push_hex(&{fb}, u64({av}), {min_d}i64)")
                    elif spec in ("f", "g", "e"):
                        f_spec = fmt[i + 1 : j]
                        prec = 6
                        if "." in f_spec:
                            p_str = "".join(ch for ch in f_spec.split(".", 1)[1] if ch.isdigit())
                            if p_str:
                                prec = int(p_str)
                        is_g = "true" if spec == "g" else "false"
                        self.pre.append(f"_ := _zc_flat_fmt_f64(&{fb}, f64({av}), {prec}i64, {is_g})")
                    elif spec == "c":
                        self.pre.append(f"_ := fmt_push_byte(&{fb}, u8({av}))")
                    elif spec == "s":
                        sa = self._coerce(av, at, "u64")
                        sl = self.L.fresh("_slen")
                        self.pre.append(f"{sl}: u64 := _zc_flat_strlen({self.m_arg}, {sa})")
                        self.pre.append(f"_ := fmt_push_bytes(&{fb}, _m.data[{sa}..({sa} +% {sl})])")
                i = j + 1
            else:
                lit_buf.append(fmt[i])
                i += 1
        _flush()
        lim = "u64(4096i32)"
        if max_expr is not None:
            mv, mt = self._emit_expr(max_expr)
            lim = self._coerce(mv, mt, "u64")
        cp = self.L.fresh("_scp")
        ci = self.L.fresh("_sci")
        self.pre.append(f"{cp}: u64 := ({lim} > 0u64) ? ((u64({fb}.len) < ({lim} -% 1u64)) ? u64({fb}.len) : ({lim} -% 1u64)) : 0u64")
        self.pre.append(f"for {ci} in 0u64..{cp} {{ _m.data[{daddr} +% {ci}] = {fb}.data[{ci}] }}")
        self.pre.append(f"if {lim} > 0u64 {{ _m.data[{daddr} +% {cp}] = 0u8 }}")
        return f"i32({fb}.len)", "i32"

    def _emit_sscanf(self, src_expr: CExpr, fmt: str, args: Sequence[CExpr]) -> Tuple[str, str]:
        sv, st = self._emit_expr(src_expr)
        pos = self.L.fresh("_ss_pos")
        ok = self.L.fresh("_ss_ok")
        cnt = self.L.fresh("_ss_cnt")
        self.pre.append(f"{pos}: u64 := {self._coerce(sv, st, 'u64')}")
        self.pre.append(f"{ok}: bool := true")
        self.pre.append(f"{cnt}: i32 := 0i32")
        i = 0
        arg_idx = 0
        while i < len(fmt):
            ch = fmt[i]
            if ch.isspace():
                lp = self.L.fresh("_ss_ws")
                self.pre.append(f"if {ok} {{ for {lp} in 0..4096 {{ _ch: u8 := _m.data[{pos}]; if _ch != 32u8 && _ch != 9u8 && _ch != 10u8 && _ch != 13u8 {{ stop }} {pos} = {pos} +% 1u64 }} }}")
                while i < len(fmt) and fmt[i].isspace():
                    i += 1
                continue
            if ch != "%":
                self.pre.append(f"if {ok} {{ if _m.data[{pos}] == {ord(ch)}u8 {{ {pos} = {pos} +% 1u64 }} else {{ {ok} = false }} }}")
                i += 1
                continue
            j = i + 1
            width_s = ""
            while j < len(fmt) and fmt[j].isdigit():
                width_s += fmt[j]
                j += 1
            is_long = False
            while j < len(fmt) and fmt[j] in ("l", "h", "z"):
                if fmt[j] == "l":
                    is_long = True
                j += 1
            spec = fmt[j] if j < len(fmt) else ""
            if spec == "%":
                self.pre.append(f"if {ok} {{ if _m.data[{pos}] == 37u8 {{ {pos} = {pos} +% 1u64 }} else {{ {ok} = false }} }}")
                i = j + 1
                continue
            max_w = int(width_s) if width_s else 64
            if arg_idx < len(args):
                dv, dt = self._emit_expr(args[arg_idx])
                daddr = self._coerce(dv, dt, "u64")
                arg_idx += 1
                if spec in ("d", "i", "u", "x", "X"):
                    base = 16 if spec in ("x", "X") else 10
                    lp = self.L.fresh("_ss_ws2")
                    acc = self.L.fresh("_ss_acc")
                    neg = self.L.fresh("_ss_neg")
                    digs = self.L.fresh("_ss_dig")
                    k = self.L.fresh("_ss_k")
                    self.pre.append(f"if {ok} {{")
                    self.pre.append(f"    for {lp} in 0..4096 {{ _ch: u8 := _m.data[{pos}]; if _ch != 32u8 && _ch != 9u8 && _ch != 10u8 && _ch != 13u8 {{ stop }} {pos} = {pos} +% 1u64 }}")
                    self.pre.append(f"    {neg}: bool := false")
                    self.pre.append(f"    if _m.data[{pos}] == 45u8 {{ {neg} = true; {pos} = {pos} +% 1u64 }} else if _m.data[{pos}] == 43u8 {{ {pos} = {pos} +% 1u64 }}")
                    if base == 16:
                        self.pre.append(f"    if _m.data[{pos}] == 48u8 && (_m.data[{pos} +% 1u64] == 120u8 || _m.data[{pos} +% 1u64] == 88u8) {{ {pos} = {pos} +% 2u64 }}")
                    self.pre.append(f"    {acc}: u64 := 0u64")
                    self.pre.append(f"    {digs}: i32 := 0i32")
                    self.pre.append(f"    for {k} in 0..{max_w} {{")
                    self.pre.append(f"        _c: u8 := _m.data[{pos}]")
                    self.pre.append(f"        _d: u64 := 255u64")
                    self.pre.append(f"        if _c >= 48u8 && _c <= 57u8 {{ _d = u64(_c - 48u8) }}")
                    if base == 16:
                        self.pre.append(f"        else if _c >= 97u8 && _c <= 102u8 {{ _d = u64(_c - 87u8) }}")
                        self.pre.append(f"        else if _c >= 65u8 && _c <= 70u8 {{ _d = u64(_c - 55u8) }}")
                    self.pre.append(f"        if _d >= {base}u64 {{ stop }}")
                    self.pre.append(f"        {acc} = {acc} * {base}u64 + _d")
                    self.pre.append(f"        {digs} = {digs} + 1i32")
                    self.pre.append(f"        {pos} = {pos} +% 1u64")
                    self.pre.append(f"    }}")
                    self.pre.append(f"    if {digs} == 0i32 {{ {ok} = false }} else {{")
                    if is_long:
                        if spec in ("u", "x", "X"):
                            self.pre.append(f"        _zc_st_u64({self.m_arg}, {daddr}, {acc})")
                        else:
                            self.pre.append(f"        _zc_st_i64({self.m_arg}, {daddr}, ({neg}) ? (-i64({acc})) : i64({acc}))")
                    else:
                        if spec in ("u", "x", "X"):
                            self.pre.append(f"        _zc_st_u32({self.m_arg}, {daddr}, u32({acc}))")
                        else:
                            self.pre.append(f"        _zc_st_i32({self.m_arg}, {daddr}, ({neg}) ? (-i32({acc})) : i32({acc}))")
                    self.pre.append(f"        {cnt} = {cnt} + 1i32")
                    self.pre.append(f"    }}")
                    self.pre.append(f"}}")
                elif spec == "c":
                    self.pre.append(f"if {ok} {{ if _m.data[{pos}] == 0u8 {{ {ok} = false }} else {{ _zc_st_u8({self.m_arg}, {daddr}, _m.data[{pos}]); {pos} = {pos} +% 1u64; {cnt} = {cnt} + 1i32 }} }}")
                else:
                    self.pre.append(f"{ok} = false")
            i = j + 1
        return cnt, "i32"


def lift_c_flat_source(source: str, *, filename: str = "<input>", preprocess: bool = False) -> str:
    unit = parse_c_source(source, filename=filename)
    return FlatLifter(unit).lift()


def lift_c_flat_file(path: str, *, preprocess: bool = True, defines: Sequence[str] = (), include_dirs: Sequence[str] = ()) -> str:
    unit = parse_c_file(path, preprocess=preprocess, defines=defines, include_dirs=include_dirs)
    return FlatLifter(unit).lift()
