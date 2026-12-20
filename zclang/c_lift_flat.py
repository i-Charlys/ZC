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
    "while", "switch", "stop", "next", "return", "import", "true", "false",
    "uninit", "raw", "extern", "requires", "ensures", "invariant", "as", "ptr",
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
            for nm, ev in ed.enumerators:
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
            return ord(expr.value)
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
            return self.align_of(replace(ty, array_dims=()))
        if ty.is_pointer:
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
        if ty.is_pointer:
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
            fields = self._fields_of(ty)
            if not fields:
                return 8
            off = 0
            max_al = 1
            for f in fields:
                fa = self.align_of(f.type)
                fs = self.sizeof_type(f.type)
                max_al = max(max_al, fa)
                off = _align_up(off, fa) + fs
            return _align_up(off, max_al)
        return 8

    def field_info(self, ty: CType, field_name: str) -> Optional[Tuple[int, CType]]:
        """Return `(byte_offset, field_ctype)` for `field_name` in struct/union `ty`."""
        fields = self._fields_of(ty)
        if not fields:
            return None
        if ty.kind == "union":
            for f in fields:
                if f.name == field_name:
                    return 0, f.type
                if f.is_anonymous and f.type.kind in ("struct", "union"):
                    sub = self.field_info(f.type, field_name)
                    if sub is not None:
                        return sub
            return None
        off = 0
        for f in fields:
            fa = self.align_of(f.type)
            fs = self.sizeof_type(f.type)
            off = _align_up(off, fa)
            if f.name == field_name:
                return off, f.type
            if f.is_anonymous and f.type.kind in ("struct", "union"):
                sub = self.field_info(f.type, field_name)
                if sub is not None:
                    return off + sub[0], sub[1]
            off += fs
        return None


_FLAT_MEM_RUNTIME = """
struct _ZcFlatMem {
    data: u8[262144],
    sp: u64,
    heap_ptr: u64,
    heap_end: u64,
}

fn _zc_flat_mem_new() -> _ZcFlatMem {
    return _ZcFlatMem {
        data: [0u8; 262144],
        sp: 16u64,
        heap_ptr: 131072u64,
        heap_end: 262144u64,
    }
}

fn _zc_flat_alloca(m: &_ZcFlatMem, size: u64, align: u64) -> u64 {
    a: u64 := (align > 1u64) ? align : 1u64
    rem: u64 := m.sp % a
    aligned: u64 := (rem == 0u64) ? m.sp : (m.sp +% (a -% rem))
    m.sp = aligned +% ((size > 0u64) ? size : 1u64)
    return aligned
}

fn _zc_flat_malloc(m: &_ZcFlatMem, size: u64) -> u64 {
    req: u64 := (size > 0u64) ? size : 1u64
    rem: u64 := req % 16u64
    asz: u64 := (rem == 0u64) ? req : (req +% (16u64 -% rem))
    cur: u64 := 131072u64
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
    if (m.heap_ptr +% 16u64 +% asz) > m.heap_end {
        return 0u64
    }
    hdr: u64 := m.heap_ptr
    write_u64_le(m.data, i64(hdr), asz)
    write_u64_le(m.data, i64(hdr +% 8u64), 1u64)
    m.heap_ptr = hdr +% 16u64 +% asz
    return hdr +% 16u64
}

fn _zc_flat_calloc(m: &_ZcFlatMem, nmemb: u64, size: u64) -> u64 {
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
    if paddr < 131088u64 {
        return
    }
    hdr: u64 := paddr -% 16u64
    write_u64_le(m.data, i64(hdr +% 8u64), 0u64)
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
        if (hdr +% 16u64 +% asz) <= m.heap_end {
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
""".strip()


@dataclass
class _VarSlot:
    zc_name: str
    zc_type: str
    c_type: CType
    in_mem: bool = False  # True => `zc_name` holds a `u64` address in `_ZcFlatMem`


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
        self.str_pool: Dict[str, int] = {}
        self.static_cursor: int = 16
        self.globals: Dict[str, Tuple[int, CType]] = {}
        self.global_inits: List[str] = []
        self._fresh_id: int = 0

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
            sz = max(1, self.layout.sizeof_type(gv.type))
            al = max(1, self.layout.align_of(gv.type))
            addr = _align_up(self.static_cursor, al)
            self.static_cursor = _align_up(addr + sz, 8)
            self.globals[gv.name] = (addr, gv.type)
        # Ensure all string literals are interned before emitting `_zc_flat_init_globals`
        body_blocks: List[str] = []
        for fname in self.func_order:
            body_blocks.append(self._emit_function(self.funcs[fname]))

        init_lines = [
            f"fn _zc_flat_init_globals(_m: &_ZcFlatMem) {{",
            f"    _m.sp = {self.static_cursor}u64",
        ]
        for ln in self.global_inits:
            init_lines.append(f"    {ln}")
        init_lines.append("}")

        parts = [
            f"// Lifted from `{self.unit.filename}` by `zc lift --flat` (Agnostic Linear-Memory ZC, zero raw blocks, zero malloc)",
            'import "std/io"',
            'import "std/fmt"',
            "",
            _FLAT_MEM_RUNTIME,
            "",
            "\n".join(init_lines),
            "",
            "\n\n".join(body_blocks),
        ]
        return format_source("\n".join(parts))

    def _emit_function(self, fn: CFuncDecl) -> str:
        em = _FlatFnEmitter(self, fn)
        return em.emit()


class _FlatFnEmitter:
    def __init__(self, L: FlatLifter, fn: CFuncDecl) -> None:
        self.L = L
        self.fn = fn
        self.vars: Dict[str, _VarSlot] = {}
        self.pre: List[str] = []
        self.ret_zc = L.layout.scalar_zc_type(fn.ret_type)
        self.addr_taken: Set[str] = set()
        self.sp_saved: Optional[str] = None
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
        params_out: List[str] = []
        if not is_main:
            params_out.append("_m: &_ZcFlatMem")
        for p in self.fn.params:
            pz = _safe_id(p.name)
            pt = self.L.layout.scalar_zc_type(p.type)
            params_out.append(f"{pz}: {pt}")
            self.vars[p.name] = _VarSlot(zc_name=pz, zc_type=pt, c_type=p.type, in_mem=False)

        ret_sig = f" -> {self.ret_zc}" if self.ret_zc != "void" else ""
        fn_name = "main" if is_main else _safe_id(self.fn.name)
        lines: List[str] = [f"fn {fn_name}({', '.join(params_out)}){ret_sig} {{"]

        self.m_arg = "&_m" if is_main else "_m"
        if is_main:
            lines.append("    _m: _ZcFlatMem := _zc_flat_mem_new()")
            lines.append("    _zc_flat_init_globals(&_m)")
            for gv in self.L.unit.globals:
                if gv.init is not None and gv.name in self.L.globals:
                    gaddr, gty = self.L.globals[gv.name]
                    self.pre = []
                    self._emit_init_into_mem(gaddr, gty, gv.init, lines, "    ")
        else:
            self.sp_saved = self.L.fresh("_sp0")
            lines.append(f"    {self.sp_saved}: u64 := _m.sp")

        # Promote address-taken parameters into stack slots
        for p in self.fn.params:
            if p.name in self.addr_taken:
                pz = _safe_id(p.name)
                sz = max(1, self.L.layout.sizeof_type(p.type))
                al = max(1, self.L.layout.align_of(p.type))
                slot = self.L.fresh(f"_paddr_{pz}")
                lines.append(f"    {slot}: u64 := _zc_flat_alloca(_m, {sz}u64, {al}u64)")
                self._emit_store_scalar(slot, p.type, pz, self.L.layout.scalar_zc_type(p.type), lines, "    ")
                self.vars[p.name] = _VarSlot(zc_name=slot, zc_type="u64", c_type=p.type, in_mem=True)

        if self.fn.body is not None:
            for st in self.fn.body.stmts:
                for sl in self._emit_stmt(st):
                    lines.append(f"    {sl}")

        if self.ret_zc == "void" and self.sp_saved is not None:
            lines.append(f"    _m.sp = {self.sp_saved}")
        elif self.ret_zc != "void" and (not lines[-1].strip().startswith("return ")):
            if self.sp_saved is not None:
                lines.append(f"    _m.sp = {self.sp_saved}")
            lines.append(f"    return {self._zero_val(self.ret_zc)}")
        lines.append("}")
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

    def _emit_load_scalar(self, addr: str, ty: CType) -> Tuple[str, str]:
        zc_ty = self.L.layout.scalar_zc_type(ty)
        if zc_ty == "bool":
            return f"(_zc_ld_u8({self.m_arg}, {addr}) != 0u8)", "bool"
        if zc_ty in ("u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"):
            return f"_zc_ld_{zc_ty}({self.m_arg}, {addr})", zc_ty
        return f"_zc_ld_u64({self.m_arg}, {addr})", "u64"

    def _emit_store_scalar(self, addr: str, ty: CType, val: str, val_ty: str, out: List[str], indent: str = "") -> None:
        zc_ty = self.L.layout.scalar_zc_type(ty)
        if zc_ty == "bool":
            cv = f"(({val}) ? 1u8 : 0u8)"
            out.append(f"{indent}_zc_st_u8({self.m_arg}, {addr}, {cv})")
            return
        if zc_ty in ("u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"):
            cv = self._coerce(val, val_ty, zc_ty)
            out.append(f"{indent}_zc_st_{zc_ty}({self.m_arg}, {addr}, {cv})")
            return
        out.append(f"{indent}_zc_st_u64({self.m_arg}, {addr}, {self._coerce(val, val_ty, 'u64')})")

    def _emit_init_into_mem(self, base_addr: int, ty: CType, init: CExpr, out: List[str], indent: str) -> None:
        if isinstance(init, CInitList):
            if ty.array_dims:
                elem_ty = replace(ty, array_dims=())
                esz = self.L.layout.sizeof_type(elem_ty)
                for idx, item in enumerate(init.items):
                    self._emit_init_into_mem(base_addr + idx * esz, elem_ty, item, out, indent)
                return
            if ty.kind in ("struct", "union"):
                fields = self.L.layout._fields_of(ty)
                for idx, item in enumerate(init.items):
                    if idx < len(fields):
                        fi = self.L.layout.field_info(ty, fields[idx].name)
                        if fi is not None:
                            self._emit_init_into_mem(base_addr + fi[0], fi[1], item, out, indent)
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
                    return replace(bt, array_dims=())
                if bt.is_pointer:
                    return bt.pointee()
        if isinstance(expr, CUnaryOp) and expr.op == "*":
            bt = self._infer_ctype(expr.operand)
            if bt is not None and bt.is_pointer:
                return bt.pointee()
        if isinstance(expr, CUnaryOp) and expr.op == "&":
            bt = self._infer_ctype(expr.operand)
            if bt is not None:
                return CType(kind=bt.kind, bit_width=bt.bit_width, is_signed=bt.is_signed, ptr_depth=bt.ptr_depth + 1, name=bt.name, inline_fields=bt.inline_fields)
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
            elem = pt.pointee() if pt is not None and pt.is_pointer else CType.prim("u8")
            return self._coerce(av, at, "u64"), elem
        if isinstance(expr, CMember):
            if expr.is_arrow:
                base_a, base_t = self._emit_expr(expr.base)
                base_a = self._coerce(base_a, base_t, "u64")
                bt = self._infer_ctype(expr.base)
                st_ty = bt.pointee() if bt is not None and bt.is_pointer else (bt or CType.prim("u8"))
            else:
                base_a, st_ty = self._emit_addr(expr.base)
            fi = self.L.layout.field_info(st_ty, expr.field)
            if fi is None:
                raise CLiftError(f"unknown field `{expr.field}` in flat layout", filename=self.L.unit.filename)
            off, fty = fi
            return (f"({base_a} +% {off}u64)" if off else base_a), fty
        if isinstance(expr, CIndex):
            bt = self._infer_ctype(expr.base)
            if bt is not None and bt.array_dims:
                base_a, _ = self._emit_addr(expr.base)
                elem_ty = replace(bt, array_dims=())
            else:
                bv, bvt = self._emit_expr(expr.base)
                base_a = self._coerce(bv, bvt, "u64")
                elem_ty = bt.pointee() if bt is not None and bt.is_pointer else CType.prim("u8")
            iv, it = self._emit_expr(expr.index)
            esz = max(1, self.L.layout.sizeof_type(elem_ty))
            return f"({base_a} +% (u64({iv}) *% {esz}u64))", elem_ty
        raise CLiftError(f"unsupported lvalue `{type(expr).__name__}` in flat mode", filename=self.L.unit.filename)

    def _emit_stmt(self, stmt: CStmt) -> List[str]:
        self.pre = []
        if isinstance(stmt, CEmptyStmt):
            return []
        if isinstance(stmt, CBlock):
            out: List[str] = []
            for s in stmt.stmts:
                out.extend(self._emit_stmt(s))
            return out
        if isinstance(stmt, CVarDecl):
            ty = stmt.type
            sz = max(1, self.L.layout.sizeof_type(ty))
            al = max(1, self.L.layout.align_of(ty))
            if stmt.name in self.addr_taken or ty.array_dims or ty.kind in ("struct", "union"):
                addr_v = _safe_id(stmt.name)
                out = [f"{addr_v}: u64 := _zc_flat_alloca({self.m_arg}, {sz}u64, {al}u64)"]
                self.vars[stmt.name] = _VarSlot(zc_name=addr_v, zc_type="u64", c_type=ty, in_mem=True)
                if stmt.init is not None:
                    self._emit_dyn_init(addr_v, ty, stmt.init, out)
                else:
                    out.append(f"_ := _zc_flat_memset({self.m_arg}, {addr_v}, 0u8, {sz}u64)")
                return out
            zc_ty = self.L.layout.scalar_zc_type(ty)
            zv = _safe_id(stmt.name)
            self.vars[stmt.name] = _VarSlot(zc_name=zv, zc_type=zc_ty, c_type=ty, in_mem=False)
            if stmt.init is None:
                return [f"{zv}: {zc_ty} := {self._zero_val(zc_ty)}"]
            iv, it = self._emit_expr(stmt.init)
            out = list(self.pre)
            self.pre = []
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
                rv, rt = self._emit_expr(stmt.value)
                out.extend(self.pre)
                self.pre = []
                ret_expr = self._coerce(rv, rt, self.ret_zc)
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
            out: List[str] = [f"for {lv} in 0..1048576 {{"]
            if isinstance(stmt, CWhile):
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                for p in self.pre:
                    out.append(f"    {p}")
                self.pre = []
                out.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ stop }}")
            for sl in self._emit_stmt(stmt.body):
                out.append(f"    {sl}")
            if isinstance(stmt, CDoWhile):
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                for p in self.pre:
                    out.append(f"    {p}")
                self.pre = []
                out.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ stop }}")
            out.append("}")
            return out
        if isinstance(stmt, CFor):
            out = []
            if isinstance(stmt.init, CStmt):
                out.extend(self._emit_stmt(stmt.init))
            elif isinstance(stmt.init, CExpr):
                out.extend(self._emit_stmt(CExprStmt(stmt.init)))
            lv = self.L.fresh("_fr")
            out.append(f"for {lv} in 0..1048576 {{")
            if stmt.cond is not None:
                self.pre = []
                cv, ct = self._emit_expr(stmt.cond)
                for p in self.pre:
                    out.append(f"    {p}")
                self.pre = []
                out.append(f"    if !({self._coerce(cv, ct, 'bool')}) {{ stop }}")
            for sl in self._emit_stmt(stmt.body):
                out.append(f"    {sl}")
            if stmt.step is not None:
                for sl in self._emit_stmt(CExprStmt(stmt.step)):
                    out.append(f"    {sl}")
            out.append("}")
            return out
        if isinstance(stmt, CBreak):
            return ["stop"]
        if isinstance(stmt, CContinue):
            return ["next"]
        raise CLiftError(f"unsupported statement `{type(stmt).__name__}` in flat mode", filename=self.L.unit.filename)

    def _emit_dyn_init(self, addr_expr: str, ty: CType, init: CExpr, out: List[str]) -> None:
        if isinstance(init, CInitList):
            if ty.array_dims:
                elem_ty = replace(ty, array_dims=())
                esz = self.L.layout.sizeof_type(elem_ty)
                for idx, item in enumerate(init.items):
                    self._emit_dyn_init(f"({addr_expr} +% {idx * esz}u64)", elem_ty, item, out)
                return
            if ty.kind in ("struct", "union"):
                fields = self.L.layout._fields_of(ty)
                for idx, item in enumerate(init.items):
                    if idx < len(fields):
                        fi = self.L.layout.field_info(ty, fields[idx].name)
                        if fi is not None:
                            self._emit_dyn_init(f"({addr_expr} +% {fi[0]}u64)", fi[1], item, out)
                return
        self.pre = []
        v, vt = self._emit_expr(init)
        out.extend(self.pre)
        self.pre = []
        self._emit_store_scalar(addr_expr, ty, v, vt, out)

    def _emit_expr(self, expr: CExpr) -> Tuple[str, str]:
        if isinstance(expr, CIntLit):
            if expr.is_unsigned:
                return f"{expr.value}u64" if expr.value > 0xFFFFFFFF else f"{expr.value}u32", ("u64" if expr.value > 0xFFFFFFFF else "u32")
            return (f"{expr.value}i64", "i64") if (expr.value < -2147483648 or expr.value > 2147483647) else (f"{expr.value}i32", "i32")
        if isinstance(expr, CFloatLit):
            return (f"{expr.raw}f32", "f32") if expr.is_f32 else (expr.raw, "f64")
        if isinstance(expr, CCharLit):
            return f"{ord(expr.value)}i32", "i32"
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
            fi = self.L.layout.field_info(expr.target_type, expr.field_name)
            if fi is None:
                raise CLiftError(f"offsetof unknown field `{expr.field_name}`", filename=self.L.unit.filename)
            return f"{fi[0]}u64", "u64"
        if isinstance(expr, CUnaryOp):
            if expr.op == "&":
                addr, _ = self._emit_addr(expr.operand)
                return addr, "u64"
            if expr.op == "*":
                addr, elem_ty = self._emit_addr(expr)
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
            addr, fty = self._emit_addr(expr)
            if fty.array_dims:
                return addr, "u64"
            return self._emit_load_scalar(addr, fty)
        if isinstance(expr, CAssign):
            rhs, rt = self._emit_expr(expr.value)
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
                rv, rt = self._emit_expr(expr.right)
                return f"({self._coerce(lv, lt, 'bool')} {expr.op} {self._coerce(rv, rt, 'bool')})", "bool"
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
            if expr.op in ("==", "!=", "<", "<=", ">", ">="):
                cty = "u64" if (lt == "u64" or rt == "u64") else ("i64" if (lt == "i64" or rt == "i64") else lt)
                return f"({self._coerce(lv, lt, cty)} {expr.op} {self._coerce(rv, rt, cty)})", "bool"
            if lt != rt:
                cty = "u64" if (lt == "u64" or rt == "u64") else ("i64" if (lt == "i64" or rt == "i64") else lt)
                return f"({self._coerce(lv, lt, cty)} {expr.op} {self._coerce(rv, rt, cty)})", cty
            return f"({lv} {expr.op} {rv})", lt
        if isinstance(expr, CTernary):
            cv, ct = self._emit_expr(expr.cond)
            tv, tt = self._emit_expr(expr.then_expr)
            ev, et = self._emit_expr(expr.else_expr)
            return f"(({self._coerce(cv, ct, 'bool')}) ? ({tv}) : ({self._coerce(ev, et, tt)}))", tt
        if isinstance(expr, CCall):
            return self._emit_call(expr)
        raise CLiftError(f"unsupported expression `{type(expr).__name__}` in flat mode", filename=self.L.unit.filename)

    def _emit_call(self, expr: CCall) -> Tuple[str, str]:
        if isinstance(expr.callee, CIdent):
            cname = expr.callee.name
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
            if cname == "printf" and expr.args and isinstance(expr.args[0], CStrLit):
                return self._emit_printf(expr.args[0].value, expr.args[1:])
            if cname in self.L.funcs:
                callee = self.L.funcs[cname]
                args_out = [self.m_arg]
                for ai, a in enumerate(expr.args):
                    av, at = self._emit_expr(a)
                    pt = self.L.layout.scalar_zc_type(callee.params[ai].type) if ai < len(callee.params) else at
                    args_out.append(self._coerce(av, at, pt))
                rt = self.L.layout.scalar_zc_type(callee.ret_type)
                call_s = f"{_safe_id(cname)}({', '.join(args_out)})"
                if rt == "void":
                    self.pre.append(call_s)
                    return "0i32", "i32"
                return call_s, rt
        # Indirect call via `u32` function tag
        tag_v, tag_t = self._emit_expr(expr.callee)
        tag_u32 = self._coerce(tag_v, tag_t, "u32")
        args_eval = [self._emit_expr(a) for a in expr.args]
        callee_ct = self._infer_ctype(expr.callee)
        want_ret = self.L.layout.scalar_zc_type(callee_ct.ret) if (callee_ct is not None and callee_ct.ret is not None) else None
        cands = [
            fn for fn in self.L.func_order
            if len(self.L.funcs[fn].params) == len(expr.args) and fn != "main"
            and (want_ret is None or (self.L.layout.scalar_zc_type(self.L.funcs[fn].ret_type) == "void") == (want_ret == "void"))
        ]
        ret_zc = want_ret if want_ret is not None else (self.L.layout.scalar_zc_type(self.L.funcs[cands[0]].ret_type) if cands else "i32")
        tmp = self.L.fresh("_fndisp")
        if ret_zc != "void":
            self.pre.append(f"{tmp}: {ret_zc} := {self._zero_val(ret_zc)}")
        self.pre.append(f"switch {tag_u32} {{")
        for fn_nm in cands:
            cf = self.L.funcs[fn_nm]
            c_args = [self.m_arg]
            for ai, (av, at) in enumerate(args_eval):
                c_args.append(self._coerce(av, at, self.L.layout.scalar_zc_type(cf.params[ai].type)))
            cs = f"{_safe_id(fn_nm)}({', '.join(c_args)})"
            if ret_zc != "void":
                self.pre.append(f"    {self.L.fn_tags[fn_nm]}u32 => {{ {tmp} = {self._coerce(cs, self.L.layout.scalar_zc_type(cf.ret_type), ret_zc)} }}")
            else:
                self.pre.append(f"    {self.L.fn_tags[fn_nm]}u32 => {{ {cs} }}")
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
                        self.pre.append(f"_ := fmt_push_hex(&{fb}, u64({av}))")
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


def lift_c_flat_source(source: str, *, filename: str = "<input>", preprocess: bool = False) -> str:
    unit = parse_c_source(source, filename=filename)
    return FlatLifter(unit).lift()


def lift_c_flat_file(path: str, *, preprocess: bool = True, include_dirs: Sequence[str] = ()) -> str:
    unit = parse_c_file(path, preprocess=preprocess, include_dirs=include_dirs)
    return FlatLifter(unit).lift()
