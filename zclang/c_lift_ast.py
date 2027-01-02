"""Zero-float, frozen typed C11/GNU C AST for `zc lift` (Phase 9A).

Strictly adheres to ZC's zero-float policy:
- Zero float literals, zero `float()` calls, and zero `/` true-division operators.
- All bit widths, array lengths, byte sizes, and constant evaluations use exact `int`.
- C floating-point literals (`CFloatLit`) preserve their exact source spelling (`raw: str`).
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Dict, Optional, Tuple, Union


# ---------------------------------------------------------------------------
# Source Span & Canonical Primitive Type Tables (exact int, zero floats)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CSpan:
    """1-based source location span in a C translation unit."""

    line: int = 1
    col: int = 1
    end_line: int = 1
    end_col: int = 1
    file: str = ""


# Canonical scalar kind -> (bit_width, is_signed, default_lp64_bytes)
_PRIM_SPEC: Dict[str, Tuple[int, Optional[bool], int]] = {
    "i8": (8, True, 1),
    "u8": (8, False, 1),
    "i16": (16, True, 2),
    "u16": (16, False, 2),
    "i32": (32, True, 4),
    "u32": (32, False, 4),
    "i64": (64, True, 8),
    "u64": (64, False, 8),
    "i128": (128, True, 16),
    "u128": (128, False, 16),
    "usize": (64, False, 8),
    "isize": (64, True, 8),
    "f32": (32, None, 4),
    "f64": (64, None, 8),
    "bool": (8, False, 1),
    "void": (0, None, 0),
}

INT_KINDS = frozenset(
    {"i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "i128", "u128", "usize", "isize"}
)
FLOAT_KINDS = frozenset({"f32", "f64"})
SCALAR_KINDS = frozenset(_PRIM_SPEC.keys())


# ---------------------------------------------------------------------------
# CTypeNode — Full Recursive C11 Declarator Tree
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CBaseTypeNode:
    """Leaf base type node inside a C11 declarator tree (with base-level qualifiers)."""

    kind: str
    bit_width: int = 0
    is_signed: Optional[bool] = None
    is_const: bool = False
    is_restrict: bool = False
    is_volatile: bool = False
    address_space: Optional[str] = None
    name: Optional[str] = None
    c_name: str = ""
    typeof_expr: Optional["CExpr"] = None


@dataclass(frozen=True)
class CPtrNode:
    """Pointer indirection node wrapping `inner` with per-level C11 qualifiers."""

    inner: "CTypeNode"
    is_const: bool = False
    is_restrict: bool = False
    is_volatile: bool = False
    address_space: Optional[str] = None


@dataclass(frozen=True)
class CArrayNode:
    """Array node wrapping element type `inner` (outermost dimension wraps inner)."""

    inner: "CTypeNode"
    length: Optional[int] = None


@dataclass(frozen=True)
class CFuncNode:
    """Function type node returning `ret` with parameter types `params`."""

    ret: "CTypeNode"
    params: Tuple["CType", ...] = ()
    is_variadic: bool = False


CTypeNode = Union[CBaseTypeNode, CPtrNode, CArrayNode, CFuncNode]


def _base_node_from_fields(
    kind: str,
    bit_width: int,
    is_signed: Optional[bool],
    is_const: bool,
    is_restrict: bool,
    is_volatile: bool,
    address_space: Optional[str],
    name: Optional[str],
    c_name: str,
    typeof_expr: Optional["CExpr"],
) -> CBaseTypeNode:
    return CBaseTypeNode(
        kind=kind,
        bit_width=bit_width,
        is_signed=is_signed,
        is_const=is_const,
        is_restrict=is_restrict,
        is_volatile=is_volatile,
        address_space=address_space,
        name=name,
        c_name=c_name,
        typeof_expr=typeof_expr,
    )


def _qualify_decl_node(
    node: CTypeNode,
    *,
    is_const: bool = False,
    is_restrict: bool = False,
    is_volatile: bool = False,
    address_space: Optional[str] = None,
) -> CTypeNode:
    """Apply C11 §6.7.3 qualifiers to a declarator tree node."""
    if isinstance(node, CPtrNode):
        return CPtrNode(
            inner=node.inner,
            is_const=node.is_const or is_const,
            is_restrict=node.is_restrict or is_restrict,
            is_volatile=node.is_volatile or is_volatile,
            address_space=address_space if address_space is not None else node.address_space,
        )
    if isinstance(node, CArrayNode):
        # C11 §6.7.3p9: qualifier on an array type qualifies its element type.
        return CArrayNode(
            inner=_qualify_decl_node(
                node.inner,
                is_const=is_const,
                is_restrict=is_restrict,
                is_volatile=is_volatile,
                address_space=address_space,
            ),
            length=node.length,
        )
    if isinstance(node, CBaseTypeNode):
        return CBaseTypeNode(
            kind=node.kind,
            bit_width=node.bit_width,
            is_signed=node.is_signed,
            is_const=node.is_const or is_const,
            is_restrict=node.is_restrict or is_restrict,
            is_volatile=node.is_volatile or is_volatile,
            address_space=address_space if address_space is not None else node.address_space,
            name=node.name,
            c_name=node.c_name,
            typeof_expr=node.typeof_expr,
        )
    return node


def rename_declarator_base(
    node: Optional[CTypeNode],
    *,
    name: Optional[str] = None,
    c_name: Optional[str] = None,
    keep_existing_name: bool = False,
) -> Optional[CTypeNode]:
    """Update the leaf `CBaseTypeNode` tag/spelling inside a declarator tree."""
    if node is None:
        return None
    if isinstance(node, CPtrNode):
        return CPtrNode(
            inner=rename_declarator_base(node.inner, name=name, c_name=c_name, keep_existing_name=keep_existing_name),  # type: ignore[arg-type]
            is_const=node.is_const,
            is_restrict=node.is_restrict,
            is_volatile=node.is_volatile,
            address_space=node.address_space,
        )
    if isinstance(node, CArrayNode):
        return CArrayNode(
            inner=rename_declarator_base(node.inner, name=name, c_name=c_name, keep_existing_name=keep_existing_name),  # type: ignore[arg-type]
            length=node.length,
        )
    if isinstance(node, CFuncNode):
        return CFuncNode(
            ret=rename_declarator_base(node.ret, name=name, c_name=c_name, keep_existing_name=keep_existing_name),  # type: ignore[arg-type]
            params=node.params,
            is_variadic=node.is_variadic,
        )
    return CBaseTypeNode(
        kind=node.kind,
        bit_width=node.bit_width,
        is_signed=node.is_signed,
        is_const=node.is_const,
        is_restrict=node.is_restrict,
        is_volatile=node.is_volatile,
        address_space=node.address_space,
        name=node.name if keep_existing_name else (name if name is not None else node.name),
        c_name=c_name if c_name is not None else node.c_name,
        typeof_expr=node.typeof_expr,
    )


def _base_node_of_decl(node: CTypeNode) -> Optional[CBaseTypeNode]:
    cur: CTypeNode = node
    while True:
        if isinstance(cur, CBaseTypeNode):
            return cur
        if isinstance(cur, (CPtrNode, CArrayNode)):
            cur = cur.inner
        elif isinstance(cur, CFuncNode):
            cur = cur.ret
        else:
            return None


def _sizeof_decl_node(node: CTypeNode, ptr_bytes: int = 8) -> Optional[int]:
    if isinstance(node, CPtrNode):
        return ptr_bytes
    if isinstance(node, CArrayNode):
        if node.length is None:
            return None
        elem_sz = _sizeof_decl_node(node.inner, ptr_bytes)
        if elem_sz is None:
            return None
        return node.length * elem_sz
    if isinstance(node, CFuncNode):
        return None
    if node.kind in _PRIM_SPEC:
        return _PRIM_SPEC[node.kind][2]
    if node.kind == "enum":
        return 4
    return None


def _alignof_decl_node(node: CTypeNode, ptr_bytes: int = 8) -> Optional[int]:
    if isinstance(node, CPtrNode):
        return ptr_bytes
    if isinstance(node, CArrayNode):
        return _alignof_decl_node(node.inner, ptr_bytes)
    if isinstance(node, CFuncNode):
        return None
    if node.kind == "void":
        return None
    if node.kind in _PRIM_SPEC:
        return _PRIM_SPEC[node.kind][2]
    if node.kind == "enum":
        return 4
    return None


def _wrap_ptrs_on_node(
    node: CTypeNode,
    ptr_depth: int,
    ptr_const: Tuple[bool, ...],
    ptr_restrict: Tuple[bool, ...],
    ptr_volatile: Tuple[bool, ...],
    ptr_address_space: Tuple[Optional[str], ...],
) -> CTypeNode:
    cur = node
    for idx in range(ptr_depth - 1, -1, -1):
        cur = CPtrNode(
            inner=cur,
            is_const=ptr_const[idx] if idx < len(ptr_const) else False,
            is_restrict=ptr_restrict[idx] if idx < len(ptr_restrict) else False,
            is_volatile=ptr_volatile[idx] if idx < len(ptr_volatile) else False,
            address_space=ptr_address_space[idx] if idx < len(ptr_address_space) else None,
        )
    return cur


# ---------------------------------------------------------------------------
# CType — Full C11 Type Representation
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CType:
    """Explicitly typed C11 type representation.

    Tracks:
    - Canonical scalar kind (`i8/u8/i16/u16/i32/u32/i64/u64/usize/isize/f32/f64/bool/void`),
      aggregate kind (`struct`/`union`/`enum`), or function-pointer kind (`fn_ptr`).
    - Exact `bit_width` (`int`) and `is_signed` (`True`/`False`/`None`).
    - Pointer indirection depth (`ptr_depth`) and qualifiers (`is_const`, `is_restrict`,
      `is_volatile`, plus per-pointer-level `ptr_const` / `ptr_restrict` / `ptr_volatile` /
      `ptr_address_space`).
    - Fixed/unsized array dimensions (`array_dims`, outermost first).
    - Full recursive C11 declarator tree (`declarator`: `CBaseTypeNode | CPtrNode | CArrayNode | CFuncNode`)
      preserving exact nesting order (e.g. `int (*p)[4]` vs `int *a[4]`) and per-level qualifiers.
    - Aggregate tag or typedef name (`name`) and inline anonymous member fields (`inline_fields`).
    - Function-pointer signature (`params`, `ret`, `is_variadic`).
    """

    kind: str
    bit_width: int = 0
    is_signed: Optional[bool] = None
    ptr_depth: int = 0
    is_const: bool = False
    is_restrict: bool = False
    is_volatile: bool = False
    address_space: Optional[str] = None
    ptr_const: Tuple[bool, ...] = ()
    ptr_restrict: Tuple[bool, ...] = ()
    ptr_volatile: Tuple[bool, ...] = ()
    ptr_address_space: Tuple[Optional[str], ...] = ()
    array_dims: Tuple[Optional[int], ...] = ()
    name: Optional[str] = None
    inline_fields: Tuple["CField", ...] = ()
    params: Tuple["CType", ...] = ()
    ret: Optional["CType"] = None
    is_variadic: bool = False
    c_name: str = ""
    typeof_expr: Optional["CExpr"] = None
    declarator: Optional[CTypeNode] = None

    def __post_init__(self) -> None:
        if self.declarator is not None:
            d_ptrs = 0
            d_dims: list[Optional[int]] = []
            d_p_const: list[bool] = []
            d_p_restrict: list[bool] = []
            d_p_volatile: list[bool] = []
            d_p_as: list[Optional[str]] = []
            cur: CTypeNode = self.declarator
            while isinstance(cur, (CPtrNode, CArrayNode)):
                if isinstance(cur, CPtrNode):
                    d_ptrs += 1
                    d_p_const.append(cur.is_const)
                    d_p_restrict.append(cur.is_restrict)
                    d_p_volatile.append(cur.is_volatile)
                    d_p_as.append(cur.address_space)
                    cur = cur.inner
                else:
                    d_dims.append(cur.length)
                    cur = cur.inner
            stale = (
                d_ptrs != self.ptr_depth
                or tuple(d_dims) != self.array_dims
                or tuple(d_p_const) != self.ptr_const
                or tuple(d_p_restrict) != self.ptr_restrict
                or tuple(d_p_volatile) != self.ptr_volatile
                or tuple(d_p_as) != self.ptr_address_space
            )
            if not stale and isinstance(cur, CBaseTypeNode):
                stale = (
                    cur.kind != self.kind
                    or cur.name != self.name
                    or cur.c_name != self.c_name
                    or cur.bit_width != self.bit_width
                    or cur.is_signed != self.is_signed
                    or cur.is_const != self.is_const
                    or cur.address_space != self.address_space
                    or (cur.is_volatile or any(d_p_volatile)) != self.is_volatile
                    or (cur.is_restrict or any(d_p_restrict)) != self.is_restrict
                )
            elif not stale and isinstance(cur, CFuncNode):
                stale = self.kind != "fn_ptr"
            if stale:
                object.__setattr__(self, "declarator", None)

    def _ensure_declarator(self) -> CTypeNode:
        if self.declarator is not None:
            return self.declarator
        if self.kind == "fn_ptr":
            ret_t = self.ret if self.ret is not None else CType.prim("void")
            node: CTypeNode = CFuncNode(
                ret=ret_t._ensure_declarator(),
                params=self.params,
                is_variadic=self.is_variadic,
            )
            node = _wrap_ptrs_on_node(
                node,
                self.ptr_depth,
                self.ptr_const,
                self.ptr_restrict,
                self.ptr_volatile,
                self.ptr_address_space,
            )
            for dim in reversed(self.array_dims):
                node = CArrayNode(inner=node, length=dim)
            return node
        base = _base_node_from_fields(
            self.kind,
            self.bit_width,
            self.is_signed,
            self.is_const,
            self.is_restrict,
            self.is_volatile,
            self.address_space,
            self.name,
            self.c_name,
            self.typeof_expr,
        )
        node = _wrap_ptrs_on_node(
            base,
            self.ptr_depth,
            self.ptr_const,
            self.ptr_restrict,
            self.ptr_volatile,
            self.ptr_address_space,
        )
        for dim in reversed(self.array_dims):
            node = CArrayNode(inner=node, length=dim)
        return node

    # --- Factories ----------------------------------------------------------

    @classmethod
    def prim(
        cls,
        kind: str,
        *,
        ptr_depth: int = 0,
        is_const: bool = False,
        is_restrict: bool = False,
        is_volatile: bool = False,
        address_space: Optional[str] = None,
        array_dims: Tuple[Optional[int], ...] = (),
        c_name: str = "",
    ) -> "CType":
        if kind not in _PRIM_SPEC:
            raise ValueError(f"Unknown primitive CType kind: {kind!r}")
        bits, signed, _ = _PRIM_SPEC[kind]
        eff_cname = c_name or kind
        p_const = (False,) * ptr_depth
        p_restrict = (is_restrict,) + (False,) * (ptr_depth - 1) if ptr_depth > 0 else ()
        p_volatile = (False,) * ptr_depth
        p_as = (None,) * ptr_depth
        decl: CTypeNode = _base_node_from_fields(
            kind, bits, signed, is_const, is_restrict if ptr_depth == 0 else False, is_volatile, address_space, None, eff_cname, None
        )
        decl = _wrap_ptrs_on_node(decl, ptr_depth, p_const, p_restrict, p_volatile, p_as)
        for dim in reversed(array_dims):
            decl = CArrayNode(inner=decl, length=dim)
        return cls(
            kind=kind,
            bit_width=bits,
            is_signed=signed,
            ptr_depth=ptr_depth,
            is_const=is_const,
            is_restrict=is_restrict,
            is_volatile=is_volatile,
            address_space=address_space,
            ptr_const=p_const,
            ptr_restrict=p_restrict,
            ptr_volatile=p_volatile,
            ptr_address_space=p_as,
            array_dims=array_dims,
            c_name=eff_cname,
            declarator=decl,
        )

    @classmethod
    def struct(
        cls,
        name: Optional[str],
        *,
        ptr_depth: int = 0,
        is_const: bool = False,
        is_restrict: bool = False,
        address_space: Optional[str] = None,
        inline_fields: Tuple["CField", ...] = (),
        c_name: str = "",
    ) -> "CType":
        eff_cname = c_name or (f"struct {name}" if name else "struct")
        p_const = (False,) * ptr_depth
        p_restrict = (is_restrict,) + (False,) * (ptr_depth - 1) if ptr_depth > 0 else ()
        p_volatile = (False,) * ptr_depth
        p_as = (None,) * ptr_depth
        decl: CTypeNode = _base_node_from_fields(
            "struct", 0, None, is_const, is_restrict if ptr_depth == 0 else False, False, address_space, name, eff_cname, None
        )
        decl = _wrap_ptrs_on_node(decl, ptr_depth, p_const, p_restrict, p_volatile, p_as)
        return cls(
            kind="struct",
            bit_width=0,
            is_signed=None,
            ptr_depth=ptr_depth,
            is_const=is_const,
            is_restrict=is_restrict,
            address_space=address_space,
            ptr_const=p_const,
            ptr_restrict=p_restrict,
            ptr_volatile=p_volatile,
            ptr_address_space=p_as,
            name=name,
            inline_fields=inline_fields,
            c_name=eff_cname,
            declarator=decl,
        )

    @classmethod
    def union(
        cls,
        name: Optional[str],
        *,
        ptr_depth: int = 0,
        is_const: bool = False,
        is_restrict: bool = False,
        address_space: Optional[str] = None,
        inline_fields: Tuple["CField", ...] = (),
        c_name: str = "",
    ) -> "CType":
        eff_cname = c_name or (f"union {name}" if name else "union")
        p_const = (False,) * ptr_depth
        p_restrict = (is_restrict,) + (False,) * (ptr_depth - 1) if ptr_depth > 0 else ()
        p_volatile = (False,) * ptr_depth
        p_as = (None,) * ptr_depth
        decl: CTypeNode = _base_node_from_fields(
            "union", 0, None, is_const, is_restrict if ptr_depth == 0 else False, False, address_space, name, eff_cname, None
        )
        decl = _wrap_ptrs_on_node(decl, ptr_depth, p_const, p_restrict, p_volatile, p_as)
        return cls(
            kind="union",
            bit_width=0,
            is_signed=None,
            ptr_depth=ptr_depth,
            is_const=is_const,
            is_restrict=is_restrict,
            address_space=address_space,
            ptr_const=p_const,
            ptr_restrict=p_restrict,
            ptr_volatile=p_volatile,
            ptr_address_space=p_as,
            name=name,
            inline_fields=inline_fields,
            c_name=eff_cname,
            declarator=decl,
        )

    @classmethod
    def enum(
        cls,
        name: Optional[str],
        *,
        ptr_depth: int = 0,
        is_const: bool = False,
        is_restrict: bool = False,
        address_space: Optional[str] = None,
        c_name: str = "",
    ) -> "CType":
        eff_cname = c_name or (f"enum {name}" if name else "enum")
        p_const = (False,) * ptr_depth
        p_restrict = (is_restrict,) + (False,) * (ptr_depth - 1) if ptr_depth > 0 else ()
        p_volatile = (False,) * ptr_depth
        p_as = (None,) * ptr_depth
        decl: CTypeNode = _base_node_from_fields(
            "enum", 32, True, is_const, is_restrict if ptr_depth == 0 else False, False, address_space, name, eff_cname, None
        )
        decl = _wrap_ptrs_on_node(decl, ptr_depth, p_const, p_restrict, p_volatile, p_as)
        return cls(
            kind="enum",
            bit_width=32,
            is_signed=True,
            ptr_depth=ptr_depth,
            is_const=is_const,
            is_restrict=is_restrict,
            address_space=address_space,
            ptr_const=p_const,
            ptr_restrict=p_restrict,
            ptr_volatile=p_volatile,
            ptr_address_space=p_as,
            name=name,
            c_name=eff_cname,
            declarator=decl,
        )

    @classmethod
    def fn_ptr(
        cls,
        ret: "CType",
        params: Tuple["CType", ...] = (),
        *,
        name: Optional[str] = None,
        is_variadic: bool = False,
        ptr_depth: int = 1,
        is_const: bool = False,
        address_space: Optional[str] = None,
        array_dims: Tuple[Optional[int], ...] = (),
        c_name: str = "",
    ) -> "CType":
        p_const = (False,) * ptr_depth
        p_restrict = (False,) * ptr_depth
        p_volatile = (False,) * ptr_depth
        p_as = (None,) * ptr_depth
        decl: CTypeNode = CFuncNode(
            ret=ret._ensure_declarator(),
            params=params,
            is_variadic=is_variadic,
        )
        decl = _wrap_ptrs_on_node(decl, ptr_depth, p_const, p_restrict, p_volatile, p_as)
        for dim in reversed(array_dims):
            decl = CArrayNode(inner=decl, length=dim)
        return cls(
            kind="fn_ptr",
            bit_width=64,
            is_signed=None,
            ptr_depth=ptr_depth,
            is_const=is_const,
            address_space=address_space,
            ptr_const=p_const,
            ptr_restrict=p_restrict,
            ptr_volatile=p_volatile,
            ptr_address_space=p_as,
            array_dims=array_dims,
            name=name,
            params=params,
            ret=ret,
            is_variadic=is_variadic,
            c_name=c_name or (name or "fn_ptr"),
            declarator=decl,
        )

    # --- Derived type builders ----------------------------------------------

    def with_ptr(
        self,
        *,
        is_const: bool = False,
        is_restrict: bool = False,
        is_volatile: bool = False,
        address_space: Optional[str] = None,
    ) -> "CType":
        """Wrap this type with an additional pointer indirection level."""
        inner_decl = self._ensure_declarator()
        new_decl = CPtrNode(
            inner=inner_decl,
            is_const=is_const,
            is_restrict=is_restrict,
            is_volatile=is_volatile,
            address_space=address_space,
        )
        return CType(
            kind=self.kind,
            bit_width=self.bit_width,
            is_signed=self.is_signed,
            ptr_depth=self.ptr_depth + 1,
            is_const=self.is_const,
            is_restrict=self.is_restrict or is_restrict,
            is_volatile=self.is_volatile or is_volatile,
            address_space=self.address_space,
            ptr_const=(is_const,) + self.ptr_const,
            ptr_restrict=(is_restrict,) + self.ptr_restrict,
            ptr_volatile=(is_volatile,) + self.ptr_volatile,
            ptr_address_space=(address_space,) + self.ptr_address_space,
            array_dims=self.array_dims,
            name=self.name,
            inline_fields=self.inline_fields,
            params=self.params,
            ret=self.ret,
            is_variadic=self.is_variadic,
            c_name=self.c_name,
            typeof_expr=self.typeof_expr,
            declarator=new_decl,
        )

    def with_array(self, length: Optional[int]) -> "CType":
        """Wrap this type as an array of `length` elements (outermost dimension)."""
        inner_decl = self._ensure_declarator()
        new_decl = CArrayNode(inner=inner_decl, length=length)
        return CType(
            kind=self.kind,
            bit_width=self.bit_width,
            is_signed=self.is_signed,
            ptr_depth=self.ptr_depth,
            is_const=self.is_const,
            is_restrict=self.is_restrict,
            is_volatile=self.is_volatile,
            address_space=self.address_space,
            ptr_const=self.ptr_const,
            ptr_restrict=self.ptr_restrict,
            ptr_volatile=self.ptr_volatile,
            ptr_address_space=self.ptr_address_space,
            array_dims=(length,) + self.array_dims,
            name=self.name,
            inline_fields=self.inline_fields,
            params=self.params,
            ret=self.ret,
            is_variadic=self.is_variadic,
            c_name=self.c_name,
            typeof_expr=self.typeof_expr,
            declarator=new_decl,
        )

    def with_qualifiers(
        self,
        *,
        is_const: bool = False,
        is_restrict: bool = False,
        is_volatile: bool = False,
        address_space: Optional[str] = None,
    ) -> "CType":
        """Merge C11 qualifiers onto this type (top-level pointer for typedef'd pointers)."""
        cur_decl = self._ensure_declarator()
        elem_decl = cur_decl
        while isinstance(elem_decl, CArrayNode):
            elem_decl = elem_decl.inner
        if isinstance(elem_decl, CFuncNode):
            return self
        if isinstance(elem_decl, CPtrNode):
            new_decl = _qualify_decl_node(
                cur_decl,
                is_const=is_const,
                is_restrict=is_restrict,
                is_volatile=is_volatile,
                address_space=address_space,
            )
            p_const = ((self.ptr_const[0] or is_const),) + self.ptr_const[1:] if self.ptr_const else (is_const,)
            p_restrict = ((self.ptr_restrict[0] or is_restrict),) + self.ptr_restrict[1:] if self.ptr_restrict else (is_restrict,)
            p_volatile = ((self.ptr_volatile[0] or is_volatile),) + self.ptr_volatile[1:] if self.ptr_volatile else (is_volatile,)
            p_as = (
                (address_space if address_space is not None else self.ptr_address_space[0],) + self.ptr_address_space[1:]
                if self.ptr_address_space
                else (address_space,)
            )
            return CType(
                kind=self.kind,
                bit_width=self.bit_width,
                is_signed=self.is_signed,
                ptr_depth=self.ptr_depth,
                is_const=self.is_const,
                is_restrict=self.is_restrict or is_restrict,
                is_volatile=self.is_volatile or is_volatile,
                address_space=self.address_space,
                ptr_const=p_const,
                ptr_restrict=p_restrict,
                ptr_volatile=p_volatile,
                ptr_address_space=p_as,
                array_dims=self.array_dims,
                name=self.name,
                inline_fields=self.inline_fields,
                params=self.params,
                ret=self.ret,
                is_variadic=self.is_variadic,
                c_name=self.c_name,
                typeof_expr=self.typeof_expr,
                declarator=new_decl,
            )
        new_decl = _qualify_decl_node(
            cur_decl,
            is_const=is_const,
            is_restrict=is_restrict,
            is_volatile=is_volatile,
            address_space=address_space,
        )
        return CType(
            kind=self.kind,
            bit_width=self.bit_width,
            is_signed=self.is_signed,
            ptr_depth=self.ptr_depth,
            is_const=self.is_const or is_const,
            is_restrict=self.is_restrict or is_restrict,
            is_volatile=self.is_volatile or is_volatile,
            address_space=address_space if address_space is not None else self.address_space,
            ptr_const=self.ptr_const,
            ptr_restrict=self.ptr_restrict,
            ptr_volatile=self.ptr_volatile,
            ptr_address_space=self.ptr_address_space,
            array_dims=self.array_dims,
            name=self.name,
            inline_fields=self.inline_fields,
            params=self.params,
            ret=self.ret,
            is_variadic=self.is_variadic,
            c_name=self.c_name,
            typeof_expr=self.typeof_expr,
            declarator=new_decl,
        )

    def pointee(self) -> "CType":
        """Return the element/pointee type (strips outermost declarator layer)."""
        if self.declarator is not None:
            if isinstance(self.declarator, CArrayNode):
                new_decl = self.declarator.inner
                return CType(
                    kind=self.kind,
                    bit_width=self.bit_width,
                    is_signed=self.is_signed,
                    ptr_depth=self.ptr_depth,
                    is_const=self.is_const,
                    is_restrict=self.is_restrict,
                    is_volatile=self.is_volatile,
                    address_space=self.address_space,
                    ptr_const=self.ptr_const,
                    ptr_restrict=self.ptr_restrict,
                    ptr_volatile=self.ptr_volatile,
                    ptr_address_space=self.ptr_address_space,
                    array_dims=self.array_dims[1:],
                    name=self.name,
                    inline_fields=self.inline_fields,
                    params=self.params,
                    ret=self.ret,
                    is_variadic=self.is_variadic,
                    c_name=self.c_name,
                    typeof_expr=self.typeof_expr,
                    declarator=new_decl,
                )
            if isinstance(self.declarator, CPtrNode):
                new_decl = self.declarator.inner
                new_ptr_const = self.ptr_const[1:] if self.ptr_const else ()
                new_ptr_restrict = self.ptr_restrict[1:] if self.ptr_restrict else ()
                new_ptr_volatile = self.ptr_volatile[1:] if self.ptr_volatile else ()
                new_ptr_address_space = self.ptr_address_space[1:] if self.ptr_address_space else ()
                if isinstance(new_decl, CFuncNode):
                    # Function type itself is never qualified; qualifiers belong on `ret`.
                    p_is_const = False
                    p_is_restrict = False
                    p_is_volatile = False
                    p_addr_space = None
                else:
                    base_node = _base_node_of_decl(new_decl)
                    p_is_const = base_node.is_const if base_node is not None else self.is_const
                    p_is_restrict = any(new_ptr_restrict) or (base_node.is_restrict if base_node is not None else False)
                    p_is_volatile = any(new_ptr_volatile) or (base_node.is_volatile if base_node is not None else False)
                    p_addr_space = base_node.address_space if base_node is not None else self.address_space
                return CType(
                    kind=self.kind,
                    bit_width=self.bit_width,
                    is_signed=self.is_signed,
                    ptr_depth=max(0, self.ptr_depth - 1),
                    is_const=p_is_const,
                    is_restrict=p_is_restrict,
                    is_volatile=p_is_volatile,
                    address_space=p_addr_space,
                    ptr_const=new_ptr_const,
                    ptr_restrict=new_ptr_restrict,
                    ptr_volatile=new_ptr_volatile,
                    ptr_address_space=new_ptr_address_space,
                    array_dims=self.array_dims,
                    name=self.name,
                    inline_fields=self.inline_fields,
                    params=self.params,
                    ret=self.ret,
                    is_variadic=self.is_variadic,
                    c_name=self.c_name,
                    typeof_expr=self.typeof_expr,
                    declarator=new_decl,
                )
            raise ValueError(f"Cannot dereference non-pointer CType: {self!r}")

        if self.array_dims:
            return CType(
                kind=self.kind,
                bit_width=self.bit_width,
                is_signed=self.is_signed,
                ptr_depth=self.ptr_depth,
                is_const=self.is_const,
                is_restrict=self.is_restrict,
                is_volatile=self.is_volatile,
                address_space=self.address_space,
                ptr_const=self.ptr_const,
                ptr_restrict=self.ptr_restrict,
                ptr_volatile=self.ptr_volatile,
                ptr_address_space=self.ptr_address_space,
                array_dims=self.array_dims[1:],
                name=self.name,
                inline_fields=self.inline_fields,
                params=self.params,
                ret=self.ret,
                is_variadic=self.is_variadic,
                c_name=self.c_name,
                typeof_expr=self.typeof_expr,
            )
        if self.ptr_depth <= 0:
            raise ValueError(f"Cannot dereference non-pointer CType: {self!r}")
        new_ptr_const = self.ptr_const[1:] if self.ptr_const else ()
        new_ptr_restrict = self.ptr_restrict[1:] if self.ptr_restrict else ()
        new_ptr_volatile = self.ptr_volatile[1:] if self.ptr_volatile else ()
        new_ptr_address_space = self.ptr_address_space[1:] if self.ptr_address_space else ()
        return CType(
            kind=self.kind,
            bit_width=self.bit_width,
            is_signed=self.is_signed,
            ptr_depth=self.ptr_depth - 1,
            is_const=self.is_const,
            is_restrict=any(new_ptr_restrict),
            is_volatile=any(new_ptr_volatile),
            address_space=self.address_space,
            ptr_const=new_ptr_const,
            ptr_restrict=new_ptr_restrict,
            ptr_volatile=new_ptr_volatile,
            ptr_address_space=new_ptr_address_space,
            array_dims=(),
            name=self.name,
            inline_fields=self.inline_fields,
            params=self.params,
            ret=self.ret,
            is_variadic=self.is_variadic,
            c_name=self.c_name,
            typeof_expr=self.typeof_expr,
        )

    # --- Query properties ---------------------------------------------------

    @property
    def is_pointer(self) -> bool:
        if self.declarator is not None:
            return isinstance(self.declarator, CPtrNode) and not isinstance(self.declarator.inner, CFuncNode)
        return self.ptr_depth > 0 and self.kind != "fn_ptr"

    @property
    def is_fn_ptr(self) -> bool:
        return self.kind == "fn_ptr"

    @property
    def is_array(self) -> bool:
        if self.declarator is not None:
            return isinstance(self.declarator, CArrayNode)
        return len(self.array_dims) > 0

    @property
    def array_len(self) -> Optional[int]:
        if self.declarator is not None:
            return self.declarator.length if isinstance(self.declarator, CArrayNode) else None
        return self.array_dims[0] if self.array_dims else None

    @property
    def is_integer(self) -> bool:
        return self.ptr_depth == 0 and not self.array_dims and self.kind in INT_KINDS

    @property
    def is_unsigned(self) -> bool:
        return self.is_integer and self.is_signed is False

    @property
    def is_float(self) -> bool:
        return self.ptr_depth == 0 and not self.array_dims and self.kind in FLOAT_KINDS

    @property
    def is_void(self) -> bool:
        return self.kind == "void" and self.ptr_depth == 0 and not self.array_dims

    @property
    def is_void_ptr(self) -> bool:
        if self.declarator is not None:
            return isinstance(self.declarator, CPtrNode) and isinstance(self.declarator.inner, CBaseTypeNode) and self.declarator.inner.kind == "void"
        return self.kind == "void" and self.ptr_depth == 1 and not self.array_dims

    def sizeof_bytes(self, ptr_bytes: int = 8) -> Optional[int]:
        """Return exact LP64 byte size (`int`) for scalars/pointers/arrays, or `None` for aggregates."""
        if self.declarator is not None:
            return _sizeof_decl_node(self.declarator, ptr_bytes)
        elem_size: Optional[int]
        if self.kind == "fn_ptr" or self.ptr_depth > 0:
            elem_size = ptr_bytes
        elif self.kind in _PRIM_SPEC:
            elem_size = _PRIM_SPEC[self.kind][2]
        elif self.kind == "enum":
            elem_size = 4
        else:
            elem_size = None
        if elem_size is None:
            return None
        total = elem_size
        for dim in self.array_dims:
            if dim is None:
                return None
            total = total * dim
        return total

    def alignof_bytes(self, ptr_bytes: int = 8) -> Optional[int]:
        """Return exact LP64 alignment (`int`) for scalars/pointers/arrays/enums, or `None` for aggregates/void."""
        if self.declarator is not None:
            return _alignof_decl_node(self.declarator, ptr_bytes)
        if self.kind == "fn_ptr" or self.ptr_depth > 0:
            return ptr_bytes
        if self.kind == "void":
            return None
        if self.kind in _PRIM_SPEC:
            return _PRIM_SPEC[self.kind][2]
        if self.kind == "enum":
            return 4
        return None


# ---------------------------------------------------------------------------
# Expressions (`CExpr`)
# ---------------------------------------------------------------------------


class CExpr:
    """Marker base class for all C11 expression AST nodes."""


@dataclass(frozen=True)
class CIntLit(CExpr):
    """Exact integer literal (decimal, hex, octal, binary)."""

    value: int
    raw: str = ""
    is_unsigned: bool = False
    bit_width: int = 0
    base: int = 10
    suffix: str = ""
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CFloatLit(CExpr):
    """C floating-point literal stored strictly as raw text (ZERO Python float)."""

    raw: str
    is_f32: bool = False
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CStrLit(CExpr):
    """C string literal (with adjacent string literals concatenated)."""

    value: str
    raw: str = ""
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CCharLit(CExpr):
    """C character literal stored as exact integer code point."""

    value: int
    raw: str = ""
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CIdent(CExpr):
    """Identifier reference."""

    name: str
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CBinOp(CExpr):
    """Binary operation (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, `&`, `|`, `^`, comparisons, `&&`, `||`)."""

    op: str
    left: CExpr
    right: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CUnaryOp(CExpr):
    """Unary prefix (`+`, `-`, `!`, `~`, `*`, `&`, `++`, `--`) or postfix (`++`, `--`) operation."""

    op: str
    operand: CExpr
    is_postfix: bool = False
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CAssign(CExpr):
    """Simple or compound assignment (`=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`)."""

    op: str
    target: CExpr
    value: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CCall(CExpr):
    """Function or function-pointer call."""

    callee: CExpr
    args: Tuple[CExpr, ...]
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CIndex(CExpr):
    """Array/pointer subscript `base[index]`."""

    base: CExpr
    index: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CMember(CExpr):
    """Struct/union field access `base.field` (`is_arrow=False`) or `base->field` (`is_arrow=True`)."""

    base: CExpr
    field: str
    is_arrow: bool = False
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CBuiltinTypesCompatible(CExpr):
    """`__builtin_types_compatible_p(type_a, type_b)` evaluated statically at emission."""

    type_a: CType
    type_b: CType
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CBuiltinChooseExpr(CExpr):
    """`__builtin_choose_expr(cond, then_expr, else_expr)` with a compile-time constant `cond`."""

    cond: CExpr
    then_expr: CExpr
    else_expr: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CCast(CExpr):
    """Explicit C type cast `(target_type)expr`."""

    target_type: CType
    expr: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CSizeof(CExpr):
    """`sizeof(Type)` (`target_type` set) or `sizeof(expr)` / `sizeof expr` (`expr` set)."""

    target_type: Optional[CType] = None
    expr: Optional[CExpr] = None
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CAlignof(CExpr):
    """`_Alignof(Type)` / `__alignof__(Type)` / `__alignof__(expr)`."""

    target_type: Optional[CType] = None
    expr: Optional[CExpr] = None
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class COffsetof(CExpr):
    """`__builtin_offsetof(Type, field)` / `offsetof(Type, field)`."""

    target_type: CType
    field: str
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CAddrOfLabel(CExpr):
    """GNU labels-as-values address `&&label`."""

    label: str
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CStmtExpr(CExpr):
    """GNU statement expression `({ ... })`."""

    block: CBlock
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CTernary(CExpr):
    """Ternary conditional expression `cond ? then_expr : else_expr`."""

    cond: CExpr
    then_expr: CExpr
    else_expr: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CInitList(CExpr):
    """Brace initializer list `{ ... }` or C99 compound literal `(T){ ... }`.

    `designators` is either empty (all positional) or aligned 1-to-1 with `items`
    where each entry is `None` (positional) or a string like `".field"`, `"[0]"`,
    or a GNU range `"[lo...hi]"`.

    `range_designators` is either empty (no range designators) or aligned 1-to-1 with
    `items`, storing the exact `(lo_expr, hi_expr)` AST pair for each `[lo ... hi]`
    entry (and `None` for non-range entries).
    """

    items: Tuple[CExpr, ...]
    designators: Tuple[Optional[str], ...] = ()
    target_type: Optional[CType] = None
    span: CSpan = field(default_factory=CSpan)
    range_designators: Tuple[Optional[Tuple[CExpr, CExpr]], ...] = ()


@dataclass(frozen=True)
class CComma(CExpr):
    """Comma operator expression `e1, e2, ...`."""

    exprs: Tuple[CExpr, ...]
    span: CSpan = field(default_factory=CSpan)


# ---------------------------------------------------------------------------
# Statements (`CStmt`)
# ---------------------------------------------------------------------------


class CStmt:
    """Marker base class for all C11 statement AST nodes."""


@dataclass(frozen=True)
class CEmptyStmt(CStmt):
    """Empty statement `;`."""

    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CBlock(CStmt):
    """Compound statement `{ stmt* }`."""

    stmts: Tuple[CStmt, ...]
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CVarDecl(CStmt):
    """Local variable declaration statement."""

    name: str
    type: CType
    init: Optional[CExpr] = None
    is_static: bool = False
    is_const: bool = False
    is_register: bool = False
    asm_reg: Optional[str] = None
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CIf(CStmt):
    """`if (cond) then_branch [else else_branch]`."""

    cond: CExpr
    then_branch: CStmt
    else_branch: Optional[CStmt] = None
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CFor(CStmt):
    """`for (init; cond; step) body`."""

    init: Optional[Union[CStmt, CExpr]] = None
    cond: Optional[CExpr] = None
    step: Optional[CExpr] = None
    body: CStmt = field(default_factory=CEmptyStmt)
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CWhile(CStmt):
    """`while (cond) body`."""

    cond: CExpr
    body: CStmt
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CDoWhile(CStmt):
    """`do body while (cond);`."""

    body: CStmt
    cond: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CCase(CStmt):
    """One `case expr:` or `default:` arm in a `switch` statement."""

    value: Optional[CExpr]
    stmts: Tuple[CStmt, ...]
    is_default: bool = False
    falls_through: bool = False
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CSwitch(CStmt):
    """`switch (expr) { case ...: ... default: ... }`."""

    expr: CExpr
    cases: Tuple[CCase, ...]
    body: Optional[CBlock] = None
    nested_cases: Tuple[CCase, ...] = ()
    span: CSpan = field(default_factory=CSpan)

    def grouped_cases(self) -> Tuple[Tuple[Tuple[Optional[CExpr], ...], bool, Tuple[CStmt, ...], bool], ...]:
        """Group consecutive empty-body fallthrough labels into `(values, has_default, stmts, falls_through)`."""
        out = []
        pending_vals = []
        pending_default = False
        for c in self.cases:
            if c.is_default:
                pending_default = True
            else:
                pending_vals.append(c.value)
            if c.stmts or not c.falls_through:
                out.append((tuple(pending_vals), pending_default, c.stmts, c.falls_through))
                pending_vals = []
                pending_default = False
        if pending_vals or pending_default:
            out.append((tuple(pending_vals), pending_default, (), False))
        return tuple(out)


@dataclass(frozen=True)
class CReturn(CStmt):
    """`return [value];`."""

    value: Optional[CExpr] = None
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CBreak(CStmt):
    """`break;`."""

    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CContinue(CStmt):
    """`continue;`."""

    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CGoto(CStmt):
    """`goto label;`."""

    label: str
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CGotoExpr(CStmt):
    """GNU computed goto `goto *expr;`."""

    target: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CLabel(CStmt):
    """`name: stmt` labeled statement."""

    name: str
    stmt: Optional[CStmt] = None
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CExprStmt(CStmt):
    """Expression statement `expr;`."""

    expr: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CAsmStmt(CStmt):
    """Inline assembly statement `asm [volatile|goto] ( ... );` classified via open dialects."""

    template: str
    is_volatile: bool = False
    is_goto: bool = False
    raw_body: str = ""
    # (symbolic name, constraint, expression); None when the operands did not parse.
    outputs: Optional[Tuple[Tuple[Optional[str], str, CExpr], ...]] = None
    inputs: Tuple[Tuple[Optional[str], str, CExpr], ...] = ()
    clobbers: Tuple[str, ...] = ()
    span: CSpan = field(default_factory=CSpan)


# ---------------------------------------------------------------------------
# Declarations & Translation Unit (`CLiftUnit`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CField:
    """Field inside a `struct` or `union` (supports nested anonymous structs/unions & bitfields)."""

    name: str
    type: CType
    bitfield_width: Optional[int] = None
    is_anonymous: bool = False
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CStructDecl:
    """Top-level `struct` declaration (or typedef-promoted anonymous struct)."""

    name: str
    fields: Tuple[CField, ...]
    is_forward: bool = False
    is_typedef: bool = False
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CUnionDecl:
    """Top-level `union` declaration (or typedef-promoted anonymous union)."""

    name: str
    fields: Tuple[CField, ...]
    is_forward: bool = False
    is_typedef: bool = False
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CEnumItem:
    """Single enumerator inside an `enum` declaration."""

    name: str
    value: Optional[CExpr] = None
    resolved_value: Optional[int] = None
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CEnumDecl:
    """Top-level `enum` declaration."""

    name: str
    items: Tuple[CEnumItem, ...]
    is_typedef: bool = False
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CTypedefDecl:
    """Top-level `typedef target name;` declaration."""

    name: str
    target: CType
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CMacroConst:
    """Harvested pure integer/hex/bitshift `#define NAME EXPR` constant."""

    name: str
    raw_expr: str
    value: Optional[int]
    expr: Optional[CExpr] = None
    is_unsigned: bool = False
    bit_width: int = 0
    span: CSpan = field(default_factory=CSpan)


def subst_macro_idents(node: object, mapping: Dict[str, "CExpr"]) -> object:
    """Replace macro-body parameter identifiers by the caller's argument expressions."""
    if isinstance(node, CIdent):
        return mapping.get(node.name, node)
    if isinstance(node, CType):
        return node
    if isinstance(node, tuple):
        return tuple(subst_macro_idents(item, mapping) for item in node)
    if hasattr(node, "__dataclass_fields__"):
        changes: Dict[str, object] = {}
        for fname in node.__dataclass_fields__:
            value = getattr(node, fname)
            if fname == "name" and type(node).__name__ == "CVarDecl" and isinstance(value, str):
                mapped = mapping.get(value)
                if isinstance(mapped, CIdent) and mapped.name != value:
                    changes[fname] = mapped.name
                continue
            replaced = subst_macro_idents(value, mapping)
            if replaced is not value:
                changes[fname] = replaced
        return replace(node, **changes) if changes else node
    return node


@dataclass(frozen=True)
class CFnMacro:
    """Harvested `#define NAME(args) BODY` forwarding macro whose body resolves to a lifted callee."""

    name: str
    params: Tuple[str, ...]
    body: CExpr
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CGlobalVar:
    """Top-level global or file-static variable declaration."""

    name: str
    type: CType
    init: Optional[CExpr] = None
    is_static: bool = False
    is_extern: bool = False
    is_const: bool = False
    is_register: bool = False
    asm_reg: Optional[str] = None
    span: CSpan = field(default_factory=CSpan)
    link_section: str = ""


@dataclass(frozen=True)
class CParam:
    """Function parameter declaration."""

    name: str
    type: CType
    span: CSpan = field(default_factory=CSpan)


@dataclass(frozen=True)
class CFuncDecl:
    """Top-level C function declaration or definition (`body is None` for prototype)."""

    name: str
    ret_type: CType
    params: Tuple[CParam, ...]
    body: Optional[CBlock] = None
    is_static: bool = False
    is_inline: bool = False
    is_extern: bool = False
    is_variadic: bool = False
    span: CSpan = field(default_factory=CSpan)
    link_section: str = ""


@dataclass(frozen=True)
class CLiftUnit:
    """Root typed C11 translation unit produced by `c_lift_parser`."""

    filename: str = "<input>"
    includes: Tuple[str, ...] = ()
    macro_consts: Tuple[CMacroConst, ...] = ()
    fn_macros: Tuple[CFnMacro, ...] = ()
    typedefs: Tuple[CTypedefDecl, ...] = ()
    enums: Tuple[CEnumDecl, ...] = ()
    structs: Tuple[CStructDecl, ...] = ()
    unions: Tuple[CUnionDecl, ...] = ()
    globals: Tuple[CGlobalVar, ...] = ()
    functions: Tuple[CFuncDecl, ...] = ()
    plain_char_unsigned: bool = False  # `-funsigned-char`, as the Linux kernel builds

    def get_func(self, name: str) -> Optional[CFuncDecl]:
        for fn in self.functions:
            if fn.name == name and fn.body is not None:
                return fn
        for fn in self.functions:
            if fn.name == name:
                return fn
        return None

    def get_struct(self, name: str) -> Optional[CStructDecl]:
        for st in self.structs:
            if st.name == name and not st.is_forward:
                return st
        for st in self.structs:
            if st.name == name:
                return st
        return None

    def get_union(self, name: str) -> Optional[CUnionDecl]:
        for un in self.unions:
            if un.name == name and not un.is_forward:
                return un
        for un in self.unions:
            if un.name == name:
                return un
        return None

    def get_enum(self, name: str) -> Optional[CEnumDecl]:
        for en in self.enums:
            if en.name == name:
                return en
        return None

    def get_global(self, name: str) -> Optional[CGlobalVar]:
        for gv in self.globals:
            if gv.name == name:
                return gv
        return None

    def get_macro(self, name: str) -> Optional[CMacroConst]:
        for mc in self.macro_consts:
            if mc.name == name:
                return mc
        return None

    def get_typedef(self, name: str) -> Optional[CTypedefDecl]:
        for td in self.typedefs:
            if td.name == name:
                return td
        return None
