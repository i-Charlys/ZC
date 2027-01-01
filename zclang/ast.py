"""Immutable AST node definitions for ZcLang."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Tuple, Union

from zclang.errors import SourceSpan


# ---------------------------------------------------------------------------
# Marker base classes for clean isinstance() dispatch in M2/M3/M4
# ---------------------------------------------------------------------------


class AstNode:
    """Marker base class for all ZcLang AST nodes."""


class TopItem(AstNode):
    """Top-level item in a ZcLang program."""


class TypeExpr(AstNode):
    """Syntactic type expression."""


class Stmt(AstNode):
    """Statement node inside a block."""


class LetBind(AstNode):
    """Binding pattern on the LHS of a `let` statement."""


class Pattern(AstNode):
    """Pattern in a `match` arm."""


class Expr(AstNode):
    """Expression node."""


# ---------------------------------------------------------------------------
# Program & Attributes
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AttrArg(AstNode):
    """Attribute argument: either `key = value` or positional `ident` (key=None)."""

    key: Optional[str]
    value: Union[int, str]
    span: SourceSpan


@dataclass(frozen=True)
class Attr(AstNode):
    """Compile-time attribute `#[name]` or `#[name(arg1, ...)]`."""

    name: str
    args: Tuple[AttrArg, ...]
    span: SourceSpan


@dataclass(frozen=True)
class Program(AstNode):
    """Root AST node for a ZcLang compilation unit."""

    items: Tuple[TopItem, ...]
    span: SourceSpan
    cimport_headers: Tuple[str, ...] = ()
    csource_files: Tuple[str, ...] = ()
    link_libs: Tuple[str, ...] = ()
    private_symbol_origins: Tuple[Tuple[str, str, str, str], ...] = ()
    type_aliases: Tuple[Tuple[str, "TypeExpr"], ...] = ()


# ---------------------------------------------------------------------------
# Top-level Definitions
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Variant(AstNode):
    """Enum variant declaration `Name`, `Name(T1, ...)`, or `Name = Expr`."""

    name: str
    payload_types: Tuple[TypeExpr, ...]
    span: SourceSpan
    discriminant: Optional[Expr] = None


@dataclass(frozen=True)
class EnumDef(TopItem):
    """Algebraic enum declaration `[pub] enum Name[: UnderlyingType] { ... }`."""

    attrs: Tuple[Attr, ...]
    name: str
    variants: Tuple[Variant, ...]
    span: SourceSpan
    is_pub: bool = False
    underlying_type: Optional[TypeExpr] = None


@dataclass(frozen=True)
class FlagMember(AstNode):
    """Bitflags member declaration `Name` (auto `1 << next_bit`) or `Name = Expr` (explicit mask)."""

    name: str
    value: Optional[Expr]
    span: SourceSpan


@dataclass(frozen=True)
class FlagsDef(TopItem):
    """Bitflags declaration `[pub] flags Name[: UnderlyingType] { ... }`."""

    attrs: Tuple[Attr, ...]
    name: str
    underlying_type: Optional[TypeExpr]
    members: Tuple[FlagMember, ...]
    span: SourceSpan
    is_pub: bool = False


@dataclass(frozen=True)
class Field(AstNode):
    """Struct field declaration `[pub] name: Type`."""

    name: str
    type_expr: TypeExpr
    span: SourceSpan
    is_pub: bool = False
    is_const: bool = False


@dataclass(frozen=True)
class StructDef(TopItem):
    """Struct declaration `[pub] [linear] [packed|extern|soa] struct Name[[T, ...]] { ... }`."""

    attrs: Tuple[Attr, ...]
    name: str
    fields: Tuple[Field, ...]
    span: SourceSpan
    is_pub: bool = False
    layout: str = "auto"  # "auto" | "packed" | "extern" | "soa"
    cimport_header: Optional[str] = None
    generic_params: Tuple[GenericParam, ...] = ()
    is_linear: bool = False


@dataclass(frozen=True)
class ConstDef(TopItem):
    """Top-level constant declaration `[pub] const NAME [: Type] := Expr`."""

    attrs: Tuple[Attr, ...]
    name: str
    type_expr: Optional[TypeExpr]
    init: Expr
    span: SourceSpan
    is_pub: bool = False


@dataclass(frozen=True)
class StaticDef(TopItem):
    """Global variable: `[pub extern "C"] static [mut] NAME: Type [:= Expr]`.

    `extern "C" static` without `pub` declares a variable defined elsewhere.
    """

    attrs: Tuple[Attr, ...]
    name: str
    type_expr: TypeExpr
    init: Optional[Expr]
    span: SourceSpan
    is_mut: bool = False
    is_pub: bool = False
    extern_c: bool = False


@dataclass(frozen=True)
class GenericParam(AstNode):
    """Generic type parameter `T[: Contract1 [+ Contract2]]` or const parameter `const N: usize`."""

    name: str
    is_const: bool
    const_type: Optional[str]  # None for type params; e.g. "usize" for const params
    span: SourceSpan
    bounds: Tuple[str, ...] = ()


@dataclass(frozen=True)
class ContractMethod(AstNode):
    """Required function signature inside `[pub] contract Name[T] { fn ... }`."""

    name: str
    params: Tuple[Param, ...]
    return_type: Optional[TypeExpr]
    span: SourceSpan


@dataclass(frozen=True)
class ContractDecl(TopItem):
    """Static zero-cost compile-time interface `[pub] contract Name[T, ...] { ... }`."""

    attrs: Tuple[Attr, ...]
    name: str
    type_params: Tuple[GenericParam, ...]
    methods: Tuple[ContractMethod, ...]
    span: SourceSpan
    is_pub: bool = False

    @property
    def type_param(self) -> Optional[GenericParam]:
        return self.type_params[0] if self.type_params else None


@dataclass(frozen=True)
class Param(AstNode):
    """Function parameter `[own|erased|shared] [mut] name: Type` (or `self` / `mut self`)."""

    mult: Optional[str]  # None | "own" | "erased" | "shared"
    is_mut: bool
    name: str
    type_expr: TypeExpr
    span: SourceSpan
    is_self: bool = False
    by_ref: bool = False
    is_const_type: bool = False


@dataclass(frozen=True)
class ExternFn(AstNode):
    """External C function prototype inside `extern "C" { ... }`."""

    name: str
    params: Tuple[Param, ...]
    return_type: Optional[TypeExpr]
    span: SourceSpan


@dataclass(frozen=True)
class ExternBlock(TopItem):
    """External FFI block `extern "C" { ... }`."""

    attrs: Tuple[Attr, ...]
    abi: str
    fns: Tuple[ExternFn, ...]
    span: SourceSpan
    cimport_header: Optional[str] = None


@dataclass(frozen=True)
class ImportDecl(TopItem):
    """Top-level module import declaration `import \"relative/path.zc\" [as alias]`."""

    path: str
    span: SourceSpan
    alias: Optional[str] = None


@dataclass(frozen=True)
class TypeAliasDef(TopItem):
    """Transparent type alias `[pub] type Name = Type` (resolved away before type checking)."""

    name: str
    target: TypeExpr
    is_pub: bool
    span: SourceSpan


@dataclass(frozen=True)
class CImportDecl(TopItem):
    """Top-level C11/Zig header import declaration `cimport \"header.h\"`."""

    path: str
    span: SourceSpan


@dataclass(frozen=True)
class CSourceDecl(TopItem):
    """Top-level C11 implementation source declaration `csource \"path/to/helper.c\"`."""

    path: str
    span: SourceSpan


@dataclass(frozen=True)
class LinkDecl(TopItem):
    """Top-level linker library declaration `link \"libname\"`."""

    lib: str
    span: SourceSpan


@dataclass(frozen=True)
class ComptimeIfTop(TopItem):
    """Top-level conditional compilation `comptime if cond { ... } else { ... }`."""

    cond: Expr
    then_items: Tuple[TopItem, ...]
    else_items: Tuple[TopItem, ...]
    span: SourceSpan


@dataclass(frozen=True)
class OpaqueDef(TopItem):
    """Opaque external FFI handle declaration `[pub] opaque Name;`."""

    attrs: Tuple[Attr, ...]
    name: str
    span: SourceSpan
    is_pub: bool = False
    cimport_header: Optional[str] = None
    cimport_is_ptr_typedef: bool = False


@dataclass(frozen=True)
class FnDef(TopItem):
    """Top-level ZcLang function definition `[pub] [comptime] [extern "C"] fn ...`."""

    attrs: Tuple[Attr, ...]
    name: str
    params: Tuple[Param, ...]
    return_type: Optional[TypeExpr]
    body: Block
    span: SourceSpan
    is_pub: bool = False
    extern_abi: Optional[str] = None
    generic_params: Tuple[GenericParam, ...] = ()
    impl_target: Optional[str] = None
    is_comptime: bool = False
    requires: Tuple[Expr, ...] = ()
    ensures: Tuple[Expr, ...] = ()


@dataclass(frozen=True)
class ImplBlock(TopItem):
    """Inherent method / associated function block `impl[<...>] StructName { ... }`."""

    attrs: Tuple[Attr, ...]
    generic_params: Tuple[GenericParam, ...]
    target_name: str
    methods: Tuple[FnDef, ...]
    span: SourceSpan
    target_type_args: Tuple[Union[TypeExpr, int], ...] = ()


# ---------------------------------------------------------------------------
# ZC 2.0 Relational State-Space, DBSP Incremental Views & Effect Phases
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class TableColumnDef(AstNode):
    """Column declaration `[#[attr]*] [pub] name: Type [@ann(...)]* [invariant(Expr)]*`."""

    name: str
    type_expr: TypeExpr
    span: SourceSpan
    is_pub: bool = False
    attrs: Tuple[Attr, ...] = ()
    invariants: Tuple[Expr, ...] = ()


@dataclass(frozen=True)
class TableStateDef(AstNode):
    """State partition inside a `table`: `[#[attr]*] state Name [invariant(Expr)]* { col1, ... }`."""

    name: str
    columns: Tuple[TableColumnDef, ...]
    span: SourceSpan
    attrs: Tuple[Attr, ...] = ()
    invariants: Tuple[Expr, ...] = ()


@dataclass(frozen=True)
class TableDef(TopItem):
    """State-partitioned or flat SoA table `[pub] table Name [[cap Expr]] { ... }`.

    - Partitioned tables populate `states` (non-empty) and leave `columns = ()`.
    - Flat single-state tables populate `columns` (non-empty) and leave `states = ()`.
    - `capacity` is `None` when omitted (default capacity: 1024).
    """

    attrs: Tuple[Attr, ...]
    name: str
    states: Tuple[TableStateDef, ...]
    columns: Tuple[TableColumnDef, ...]
    span: SourceSpan
    is_pub: bool = False
    capacity: Optional[Expr] = None


@dataclass(frozen=True)
class TableRef(AstNode):
    """Reference to a table or table state partition: `Table` or `Table.State`."""

    table: str
    state: Optional[str]
    span: SourceSpan


@dataclass(frozen=True)
class IncrementalViewDef(TopItem):
    """DBSP incremental view `[pub] incremental view Name := <query>`.

    `query_kind`:
      - `"from"`: `from [alias in] Table[.State] [where E] [group_by E] [select E] [sum(E)|count()|min(E)|max(E)]`
      - `"join"`: `join a in T1[.S1], b in T2[.S2] on E [where E] [group_by E] [select E] [agg(...)]`
      - `"fixpoint"`: `fixpoint reach from SeedTable[.State] via EdgeTable[.State] [where E]`
    """

    attrs: Tuple[Attr, ...]
    name: str
    query_kind: str  # "from" | "join" | "fixpoint"
    source: TableRef
    span: SourceSpan
    is_pub: bool = False
    source_alias: Optional[str] = None
    join_source: Optional[TableRef] = None
    join_alias: Optional[str] = None
    on_expr: Optional[Expr] = None
    fixpoint_op: Optional[str] = None  # "reach"
    via_source: Optional[TableRef] = None
    where_expr: Optional[Expr] = None
    group_by_expr: Optional[Expr] = None
    select_expr: Optional[Expr] = None
    agg_op: Optional[str] = None  # None | "sum" | "count" | "min" | "max"
    agg_expr: Optional[Expr] = None


@dataclass(frozen=True)
class ColumnRef(AstNode):
    """Table column footprint in `phase` `reads(...)` / `writes(...)`.

    - `Table.State.col` -> `table="Table", state="State", column="col"`
    - `Table.State.*`   -> `table="Table", state="State", column="*"`
    - `Table.col`       -> `table="Table", state=None, column="col"`
    - `Table`           -> `table="Table", state=None, column=None`
    """

    table: str
    state: Optional[str]
    column: Optional[str]
    span: SourceSpan


@dataclass(frozen=True)
class PhaseTransition(AstNode):
    """Declared state transition `Table: FromState -> ToState` inside `phase ... transitions(...)`."""

    table: str
    from_state: str
    to_state: str
    span: SourceSpan


@dataclass(frozen=True)
class SwarmInteractDef(TopItem):
    """Active-pair interaction rule `[pub] swarm interact name(a: T1 >< b: T2) [-> Ret] { ... }`."""

    attrs: Tuple[Attr, ...]
    name: str
    lhs: Param
    rhs: Param
    return_type: Optional[TypeExpr]
    body: Block
    span: SourceSpan
    is_pub: bool = False

    def to_fn_def(self) -> FnDef:
        return FnDef(
            attrs=self.attrs,
            name=self.name,
            generic_params=(),
            params=(self.lhs, self.rhs),
            return_type=self.return_type,
            body=self.body,
            span=self.span,
            is_pub=self.is_pub,
        )


@dataclass(frozen=True)
class SwarmWireDef(TopItem):
    """Sovereign IPC wire contract `[pub] swarm wire name(payload: T, escrow: E, mode: "...")`."""

    attrs: Tuple[Attr, ...]
    name: str
    payload_type: TypeExpr
    escrow_type: TypeExpr
    mode: str
    span: SourceSpan
    is_pub: bool = False


@dataclass(frozen=True)
class PhaseDef(TopItem):
    """Effect-declared phase `[pub] phase Name[(params)] [reads(...)] [writes(...)] [transitions(...)] [on space] { ... }`."""

    attrs: Tuple[Attr, ...]
    name: str
    params: Tuple[Param, ...]
    reads: Tuple[ColumnRef, ...]
    writes: Tuple[ColumnRef, ...]
    transitions: Tuple[PhaseTransition, ...]
    body: Block
    span: SourceSpan
    is_pub: bool = False
    exec_space: str = "auto"  # "auto" | "cpu" | "numa" | "steal" | "gpu" | "gpus" | "all"


# ---------------------------------------------------------------------------
# Type Expressions
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PrimType(TypeExpr):
    """Primitive type: u8, u16, u32, i32, i64, u64, f32, f64, bool, unit, void, cstr."""

    name: str
    span: SourceSpan


@dataclass(frozen=True)
class FixedArrayType(TypeExpr):
    """Fixed-size static array type `[T; N]` (with concrete `int` or const-param `str` length)."""

    elem: TypeExpr
    size: Union[int, str]
    span: SourceSpan
    is_const: bool = False


@dataclass(frozen=True)
class NamedType(TypeExpr):
    """User-defined enum, struct, or generic struct instantiation type name."""

    name: str
    span: SourceSpan
    type_args: Tuple[Union[TypeExpr, int], ...] = ()


@dataclass(frozen=True)
class VarArrayType(TypeExpr):
    """`VarArray<T>` or `T[..]` / `T[..N]` type."""

    elem: TypeExpr
    span: SourceSpan
    cap: Optional[Union[int, str]] = None
    is_const: bool = False


@dataclass(frozen=True)
class SliceType(TypeExpr):
    """Borrowed contiguous slice type `Slice<T>` (`is_mut=False`) or `MutSlice<T>` (`is_mut=True`)."""

    elem: TypeExpr
    is_mut: bool
    span: SourceSpan


@dataclass(frozen=True)
class ChanType(TypeExpr):
    """`chan<T>` or `pipe T[N]` channel type."""

    elem: TypeExpr
    span: SourceSpan
    cap: Optional[Union[int, str]] = None


@dataclass(frozen=True)
class OptionType(TypeExpr):
    """`Option<T>` or `?T` optional value type."""

    elem: TypeExpr
    span: SourceSpan


@dataclass(frozen=True)
class ResultType(TypeExpr):
    """`Result<T, E>` or `T ! E` built-in tagged result type."""

    ok_type: TypeExpr
    err_type: TypeExpr
    span: SourceSpan


@dataclass(frozen=True)
class PtrType(TypeExpr):
    """`ptr<T>` or `*T` / `const *T` FFI/raw pointer type."""

    elem: TypeExpr
    span: SourceSpan
    is_const: bool = False


@dataclass(frozen=True)
class RefType(TypeExpr):
    """Single-level non-null mutable reference parameter type `&T`."""

    elem: TypeExpr
    span: SourceSpan


@dataclass(frozen=True)
class FnType(TypeExpr):
    """Function/closure type `fn(T1, ...) -> R`."""

    params: Tuple[TypeExpr, ...]
    return_type: Optional[TypeExpr]
    span: SourceSpan


@dataclass(frozen=True)
class TupleType(TypeExpr):
    """Tuple type `(T1, T2, ...)`."""

    elems: Tuple[TypeExpr, ...]
    span: SourceSpan


# ---------------------------------------------------------------------------
# Blocks & Statements
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Block(Expr):
    """Lexical block `[label:] { Stmt* Expr? }`."""

    stmts: Tuple[Stmt, ...]
    tail_expr: Optional[Expr]
    span: SourceSpan
    label: Optional[str] = None


@dataclass(frozen=True)
class BlockYieldStmt(Stmt):
    """Explicit block yield `=> Expr` or labeled block early return `=> :label [Expr]`."""

    value: Optional[Expr]
    span: SourceSpan
    label: Optional[str] = None


@dataclass(frozen=True)
class IdentBind(LetBind):
    """Single variable binding `[own|erased|shared] [mut] name`."""

    mult: Optional[str]  # None | "own" | "erased" | "shared"
    is_mut: bool
    name: str
    span: SourceSpan


@dataclass(frozen=True)
class TupleBind(LetBind):
    """Tuple destructuring binding `(b1, b2, ...)`."""

    elems: Tuple[LetBind, ...]
    span: SourceSpan


@dataclass(frozen=True)
class LetStmt(Stmt):
    """`[Attr*] let LetBind [: Type] = Expr;`, `x [: Type] := Expr`, `x: Type`, or `const X [: Type] := Expr`."""

    attrs: Tuple[Attr, ...]
    bind: LetBind
    type_expr: Optional[TypeExpr]
    init: Optional[Expr]
    span: SourceSpan
    is_const: bool = False
    is_uninit: bool = False


@dataclass(frozen=True)
class CondInit(AstNode):
    """Scoped declaration or reassignment inside an `if` / `while` condition."""

    kind: str  # "decl" (:=) | "assign" (=)
    name: str
    type_expr: Optional[TypeExpr]
    init: Expr
    span: SourceSpan

    @property
    def is_decl(self) -> bool:
        return self.kind == "decl"

    @property
    def is_mut(self) -> bool:
        return True


@dataclass(frozen=True)
class AssignStmt(Stmt):
    """`LValue = Expr;` or compound assignment `LValue op= Expr;`."""

    target: LValue
    value: Expr
    span: SourceSpan
    op: Optional[str] = None


@dataclass(frozen=True)
class BreakStmt(Stmt):
    """`break [label];` or `stop [label]` loop exit statement."""

    span: SourceSpan
    label: Optional[str] = None


@dataclass(frozen=True)
class ContinueStmt(Stmt):
    """`continue [label];` or `next [label]` loop iteration skip statement."""

    span: SourceSpan
    label: Optional[str] = None


@dataclass(frozen=True)
class WhileStmt(Stmt):
    """`[Attr*] [label:] while [CondInit] Expr [invariant(Expr)*] [decreases(Expr)] Block`."""

    cond: Expr
    body: Block
    span: SourceSpan
    label: Optional[str] = None
    cond_inits: Tuple[CondInit, ...] = ()
    is_bare_decl_cond: bool = False
    attrs: Tuple[Attr, ...] = ()
    invariants: Tuple[Expr, ...] = ()
    decreases: Optional[Expr] = None


@dataclass(frozen=True)
class ForStmt(Stmt):
    """`[Attr*] [label:] for Ident in Expr..Expr [invariant(Expr)*] [decreases(Expr)] Block`."""

    var: str
    start: Expr
    end: Expr
    body: Block
    span: SourceSpan
    label: Optional[str] = None
    inclusive: bool = False
    attrs: Tuple[Attr, ...] = ()
    invariants: Tuple[Expr, ...] = ()
    decreases: Optional[Expr] = None


@dataclass(frozen=True)
class ForEachStmt(Stmt):
    """`[Attr*] [label:] for Ident in Expr [invariant(Expr)*] Block` (table / state partition scan)."""

    var: str
    iterable: Expr
    body: Block
    span: SourceSpan
    label: Optional[str] = None
    attrs: Tuple[Attr, ...] = ()
    invariants: Tuple[Expr, ...] = ()


@dataclass(frozen=True)
class ParForStmt(Stmt):
    """`[Attr*] par[(exec_space, tile=N, halo=H, threads=K)] for Ident in Expr..Expr Block`."""

    var: str
    start: Expr
    end: Expr
    body: Block
    span: SourceSpan
    inclusive: bool = False
    attrs: Tuple[Attr, ...] = ()
    exec_space: str = "auto"  # "auto" | "cpu" | "numa" | "steal" | "swarm" | "gpu" | "gpu_idx" | "gpus" | "all"
    gpu_index: Optional[Expr] = None
    tile: Optional[Expr] = None
    halo: Optional[Expr] = None
    threads: Optional[Expr] = None
    gravity: Optional[Expr] = None


@dataclass(frozen=True)
class ReturnStmt(Stmt):
    """`return [Expr];`."""

    value: Optional[Expr]
    span: SourceSpan


@dataclass(frozen=True)
class DeferStmt(Stmt):
    """`defer Stmt` / `defer { ... }` — runs at scope exit in LIFO order (lowered away by `desugar`)."""

    body: Block
    span: SourceSpan


@dataclass(frozen=True)
class ExprStmt(Stmt):
    """Expression statement `Expr;` (or block-terminated expression)."""

    expr: Expr
    span: SourceSpan


@dataclass(frozen=True)
class DeferStmt(Stmt):
    """`defer { ... }` / `defer stmt` or `errdefer { ... }` / `errdefer stmt`."""

    body: Block
    is_errdefer: bool
    span: SourceSpan


@dataclass(frozen=True)
class GhostStmt(Stmt):
    """Proof-only `ghost { ... }` or `ghost stmt` (erased in C11 codegen)."""

    body: Block
    span: SourceSpan


# ---------------------------------------------------------------------------
# Patterns & Match Arms
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class WildcardPat(Pattern):
    """Wildcard pattern `_`."""

    span: SourceSpan


@dataclass(frozen=True)
class LitPat(Pattern):
    """Literal pattern (`int`, `byte`, or `bool`)."""

    kind: str  # "int" | "byte" | "bool"
    value: Union[int, bool]
    suffix: Optional[str]
    span: SourceSpan


@dataclass(frozen=True)
class RangePat(Pattern):
    """Integer range pattern `lo..hi` (`inclusive=False`) or `lo..=hi` (`inclusive=True`)."""

    start: LitPat
    end: LitPat
    span: SourceSpan
    inclusive: bool = False


@dataclass(frozen=True)
class VarPat(Pattern):
    """Identifier pattern `x` (may resolve in M2 to a 0-ary enum variant such as `None` or `Nil`)."""

    name: str
    span: SourceSpan


@dataclass(frozen=True)
class TuplePat(Pattern):
    """Tuple pattern `(p1, p2, ...)`."""

    elems: Tuple[Pattern, ...]
    span: SourceSpan


@dataclass(frozen=True)
class CtorPat(Pattern):
    """Constructor pattern `Ctor(p1, ...)` or `Enum::Ctor(p1, ...)` or `Enum::Ctor`."""

    enum_name: Optional[str]
    ctor_name: str
    args: Tuple[Pattern, ...]
    span: SourceSpan


@dataclass(frozen=True)
class MatchArm(AstNode):
    """Single arm `Pattern => Expr` inside a `match` expression."""

    pattern: Pattern
    body: Expr
    span: SourceSpan


# ---------------------------------------------------------------------------
# Expressions
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class MatchExpr(Expr):
    """`match Expr { arm1, ... }`."""

    scrutinee: Expr
    arms: Tuple[MatchArm, ...]
    span: SourceSpan


@dataclass(frozen=True)
class IfExpr(Expr):
    """`[cold|hot] if [CondInit] Expr (Block | => Stmt) [else (IfExpr | Block)]`."""

    cond: Expr
    then_block: Block
    else_branch: Optional[Union[IfExpr, Block]]
    span: SourceSpan
    branch_hint: Optional[str] = None  # None | "cold" | "hot"
    cond_inits: Tuple[CondInit, ...] = ()
    is_bare_decl_cond: bool = False
    must_diverge: bool = False


@dataclass(frozen=True)
class ComptimeIfExpr(Expr):
    """Compile-time conditional expression/statement `comptime if cond { ... } else { ... }`."""

    cond: Expr
    then_block: Block
    else_branch: Optional[Union[ComptimeIfExpr, Block]]
    span: SourceSpan


@dataclass(frozen=True)
class ComptimeBlockExpr(Expr):
    """Compile-time evaluated block `comptime { ... }`."""

    body: Block
    span: SourceSpan


@dataclass(frozen=True)
class RawBlockExpr(Expr):
    """`raw Block` gating raw pointer dereference & arithmetic."""

    body: Block
    span: SourceSpan


@dataclass(frozen=True)
class ChainedCmpExpr(Expr):
    """Mathematical chained comparison `e0 op0 e1 op1 e2 ...` (single middle evaluation)."""

    operands: Tuple[Expr, ...]
    ops: Tuple[str, ...]
    span: SourceSpan


@dataclass(frozen=True)
class TernaryExpr(Expr):
    """Branchless ternary expression `cond ? then_expr : else_expr`."""

    cond: Expr
    then_expr: Expr
    else_expr: Expr
    span: SourceSpan


@dataclass(frozen=True)
class SizeofExpr(Expr):
    """Compile-time `sizeof(Type)` expression returning `u64`."""

    target_type: TypeExpr
    span: SourceSpan


@dataclass(frozen=True)
class RegionExpr(Expr):
    """`region Block`."""

    body: Block
    span: SourceSpan


@dataclass(frozen=True)
class ParallelExpr(Expr):
    """`parallel(left, right, shared)`."""

    left: Expr
    right: Expr
    shared: Expr
    span: SourceSpan


@dataclass(frozen=True)
class ParReduceExpr(Expr):
    """`par[(exec_space, ...)] reduce(op) Ident in Expr..Expr Block` (bit-exact associative monoid reduction)."""

    op: str  # "+" | "*" | "^" | "min" | "max"
    var: str
    start: Expr
    end: Expr
    body: Block
    span: SourceSpan
    inclusive: bool = False
    exec_space: str = "auto"  # "auto" | "cpu" | "numa" | "steal" | "swarm" | "gpu" | "gpu_idx" | "gpus" | "all"
    gpu_index: Optional[Expr] = None
    tile: Optional[Expr] = None
    halo: Optional[Expr] = None
    threads: Optional[Expr] = None
    gravity: Optional[Expr] = None


@dataclass(frozen=True)
class ClosureParam(AstNode):
    """Closure parameter `name[: Type]`."""

    name: str
    type_expr: Optional[TypeExpr]
    span: SourceSpan


@dataclass(frozen=True)
class ClosureExpr(Expr):
    """`|params| [-> Type] (Block | Expr)`."""

    params: Tuple[ClosureParam, ...]
    return_type: Optional[TypeExpr]
    body: Expr
    span: SourceSpan


@dataclass(frozen=True)
class BinExpr(Expr):
    """Binary operation `left op right`."""

    op: str
    left: Expr
    right: Expr
    span: SourceSpan


@dataclass(frozen=True)
class UnaryExpr(Expr):
    """Unary operation `op operand` (`!`, `-`, `~`, or `&`)."""

    op: str
    operand: Expr
    span: SourceSpan


@dataclass(frozen=True)
class CallExpr(Expr):
    """Function/constructor call `callee[::<...>](args...)`."""

    callee: Expr
    args: Tuple[Expr, ...]
    span: SourceSpan
    turbofish_args: Tuple[Union[TypeExpr, int], ...] = ()


@dataclass(frozen=True)
class TryExpr(Expr):
    """Postfix `?` propagation expression `expr?`."""

    expr: Expr
    span: SourceSpan


@dataclass(frozen=True)
class StructLitExpr(Expr):
    """Named struct literal `Name[[T, ...]] { field_b: expr1, field_a: expr2 }`."""

    name: str
    fields: Tuple[Tuple[str, Expr], ...]
    span: SourceSpan
    type_args: Tuple[Union[TypeExpr, int], ...] = ()


@dataclass(frozen=True)
class IndexExpr(Expr):
    """Index access `target[index]`."""

    target: Expr
    index: Expr
    span: SourceSpan


@dataclass(frozen=True)
class SubSliceExpr(Expr):
    """Ergonomic sub-slice `target[start..end]` / `target[start..=end]` (`is_mut=False`) or `mut ...` (`is_mut=True`)."""

    target: Expr
    start: Expr
    end: Expr
    is_mut: bool
    span: SourceSpan
    inclusive: bool = False


@dataclass(frozen=True)
class FieldExpr(Expr):
    """Struct field access `target.field`."""

    target: Expr
    field: str
    span: SourceSpan


@dataclass(frozen=True)
class TupleIndexExpr(Expr):
    """Tuple projection `target.0`, `target.1`, ..."""

    target: Expr
    index: int
    span: SourceSpan


@dataclass(frozen=True)
class CastExpr(Expr):
    """Explicit type cast `expr as Type`."""

    expr: Expr
    target_type: TypeExpr
    span: SourceSpan


@dataclass(frozen=True)
class VarArrayNewExpr(Expr):
    """`vararray<Type>(cap)`."""

    elem_type: TypeExpr
    cap: Expr
    span: SourceSpan


@dataclass(frozen=True)
class VarArrayLitExpr(Expr):
    """`vararray<Type>[e0, e1, ...]`."""

    elem_type: TypeExpr
    elems: Tuple[Expr, ...]
    span: SourceSpan


@dataclass(frozen=True)
class ArrayRepeatExpr(Expr):
    """Fixed-size array repeat literal `[val; N]` (with `int` or const-param `str` count)."""

    value: Expr
    count: Union[int, str]
    span: SourceSpan


@dataclass(frozen=True)
class ArrayLitExpr(Expr):
    """Fixed-size array list literal `[e0, e1, ...]`."""

    elems: Tuple[Expr, ...]
    span: SourceSpan


@dataclass(frozen=True)
class ArrayInitEntry(AstNode):
    """Single indexed or range initializer entry inside an ergonomic array literal.

    - `idx = val` -> `start=idx, end=None, inclusive=False, value=val`
    - `lo..hi = val` -> `start=lo, end=hi, inclusive=False, value=val`
    - `lo..=hi = val` -> `start=lo, end=hi, inclusive=True, value=val`
    """

    start: Expr
    end: Optional[Expr]
    inclusive: bool
    value: Expr
    span: SourceSpan


@dataclass(frozen=True)
class ArrayFillExpr(Expr):
    """Ergonomic fixed-size array initializer:
    - `[..val]` or `[val; ..]` (inferred-length fill)
    - `[e0, e1, ..val]` (prefix + fill)
    - `[0..4 = 0xFF, 4..=7 = 0xAA, 8 = 1, ..0]` (indexed/range + optional fill)
    """

    prefix: Tuple[Expr, ...]
    entries: Tuple[ArrayInitEntry, ...]
    fill: Optional[Expr]
    span: SourceSpan


@dataclass(frozen=True)
class RangeExpr(Expr):
    """Range expression `start..end` (`inclusive=False`) or `start..=end` (`inclusive=True`)."""

    start: Expr
    end: Expr
    span: SourceSpan
    inclusive: bool = False


@dataclass(frozen=True)
class UninitExpr(Expr):
    """Explicit uninitialized value marker `uninit` (opt-out for I/O / DMA buffers)."""

    span: SourceSpan


@dataclass(frozen=True)
class ChanNewExpr(Expr):
    """`chan<Type>(cap)` (producers=None) or `chan<Type>(producers, cap)`."""

    elem_type: TypeExpr
    producers: Optional[Expr]
    cap: Expr
    span: SourceSpan


@dataclass(frozen=True)
class PathExpr(Expr):
    """Qualified path `Qualifier::Member` (e.g. `Enum::Variant`)."""

    qualifier: str
    member: str
    span: SourceSpan
    type_args: Tuple[Union[TypeExpr, int], ...] = ()


@dataclass(frozen=True)
class TupleExpr(Expr):
    """Tuple literal `(e0, e1, ...)`."""

    elems: Tuple[Expr, ...]
    span: SourceSpan


@dataclass(frozen=True)
class BytesLitExpr(Expr):
    """String / byte-string literal (`"..."` or `b"..."`, typed as `const u8[]`)."""

    value: bytes
    span: SourceSpan
    from_plain_str: bool = False
    str_value: Optional[str] = None


@dataclass(frozen=True)
class LitExpr(Expr):
    """Literal expression (`int`, `byte`, `float`, `bool`, `str`, `unit`)."""

    kind: str  # "int" | "byte" | "float" | "bool" | "str" | "unit"
    value: Union[int, bool, str, None]
    suffix: Optional[str]
    span: SourceSpan


@dataclass(frozen=True)
class StateTransitionExpr(Expr):
    """State transition arrow argument `FromState -> ToState` (e.g. `Entities.move_state(h, Alive -> Dead, ...)`)."""

    from_state: str
    to_state: str
    span: SourceSpan


@dataclass(frozen=True)
class IdentExpr(Expr):
    """Identifier expression."""

    name: str
    span: SourceSpan


@dataclass(frozen=True)
class HoleExpr(Expr):
    """Typed hole (`_?`, `hole(["name"])`) or synthesis placeholder (`synth(["hint"])`)."""

    name: Optional[str]
    is_synth: bool
    span: SourceSpan


LValue = Union[IdentExpr, FieldExpr, IndexExpr]


def is_lvalue(expr: Expr) -> bool:
    """Return True if `expr` conforms to `LValue := Ident ("." Ident | "[" Expr "]")*`."""
    cur: Expr = expr
    while True:
        if isinstance(cur, IdentExpr):
            return True
        if isinstance(cur, (FieldExpr, IndexExpr)):
            cur = cur.target
            continue
        return False


__all__ = [
    "DeferStmt",
    "TypeAliasDef",
    "SourceSpan",
    "AstNode",
    "TopItem",
    "TypeExpr",
    "Stmt",
    "LetBind",
    "Pattern",
    "Expr",
    "LValue",
    "is_lvalue",
    "AttrArg",
    "Attr",
    "Program",
    "Variant",
    "EnumDef",
    "FlagMember",
    "FlagsDef",
    "Field",
    "StructDef",
    "ConstDef",
    "StaticDef",
    "GenericParam",
    "ContractMethod",
    "ContractDecl",
    "Param",
    "ExternFn",
    "ExternBlock",
    "ImportDecl",
    "CImportDecl",
    "CSourceDecl",
    "LinkDecl",
    "ComptimeIfTop",
    "OpaqueDef",
    "FnDef",
    "ImplBlock",
    "TableColumnDef",
    "TableStateDef",
    "TableDef",
    "TableRef",
    "IncrementalViewDef",
    "ColumnRef",
    "PhaseTransition",
    "PhaseDef",
    "SwarmInteractDef",
    "SwarmWireDef",
    "PrimType",
    "FixedArrayType",
    "NamedType",
    "VarArrayType",
    "SliceType",
    "ChanType",
    "OptionType",
    "ResultType",
    "PtrType",
    "RefType",
    "FnType",
    "TupleType",
    "Block",
    "BlockYieldStmt",
    "IdentBind",
    "TupleBind",
    "LetStmt",
    "CondInit",
    "AssignStmt",
    "BreakStmt",
    "ContinueStmt",
    "WhileStmt",
    "ForStmt",
    "ForEachStmt",
    "ParForStmt",
    "ReturnStmt",
    "ExprStmt",
    "DeferStmt",
    "GhostStmt",
    "WildcardPat",
    "LitPat",
    "RangePat",
    "VarPat",
    "TuplePat",
    "CtorPat",
    "MatchArm",
    "MatchExpr",
    "IfExpr",
    "ComptimeIfExpr",
    "ComptimeBlockExpr",
    "RawBlockExpr",
    "ChainedCmpExpr",
    "TernaryExpr",
    "SizeofExpr",
    "RegionExpr",
    "ParallelExpr",
    "ParReduceExpr",
    "ClosureParam",
    "ClosureExpr",
    "BinExpr",
    "UnaryExpr",
    "CallExpr",
    "TryExpr",
    "StructLitExpr",
    "IndexExpr",
    "SubSliceExpr",
    "FieldExpr",
    "TupleIndexExpr",
    "CastExpr",
    "VarArrayNewExpr",
    "VarArrayLitExpr",
    "ArrayRepeatExpr",
    "ArrayLitExpr",
    "ArrayInitEntry",
    "ArrayFillExpr",
    "RangeExpr",
    "UninitExpr",
    "ChanNewExpr",
    "PathExpr",
    "TupleExpr",
    "BytesLitExpr",
    "LitExpr",
    "StateTransitionExpr",
    "IdentExpr",
    "HoleExpr",
]
