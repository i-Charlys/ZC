"""Recursive-descent and Pratt parser for ZcLang (`docs/syntax.md`)."""

from __future__ import annotations

import sys
from typing import Dict, List, Optional, Set, Tuple, Union

from zclang.ast import (
    DeferStmt,
    TypeAliasDef,
    ArrayFillExpr,
    ArrayInitEntry,
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
    Attr,
    AttrArg,
    BinExpr,
    Block,
    BlockYieldStmt,
    BreakStmt,
    BytesLitExpr,
    CImportDecl,
    CSourceDecl,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ChanNewExpr,
    ChanType,
    ClosureExpr,
    ClosureParam,
    ColumnRef,
    ComptimeBlockExpr,
    ComptimeIfExpr,
    ComptimeIfTop,
    CondInit,
    ConstDef,
    StaticDef,
    ContinueStmt,
    ContractDecl,
    ContractMethod,
    CtorPat,
    DeferStmt,
    EnumDef,
    Expr,
    ExprStmt,
    GhostStmt,
    ExternBlock,
    ExternFn,
    Field,
    FieldExpr,
    FixedArrayType,
    FlagMember,
    FlagsDef,
    FnDef,
    FnType,
    ForEachStmt,
    ForStmt,
    GenericParam,
    HoleExpr,
    IdentBind,
    IdentExpr,
    IfExpr,
    ImplBlock,
    ImportDecl,
    IncrementalViewDef,
    IndexExpr,
    LetBind,
    LetStmt,
    LinkDecl,
    LitExpr,
    LitPat,
    MatchArm,
    MatchExpr,
    NamedType,
    OpaqueDef,
    OptionType,
    ParForStmt,
    ParReduceExpr,
    ParallelExpr,
    Param,
    PathExpr,
    Pattern,
    PhaseDef,
    SwarmInteractDef,
    SwarmWireDef,
    PhaseTransition,
    PrimType,
    Program,
    PtrType,
    RangeExpr,
    RangePat,
    RawBlockExpr,
    RefType,
    RegionExpr,
    ResultType,
    ReturnStmt,
    SizeofExpr,
    SliceType,
    StateTransitionExpr,
    Stmt,
    StructDef,
    StructLitExpr,
    SubSliceExpr,
    TableColumnDef,
    TableDef,
    TableRef,
    TableStateDef,
    TernaryExpr,
    TopItem,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    TuplePat,
    TupleType,
    TypeExpr,
    UnaryExpr,
    UninitExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    VarArrayType,
    Variant,
    VarPat,
    WhileStmt,
    WildcardPat,
    is_lvalue,
)
from zclang.errors import SourceSpan, ZcError
from zclang.lexer import Token, TokenKind, tokenize
from zclang.typesys import parse_int_prim_name


_BINOP_PRECEDENCE: Dict[TokenKind, int] = {
    TokenKind.QUESTION_QUESTION: 0,
    TokenKind.PIPE_PIPE: 1,
    TokenKind.KW_OR: 1,
    TokenKind.AMP_AMP: 2,
    TokenKind.KW_AND: 2,
    TokenKind.PIPE: 3,
    TokenKind.CARET: 4,
    TokenKind.AMP: 5,
    TokenKind.EQ_EQ: 6,
    TokenKind.BANG_EQ: 6,
    TokenKind.LT: 6,
    TokenKind.LT_EQ: 6,
    TokenKind.GT: 6,
    TokenKind.GT_EQ: 6,
    TokenKind.SHL: 8,
    TokenKind.SHR: 8,
    TokenKind.PLUS: 9,
    TokenKind.MINUS: 9,
    TokenKind.PLUS_PERCENT: 9,
    TokenKind.MINUS_PERCENT: 9,
    TokenKind.PLUS_PIPE: 9,
    TokenKind.MINUS_PIPE: 9,
    TokenKind.STAR: 10,
    TokenKind.SLASH: 10,
    TokenKind.PERCENT: 10,
    TokenKind.STAR_PERCENT: 10,
}

_CMP_TOKEN_KINDS = frozenset(
    {
        TokenKind.EQ_EQ,
        TokenKind.BANG_EQ,
        TokenKind.LT,
        TokenKind.LT_EQ,
        TokenKind.GT,
        TokenKind.GT_EQ,
    }
)
_CMP_OPS = frozenset({"==", "!=", "<", "<=", ">", ">="})
_BITWISE_OPS = frozenset({"&", "|", "^", "<<", ">>"})

_PRIM_TYPE_TOKENS: Dict[TokenKind, str] = {
    TokenKind.KW_I32: "i32",
    TokenKind.KW_I64: "i64",
    TokenKind.KW_U64: "u64",
    TokenKind.KW_BOOL: "bool",
    TokenKind.KW_UNIT: "unit",
    TokenKind.KW_VOID: "void",
    TokenKind.KW_CSTR: "cstr",
}

_CONTEXTUAL_PRIM_TYPE_NAMES = frozenset(
    {
        "u8",
        "u16",
        "u32",
        "f32",
        "f64",
        "u8x16",
        "i32x4",
        "u32x4",
        "f32x4",
        "u8x32",
        "i32x8",
        "u32x8",
        "f32x8",
        "usize",
        "dyn",
        "isize",
    }
)

_CONTEXTUAL_IDENT_KINDS = frozenset(
    {
        TokenKind.KW_NEXT,
        TokenKind.KW_RAW,
        TokenKind.KW_PACKED,
        TokenKind.KW_COLD,
        TokenKind.KW_HOT,
        TokenKind.KW_PIPE,
        TokenKind.KW_CSOURCE,
        TokenKind.KW_LINK,
        TokenKind.KW_FLAGS,
    }
)

_MULT_TOKENS: Dict[TokenKind, str] = {
    TokenKind.KW_OWN: "own",
    TokenKind.KW_ERASED: "erased",
    TokenKind.KW_SHARED: "shared",
}

_COMPOUND_ASSIGN_OPS: Dict[TokenKind, str] = {
    TokenKind.PLUS_EQ: "+",
    TokenKind.MINUS_EQ: "-",
    TokenKind.STAR_EQ: "*",
    TokenKind.SLASH_EQ: "/",
    TokenKind.PERCENT_EQ: "%",
    TokenKind.AMP_EQ: "&",
    TokenKind.PIPE_EQ: "|",
    TokenKind.CARET_EQ: "^",
    TokenKind.SHL_EQ: "<<",
    TokenKind.SHR_EQ: ">>",
}


def _is_prim_type_ident_name(name: str) -> bool:
    return name in _CONTEXTUAL_PRIM_TYPE_NAMES or parse_int_prim_name(name) is not None


def _is_castable_prim_name(name: str) -> bool:
    return name in ("f32", "f64", "bool", "usize", "isize") or parse_int_prim_name(name) is not None


def _normalize_prim_name(name: str) -> str:
    if name == "usize":
        return "u64"
    if name == "isize":
        return "i64"
    return name


def _normalize_int_suffix(suffix: Optional[str]) -> Optional[str]:
    if suffix == "usize":
        return "u64"
    if suffix == "isize":
        return "i64"
    return suffix


_MAX_PARSE_DEPTH: int = 96


class Parser:
    """Recursive-descent + Pratt parser producing immutable ZcLang ASTs."""

    def __init__(self, tokens: List[Token]) -> None:
        self.tokens: List[Token] = list(tokens)
        self.idx: int = 0
        self._allow_struct_lit: bool = True
        self._paren_depth: int = 0
        self._paren_expr_ids: Set[int] = set()
        self._cond_inits_sink: Optional[List[CondInit]] = None
        self._in_short_circuit_cond: bool = False
        self._bare_decl_expr_ids: Set[int] = set()
        self._in_ternary_then: bool = False
        self._with_counter: int = 0
        self._open_slice_counter: int = 0
        self._recursion_depth: int = 0

    def _enter_recursion(self) -> None:
        if self._recursion_depth >= _MAX_PARSE_DEPTH:
            raise ZcError.single(
                code="E1005",
                message=f"maximum syntax nesting depth ({_MAX_PARSE_DEPTH}) exceeded",
                span=self._cur().span,
                hint="simplify deeply nested expressions, blocks, types, or patterns",
            )
        self._recursion_depth += 1

    def _is_ident_like(self, tok: Optional[Token] = None) -> bool:
        t = self._cur() if tok is None else tok
        return t.kind == TokenKind.IDENT or t.kind in _CONTEXTUAL_IDENT_KINDS

    def _expect_ident_like(self, message: str) -> Token:
        tok = self._cur()
        if self._is_ident_like(tok):
            return self._advance()
        raise ZcError.single(code="E1005", message=message, span=tok.span)

    def _newline_before_cur(self) -> bool:
        if self.idx == 0:
            return False
        prev = self.tokens[self.idx - 1]
        cur = self._cur()
        return cur.kind == TokenKind.EOF or cur.span.start_line > prev.span.end_line

    def _consume_stmt_term(self, what: str) -> SourceSpan:
        if self._at(TokenKind.SEMI):
            return self._advance().span
        if self._at(TokenKind.RBRACE) or self._at(TokenKind.EOF) or self._newline_before_cur():
            return self.tokens[self.idx - 1].span if self.idx > 0 else self._cur().span
        tok = self._cur()
        raise ZcError.single(
            code="E1005",
            message=f"expected `;` or newline after {what}, found `{tok.lexeme or tok.kind.value}`",
            span=tok.span,
        )

    def _parse_expr_with_struct_lit(self, allow: bool) -> Expr:
        prev = self._allow_struct_lit
        self._allow_struct_lit = allow
        try:
            return self._parse_expr()
        finally:
            self._allow_struct_lit = prev

    def _cur(self) -> Token:
        return self.tokens[self.idx]

    def _peek(self, offset: int = 1) -> Token:
        pos = self.idx + offset
        if pos >= len(self.tokens):
            return self.tokens[-1]
        return self.tokens[pos]

    def _at(self, kind: TokenKind) -> bool:
        return self._cur().kind == kind

    def _advance(self) -> Token:
        tok = self.tokens[self.idx]
        if tok.kind != TokenKind.EOF:
            self.idx += 1
        return tok

    def _expect(self, kind: TokenKind, message: Optional[str] = None) -> Token:
        tok = self._cur()
        if tok.kind == kind:
            return self._advance()
        msg = message or f"expected `{kind.value}`, found `{tok.lexeme or tok.kind.value}`"
        raise ZcError.single(code="E1005", message=msg, span=tok.span)

    def _expect_gt(self) -> SourceSpan:
        """Consume `>` in a type argument list, splitting `>>` if nested."""
        tok = self._cur()
        if tok.kind == TokenKind.GT:
            self._advance()
            return tok.span
        if tok.kind == TokenKind.SHR:
            first_span = SourceSpan(
                file=tok.span.file,
                start_line=tok.span.start_line,
                start_col=tok.span.start_col,
                end_line=tok.span.start_line,
                end_col=tok.span.start_col + 1,
                start_offset=tok.span.start_offset,
                end_offset=tok.span.start_offset + 1,
            )
            rest_span = SourceSpan(
                file=tok.span.file,
                start_line=tok.span.start_line,
                start_col=tok.span.start_col + 1,
                end_line=tok.span.end_line,
                end_col=tok.span.end_col,
                start_offset=tok.span.start_offset + 1,
                end_offset=tok.span.end_offset,
            )
            self.tokens[self.idx] = Token(
                kind=TokenKind.GT, lexeme=">", span=rest_span
            )
            return first_span
        raise ZcError.single(
            code="E1005",
            message=f"expected `>`, found `{tok.lexeme or tok.kind.value}`",
            span=tok.span,
        )

    # ------------------------------------------------------------------
    # Program & Top-level Items
    # ------------------------------------------------------------------

    def parse_program(self) -> Program:
        start_span = self._cur().span
        items: List[TopItem] = []
        while not self._at(TokenKind.EOF):
            items.append(self._parse_top_item())
        end_span = items[-1].span if items else start_span
        prog_span = start_span.merge(end_span)
        from zclang.desugar import desugar_file

        return desugar_file(Program(items=tuple(items), span=prog_span))

    def _parse_attrs(self) -> Tuple[Attr, ...]:
        attrs: List[Attr] = []
        while self._at(TokenKind.HASH_LBRACKET):
            attrs.append(self._parse_attr())
        return tuple(attrs)

    def _parse_attr(self) -> Attr:
        start_tok = self._expect(TokenKind.HASH_LBRACKET)
        name_tok = self._expect(TokenKind.IDENT, "expected attribute name after `#[`")
        args: List[AttrArg] = []
        if self._at(TokenKind.LPAREN):
            self._advance()
            while not self._at(TokenKind.RPAREN):
                args.append(self._parse_attr_arg())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            self._expect(TokenKind.RPAREN, "expected `)` or `,` in attribute argument list")
        end_tok = self._expect(TokenKind.RBRACKET, "expected `]` to close attribute")
        return Attr(
            name=name_tok.lexeme,
            args=tuple(args),
            span=start_tok.span.merge(end_tok.span),
        )

    def _parse_attr_arg(self) -> AttrArg:
        if self._at(TokenKind.INT_LIT):
            val_tok = self._advance()
            assert val_tok.int_value is not None
            if val_tok.int_suffix is not None:
                raise ZcError.single(
                    code="E1007",
                    message="attribute integer argument cannot have a type suffix",
                    span=val_tok.span,
                )
            return AttrArg(key=None, value=val_tok.int_value, span=val_tok.span)
        key_tok = self._expect_ident_like("expected identifier or integer in attribute argument")
        if self._at(TokenKind.EQ):
            self._advance()
            val_tok = self._cur()
            if val_tok.kind == TokenKind.INT_LIT:
                self._advance()
                assert val_tok.int_value is not None
                if val_tok.int_suffix is not None:
                    raise ZcError.single(
                        code="E1007",
                        message="attribute integer argument cannot have a type suffix",
                        span=val_tok.span,
                    )
                return AttrArg(
                    key=key_tok.lexeme,
                    value=val_tok.int_value,
                    span=key_tok.span.merge(val_tok.span),
                )
            if val_tok.kind == TokenKind.STR_LIT:
                self._advance()
                assert val_tok.str_value is not None
                return AttrArg(
                    key=key_tok.lexeme,
                    value=val_tok.str_value,
                    span=key_tok.span.merge(val_tok.span),
                )
            if self._is_ident_like(val_tok):
                self._advance()
                return AttrArg(
                    key=key_tok.lexeme,
                    value=val_tok.lexeme,
                    span=key_tok.span.merge(val_tok.span),
                )
            raise ZcError.single(
                code="E1007",
                message=f"expected integer, string, or identifier in attribute argument, found `{val_tok.lexeme or val_tok.kind.value}`",
                span=val_tok.span,
            )
        return AttrArg(key=None, value=key_tok.lexeme, span=key_tok.span)

    def _parse_top_item(self) -> TopItem:
        attrs = self._parse_attrs()
        tok = self._cur()
        if self._is_type_alias_start(0):
            return self._parse_type_alias(attrs, is_pub=False, start=tok)
        if tok.kind == TokenKind.KW_PUB and self._is_type_alias_start(1):
            self._advance()
            return self._parse_type_alias(attrs, is_pub=True, start=tok)
        if tok.kind == TokenKind.KW_PUB:
            pub_tok = self._advance()
            ntok = self._cur()
            if ntok.kind == TokenKind.KW_FN:
                return self._parse_fn_def(attrs, is_pub=True, extern_abi=None, start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.KW_COMPTIME:
                self._advance()
                if not self._at(TokenKind.KW_FN):
                    raise ZcError.single(
                        code="E1005",
                        message=f"expected `fn` after `pub comptime`, found `{self._cur().lexeme or self._cur().kind.value}`",
                        span=self._cur().span,
                    )
                return self._parse_fn_def(
                    attrs,
                    is_pub=True,
                    extern_abi=None,
                    start_span_override=pub_tok.span,
                    is_comptime=True,
                )
            if ntok.kind == TokenKind.KW_EXTERN:
                self._advance()
                if self._at(TokenKind.KW_STRUCT):
                    return self._parse_struct_def(attrs, is_pub=True, layout="extern", start_span_override=pub_tok.span)
                abi_tok = self._expect(TokenKind.STR_LIT, 'expected ABI string `"C"` or `struct` after `pub extern`')
                if abi_tok.str_value != "C":
                    raise ZcError.single(
                        code="E1008",
                        message=f'unsupported extern ABI `{abi_tok.str_value}`; only `"C"` is supported',
                        span=abi_tok.span,
                    )
                if self._is_static_start():
                    return self._parse_static_def(attrs, is_pub=True, extern_c=True, start=pub_tok.span)
                return self._parse_fn_def(attrs, is_pub=True, extern_abi="C", start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.IDENT and ntok.lexeme == "linear" and self._peek(1).kind in (
                TokenKind.KW_STRUCT,
                TokenKind.KW_PACKED,
            ):
                self._advance()
                sub_layout = "auto"
                if self._at(TokenKind.KW_PACKED):
                    self._advance()
                    sub_layout = "packed"
                return self._parse_struct_def(
                    attrs,
                    is_pub=True,
                    layout=sub_layout,
                    is_linear=True,
                    start_span_override=pub_tok.span,
                )
            if ntok.kind == TokenKind.KW_PACKED:
                self._advance()
                return self._parse_struct_def(attrs, is_pub=True, layout="packed", start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.IDENT and ntok.lexeme == "soa" and self._peek(1).kind == TokenKind.KW_STRUCT:
                self._advance()
                return self._parse_struct_def(attrs, is_pub=True, layout="soa", start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.KW_STRUCT:
                return self._parse_struct_def(attrs, is_pub=True, layout="auto", start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.KW_ENUM:
                return self._parse_enum_def(attrs, is_pub=True, start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.KW_FLAGS:
                return self._parse_flags_def(attrs, is_pub=True, start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.KW_CONST:
                return self._parse_const_def(attrs, is_pub=True, start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.KW_CONTRACT:
                return self._parse_contract_decl(attrs, is_pub=True, start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.IDENT and ntok.lexeme == "opaque":
                return self._parse_opaque_def(attrs, is_pub=True, start_span_override=pub_tok.span)
            if ntok.kind == TokenKind.IDENT and ntok.lexeme == "table":
                return self._parse_table_def(attrs, is_pub=True, start_span_override=pub_tok.span)
            if (
                ntok.kind == TokenKind.IDENT
                and ntok.lexeme == "incremental"
                and self._peek(1).kind == TokenKind.IDENT
                and self._peek(1).lexeme == "view"
            ):
                return self._parse_incremental_view_def(
                    attrs, is_pub=True, start_span_override=pub_tok.span
                )
            if ntok.kind == TokenKind.IDENT and ntok.lexeme == "phase":
                return self._parse_phase_def(attrs, is_pub=True, start_span_override=pub_tok.span)
            if (
                ntok.kind == TokenKind.IDENT
                and ntok.lexeme == "swarm"
                and self._peek(1).kind == TokenKind.IDENT
                and self._peek(1).lexeme in ("interact", "wire")
            ):
                if self._peek(1).lexeme == "interact":
                    return self._parse_swarm_interact_def(attrs, is_pub=True, start_span_override=pub_tok.span)
                return self._parse_swarm_wire_def(attrs, is_pub=True, start_span_override=pub_tok.span)
            raise ZcError.single(
                code="E1005",
                message=f"expected `fn`, `extern`, `packed struct`, `struct`, `enum`, `flags`, `const`, `contract`, `opaque`, `table`, `incremental view`, `phase`, or `swarm` after `pub`, found `{ntok.lexeme or ntok.kind.value}`",
                span=ntok.span,
            )
        if tok.kind == TokenKind.KW_ENUM:
            return self._parse_enum_def(attrs)
        if tok.kind == TokenKind.KW_FLAGS:
            return self._parse_flags_def(attrs)
        if tok.kind == TokenKind.IDENT and tok.lexeme == "linear" and self._peek(1).kind in (
            TokenKind.KW_STRUCT,
            TokenKind.KW_PACKED,
        ):
            lkw = self._advance()
            sub_layout = "auto"
            if self._at(TokenKind.KW_PACKED):
                self._advance()
                sub_layout = "packed"
            return self._parse_struct_def(
                attrs,
                layout=sub_layout,
                is_linear=True,
                start_span_override=lkw.span,
            )
        if tok.kind == TokenKind.KW_PACKED:
            pkw = self._advance()
            return self._parse_struct_def(attrs, layout="packed", start_span_override=pkw.span)
        if tok.kind == TokenKind.IDENT and tok.lexeme == "soa" and self._peek(1).kind == TokenKind.KW_STRUCT:
            skw = self._advance()
            return self._parse_struct_def(attrs, layout="soa", start_span_override=skw.span)
        if tok.kind == TokenKind.KW_STRUCT:
            return self._parse_struct_def(attrs, layout="auto")
        if tok.kind == TokenKind.KW_CONST:
            return self._parse_const_def(attrs)
        if self._is_static_start():
            return self._parse_static_def(attrs, is_pub=False, extern_c=False, start=tok.span)
        if tok.kind == TokenKind.KW_EXTERN:
            if self._peek(1).kind == TokenKind.KW_STRUCT:
                ekw = self._advance()
                return self._parse_struct_def(attrs, layout="extern", start_span_override=ekw.span)
            if self._peek(1).kind == TokenKind.STR_LIT and self._peek(2).lexeme == "static":
                ekw = self._advance()
                if self._advance().str_value != "C":
                    raise ZcError.single(code="E1008", message='only `extern "C" static` is supported', span=ekw.span)
                return self._parse_static_def(attrs, is_pub=False, extern_c=True, start=ekw.span)
            return self._parse_extern_block(attrs)
        if tok.kind == TokenKind.KW_IMPORT:
            return self._parse_import_decl(attrs)
        if tok.kind == TokenKind.KW_CIMPORT:
            return self._parse_cimport_decl(attrs)
        if tok.kind == TokenKind.KW_CSOURCE:
            return self._parse_csource_decl(attrs)
        if tok.kind == TokenKind.KW_LINK:
            return self._parse_link_decl(attrs)
        if tok.kind == TokenKind.KW_COMPTIME:
            ckw = self._advance()
            if self._at(TokenKind.KW_IF):
                if attrs:
                    raise ZcError.single(
                        code="E1007",
                        message="attributes cannot annotate top-level `comptime if`",
                        span=attrs[0].span,
                    )
                return self._parse_comptime_if_top(start_span_override=ckw.span)
            if self._at(TokenKind.KW_FN):
                return self._parse_fn_def(attrs, start_span_override=ckw.span, is_comptime=True)
            raise ZcError.single(
                code="E1005",
                message=f"expected `if` or `fn` after top-level `comptime`, found `{self._cur().lexeme or self._cur().kind.value}`",
                span=self._cur().span,
            )
        if tok.kind == TokenKind.KW_IMPL:
            return self._parse_impl_block(attrs)
        if tok.kind == TokenKind.KW_CONTRACT:
            return self._parse_contract_decl(attrs)
        if tok.kind == TokenKind.IDENT and tok.lexeme == "opaque":
            return self._parse_opaque_def(attrs)
        if tok.kind == TokenKind.IDENT and tok.lexeme == "table":
            return self._parse_table_def(attrs)
        if (
            tok.kind == TokenKind.IDENT
            and tok.lexeme == "incremental"
            and self._peek(1).kind == TokenKind.IDENT
            and self._peek(1).lexeme == "view"
        ):
            return self._parse_incremental_view_def(attrs)
        if tok.kind == TokenKind.IDENT and tok.lexeme == "phase":
            return self._parse_phase_def(attrs)
        if (
            tok.kind == TokenKind.IDENT
            and tok.lexeme == "swarm"
            and self._peek(1).kind == TokenKind.IDENT
            and self._peek(1).lexeme in ("interact", "wire")
        ):
            if self._peek(1).lexeme == "interact":
                return self._parse_swarm_interact_def(attrs)
            return self._parse_swarm_wire_def(attrs)
        if tok.kind == TokenKind.KW_FN:
            return self._parse_fn_def(attrs)
        raise ZcError.single(
            code="E1005",
            message=f"expected top-level item (`import`, `cimport`, `csource`, `link`, `comptime`, `enum`, `flags`, `struct`, `packed struct`, `extern struct`, `soa struct`, `linear struct`, `type`, `const`, `contract`, `impl`, `opaque`, `table`, `incremental view`, `phase`, `extern`, `pub`, or `fn`), found `{tok.lexeme or tok.kind.value}`",
            span=tok.span,
        )

    def _parse_const_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> ConstDef:
        kw = self._expect(TokenKind.KW_CONST)
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        name_tok = self._expect_ident_like("expected constant name after `const`")
        type_expr: Optional[TypeExpr] = None
        if self._at(TokenKind.COLON):
            self._advance()
            type_expr = self._parse_type()
        if self._at(TokenKind.COLON_EQ) or self._at(TokenKind.EQ):
            self._advance()
        else:
            raise ZcError.single(
                code="E1005",
                message=f"expected `:=` or `=` in `const` declaration, found `{self._cur().lexeme or self._cur().kind.value}`",
                span=self._cur().span,
            )
        init = self._parse_expr()
        end_span = self._consume_stmt_term("`const` declaration")
        return ConstDef(
            attrs=attrs,
            name=name_tok.lexeme,
            type_expr=type_expr,
            init=init,
            span=start_span.merge(end_span),
            is_pub=is_pub,
        )

    def _is_static_start(self) -> bool:
        """`static` is a word only at item level: `static name:` or `static mut name:`."""
        tok = self._cur()
        if tok.kind != TokenKind.IDENT or tok.lexeme != "static":
            return False
        return self._peek(1).kind in (TokenKind.IDENT, TokenKind.KW_MUT)

    def _parse_static_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool,
        extern_c: bool,
        start: SourceSpan,
    ) -> StaticDef:
        self._advance()  # `static`
        is_mut = self._at(TokenKind.KW_MUT)
        if is_mut:
            self._advance()
        name_tok = self._expect_ident_like("expected variable name after `static`")
        self._expect(TokenKind.COLON, "a `static` needs an explicit type")
        type_expr = self._parse_type()
        init: Optional[Expr] = None
        if self._at(TokenKind.COLON_EQ) or self._at(TokenKind.EQ):
            self._advance()
            init = self._parse_expr()
        end_span = self._consume_stmt_term("`static` declaration")
        return StaticDef(
            attrs=attrs,
            name=name_tok.lexeme,
            type_expr=type_expr,
            init=init,
            span=(attrs[0].span if attrs else start).merge(end_span),
            is_mut=is_mut,
            is_pub=is_pub,
            extern_c=extern_c,
        )

    def _parse_import_decl(self, attrs: Tuple[Attr, ...]) -> ImportDecl:
        kw = self._expect(TokenKind.KW_IMPORT)
        if attrs:
            raise ZcError.single(
                code="E1007",
                message="attributes cannot annotate `import` declarations",
                span=attrs[0].span,
            )
        path_tok = self._expect(
            TokenKind.STR_LIT, 'expected module path string literal after `import` (e.g. `import "foo.zc"`)'
        )
        assert path_tok.str_value is not None
        if not path_tok.str_value.strip():
            raise ZcError.single(
                code="E1005",
                message="`import` path string cannot be empty",
                span=path_tok.span,
            )
        alias: Optional[str] = None
        if self._cur().kind == TokenKind.IDENT and self._cur().lexeme == "as" or self._at(TokenKind.KW_AS):
            self._advance()
            alias_tok = self._expect(TokenKind.IDENT, "expected module alias identifier after `as`")
            alias = alias_tok.lexeme
        end_span = self._consume_stmt_term("`import` declaration")
        return ImportDecl(path=path_tok.str_value, span=kw.span.merge(end_span), alias=alias)

    def _parse_cimport_decl(self, attrs: Tuple[Attr, ...]) -> CImportDecl:
        kw = self._expect(TokenKind.KW_CIMPORT)
        if attrs:
            raise ZcError.single(
                code="E1007",
                message="attributes cannot annotate `cimport` declarations",
                span=attrs[0].span,
            )
        path_tok = self._expect(
            TokenKind.STR_LIT, 'expected C header path string literal after `cimport` (e.g. `cimport "foo.h"`)'
        )
        assert path_tok.str_value is not None
        if not path_tok.str_value.strip():
            raise ZcError.single(
                code="E1005",
                message="`cimport` header path string cannot be empty",
                span=path_tok.span,
            )
        end_span = self._consume_stmt_term("`cimport` declaration")
        return CImportDecl(path=path_tok.str_value, span=kw.span.merge(end_span))

    def _parse_csource_decl(self, attrs: Tuple[Attr, ...]) -> CSourceDecl:
        kw = self._expect(TokenKind.KW_CSOURCE)
        if attrs:
            raise ZcError.single(
                code="E1007",
                message="attributes cannot annotate `csource` declarations",
                span=attrs[0].span,
            )
        path_tok = self._expect(
            TokenKind.STR_LIT,
            'expected C source path string literal after `csource` (e.g. `csource "helper.c"`)',
        )
        assert path_tok.str_value is not None
        if not path_tok.str_value.strip():
            raise ZcError.single(
                code="E1005",
                message="`csource` file path string cannot be empty",
                span=path_tok.span,
            )
        end_span = self._consume_stmt_term("`csource` declaration")
        return CSourceDecl(path=path_tok.str_value, span=kw.span.merge(end_span))

    def _parse_link_decl(self, attrs: Tuple[Attr, ...]) -> LinkDecl:
        kw = self._expect(TokenKind.KW_LINK)
        if attrs:
            raise ZcError.single(
                code="E1007",
                message="attributes cannot annotate `link` declarations",
                span=attrs[0].span,
            )
        lib_tok = self._expect(
            TokenKind.STR_LIT,
            'expected library name string literal after `link` (e.g. `link "m"`)',
        )
        assert lib_tok.str_value is not None
        lib_name = lib_tok.str_value.strip()
        if not lib_name:
            raise ZcError.single(
                code="E1005",
                message="`link` library name string cannot be empty",
                span=lib_tok.span,
            )
        if lib_name.startswith("-") or any(ch.isspace() for ch in lib_name):
            raise ZcError.single(
                code="E1005",
                message=f'`link` library name `{lib_tok.str_value}` must be a bare library name (e.g. `link "m"`), not a flag or whitespace',
                span=lib_tok.span,
            )
        end_span = self._consume_stmt_term("`link` declaration")
        return LinkDecl(lib=lib_name, span=kw.span.merge(end_span))

    def _parse_top_item_block(self) -> Tuple[Tuple[TopItem, ...], SourceSpan]:
        lb = self._expect(TokenKind.LBRACE, "expected `{` for top-level `comptime if` branch")
        items: List[TopItem] = []
        while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
            items.append(self._parse_top_item())
        rb = self._expect(TokenKind.RBRACE, "expected `}` to close top-level `comptime if` branch")
        return tuple(items), lb.span.merge(rb.span)

    def _parse_comptime_if_top(
        self, *, start_span_override: Optional[SourceSpan] = None
    ) -> ComptimeIfTop:
        kw = self._expect(TokenKind.KW_IF)
        start_span = start_span_override or kw.span
        cond = self._parse_expr_with_struct_lit(False)
        then_items, then_span = self._parse_top_item_block()
        else_items: Tuple[TopItem, ...] = ()
        end_span = then_span
        if self._at(TokenKind.KW_ELSE):
            self._advance()
            if self._at(TokenKind.KW_COMPTIME) and self._peek(1).kind == TokenKind.KW_IF:
                ckw = self._advance()
                nested = self._parse_comptime_if_top(start_span_override=ckw.span)
                else_items = (nested,)
                end_span = nested.span
            elif self._at(TokenKind.KW_IF):
                nested = self._parse_comptime_if_top()
                else_items = (nested,)
                end_span = nested.span
            else:
                else_items, end_span = self._parse_top_item_block()
        return ComptimeIfTop(
            cond=cond,
            then_items=then_items,
            else_items=else_items,
            span=start_span.merge(end_span),
        )

    def _parse_opaque_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> OpaqueDef:
        kw = self._advance()  # contextual `opaque`
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        name_tok = self._expect_ident_like("expected opaque handle name after `opaque`")
        end_span = self._consume_stmt_term("`opaque` handle declaration")
        return OpaqueDef(
            attrs=attrs,
            name=name_tok.lexeme,
            span=start_span.merge(end_span),
            is_pub=is_pub,
        )

    # ------------------------------------------------------------------
    # ZC 2.0: Relational Tables, DBSP Incremental Views & Effect Phases
    # ------------------------------------------------------------------

    def _parse_table_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> TableDef:
        kw = self._advance()  # contextual `table`
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        name_tok = self._expect_ident_like("expected table name after `table`")
        capacity: Optional[Expr] = None
        if self._at(TokenKind.LBRACKET):
            self._advance()  # '['
            cap_tok = self._expect_ident_like("expected `cap` inside table capacity clause `[cap N]`")
            if cap_tok.lexeme != "cap":
                raise ZcError.single(
                    code="E1005",
                    message=f"expected `cap` inside table capacity clause `[cap N]`, found `{cap_tok.lexeme}`",
                    span=cap_tok.span,
                )
            if self._at(TokenKind.EQ):
                self._advance()
            self._paren_depth += 1
            try:
                capacity = self._parse_expr_with_struct_lit(False)
            finally:
                self._paren_depth -= 1
            self._expect(TokenKind.RBRACKET, "expected `]` to close table capacity clause `[cap N]`")
        elif self._at(TokenKind.LPAREN):
            self._advance()  # '('
            cap_tok = self._expect_ident_like("expected `cap` inside table capacity clause `(cap = N)`")
            if cap_tok.lexeme != "cap":
                raise ZcError.single(
                    code="E1005",
                    message=f"expected `cap` inside table capacity clause `(cap = N)`, found `{cap_tok.lexeme}`",
                    span=cap_tok.span,
                )
            if self._at(TokenKind.EQ):
                self._advance()
            self._paren_depth += 1
            try:
                capacity = self._parse_expr_with_struct_lit(False)
            finally:
                self._paren_depth -= 1
            self._expect(TokenKind.RPAREN, "expected `)` to close table capacity clause `(cap = N)`")
        elif self._cur().kind == TokenKind.IDENT and self._cur().lexeme == "cap":
            self._advance()  # contextual `cap`
            if self._at(TokenKind.EQ):
                self._advance()
            capacity = self._parse_expr_with_struct_lit(False)

        self._expect(TokenKind.LBRACE, f"expected `{{` to open table `{name_tok.lexeme}`")
        states: List[TableStateDef] = []
        flat_columns: List[TableColumnDef] = []
        while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
            item_attrs = self._parse_attrs()
            if (
                self._cur().kind == TokenKind.IDENT
                and self._cur().lexeme == "state"
                and self._peek(1).kind != TokenKind.COLON
            ):
                if flat_columns:
                    raise ZcError.single(
                        code="E1005",
                        message=f"table `{name_tok.lexeme}` cannot mix `state` partitions and top-level columns",
                        span=self._cur().span,
                    )
                states.append(self._parse_table_state_def(item_attrs))
                if self._at(TokenKind.COMMA):
                    self._advance()
            else:
                if states:
                    raise ZcError.single(
                        code="E1005",
                        message=f"table `{name_tok.lexeme}` cannot mix `state` partitions and top-level columns",
                        span=self._cur().span,
                    )
                flat_columns.append(self._parse_table_column_def(item_attrs))
                if self._at(TokenKind.COMMA):
                    self._advance()
                elif self._newline_before_cur() or self._at(TokenKind.RBRACE):
                    continue
                else:
                    break

        if not states and not flat_columns:
            raise ZcError.single(
                code="E1005",
                message=f"table `{name_tok.lexeme}` must declare at least one `state` partition or column",
                span=name_tok.span,
            )
        end_tok = self._expect(TokenKind.RBRACE, f"expected `}}` to close table `{name_tok.lexeme}`")
        return TableDef(
            attrs=attrs,
            name=name_tok.lexeme,
            states=tuple(states),
            columns=tuple(flat_columns),
            span=start_span.merge(end_tok.span),
            is_pub=is_pub,
            capacity=capacity,
        )

    def _parse_table_state_def(self, attrs: Tuple[Attr, ...]) -> TableStateDef:
        kw = self._advance()  # contextual `state`
        start_span = attrs[0].span if attrs else kw.span
        name_tok = self._expect_ident_like("expected state partition name after `state`")
        invariants: List[Expr] = []
        while (
            self._cur().kind == TokenKind.IDENT
            and self._cur().lexeme == "invariant"
            and self._peek(1).kind == TokenKind.LPAREN
        ):
            self._advance()  # 'invariant'
            self._advance()  # '('
            self._paren_depth += 1
            try:
                inv_expr = self._parse_expr()
            finally:
                self._paren_depth -= 1
            self._expect(TokenKind.RPAREN, "expected `)` after state `invariant(...)` expression")
            invariants.append(inv_expr)
        self._expect(TokenKind.LBRACE, f"expected `{{` to open state `{name_tok.lexeme}`")
        columns: List[TableColumnDef] = []
        while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
            col_attrs = self._parse_attrs()
            if (
                not col_attrs
                and self._cur().kind == TokenKind.IDENT
                and self._cur().lexeme == "invariant"
                and self._peek(1).kind == TokenKind.LPAREN
            ):
                self._advance()  # 'invariant'
                self._advance()  # '('
                self._paren_depth += 1
                try:
                    inv_expr = self._parse_expr()
                finally:
                    self._paren_depth -= 1
                self._expect(TokenKind.RPAREN, "expected `)` after state `invariant(...)` expression")
                invariants.append(inv_expr)
            else:
                columns.append(self._parse_table_column_def(col_attrs))
            if self._at(TokenKind.COMMA):
                self._advance()
            elif self._newline_before_cur() or self._at(TokenKind.RBRACE):
                continue
            else:
                break
        end_tok = self._expect(
            TokenKind.RBRACE, f"expected `}}` or `,` after column in state `{name_tok.lexeme}`"
        )
        return TableStateDef(
            name=name_tok.lexeme,
            columns=tuple(columns),
            span=start_span.merge(end_tok.span),
            attrs=attrs,
            invariants=tuple(invariants),
        )

    def _parse_table_column_def(self, leading_attrs: Tuple[Attr, ...]) -> TableColumnDef:
        is_pub = False
        start_span: Optional[SourceSpan] = leading_attrs[0].span if leading_attrs else None
        if self._at(TokenKind.KW_PUB):
            pub_tok = self._advance()
            is_pub = True
            if start_span is None:
                start_span = pub_tok.span
        col_name = self._expect_ident_like("expected table column name")
        if start_span is None:
            start_span = col_name.span
        self._expect(TokenKind.COLON, f"expected `:` after table column `{col_name.lexeme}`")
        col_ty = self._parse_type()
        end_span = col_ty.span
        col_attrs: List[Attr] = list(leading_attrs)
        col_invariants: List[Expr] = []
        while True:
            if self._at(TokenKind.AT):
                at_tok = self._advance()
                ann_name = self._expect_ident_like("expected annotation name after `@`")
                ann_args: List[AttrArg] = []
                ann_end = ann_name.span
                if self._at(TokenKind.LPAREN):
                    self._advance()
                    while not self._at(TokenKind.RPAREN) and not self._at(TokenKind.EOF):
                        ann_args.append(self._parse_attr_arg())
                        if self._at(TokenKind.COMMA):
                            self._advance()
                        else:
                            break
                    rp = self._expect(
                        TokenKind.RPAREN, "expected `)` or `,` in `@` column annotation"
                    )
                    ann_end = rp.span
                col_attrs.append(
                    Attr(
                        name=ann_name.lexeme,
                        args=tuple(ann_args),
                        span=at_tok.span.merge(ann_end),
                    )
                )
                end_span = ann_end
            elif (
                not self._newline_before_cur()
                and self._cur().kind == TokenKind.IDENT
                and self._cur().lexeme == "invariant"
                and self._peek(1).kind == TokenKind.LPAREN
            ):
                self._advance()  # 'invariant'
                self._advance()  # '('
                self._paren_depth += 1
                try:
                    inv_expr = self._parse_expr()
                finally:
                    self._paren_depth -= 1
                rp = self._expect(
                    TokenKind.RPAREN, "expected `)` after column `invariant(...)` expression"
                )
                col_invariants.append(inv_expr)
                end_span = rp.span
            else:
                break
        return TableColumnDef(
            name=col_name.lexeme,
            type_expr=col_ty,
            span=start_span.merge(end_span),
            is_pub=is_pub,
            attrs=tuple(col_attrs),
            invariants=tuple(col_invariants),
        )

    def _parse_table_ref(self, context: str) -> TableRef:
        tbl_tok = self._expect_ident_like(f"expected table name in {context}")
        state_name: Optional[str] = None
        end_span = tbl_tok.span
        if self._at(TokenKind.DOT):
            self._advance()
            st_tok = self._expect_ident_like(
                f"expected state name after `{tbl_tok.lexeme}.` in {context}"
            )
            state_name = st_tok.lexeme
            end_span = st_tok.span
        return TableRef(
            table=tbl_tok.lexeme,
            state=state_name,
            span=tbl_tok.span.merge(end_span),
        )

    def _parse_incremental_view_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> IncrementalViewDef:
        inc_kw = self._advance()  # contextual `incremental`
        self._advance()  # contextual `view`
        start_span = attrs[0].span if attrs else (start_span_override or inc_kw.span)
        name_tok = self._expect_ident_like("expected view name after `incremental view`")
        if self._at(TokenKind.COLON_EQ):
            self._advance()
        else:
            raise ZcError.single(
                code="E1005",
                message=f"expected `:=` after `incremental view {name_tok.lexeme}`, found `{self._cur().lexeme or self._cur().kind.value}`",
                span=self._cur().span,
            )

        source_alias: Optional[str] = None
        join_source: Optional[TableRef] = None
        join_alias: Optional[str] = None
        on_expr: Optional[Expr] = None
        fixpoint_op: Optional[str] = None
        via_source: Optional[TableRef] = None

        head = self._cur()
        if head.kind == TokenKind.IDENT and head.lexeme == "from":
            self._advance()  # contextual `from`
            if self._is_ident_like(self._cur()) and self._peek(1).kind == TokenKind.KW_IN:
                source_alias = self._advance().lexeme
                self._advance()  # `in`
            source = self._parse_table_ref("`incremental view` `from` clause")
            query_kind = "from"
            end_span = source.span
        elif head.kind == TokenKind.IDENT and head.lexeme == "join":
            self._advance()  # contextual `join`
            la_tok = self._expect_ident_like(
                "expected left row alias after `join` (e.g. `join a in Units.Alive, b in Towers.Alive`)"
            )
            self._expect(TokenKind.KW_IN, f"expected `in` after join alias `{la_tok.lexeme}`")
            source = self._parse_table_ref("left relation of `join`")
            self._expect(TokenKind.COMMA, "expected `,` between left and right `join` relations")
            ra_tok = self._expect_ident_like("expected right row alias after `,` in `join`")
            self._expect(TokenKind.KW_IN, f"expected `in` after join alias `{ra_tok.lexeme}`")
            join_source = self._parse_table_ref("right relation of `join`")
            if not (self._cur().kind == TokenKind.IDENT and self._cur().lexeme == "on"):
                raise ZcError.single(
                    code="E1005",
                    message=f"expected `on <expr>` join predicate after `join`, found `{self._cur().lexeme or self._cur().kind.value}`",
                    span=self._cur().span,
                )
            self._advance()  # contextual `on`
            on_expr = self._parse_expr_with_struct_lit(False)
            source_alias = la_tok.lexeme
            join_alias = ra_tok.lexeme
            query_kind = "join"
            end_span = on_expr.span
        elif head.kind == TokenKind.IDENT and head.lexeme == "fixpoint":
            self._advance()  # contextual `fixpoint`
            fixpoint_op = "reach"
            if self._cur().kind == TokenKind.IDENT and self._cur().lexeme == "reach":
                self._advance()
            if not (self._cur().kind == TokenKind.IDENT and self._cur().lexeme == "from"):
                raise ZcError.single(
                    code="E1005",
                    message=f"expected `from <SeedTable>` in `fixpoint reach` view, found `{self._cur().lexeme or self._cur().kind.value}`",
                    span=self._cur().span,
                )
            self._advance()  # contextual `from`
            source = self._parse_table_ref("`fixpoint` `from` seed relation")
            if not (self._cur().kind == TokenKind.IDENT and self._cur().lexeme == "via"):
                raise ZcError.single(
                    code="E1005",
                    message=f"expected `via <EdgeTable>` in `fixpoint reach` view, found `{self._cur().lexeme or self._cur().kind.value}`",
                    span=self._cur().span,
                )
            self._advance()  # contextual `via`
            via_source = self._parse_table_ref("`fixpoint` `via` edge relation")
            query_kind = "fixpoint"
            end_span = via_source.span
        else:
            raise ZcError.single(
                code="E1005",
                message=f"expected `from`, `join`, or `fixpoint` in `incremental view {name_tok.lexeme}`, found `{head.lexeme or head.kind.value}`",
                span=head.span,
            )

        where_expr: Optional[Expr] = None
        group_by_expr: Optional[Expr] = None
        select_expr: Optional[Expr] = None
        agg_op: Optional[str] = None
        agg_expr: Optional[Expr] = None

        while not self._at(TokenKind.EOF):
            ct = self._cur()
            if ct.kind == TokenKind.IDENT and ct.lexeme == "where":
                if where_expr is not None:
                    raise ZcError.single(
                        code="E1005",
                        message="duplicate `where` clause in `incremental view`",
                        span=ct.span,
                    )
                self._advance()
                where_expr = self._parse_expr_with_struct_lit(False)
                end_span = where_expr.span
            elif ct.kind == TokenKind.IDENT and ct.lexeme == "group_by":
                if group_by_expr is not None:
                    raise ZcError.single(
                        code="E1005",
                        message="duplicate `group_by` clause in `incremental view`",
                        span=ct.span,
                    )
                self._advance()
                group_by_expr = self._parse_expr_with_struct_lit(False)
                end_span = group_by_expr.span
            elif ct.kind == TokenKind.IDENT and ct.lexeme in ("select", "map"):
                if select_expr is not None:
                    raise ZcError.single(
                        code="E1005",
                        message=f"duplicate `{ct.lexeme}` clause in `incremental view`",
                        span=ct.span,
                    )
                self._advance()
                select_expr = self._parse_expr_with_struct_lit(False)
                end_span = select_expr.span
            elif (
                ct.kind == TokenKind.IDENT
                and ct.lexeme in ("sum", "count", "min", "max")
                and self._peek(1).kind == TokenKind.LPAREN
            ):
                if agg_op is not None:
                    raise ZcError.single(
                        code="E1005",
                        message="duplicate aggregate operator in `incremental view`",
                        span=ct.span,
                    )
                agg_op = self._advance().lexeme
                self._advance()  # '('
                self._paren_depth += 1
                try:
                    if agg_op == "count" and self._at(TokenKind.RPAREN):
                        agg_expr = None
                    else:
                        agg_expr = self._parse_expr_with_struct_lit(True)
                finally:
                    self._paren_depth -= 1
                rp = self._expect(
                    TokenKind.RPAREN, f"expected `)` after `{agg_op}(...)` aggregate"
                )
                end_span = rp.span
            else:
                break

        if self._at(TokenKind.SEMI):
            end_span = self._advance().span

        return IncrementalViewDef(
            attrs=attrs,
            name=name_tok.lexeme,
            query_kind=query_kind,
            source=source,
            span=start_span.merge(end_span),
            is_pub=is_pub,
            source_alias=source_alias,
            join_source=join_source,
            join_alias=join_alias,
            on_expr=on_expr,
            fixpoint_op=fixpoint_op,
            via_source=via_source,
            where_expr=where_expr,
            group_by_expr=group_by_expr,
            select_expr=select_expr,
            agg_op=agg_op,
            agg_expr=agg_expr,
        )

    def _parse_column_ref(self) -> ColumnRef:
        t_tok = self._expect_ident_like("expected table name in `phase` column footprint")
        if not self._at(TokenKind.DOT):
            return ColumnRef(table=t_tok.lexeme, state=None, column=None, span=t_tok.span)
        self._advance()  # '.'
        if self._at(TokenKind.STAR):
            star = self._advance()
            return ColumnRef(
                table=t_tok.lexeme,
                state=None,
                column="*",
                span=t_tok.span.merge(star.span),
            )
        second_tok = self._expect_ident_like(
            f"expected state or column name after `{t_tok.lexeme}.`"
        )
        if not self._at(TokenKind.DOT):
            return ColumnRef(
                table=t_tok.lexeme,
                state=None,
                column=second_tok.lexeme,
                span=t_tok.span.merge(second_tok.span),
            )
        self._advance()  # '.'
        if self._at(TokenKind.STAR):
            star = self._advance()
            return ColumnRef(
                table=t_tok.lexeme,
                state=second_tok.lexeme,
                column="*",
                span=t_tok.span.merge(star.span),
            )
        col_tok = self._expect_ident_like(
            f"expected column name after `{t_tok.lexeme}.{second_tok.lexeme}.`"
        )
        return ColumnRef(
            table=t_tok.lexeme,
            state=second_tok.lexeme,
            column=col_tok.lexeme,
            span=t_tok.span.merge(col_tok.span),
        )

    def _parse_phase_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> PhaseDef:
        kw = self._advance()  # contextual `phase`
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        name_tok = self._expect_ident_like("expected phase name after `phase`")
        params: Tuple[Param, ...] = ()
        if self._at(TokenKind.LPAREN):
            self._advance()
            params = self._parse_param_list()
            self._expect(
                TokenKind.RPAREN, f"expected `)` after `phase {name_tok.lexeme}` parameters"
            )

        reads: List[ColumnRef] = []
        writes: List[ColumnRef] = []
        transitions: List[PhaseTransition] = []
        exec_space = "auto"
        seen_on = False

        while not self._at(TokenKind.LBRACE) and not self._at(TokenKind.EOF):
            ct = self._cur()
            if (
                ct.kind == TokenKind.IDENT
                and ct.lexeme in ("reads", "writes")
                and self._peek(1).kind == TokenKind.LPAREN
            ):
                clause_kind = self._advance().lexeme
                self._advance()  # '('
                target_list = reads if clause_kind == "reads" else writes
                while not self._at(TokenKind.RPAREN) and not self._at(TokenKind.EOF):
                    target_list.append(self._parse_column_ref())
                    if self._at(TokenKind.COMMA):
                        self._advance()
                    else:
                        break
                self._expect(
                    TokenKind.RPAREN,
                    f"expected `)` or `,` inside `phase` `{clause_kind}(...)` clause",
                )
            elif (
                ct.kind == TokenKind.IDENT
                and ct.lexeme == "transitions"
                and self._peek(1).kind == TokenKind.LPAREN
            ):
                self._advance()  # 'transitions'
                self._advance()  # '('
                while not self._at(TokenKind.RPAREN) and not self._at(TokenKind.EOF):
                    tbl_tok = self._expect_ident_like(
                        "expected table name in `transitions(...)` (e.g. `Entities: Alive -> Dead`)"
                    )
                    self._expect(
                        TokenKind.COLON,
                        f"expected `:` after table `{tbl_tok.lexeme}` in `transitions(...)`",
                    )
                    from_tok = self._expect_ident_like(
                        "expected source state name after `:` in `transitions(...)`"
                    )
                    self._expect(
                        TokenKind.ARROW,
                        f"expected `->` after source state `{from_tok.lexeme}` in `transitions(...)`",
                    )
                    to_tok = self._expect_ident_like(
                        "expected target state name after `->` in `transitions(...)`"
                    )
                    transitions.append(
                        PhaseTransition(
                            table=tbl_tok.lexeme,
                            from_state=from_tok.lexeme,
                            to_state=to_tok.lexeme,
                            span=tbl_tok.span.merge(to_tok.span),
                        )
                    )
                    if self._at(TokenKind.COMMA):
                        self._advance()
                    else:
                        break
                self._expect(
                    TokenKind.RPAREN, "expected `)` or `,` inside `phase` `transitions(...)` clause"
                )
            elif ct.kind == TokenKind.IDENT and ct.lexeme == "on":
                if seen_on:
                    raise ZcError.single(
                        code="E1005",
                        message=f"duplicate `on <exec_space>` clause on `phase {name_tok.lexeme}`",
                        span=ct.span,
                    )
                seen_on = True
                self._advance()  # contextual `on`
                sp_tok = self._expect_ident_like(
                    "expected execution space (`cpu`, `numa`, `steal`, `gpu`, `gpus`, `all`, or `auto`) after `on`"
                )
                if sp_tok.lexeme not in ("cpu", "numa", "steal", "gpu", "gpus", "all", "auto"):
                    raise ZcError.single(
                        code="E1005",
                        message=(
                            f"unknown `phase` execution space `{sp_tok.lexeme}` "
                            "(expected `cpu`, `numa`, `steal`, `gpu`, `gpus`, `all`, or `auto`)"
                        ),
                        span=sp_tok.span,
                    )
                exec_space = sp_tok.lexeme
            else:
                raise ZcError.single(
                    code="E1005",
                    message=(
                        f"expected `reads(...)`, `writes(...)`, `transitions(...)`, `on <space>`, or `{{` "
                        f"in `phase {name_tok.lexeme}`, found `{ct.lexeme or ct.kind.value}`"
                    ),
                    span=ct.span,
                )

        body = self._parse_block()
        return PhaseDef(
            attrs=attrs,
            name=name_tok.lexeme,
            params=params,
            reads=tuple(reads),
            writes=tuple(writes),
            transitions=tuple(transitions),
            body=body,
            span=start_span.merge(body.span),
            is_pub=is_pub,
            exec_space=exec_space,
        )

    def _parse_flags_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> FlagsDef:
        kw = self._expect(TokenKind.KW_FLAGS)
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        if self._at(TokenKind.KW_ENUM):
            raise ZcError.single(
                code="E1005",
                message="unexpected `enum` after `flags`; ZC uses `flags Name[: uN] { ... }` directly",
                span=self._cur().span,
                hint="remove `enum` and write `flags Name[: uN] { ... }`",
            )
        name_tok = self._expect_ident_like("expected flags type name after `flags`")
        underlying_type: Optional[TypeExpr] = None
        if self._at(TokenKind.COLON):
            self._advance()
            underlying_type = self._parse_type()
        self._expect(TokenKind.LBRACE, f"expected `{{` to open flags `{name_tok.lexeme}`")
        members: List[FlagMember] = []
        while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
            m_name = self._expect_ident_like("expected flag member name")
            m_val: Optional[Expr] = None
            m_end = m_name.span
            if self._at(TokenKind.EQ):
                self._advance()
                m_val = self._parse_expr_with_struct_lit(False)
                m_end = m_val.span
            members.append(
                FlagMember(
                    name=m_name.lexeme,
                    value=m_val,
                    span=m_name.span.merge(m_end),
                )
            )
            if self._at(TokenKind.COMMA):
                self._advance()
            elif self._newline_before_cur():
                continue
            else:
                break
        if not members:
            raise ZcError.single(
                code="E1005",
                message=f"flags `{name_tok.lexeme}` must declare at least one member",
                span=name_tok.span,
            )
        end_tok = self._expect(TokenKind.RBRACE, "expected `}` or `,` after flag member")
        return FlagsDef(
            attrs=attrs,
            name=name_tok.lexeme,
            underlying_type=underlying_type,
            members=tuple(members),
            span=start_span.merge(end_tok.span),
            is_pub=is_pub,
        )

    def _parse_enum_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> EnumDef:
        kw = self._expect(TokenKind.KW_ENUM)
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        name_tok = self._expect_ident_like("expected enum name")
        underlying_type: Optional[TypeExpr] = None
        if self._at(TokenKind.COLON):
            self._advance()
            underlying_type = self._parse_type()
        self._expect(TokenKind.LBRACE)
        variants: List[Variant] = []
        while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
            v_name = self._expect_ident_like("expected enum variant name")
            payload: List[TypeExpr] = []
            discriminant: Optional[Expr] = None
            v_end = v_name.span
            if self._at(TokenKind.LPAREN):
                self._advance()
                while not self._at(TokenKind.RPAREN):
                    payload.append(self._parse_type())
                    if self._at(TokenKind.COMMA):
                        self._advance()
                    else:
                        break
                rp = self._expect(TokenKind.RPAREN, "expected `)` or `,` in variant payload")
                v_end = rp.span
                if self._at(TokenKind.EQ):
                    raise ZcError.single(
                        code="E1005",
                        message=f"enum variant `{v_name.lexeme}` with payload cannot have an explicit discriminant `= ...`",
                        span=self._cur().span,
                    )
            elif self._at(TokenKind.EQ):
                self._advance()
                discriminant = self._parse_expr_with_struct_lit(False)
                v_end = discriminant.span
            variants.append(
                Variant(
                    name=v_name.lexeme,
                    payload_types=tuple(payload),
                    span=v_name.span.merge(v_end),
                    discriminant=discriminant,
                )
            )
            if self._at(TokenKind.COMMA):
                self._advance()
            elif self._newline_before_cur():
                continue
            else:
                break
        if not variants:
            raise ZcError.single(
                code="E1005",
                message=f"enum `{name_tok.lexeme}` must declare at least one variant",
                span=name_tok.span,
            )
        end_tok = self._expect(TokenKind.RBRACE, "expected `}` or `,` after enum variant")
        return EnumDef(
            attrs=attrs,
            name=name_tok.lexeme,
            variants=tuple(variants),
            span=start_span.merge(end_tok.span),
            is_pub=is_pub,
            underlying_type=underlying_type,
        )

    def _parse_struct_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        layout: str = "auto",
        is_linear: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> StructDef:
        kw = self._expect(TokenKind.KW_STRUCT)
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        name_tok = self._expect_ident_like("expected struct name")
        generic_params = self._parse_generic_params()
        self._expect(TokenKind.LBRACE)
        fields: List[Field] = []
        while not self._at(TokenKind.RBRACE):
            f_pub = False
            f_start_span: Optional[SourceSpan] = None
            if self._at(TokenKind.KW_PUB):
                f_pub = True
                f_start_span = self._advance().span
            f_name = self._expect_ident_like("expected struct field name")
            if f_start_span is None:
                f_start_span = f_name.span
            self._expect(TokenKind.COLON)
            f_type, f_is_const = self._parse_type_ex()
            fields.append(
                Field(
                    name=f_name.lexeme,
                    type_expr=f_type,
                    span=f_start_span.merge(f_type.span),
                    is_pub=f_pub,
                    is_const=f_is_const,
                )
            )
            if self._at(TokenKind.COMMA):
                self._advance()
            elif self._newline_before_cur():
                continue
            else:
                break
        if not fields:
            raise ZcError.single(
                code="E1005",
                message=f"struct `{name_tok.lexeme}` must declare at least one field",
                span=name_tok.span,
            )
        end_tok = self._expect(TokenKind.RBRACE, "expected `}` or `,` after struct field")
        return StructDef(
            attrs=attrs,
            name=name_tok.lexeme,
            fields=tuple(fields),
            span=start_span.merge(end_tok.span),
            is_pub=is_pub,
            layout=layout,
            generic_params=generic_params,
            is_linear=is_linear,
        )

    def _parse_contract_decl(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> ContractDecl:
        kw = self._expect(TokenKind.KW_CONTRACT)
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        name_tok = self._expect_ident_like("expected contract name after `contract`")
        type_params = self._parse_generic_params()
        if not type_params:
            raise ZcError.single(
                code="E1005",
                message=f"contract `{name_tok.lexeme}` requires at least one type parameter (e.g. `contract {name_tok.lexeme}[T] {{ ... }}`)",
                span=name_tok.span,
            )
        self._expect(TokenKind.LBRACE, f"expected `{{` to open contract `{name_tok.lexeme}`")
        methods: List[ContractMethod] = []
        while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
            fn_kw = self._expect(
                TokenKind.KW_FN,
                f"expected `fn` signature inside contract `{name_tok.lexeme}`",
            )
            fn_name = self._expect_ident_like("expected function name in contract signature")
            self._expect(TokenKind.LPAREN)
            params = self._parse_param_list()
            self._expect(TokenKind.RPAREN)
            ret_type: Optional[TypeExpr] = None
            if self._at(TokenKind.ARROW):
                self._advance()
                ret_type = self._parse_type()
            end_span = self._consume_stmt_term("contract function signature")
            methods.append(
                ContractMethod(
                    name=fn_name.lexeme,
                    params=params,
                    return_type=ret_type,
                    span=fn_kw.span.merge(end_span),
                )
            )
        end_tok = self._expect(
            TokenKind.RBRACE, f"expected `}}` to close contract `{name_tok.lexeme}`"
        )
        return ContractDecl(
            attrs=attrs,
            name=name_tok.lexeme,
            type_params=type_params,
            methods=tuple(methods),
            span=start_span.merge(end_tok.span),
            is_pub=is_pub,
        )

    def _parse_extern_block(self, attrs: Tuple[Attr, ...]) -> ExternBlock:
        kw = self._expect(TokenKind.KW_EXTERN)
        start_span = attrs[0].span if attrs else kw.span
        abi_tok = self._expect(TokenKind.STR_LIT, 'expected ABI string `"C"` after `extern`')
        if abi_tok.str_value != "C":
            raise ZcError.single(
                code="E1008",
                message=f'unsupported extern ABI `{abi_tok.str_value}`; only `"C"` is supported',
                span=abi_tok.span,
            )
        self._expect(TokenKind.LBRACE)
        fns: List[ExternFn] = []
        while not self._at(TokenKind.RBRACE):
            fn_kw = self._expect(TokenKind.KW_FN, "expected `fn` inside `extern \"C\"` block")
            fn_name = self._expect_ident_like("expected extern function name")
            self._expect(TokenKind.LPAREN)
            params = self._parse_param_list()
            self._expect(TokenKind.RPAREN)
            ret_type: Optional[TypeExpr] = None
            if self._at(TokenKind.ARROW):
                self._advance()
                ret_type = self._parse_type()
            end_span = self._consume_stmt_term("extern function prototype")
            fns.append(
                ExternFn(
                    name=fn_name.lexeme,
                    params=params,
                    return_type=ret_type,
                    span=fn_kw.span.merge(end_span),
                )
            )
        end_tok = self._expect(TokenKind.RBRACE)
        return ExternBlock(
            attrs=attrs,
            abi="C",
            fns=tuple(fns),
            span=start_span.merge(end_tok.span),
        )

    def _parse_generic_params(self) -> Tuple[GenericParam, ...]:
        use_brackets = False
        if self._at(TokenKind.LT):
            self._advance()
        elif self._at(TokenKind.LBRACKET):
            use_brackets = True
            self._advance()
        else:
            return ()
        params: List[GenericParam] = []
        while (not self._at(TokenKind.RBRACKET)) if use_brackets else (not self._at(TokenKind.GT) and not self._at(TokenKind.SHR)):
            if self._at(TokenKind.KW_CONST):
                ckw = self._advance()
                ntok = self._expect_ident_like("expected const generic parameter name after `const`")
                self._expect(TokenKind.COLON, "expected `:` after const generic parameter name")
                ty_tok = self._cur()
                if ty_tok.kind in _PRIM_TYPE_TOKENS or (
                    ty_tok.kind == TokenKind.IDENT and _is_prim_type_ident_name(ty_tok.lexeme)
                ):
                    self._advance()
                    const_ty_name = ty_tok.lexeme
                else:
                    raise ZcError.single(
                        code="E1005",
                        message=f"expected integer type (e.g. `usize`) for const generic `{ntok.lexeme}`, found `{ty_tok.lexeme or ty_tok.kind.value}`",
                        span=ty_tok.span,
                    )
                params.append(
                    GenericParam(
                        name=ntok.lexeme,
                        is_const=True,
                        const_type=const_ty_name,
                        span=ckw.span.merge(ty_tok.span),
                    )
                )
            else:
                ntok = self._expect_ident_like("expected generic type parameter name")
                bounds: List[str] = []
                end_span = ntok.span
                if self._at(TokenKind.COLON):
                    self._advance()
                    b_tok = self._expect_ident_like(
                        f"expected contract name after `:` in bound for type parameter `{ntok.lexeme}`"
                    )
                    bounds.append(b_tok.lexeme)
                    end_span = b_tok.span
                    while self._at(TokenKind.PLUS):
                        self._advance()
                        b_tok = self._expect_ident_like(
                            f"expected contract name after `+` in bound for type parameter `{ntok.lexeme}`"
                        )
                        bounds.append(b_tok.lexeme)
                        end_span = b_tok.span
                params.append(
                    GenericParam(
                        name=ntok.lexeme,
                        is_const=False,
                        const_type=None,
                        span=ntok.span.merge(end_span),
                        bounds=tuple(bounds),
                    )
                )
            if self._at(TokenKind.COMMA):
                self._advance()
            else:
                break
        if use_brackets:
            self._expect(TokenKind.RBRACKET, "expected `]` to close generic parameter list")
        else:
            self._expect_gt()
        if not params:
            raise ZcError.single(
                code="E1005",
                message="empty generic parameter list is not allowed",
                span=self._cur().span,
            )
        return tuple(params)

    def _parse_impl_block(self, attrs: Tuple[Attr, ...]) -> ImplBlock:
        kw = self._expect(TokenKind.KW_IMPL)
        start_span = attrs[0].span if attrs else kw.span
        generic_params = self._parse_generic_params()
        target_tok = self._expect(TokenKind.IDENT, "expected struct/type name after `impl`")
        target_type_args: Tuple[Union[TypeExpr, int], ...] = ()
        if self._at(TokenKind.LBRACKET):
            lb = self._advance()
            targs_list: List[Union[TypeExpr, int]] = []
            while not self._at(TokenKind.RBRACKET) and not self._at(TokenKind.EOF):
                if self._at(TokenKind.INT_LIT):
                    itok = self._advance()
                    if (
                        itok.int_suffix is not None
                        or itok.int_value is None
                        or itok.int_value <= 0
                    ):
                        raise ZcError.single(
                            code="E1005",
                            message="const generic argument in `impl` target must be a positive unsuffixed integer literal",
                            span=itok.span,
                        )
                    targs_list.append(itok.int_value)
                else:
                    targs_list.append(self._parse_type())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            rb = self._expect(TokenKind.RBRACKET, "expected `]` to close `impl` target type arguments")
            if not targs_list:
                raise ZcError.single(
                    code="E1005",
                    message="empty type argument list in `impl` target is not allowed",
                    span=lb.span.merge(rb.span),
                )
            target_type_args = tuple(targs_list)
        elif self._at(TokenKind.LT):
            ang = self._try_parse_angle_type_args()
            if ang is not None:
                target_type_args = ang[0]
        self._expect(TokenKind.LBRACE, "expected `{` to open `impl` block")
        methods: List[FnDef] = []
        while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
            m_attrs = self._parse_attrs()
            is_pub = False
            m_start_override: Optional[SourceSpan] = None
            if self._at(TokenKind.KW_PUB):
                pub_tok = self._advance()
                is_pub = True
                m_start_override = pub_tok.span
            if not self._at(TokenKind.KW_FN):
                raise ZcError.single(
                    code="E1005",
                    message=f"expected `fn` inside `impl {target_tok.lexeme}` block, found `{self._cur().lexeme or self._cur().kind.value}`",
                    span=self._cur().span,
                )
            methods.append(
                self._parse_fn_def(
                    m_attrs,
                    is_pub=is_pub,
                    extern_abi=None,
                    start_span_override=m_start_override,
                    impl_target=target_tok.lexeme,
                    impl_target_type_args=target_type_args,
                )
            )
        end_tok = self._expect(TokenKind.RBRACE, "expected `}` to close `impl` block")
        return ImplBlock(
            attrs=attrs,
            generic_params=generic_params,
            target_name=target_tok.lexeme,
            methods=tuple(methods),
            span=start_span.merge(end_tok.span),
            target_type_args=target_type_args,
        )

    def _parse_fn_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        extern_abi: Optional[str] = None,
        start_span_override: Optional[SourceSpan] = None,
        impl_target: Optional[str] = None,
        impl_target_type_args: Tuple[Union[TypeExpr, int], ...] = (),
        is_comptime: bool = False,
    ) -> FnDef:
        kw = self._expect(TokenKind.KW_FN)
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        name_tok = self._expect_ident_like("expected function name")
        generic_params = self._parse_generic_params()
        if generic_params and extern_abi is not None:
            raise ZcError.single(
                code="E1005",
                message="`extern \"C\"` functions cannot have generic parameters",
                span=generic_params[0].span,
            )
        self._expect(TokenKind.LPAREN)
        params = self._parse_param_list(
            impl_target=impl_target,
            impl_target_type_args=impl_target_type_args,
        )
        self._expect(TokenKind.RPAREN)
        ret_type: Optional[TypeExpr] = None
        if self._at(TokenKind.ARROW):
            self._advance()
            ret_type = self._parse_type()
        requires_list: List[Expr] = []
        ensures_list: List[Expr] = []
        while (
            self._cur().kind == TokenKind.IDENT
            and self._cur().lexeme in ("requires", "ensures")
            and self._peek(1).kind == TokenKind.LPAREN
        ):
            clause_tok = self._advance()
            self._advance()  # '('
            clause_expr = self._parse_expr()
            self._expect(TokenKind.RPAREN, f"expected `)` after `{clause_tok.lexeme}(...)` contract expression")
            if clause_tok.lexeme == "requires":
                requires_list.append(clause_expr)
            else:
                ensures_list.append(clause_expr)
        if self._at(TokenKind.FAT_ARROW):
            arrow_tok = self._advance()
            expr_body = self._parse_expr()
            body = Block(stmts=(), tail_expr=expr_body, span=arrow_tok.span.merge(expr_body.span))
        else:
            body = self._parse_block()
        return FnDef(
            attrs=attrs,
            name=name_tok.lexeme,
            params=params,
            return_type=ret_type,
            body=body,
            span=start_span.merge(body.span),
            is_pub=is_pub,
            extern_abi=extern_abi,
            generic_params=generic_params,
            impl_target=impl_target,
            is_comptime=is_comptime,
            requires=tuple(requires_list),
            ensures=tuple(ensures_list),
        )

    def _parse_param_list(
        self,
        *,
        impl_target: Optional[str] = None,
        impl_target_type_args: Tuple[Union[TypeExpr, int], ...] = (),
    ) -> Tuple[Param, ...]:
        params: List[Param] = []
        idx = 0
        while not self._at(TokenKind.RPAREN):
            params.append(
                self._parse_param(
                    impl_target=impl_target,
                    impl_target_type_args=impl_target_type_args,
                    is_first=(idx == 0),
                )
            )
            idx += 1
            if self._at(TokenKind.COMMA):
                self._advance()
            else:
                break
        return tuple(params)

    def _parse_param(
        self,
        *,
        impl_target: Optional[str] = None,
        impl_target_type_args: Tuple[Union[TypeExpr, int], ...] = (),
        is_first: bool = False,
    ) -> Param:
        start_span: Optional[SourceSpan] = None
        mult: Optional[str] = None
        if self._cur().kind in _MULT_TOKENS:
            mtok = self._advance()
            mult = _MULT_TOKENS[mtok.kind]
            start_span = mtok.span
        is_mut = False
        is_const_param = False
        if self._at(TokenKind.KW_MUT):
            mut_tok = self._advance()
            is_mut = True
            if start_span is None:
                start_span = mut_tok.span
        elif self._at(TokenKind.KW_CONST):
            const_tok = self._advance()
            is_const_param = True
            if start_span is None:
                start_span = const_tok.span
        if (
            not is_mut
            and not is_const_param
            and self._at(TokenKind.AMP)
            and self._peek(1).kind == TokenKind.IDENT
            and self._peek(1).lexeme == "self"
            and self._peek(2).kind != TokenKind.COLON
        ):
            amp_tok = self._advance()
            self_tok = self._advance()
            if start_span is None:
                start_span = amp_tok.span
            if impl_target is None:
                raise ZcError.single(
                    code="E1005",
                    message="`&self` parameter is only allowed inside an `impl` block",
                    span=amp_tok.span.merge(self_tok.span),
                )
            if not is_first:
                raise ZcError.single(
                    code="E1005",
                    message="`&self` must be the first parameter of a method",
                    span=amp_tok.span.merge(self_tok.span),
                )
            self_ty = NamedType(
                name=impl_target,
                span=self_tok.span,
                type_args=impl_target_type_args,
            )
            return Param(
                mult=mult,
                is_mut=True,
                name="self",
                type_expr=self_ty,
                span=start_span.merge(self_tok.span),
                is_self=True,
                by_ref=True,
            )
        name_tok = self._expect_ident_like("expected parameter name")
        if start_span is None:
            start_span = name_tok.span
        if name_tok.lexeme == "self" and not self._at(TokenKind.COLON):
            if impl_target is None:
                raise ZcError.single(
                    code="E1005",
                    message="`self` parameter is only allowed inside an `impl` block",
                    span=name_tok.span,
                )
            if not is_first:
                raise ZcError.single(
                    code="E1005",
                    message="`self` must be the first parameter of a method",
                    span=name_tok.span,
                )
            self_ty = NamedType(
                name=impl_target,
                span=name_tok.span,
                type_args=impl_target_type_args,
            )
            return Param(
                mult=mult,
                is_mut=is_mut,
                name="self",
                type_expr=self_ty,
                span=start_span.merge(name_tok.span),
                is_self=True,
                by_ref=is_mut,
                is_const_type=is_const_param,
            )
        self._expect(TokenKind.COLON)
        ty, val_is_const = self._parse_type_ex()
        if (val_is_const or is_const_param) and is_mut:
            raise ZcError.single(
                code="E1005",
                message="cannot combine `mut` with `const` parameter",
                span=start_span.merge(ty.span),
            )
        if is_const_param and isinstance(ty, SliceType) and ty.is_mut:
            ty = SliceType(elem=ty.elem, is_mut=False, span=ty.span)
        elif is_const_param and isinstance(ty, FixedArrayType) and not ty.is_const:
            ty = FixedArrayType(elem=ty.elem, size=ty.size, span=ty.span, is_const=True)
        elif is_const_param and isinstance(ty, VarArrayType) and not ty.is_const:
            ty = VarArrayType(elem=ty.elem, cap=ty.cap, span=ty.span, is_const=True)
        return Param(
            mult=mult,
            is_mut=is_mut,
            name=name_tok.lexeme,
            type_expr=ty,
            span=start_span.merge(ty.span),
            is_const_type=bool(val_is_const or is_const_param),
        )

    # ------------------------------------------------------------------
    # Types
    # ------------------------------------------------------------------

    def _parse_type_dim(self, context: str) -> Union[int, str]:
        sz_tok = self._cur()
        if sz_tok.kind == TokenKind.INT_LIT:
            self._advance()
            if sz_tok.int_suffix is not None or sz_tok.int_value is None or sz_tok.int_value <= 0:
                raise ZcError.single(
                    code="E1005",
                    message=f"size `N` in `{context}` must be a positive unsuffixed integer literal",
                    span=sz_tok.span,
                )
            return sz_tok.int_value
        if self._is_ident_like(sz_tok):
            self._advance()
            return sz_tok.lexeme
        raise ZcError.single(
            code="E1005",
            message=f"expected positive integer or const identifier in `{context}`",
            span=sz_tok.span,
        )

    def _parse_type(self) -> TypeExpr:
        ty, _ = self._parse_type_ex()
        return ty

    def _parse_type_ex(self) -> Tuple[TypeExpr, bool]:
        left, left_const = self._parse_prefix_type_ex()
        if self._at(TokenKind.BANG):
            self._advance()
            err_ty = self._parse_prefix_type()
            return (
                ResultType(
                    ok_type=left,
                    err_type=err_ty,
                    span=left.span.merge(err_ty.span),
                ),
                False,
            )
        return left, left_const

    def _parse_prefix_type(self) -> TypeExpr:
        ty, _ = self._parse_prefix_type_ex()
        return ty

    def _parse_prefix_type_ex(self) -> Tuple[TypeExpr, bool]:
        self._enter_recursion()
        try:
            tok = self._cur()
            if tok.kind == TokenKind.QUESTION:
                self._advance()
                elem = self._parse_prefix_type()
                return OptionType(elem=elem, span=tok.span.merge(elem.span)), False

            if tok.kind == TokenKind.KW_PIPE:
                self._advance()
                elem = self._parse_atom_type()
                cap: Optional[Union[int, str]] = None
                end_span = elem.span
                if self._at(TokenKind.LBRACKET):
                    self._advance()
                    cap = self._parse_type_dim("pipe T[N]")
                    rb = self._expect(TokenKind.RBRACKET, "expected `]` after `pipe T[N]` capacity")
                    end_span = rb.span
                return ChanType(elem=elem, cap=cap, span=tok.span.merge(end_span)), False

            if tok.kind == TokenKind.STAR:
                self._advance()
                elem = self._parse_prefix_type()
                return PtrType(elem=elem, is_const=False, span=tok.span.merge(elem.span)), False

            if tok.kind == TokenKind.AMP_AMP:
                raise ZcError.single(
                    code="E1005",
                    message="nested reference type `&&T` is not allowed; references `&T` are single-level non-null parameter refs",
                    span=tok.span,
                    hint="use a single-level reference `&T` instead of `&&T`",
                )

            if tok.kind == TokenKind.AMP:
                self._advance()
                if self._at(TokenKind.AMP) or self._at(TokenKind.AMP_AMP):
                    raise ZcError.single(
                        code="E1005",
                        message="nested reference type `&&T` is not allowed; references `&T` are single-level non-null parameter refs",
                        span=tok.span.merge(self._cur().span),
                        hint="use a single-level reference `&T` instead of `&&T`",
                    )
                elem, elem_is_const = self._parse_prefix_type_ex()
                if isinstance(elem, RefType):
                    raise ZcError.single(
                        code="E1005",
                        message="nested reference type `&&T` is not allowed; references `&T` are single-level non-null parameter refs",
                        span=tok.span.merge(elem.span),
                        hint="use a single-level reference `&T` instead of `&&T`",
                    )
                if elem_is_const:
                    raise ZcError.single(
                        code="E1005",
                        message="cannot take mutable reference `&` to `const` type",
                        span=tok.span.merge(elem.span),
                    )
                return RefType(elem=elem, span=tok.span.merge(elem.span)), False

            is_const = False
            const_span: Optional[SourceSpan] = None
            if tok.kind == TokenKind.KW_CONST:
                const_span = self._advance().span
                is_const = True
                if self._at(TokenKind.STAR):
                    self._advance()
                    elem = self._parse_prefix_type()
                    return PtrType(elem=elem, is_const=True, span=const_span.merge(elem.span)), False

            ty = self._parse_atom_type()
            start_span = const_span if const_span is not None else ty.span
            val_is_const = False
            while self._at(TokenKind.LBRACKET):
                if isinstance(ty, NamedType) and not ty.type_args:
                    targs_span = self._try_parse_struct_bracket_type_args()
                    if targs_span is not None:
                        targs, rb_span = targs_span
                        ty = NamedType(
                            name=ty.name,
                            span=ty.span.merge(rb_span),
                            type_args=targs,
                        )
                        continue
                self._advance()
                if self._at(TokenKind.RBRACKET):
                    rb = self._advance()
                    is_last_bracket = not self._at(TokenKind.LBRACKET)
                    slice_const = is_const and is_last_bracket
                    ty = SliceType(elem=ty, is_mut=not slice_const, span=start_span.merge(rb.span))
                    if slice_const:
                        is_const = False
                elif self._at(TokenKind.DOT_DOT):
                    self._advance()
                    va_cap: Optional[Union[int, str]] = None
                    if not self._at(TokenKind.RBRACKET):
                        va_cap = self._parse_type_dim("T[..N]")
                    rb = self._expect(TokenKind.RBRACKET, "expected `]` to close `T[..N]`")
                    is_last_bracket = not self._at(TokenKind.LBRACKET)
                    va_const = is_const and is_last_bracket
                    ty = VarArrayType(
                        elem=ty,
                        cap=va_cap,
                        span=start_span.merge(rb.span),
                        is_const=va_const,
                    )
                    if va_const:
                        is_const = False
                        val_is_const = True
                else:
                    arr_size = self._parse_type_dim("T[N]")
                    rb = self._expect(TokenKind.RBRACKET, "expected `]` to close `T[N]`")
                    is_last_bracket = not self._at(TokenKind.LBRACKET)
                    arr_const = is_const and is_last_bracket
                    ty = FixedArrayType(
                        elem=ty,
                        size=arr_size,
                        span=start_span.merge(rb.span),
                        is_const=arr_const,
                    )
                    if arr_const:
                        is_const = False
                        val_is_const = True
            if is_const:
                if isinstance(ty, FixedArrayType) and not ty.is_const:
                    ty = FixedArrayType(elem=ty.elem, size=ty.size, span=start_span.merge(ty.span), is_const=True)
                elif isinstance(ty, VarArrayType) and not ty.is_const:
                    ty = VarArrayType(elem=ty.elem, cap=ty.cap, span=start_span.merge(ty.span), is_const=True)
                val_is_const = True
            return ty, val_is_const
        finally:
            self._recursion_depth -= 1

    def _parse_atom_type(self) -> TypeExpr:
        tok = self._cur()
        if tok.kind in _PRIM_TYPE_TOKENS:
            self._advance()
            return PrimType(name=_PRIM_TYPE_TOKENS[tok.kind], span=tok.span)

        if tok.kind == TokenKind.KW_CHAN:
            self._advance()
            self._expect(TokenKind.LT)
            elem = self._parse_type()
            gt_span = self._expect_gt()
            return ChanType(elem=elem, span=tok.span.merge(gt_span))

        if tok.kind == TokenKind.KW_OPTION:
            self._advance()
            self._expect(TokenKind.LT)
            elem = self._parse_type()
            gt_span = self._expect_gt()
            return OptionType(elem=elem, span=tok.span.merge(gt_span))

        if tok.kind == TokenKind.KW_RESULT:
            self._advance()
            self._expect(TokenKind.LT)
            ok_ty = self._parse_type()
            self._expect(TokenKind.COMMA, "expected `,` between `Result<T, E>` type parameters")
            err_ty = self._parse_type()
            gt_span = self._expect_gt()
            return ResultType(ok_type=ok_ty, err_type=err_ty, span=tok.span.merge(gt_span))

        if tok.kind == TokenKind.KW_PTR:
            self._advance()
            self._expect(TokenKind.LT)
            elem = self._parse_type()
            gt_span = self._expect_gt()
            return PtrType(elem=elem, span=tok.span.merge(gt_span))

        if tok.kind == TokenKind.KW_FN:
            self._advance()
            self._expect(TokenKind.LPAREN)
            param_types: List[TypeExpr] = []
            while not self._at(TokenKind.RPAREN):
                param_types.append(self._parse_type())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            rp = self._expect(TokenKind.RPAREN)
            ret_type: Optional[TypeExpr] = None
            end_span = rp.span
            if self._at(TokenKind.ARROW):
                self._advance()
                ret_type = self._parse_type()
                end_span = ret_type.span
            return FnType(
                params=tuple(param_types),
                return_type=ret_type,
                span=tok.span.merge(end_span),
            )

        if tok.kind == TokenKind.LPAREN:
            self._advance()
            if self._at(TokenKind.RPAREN):
                raise ZcError.single(
                    code="E1005",
                    message="empty `()` is not a type; use `unit` or `void`",
                    span=tok.span.merge(self._cur().span),
                )
            elems: List[TypeExpr] = [self._parse_type()]
            self._expect(TokenKind.COMMA, "tuple type requires at least two element types")
            while not self._at(TokenKind.RPAREN):
                elems.append(self._parse_type())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            rp = self._expect(TokenKind.RPAREN)
            if len(elems) < 2:
                raise ZcError.single(
                    code="E1005",
                    message="tuple type requires at least two element types",
                    span=tok.span.merge(rp.span),
                )
            return TupleType(elems=tuple(elems), span=tok.span.merge(rp.span))

        if tok.kind == TokenKind.LBRACKET:
            lb = self._advance()
            elem = self._parse_type()
            self._expect(TokenKind.SEMI, "expected `;` in fixed array type `[T; N]`")
            arr_size = self._parse_type_dim("[T; N]")
            rb = self._expect(TokenKind.RBRACKET, "expected `]` to close fixed array type `[T; N]`")
            return FixedArrayType(elem=elem, size=arr_size, span=lb.span.merge(rb.span))

        if self._is_ident_like(tok):
            self._advance()
            if _is_prim_type_ident_name(tok.lexeme):
                return PrimType(name=_normalize_prim_name(tok.lexeme), span=tok.span)
            if tok.lexeme == "VarArray":
                self._expect(TokenKind.LT, "expected `<Type>` after `VarArray`")
                elem = self._parse_type()
                gt_span = self._expect_gt()
                return VarArrayType(elem=elem, span=tok.span.merge(gt_span))
            if tok.lexeme in ("Slice", "MutSlice"):
                is_mut_sl = tok.lexeme == "MutSlice"
                self._expect(TokenKind.LT, f"expected `<Type>` after `{tok.lexeme}`")
                elem = self._parse_type()
                gt_span = self._expect_gt()
                return SliceType(elem=elem, is_mut=is_mut_sl, span=tok.span.merge(gt_span))
            if self._at(TokenKind.LT):
                ang = self._try_parse_angle_type_args()
                if ang is not None:
                    targs, gt_span = ang
                    return NamedType(
                        name=tok.lexeme,
                        span=tok.span.merge(gt_span),
                        type_args=targs,
                    )
            return NamedType(name=tok.lexeme, span=tok.span)

        raise ZcError.single(
            code="E1005",
            message=f"expected type, found `{tok.lexeme or tok.kind.value}`",
            span=tok.span,
        )

    def _try_parse_angle_type_args(
        self,
    ) -> Optional[Tuple[Tuple[Union[TypeExpr, int], ...], SourceSpan]]:
        """Speculatively parse `<T1, T2, ...>` generic type arguments on a `NamedType`."""
        saved_idx = self.idx
        saved_toks = self.tokens[self.idx]
        try:
            self._expect(TokenKind.LT)
            args: List[Union[TypeExpr, int]] = []
            while not self._at(TokenKind.GT) and not self._at(TokenKind.SHR):
                if self._at(TokenKind.INT_LIT):
                    itok = self._advance()
                    if (
                        itok.int_suffix is not None
                        or itok.int_value is None
                        or itok.int_value <= 0
                    ):
                        self.idx = saved_idx
                        self.tokens[saved_idx] = saved_toks
                        return None
                    args.append(itok.int_value)
                else:
                    args.append(self._parse_type())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            if not args:
                self.idx = saved_idx
                self.tokens[saved_idx] = saved_toks
                return None
            gt_span = self._expect_gt()
            return tuple(args), gt_span
        except ZcError:
            self.idx = saved_idx
            self.tokens[saved_idx] = saved_toks
            return None

    def _try_parse_struct_bracket_type_args(
        self,
    ) -> Optional[Tuple[Tuple[Union[TypeExpr, int], ...], SourceSpan]]:
        """Speculatively parse `[T1, T2, ...]` generic struct type args when unambiguous.

        Leaves `[]` (slice), `[..N]` (vararray), `[INT]` (fixed array), and `[IDENT]`
        (disambiguated between fixed-array const dim and single-param generic struct
        during monomorphization) to the existing suffix array parser.
        """
        t1 = self._peek(1)
        t2 = self._peek(2)
        if t1.kind in (TokenKind.RBRACKET, TokenKind.DOT_DOT):
            return None
        if t1.kind == TokenKind.INT_LIT and t2.kind == TokenKind.RBRACKET:
            return None
        if (
            self._is_ident_like(t1)
            and not _is_prim_type_ident_name(t1.lexeme)
            and t2.kind == TokenKind.RBRACKET
        ):
            return None
        saved_idx = self.idx
        try:
            self._expect(TokenKind.LBRACKET)
            args: List[Union[TypeExpr, int]] = []
            while not self._at(TokenKind.RBRACKET):
                if self._at(TokenKind.INT_LIT):
                    itok = self._advance()
                    if (
                        itok.int_suffix is not None
                        or itok.int_value is None
                        or itok.int_value <= 0
                    ):
                        self.idx = saved_idx
                        return None
                    args.append(itok.int_value)
                else:
                    args.append(self._parse_type())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            if not args or not self._at(TokenKind.RBRACKET):
                self.idx = saved_idx
                return None
            rb = self._advance()
            return tuple(args), rb.span
        except ZcError:
            self.idx = saved_idx
            return None

    # ------------------------------------------------------------------
    # Blocks & Statements
    # ------------------------------------------------------------------

    def _is_short_decl_start(self) -> bool:
        tok = self._cur()
        if tok.kind in _MULT_TOKENS:
            return self._is_ident_like(self._peek(1)) and self._peek(2).kind in (
                TokenKind.COLON_EQ,
                TokenKind.COLON,
            )
        if self._is_ident_like(tok):
            p1 = self._peek(1).kind
            if p1 == TokenKind.COLON_EQ:
                return True
            if p1 == TokenKind.COLON and self._peek(2).kind not in (
                TokenKind.KW_FOR,
                TokenKind.KW_WHILE,
                TokenKind.LBRACE,
            ):
                return True
        return False

    def _parse_short_decl_stmt(self, attrs: Tuple[Attr, ...]) -> LetStmt:
        start_span: Optional[SourceSpan] = attrs[0].span if attrs else None
        mult: Optional[str] = None
        if self._cur().kind in _MULT_TOKENS:
            mtok = self._advance()
            mult = _MULT_TOKENS[mtok.kind]
            if start_span is None:
                start_span = mtok.span
        name_tok = self._expect_ident_like("expected variable name in declaration")
        if start_span is None:
            start_span = name_tok.span
        type_expr: Optional[TypeExpr] = None
        val_is_const = False
        if self._at(TokenKind.COLON):
            self._advance()
            type_expr, val_is_const = self._parse_type_ex()
        init: Optional[Expr] = None
        is_uninit = False
        if self._at(TokenKind.COLON_EQ):
            self._advance()
            init = self._parse_expr()
            is_uninit = isinstance(init, UninitExpr)
        elif type_expr is None:
            raise ZcError.single(
                code="E1005",
                message="expected `: Type` or `:= expr` in variable declaration",
                span=self._cur().span,
            )
        elif self._at(TokenKind.EQ):
            raise ZcError.single(
                code="E1005",
                message=f"expected `:=` (not `=`) to initialize `{name_tok.lexeme}`",
                span=self._cur().span,
                hint=f"use `{name_tok.lexeme}: ... := ...` to declare and initialize, or `{name_tok.lexeme}: ...` on its own line for definite assignment",
            )
        end_span = self._consume_stmt_term("variable declaration")
        bind = IdentBind(
            mult=mult,
            is_mut=not val_is_const,
            name=name_tok.lexeme,
            span=name_tok.span,
        )
        return LetStmt(
            attrs=attrs,
            bind=bind,
            type_expr=type_expr,
            init=init,
            span=start_span.merge(end_span),
            is_const=False,
            is_uninit=is_uninit,
        )

    def _parse_local_const_stmt(self, attrs: Tuple[Attr, ...]) -> LetStmt:
        kw = self._expect(TokenKind.KW_CONST)
        start_span = attrs[0].span if attrs else kw.span
        name_tok = self._expect_ident_like("expected constant name after `const`")
        type_expr: Optional[TypeExpr] = None
        if self._at(TokenKind.COLON):
            self._advance()
            type_expr = self._parse_type()
        if self._at(TokenKind.COLON_EQ) or self._at(TokenKind.EQ):
            self._advance()
        else:
            raise ZcError.single(
                code="E1005",
                message=f"expected `:=` or `=` in `const` declaration, found `{self._cur().lexeme or self._cur().kind.value}`",
                span=self._cur().span,
            )
        init = self._parse_expr()
        end_span = self._consume_stmt_term("`const` declaration")
        bind = IdentBind(
            mult=None,
            is_mut=False,
            name=name_tok.lexeme,
            span=name_tok.span,
        )
        return LetStmt(
            attrs=attrs,
            bind=bind,
            type_expr=type_expr,
            init=init,
            span=start_span.merge(end_span),
            is_const=True,
        )

    def _is_next_stmt_start(self) -> bool:
        if not self._at(TokenKind.KW_NEXT):
            return False
        nxt = self._peek(1)
        if nxt.kind in (
            TokenKind.LPAREN,
            TokenKind.EQ,
            TokenKind.COLON_EQ,
            TokenKind.COLON,
            TokenKind.DOT,
            TokenKind.LBRACKET,
        ) or nxt.kind in _COMPOUND_ASSIGN_OPS:
            return False
        return True

    def _parse_block_yield_stmt(self) -> BlockYieldStmt:
        arrow = self._expect(TokenKind.FAT_ARROW)
        label: Optional[str] = None
        if self._at(TokenKind.COLON):
            self._advance()
            lbl_tok = self._expect_ident_like("expected block label name after `=> :`")
            label = lbl_tok.lexeme
        val: Optional[Expr] = None
        if label is not None and (
            self._at(TokenKind.SEMI)
            or self._at(TokenKind.RBRACE)
            or self._at(TokenKind.EOF)
            or self._newline_before_cur()
        ):
            val = None
        else:
            val = self._parse_expr()
        end_span = self._consume_stmt_term("block yield `=>`")
        return BlockYieldStmt(
            value=val,
            span=arrow.span.merge(end_span),
            label=label,
        )

    def _is_defer_start(self) -> bool:
        tok = self._cur()
        if tok.kind != TokenKind.IDENT or tok.lexeme != "defer":
            return False
        nxt = self._peek(1)
        if nxt.span.start_line != tok.span.start_line:
            return False
        return nxt.kind not in (
            TokenKind.COLON,
            TokenKind.COLON_EQ,
            TokenKind.EQ,
            TokenKind.DOT,
            TokenKind.LPAREN,
            TokenKind.LBRACKET,
            TokenKind.SEMI,
            TokenKind.RBRACE,
        ) and nxt.kind not in _COMPOUND_ASSIGN_OPS

    def _parse_defer_stmt(self) -> DeferStmt:
        kw = self._advance()  # contextual `defer`
        if self._at(TokenKind.LBRACE):
            body = self._parse_block()
        else:
            st, _ = self._parse_single_inline_stmt(require_same_line_as=kw)
            body = Block(stmts=(st,), tail_expr=None, span=st.span)
        if self._at(TokenKind.SEMI):
            self._advance()
        return DeferStmt(body=body, span=kw.span.merge(body.span))

    def _is_type_alias_start(self, off: int) -> bool:
        t0 = self._peek(off) if off else self._cur()
        return (
            t0.kind == TokenKind.IDENT
            and t0.lexeme == "type"
            and self._peek(off + 1).kind == TokenKind.IDENT
            and self._peek(off + 2).kind == TokenKind.EQ
        )

    def _parse_type_alias(self, attrs: Tuple[Attr, ...], *, is_pub: bool, start: Token) -> TypeAliasDef:
        if attrs:
            raise ZcError.single(code="E1007", message="attributes cannot annotate `type` aliases", span=attrs[0].span)
        self._advance()  # `type`
        name_tok = self._expect(TokenKind.IDENT, "expected alias name after `type`")
        self._expect(TokenKind.EQ, "expected `=` after type alias name")
        target = self._parse_type()
        end_span = self._consume_stmt_term("`type` alias")
        return TypeAliasDef(name=name_tok.lexeme, target=target, is_pub=is_pub, span=start.span.merge(end_span))

    def _parse_block(
        self,
        *,
        label: Optional[str] = None,
        start_span_override: Optional[SourceSpan] = None,
        from_expr: bool = False,
    ) -> Block:
        if not from_expr:
            self._enter_recursion()
        lb = self._expect(TokenKind.LBRACE)
        prev_allow = self._allow_struct_lit
        prev_pd = self._paren_depth
        prev_tt = self._in_ternary_then
        self._allow_struct_lit = True
        self._paren_depth = 0
        self._in_ternary_then = False
        stmts: List[Stmt] = []
        tail_expr: Optional[Expr] = None

        try:
            while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
                tok = self._cur()
                if tok.kind == TokenKind.FAT_ARROW:
                    stmts.append(self._parse_block_yield_stmt())
                elif tok.kind == TokenKind.HASH_LBRACKET:
                    attrs = self._parse_attrs()
                    if self._at(TokenKind.KW_LET):
                        stmts.append(self._parse_let_stmt(attrs))
                    elif self._at(TokenKind.KW_CONST):
                        stmts.append(self._parse_local_const_stmt(attrs))
                    elif self._at(TokenKind.KW_FOR):
                        stmts.append(self._parse_for_stmt(attrs=attrs))
                        if self._at(TokenKind.SEMI):
                            self._advance()
                    elif self._at(TokenKind.KW_WHILE):
                        stmts.append(self._parse_while_stmt(attrs=attrs))
                        if self._at(TokenKind.SEMI):
                            self._advance()
                    elif self._is_par_for_start():
                        stmts.append(self._parse_par_for_stmt(attrs=attrs))
                        if self._at(TokenKind.SEMI):
                            self._advance()
                    elif (
                        self._is_ident_like(self._cur())
                        and self._peek(1).kind == TokenKind.COLON
                        and self._peek(2).kind in (TokenKind.KW_FOR, TokenKind.KW_WHILE)
                    ):
                        lbl_tok = self._advance()
                        self._advance()  # ':'
                        if self._at(TokenKind.KW_FOR):
                            stmts.append(
                                self._parse_for_stmt(
                                    label=lbl_tok.lexeme,
                                    start_span_override=attrs[0].span,
                                    attrs=attrs,
                                )
                            )
                        else:
                            stmts.append(
                                self._parse_while_stmt(
                                    label=lbl_tok.lexeme,
                                    start_span_override=attrs[0].span,
                                    attrs=attrs,
                                )
                            )
                        if self._at(TokenKind.SEMI):
                            self._advance()
                    elif self._is_short_decl_start():
                        stmts.append(self._parse_short_decl_stmt(attrs))
                    else:
                        raise ZcError.single(
                            code="E1007",
                            message="attributes inside a block may only annotate `let`, `const`, `:=`, `for`, `while`, or `par for` statements",
                            span=self._cur().span,
                        )
                elif self._is_defer_start():
                    stmts.append(self._parse_defer_stmt())
                elif tok.kind == TokenKind.KW_LET:
                    stmts.append(self._parse_let_stmt(()))
                elif tok.kind == TokenKind.KW_CONST:
                    stmts.append(self._parse_local_const_stmt(()))
                elif (
                    self._is_ident_like(tok)
                    and self._peek(1).kind == TokenKind.COLON
                    and self._peek(2).kind in (TokenKind.KW_FOR, TokenKind.KW_WHILE)
                ):
                    lbl_tok = self._advance()
                    self._advance()  # ':'
                    if self._at(TokenKind.KW_FOR):
                        stmts.append(self._parse_for_stmt(label=lbl_tok.lexeme, start_span_override=lbl_tok.span))
                    else:
                        stmts.append(self._parse_while_stmt(label=lbl_tok.lexeme, start_span_override=lbl_tok.span))
                    if self._at(TokenKind.SEMI):
                        self._advance()
                elif self._is_short_decl_start():
                    stmts.append(self._parse_short_decl_stmt(()))
                elif tok.kind == TokenKind.KW_WHILE:
                    stmts.append(self._parse_while_stmt())
                    if self._at(TokenKind.SEMI):
                        self._advance()
                elif tok.kind == TokenKind.KW_FOR:
                    stmts.append(self._parse_for_stmt())
                    if self._at(TokenKind.SEMI):
                        self._advance()
                elif self._is_par_for_start():
                    stmts.append(self._parse_par_for_stmt())
                    if self._at(TokenKind.SEMI):
                        self._advance()
                elif tok.kind == TokenKind.KW_RETURN:
                    stmts.append(self._parse_return_stmt())
                elif tok.kind in (TokenKind.KW_BREAK, TokenKind.KW_STOP):
                    bkw = self._advance()
                    lbl: Optional[str] = None
                    if not self._newline_before_cur() and self._is_ident_like():
                        lbl = self._advance().lexeme
                    end_span = self._consume_stmt_term(f"`{bkw.lexeme}`")
                    stmts.append(BreakStmt(span=bkw.span.merge(end_span), label=lbl))
                elif tok.kind == TokenKind.KW_CONTINUE or self._is_next_stmt_start():
                    ckw = self._advance()
                    lbl = None
                    if not self._newline_before_cur() and self._is_ident_like():
                        lbl = self._advance().lexeme
                    end_span = self._consume_stmt_term(f"`{ckw.lexeme}`")
                    stmts.append(ContinueStmt(span=ckw.span.merge(end_span), label=lbl))
                elif self._is_guard_stmt_start():
                    stmts.append(self._parse_guard_stmt())
                elif self._is_defer_stmt_start():
                    stmts.append(self._parse_defer_stmt())
                elif self._is_ghost_stmt_start():
                    stmts.append(self._parse_ghost_stmt())
                else:
                    expr = self._parse_expr()
                    if (
                        not self._newline_before_cur()
                        and self._at(TokenKind.COLON_EQ)
                        and isinstance(expr, TupleExpr)
                        and all(isinstance(el, IdentExpr) for el in expr.elems)
                    ):
                        self._advance()
                        rhs = self._parse_expr()
                        end_span = self._consume_stmt_term("tuple declaration")
                        tbind = TupleBind(
                            elems=tuple(
                                IdentBind(mult=None, is_mut=True, name=el.name, span=el.span)  # type: ignore[union-attr]
                                for el in expr.elems
                            ),
                            span=expr.span,
                        )
                        stmts.append(
                            LetStmt(
                                attrs=(),
                                bind=tbind,
                                type_expr=None,
                                init=rhs,
                                span=expr.span.merge(end_span),
                            )
                        )
                    elif (
                        not self._newline_before_cur()
                        and (self._at(TokenKind.EQ) or self._cur().kind in _COMPOUND_ASSIGN_OPS)
                    ):
                        if not is_lvalue(expr):
                            raise ZcError.single(
                                code="E1006",
                                message="invalid assignment target",
                                span=expr.span,
                            )
                        op_tok = self._advance()
                        op_str = _COMPOUND_ASSIGN_OPS.get(op_tok.kind)
                        rhs = self._parse_expr()
                        end_span = self._consume_stmt_term("assignment")
                        stmts.append(
                            AssignStmt(
                                target=expr,  # type: ignore[arg-type]
                                value=rhs,
                                span=expr.span.merge(end_span),
                                op=op_str,
                            )
                        )
                    elif self._at(TokenKind.SEMI):
                        semi = self._advance()
                        stmts.append(
                            ExprStmt(expr=expr, span=expr.span.merge(semi.span))
                        )
                    elif self._at(TokenKind.RBRACE):
                        tail_expr = expr
                        break
                    elif isinstance(
                        expr,
                        (
                            IfExpr,
                            ComptimeIfExpr,
                            ComptimeBlockExpr,
                            MatchExpr,
                            RegionExpr,
                            RawBlockExpr,
                            ParReduceExpr,
                            Block,
                        ),
                    ) or self._newline_before_cur():
                        stmts.append(ExprStmt(expr=expr, span=expr.span))
                    else:
                        raise ZcError.single(
                            code="E1005",
                            message=f"expected `;` or `}}` after expression, found `{self._cur().lexeme or self._cur().kind.value}`",
                            span=self._cur().span,
                        )
        finally:
            self._allow_struct_lit = prev_allow
            self._paren_depth = prev_pd
            self._in_ternary_then = prev_tt
            if not from_expr:
                self._recursion_depth -= 1

        rb = self._expect(TokenKind.RBRACE, "expected `}` to close block")
        return Block(
            stmts=tuple(stmts),
            tail_expr=tail_expr,
            span=(start_span_override or lb.span).merge(rb.span),
            label=label,
        )

    def _parse_let_stmt(self, attrs: Tuple[Attr, ...]) -> LetStmt:
        kw = self._expect(TokenKind.KW_LET)
        start_span = attrs[0].span if attrs else kw.span
        bind = self._parse_let_bind()
        type_expr: Optional[TypeExpr] = None
        val_is_const = False
        if self._at(TokenKind.COLON):
            self._advance()
            type_expr, val_is_const = self._parse_type_ex()
            if val_is_const and isinstance(bind, IdentBind) and bind.is_mut:
                raise ZcError.single(
                    code="E1005",
                    message="cannot declare `mut` variable with `const` type",
                    span=start_span.merge(type_expr.span),
                )
        self._expect(TokenKind.EQ, "expected `=` in `let` binding")
        init = self._parse_expr()
        end_span = self._consume_stmt_term("`let` statement")
        return LetStmt(
            attrs=attrs,
            bind=bind,
            type_expr=type_expr,
            init=init,
            span=start_span.merge(end_span),
            is_uninit=isinstance(init, UninitExpr),
        )

    def _parse_let_bind(self) -> LetBind:
        if self._at(TokenKind.LPAREN):
            lp = self._advance()
            elems: List[LetBind] = [self._parse_let_bind()]
            self._expect(TokenKind.COMMA, "tuple destructuring binding requires at least two elements")
            while not self._at(TokenKind.RPAREN):
                elems.append(self._parse_let_bind())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            rp = self._expect(TokenKind.RPAREN)
            if len(elems) < 2:
                raise ZcError.single(
                    code="E1005",
                    message="tuple destructuring binding requires at least two elements",
                    span=lp.span.merge(rp.span),
                )
            return TupleBind(elems=tuple(elems), span=lp.span.merge(rp.span))

        start_span: Optional[SourceSpan] = None
        mult: Optional[str] = None
        if self._cur().kind in _MULT_TOKENS:
            mtok = self._advance()
            mult = _MULT_TOKENS[mtok.kind]
            start_span = mtok.span
        is_mut = False
        if self._at(TokenKind.KW_MUT):
            mut_tok = self._advance()
            is_mut = True
            if start_span is None:
                start_span = mut_tok.span
        name_tok = self._expect_ident_like("expected variable name in `let` binding")
        if start_span is None:
            start_span = name_tok.span
        return IdentBind(
            mult=mult,
            is_mut=is_mut,
            name=name_tok.lexeme,
            span=start_span.merge(name_tok.span),
        )

    def _parse_cond_with_inits(self) -> Tuple[Tuple[CondInit, ...], Expr, bool]:
        inits: List[CondInit] = []
        prev_sink = self._cond_inits_sink
        prev_sc = self._in_short_circuit_cond
        self._cond_inits_sink = inits
        self._in_short_circuit_cond = False
        try:
            cond = self._parse_expr_with_struct_lit(False)
        finally:
            self._cond_inits_sink = prev_sink
            self._in_short_circuit_cond = prev_sc
        if self._at(TokenKind.EQ):
            raise ZcError.single(
                code="E1005",
                message="bare assignment `=` is forbidden in `if`/`while` condition",
                span=self._cur().span,
                hint="use `==` for comparison, or `if (x = expr; cond)` for explicit reassignment",
            )
        is_bare = len(inits) == 1 and id(cond) in self._bare_decl_expr_ids
        return tuple(inits), cond, is_bare

    def _parse_loop_contracts(self) -> Tuple[Tuple[Expr, ...], Optional[Expr]]:
        invariants: List[Expr] = []
        decreases: Optional[Expr] = None
        while (
            self._cur().kind == TokenKind.IDENT
            and self._cur().lexeme in ("invariant", "decreases")
            and self._peek(1).kind == TokenKind.LPAREN
        ):
            clause_tok = self._advance()
            self._advance()  # '('
            clause_expr = self._parse_expr()
            self._expect(TokenKind.RPAREN, f"expected `)` after `{clause_tok.lexeme}(...)` loop contract")
            if clause_tok.lexeme == "invariant":
                invariants.append(clause_expr)
            else:
                if decreases is not None:
                    raise ZcError.single(
                        code="E1005",
                        message="a loop may declare at most one `decreases(...)` variant clause",
                        span=clause_tok.span,
                    )
                decreases = clause_expr
        return tuple(invariants), decreases

    def _parse_while_stmt(
        self,
        *,
        label: Optional[str] = None,
        start_span_override: Optional[SourceSpan] = None,
        attrs: Tuple[Attr, ...] = (),
    ) -> WhileStmt:
        kw = self._expect(TokenKind.KW_WHILE)
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        cond_inits, cond, is_bare = self._parse_cond_with_inits()
        invariants, decreases = self._parse_loop_contracts()
        body = self._parse_block()
        return WhileStmt(
            cond=cond,
            body=body,
            span=start_span.merge(body.span),
            label=label,
            cond_inits=cond_inits,
            is_bare_decl_cond=is_bare,
            attrs=attrs,
            invariants=invariants,
            decreases=decreases,
        )

    def _parse_for_stmt(
        self,
        *,
        label: Optional[str] = None,
        start_span_override: Optional[SourceSpan] = None,
        attrs: Tuple[Attr, ...] = (),
    ) -> Union[ForStmt, ForEachStmt]:
        kw = self._expect(TokenKind.KW_FOR)
        start_span = attrs[0].span if attrs else (start_span_override or kw.span)
        var_tok = self._expect_ident_like("expected loop variable after `for`")
        self._expect(TokenKind.KW_IN, "expected `in` after `for` loop variable")
        range_expr = self._parse_expr_with_struct_lit(False)
        if isinstance(range_expr, RangeExpr):
            invariants, decreases = self._parse_loop_contracts()
            body = self._parse_block()
            return ForStmt(
                var=var_tok.lexeme,
                start=range_expr.start,
                end=range_expr.end,
                body=body,
                span=start_span.merge(body.span),
                label=label,
                inclusive=range_expr.inclusive,
                attrs=attrs,
                invariants=invariants,
                decreases=decreases,
            )
        if isinstance(range_expr, (IdentExpr, FieldExpr, IndexExpr, SubSliceExpr)):
            invariants, decreases = self._parse_loop_contracts()
            if decreases is not None:
                raise ZcError.single(
                    code="E1005",
                    message="`decreases(...)` is not supported on table/state `for` iteration",
                    span=decreases.span,
                )
            body = self._parse_block()
            return ForEachStmt(
                var=var_tok.lexeme,
                iterable=range_expr,
                body=body,
                span=start_span.merge(body.span),
                label=label,
                attrs=attrs,
                invariants=invariants,
            )
        raise ZcError.single(
            code="E1005",
            message="expected `..` or `..=` in `for` range, or table/state iterable (e.g. `Entities.Alive`)",
            span=self._cur().span,
        )

    def _par_after_clause_offset(self) -> Optional[int]:
        """If at `par` or `par(...)`, return token offset immediately after `par` / `par(...)`."""
        tok = self._cur()
        if tok.kind != TokenKind.IDENT or tok.lexeme != "par":
            return None
        nxt = self._peek(1)
        if nxt.kind != TokenKind.LPAREN:
            return 1
        depth = 0
        off = 1
        while True:
            t = self._peek(off)
            if t.kind == TokenKind.EOF:
                return None
            if t.kind == TokenKind.LPAREN:
                depth += 1
            elif t.kind == TokenKind.RPAREN:
                depth -= 1
                if depth == 0:
                    return off + 1
            off += 1

    def _is_par_for_start(self) -> bool:
        off = self._par_after_clause_offset()
        return off is not None and self._peek(off).kind == TokenKind.KW_FOR

    def _parse_swarm_interact_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> SwarmInteractDef:
        sw_tok = self._advance()  # contextual `swarm`
        self._advance()  # contextual `interact`
        start_span = attrs[0].span if attrs else (start_span_override or sw_tok.span)
        name_tok = self._expect_ident_like("expected interaction rule name after `swarm interact`")
        self._expect(TokenKind.LPAREN, "expected `(` after `swarm interact` rule name")
        lhs = self._parse_param()
        if not (self._at(TokenKind.GT) and self._peek(1).kind == TokenKind.LT):
            raise ZcError.single(
                code="E1005",
                message="expected active-pair operator `><` between `swarm interact` endpoints",
                span=self._cur().span,
                hint="syntax: swarm interact name(a: T1 >< b: T2) -> Ret { ... }",
            )
        self._advance()  # '>'
        self._advance()  # '<'
        rhs = self._parse_param()
        self._expect(TokenKind.RPAREN, "expected `)` after `swarm interact` pair endpoints")
        ret_type: Optional[TypeExpr] = None
        if self._at(TokenKind.ARROW):
            self._advance()
            ret_type = self._parse_type()
        body = self._parse_block()
        return SwarmInteractDef(
            attrs=attrs,
            name=name_tok.lexeme,
            lhs=lhs,
            rhs=rhs,
            return_type=ret_type,
            body=body,
            span=start_span.merge(body.span),
            is_pub=is_pub,
        )

    def _parse_swarm_wire_def(
        self,
        attrs: Tuple[Attr, ...],
        *,
        is_pub: bool = False,
        start_span_override: Optional[SourceSpan] = None,
    ) -> SwarmWireDef:
        sw_tok = self._advance()  # contextual `swarm`
        self._advance()  # contextual `wire`
        start_span = attrs[0].span if attrs else (start_span_override or sw_tok.span)
        name_tok = self._expect_ident_like("expected wire name after `swarm wire`")
        self._expect(TokenKind.LPAREN, "expected `(` after `swarm wire` name")
        p_kw = self._expect_ident_like("expected `payload` field in `swarm wire`")
        if p_kw.lexeme != "payload":
            raise ZcError.single(code="E1005", message=f"expected `payload:` in `swarm wire`, found `{p_kw.lexeme}`", span=p_kw.span)
        self._expect(TokenKind.COLON, "expected `:` after `payload` in `swarm wire`")
        payload_ty = self._parse_type()
        self._expect(TokenKind.COMMA, "expected `,` after `payload` type in `swarm wire`")
        e_kw = self._expect_ident_like("expected `escrow` field in `swarm wire`")
        if e_kw.lexeme != "escrow":
            raise ZcError.single(code="E1005", message=f"expected `escrow:` in `swarm wire`, found `{e_kw.lexeme}`", span=e_kw.span)
        self._expect(TokenKind.COLON, "expected `:` after `escrow` in `swarm wire`")
        escrow_ty = self._parse_type()
        self._expect(TokenKind.COMMA, "expected `,` after `escrow` type in `swarm wire`")
        m_kw = self._expect_ident_like("expected `mode` field in `swarm wire`")
        if m_kw.lexeme != "mode":
            raise ZcError.single(code="E1005", message=f"expected `mode:` in `swarm wire`, found `{m_kw.lexeme}`", span=m_kw.span)
        self._expect(TokenKind.COLON, "expected `:` after `mode` in `swarm wire`")
        mode_tok = self._expect(TokenKind.STR_LIT, "expected string literal for `mode` in `swarm wire`")
        end_tok = self._expect(TokenKind.RPAREN, "expected `)` to close `swarm wire` declaration")
        end_span = end_tok.span
        if self._at(TokenKind.SEMI):
            end_span = self._advance().span
        return SwarmWireDef(
            attrs=attrs,
            name=name_tok.lexeme,
            payload_type=payload_ty,
            escrow_type=escrow_ty,
            mode=mode_tok.str_value or "",
            span=start_span.merge(end_span),
            is_pub=is_pub,
        )

    def _parse_par_clause(
        self,
    ) -> Tuple[str, Optional[Expr], Optional[Expr], Optional[Expr], Optional[Expr], Optional[Expr]]:
        """Parse optional `(exec_space[, tile=N][, halo=H][, threads=K][, gravity=G])` after `par`."""
        if not self._at(TokenKind.LPAREN):
            return "auto", None, None, None, None, None
        self._advance()  # '('
        exec_space = "auto"
        gpu_index: Optional[Expr] = None
        tile: Optional[Expr] = None
        halo: Optional[Expr] = None
        threads: Optional[Expr] = None
        gravity: Optional[Expr] = None
        seen_space = False
        while not self._at(TokenKind.RPAREN) and not self._at(TokenKind.EOF):
            item_tok = self._expect_ident_like("expected execution space or schedule option inside `par(...)`")
            key = item_tok.lexeme
            if self._at(TokenKind.EQ):
                self._advance()
                val_expr = self._parse_expr()
                if key == "tile":
                    tile = val_expr
                elif key == "halo":
                    halo = val_expr
                elif key == "threads":
                    threads = val_expr
                elif key == "gravity":
                    gravity = val_expr
                else:
                    raise ZcError.single(
                        code="E1005",
                        message=f"unknown `par(...)` schedule option `{key}` (expected `tile`, `halo`, `threads`, or `gravity`)",
                        span=item_tok.span,
                    )
            else:
                if seen_space:
                    raise ZcError.single(
                        code="E1005",
                        message=f"duplicate execution space `{key}` inside `par(...)`",
                        span=item_tok.span,
                    )
                seen_space = True
                if key in ("cpu", "numa", "steal", "swarm", "gpus", "all"):
                    exec_space = key
                elif key == "gpu":
                    if self._at(TokenKind.LBRACKET):
                        self._advance()
                        gpu_index = self._parse_expr()
                        self._expect(TokenKind.RBRACKET, "expected `]` after `gpu[idx]` device index")
                        exec_space = "gpu_idx"
                    else:
                        exec_space = "gpu"
                else:
                    raise ZcError.single(
                        code="E1005",
                        message=(
                            f"unknown `par(...)` execution space `{key}` "
                            "(expected `cpu`, `numa`, `steal`, `swarm`, `gpu`, `gpu[idx]`, `gpus`, or `all`)"
                        ),
                        span=item_tok.span,
                    )
            if self._at(TokenKind.COMMA):
                self._advance()
            else:
                break
        self._expect(TokenKind.RPAREN, "expected `)` to close `par(...)` clause")
        return exec_space, gpu_index, tile, halo, threads, gravity

    def _parse_par_for_stmt(self, *, attrs: Tuple[Attr, ...] = ()) -> ParForStmt:
        par_tok = self._advance()  # contextual `par`
        start_span = attrs[0].span if attrs else par_tok.span
        exec_space, gpu_index, tile, halo, threads, gravity = self._parse_par_clause()
        self._expect(TokenKind.KW_FOR, "expected `for` after `par`")
        var_tok = self._expect_ident_like("expected loop variable after `par for`")
        self._expect(TokenKind.KW_IN, "expected `in` after `par for` loop variable")
        range_expr = self._parse_expr_with_struct_lit(False)
        if not isinstance(range_expr, RangeExpr):
            raise ZcError.single(
                code="E1005",
                message="expected `..` or `..=` in `par for` range",
                span=self._cur().span,
            )
        body = self._parse_block()
        return ParForStmt(
            var=var_tok.lexeme,
            start=range_expr.start,
            end=range_expr.end,
            body=body,
            span=start_span.merge(body.span),
            inclusive=range_expr.inclusive,
            attrs=attrs,
            exec_space=exec_space,
            gpu_index=gpu_index,
            tile=tile,
            halo=halo,
            threads=threads,
            gravity=gravity,
        )

    def _is_par_reduce_start(self) -> bool:
        off = self._par_after_clause_offset()
        return (
            off is not None
            and self._peek(off).kind == TokenKind.IDENT
            and self._peek(off).lexeme == "reduce"
            and self._peek(off + 1).kind == TokenKind.LPAREN
        )

    def _parse_par_reduce_expr(self) -> ParReduceExpr:
        par_tok = self._advance()  # contextual `par`
        exec_space, gpu_index, tile, halo, threads, _gravity = self._parse_par_clause()
        self._advance()  # contextual `reduce`
        self._expect(TokenKind.LPAREN, "expected `(` after `par reduce`")
        op_tok = self._cur()
        if op_tok.kind == TokenKind.PLUS:
            op_str = "+"
            self._advance()
        elif op_tok.kind == TokenKind.STAR:
            op_str = "*"
            self._advance()
        elif op_tok.kind == TokenKind.CARET:
            op_str = "^"
            self._advance()
        elif op_tok.kind == TokenKind.PLUS_PERCENT:
            op_str = "+%"
            self._advance()
        elif op_tok.kind == TokenKind.MINUS_PERCENT:
            op_str = "-%"
            self._advance()
        elif op_tok.kind == TokenKind.STAR_PERCENT:
            op_str = "*%"
            self._advance()
        elif op_tok.kind == TokenKind.AMP:
            op_str = "&"
            self._advance()
        elif op_tok.kind == TokenKind.PIPE:
            op_str = "|"
            self._advance()
        elif op_tok.kind == TokenKind.IDENT and op_tok.lexeme in ("min", "max"):
            op_str = op_tok.lexeme
            self._advance()
        else:
            raise ZcError.single(
                code="E1005",
                message=(
                    "expected associative reduction operator (`+`, `*`, `^`, `+%`, `-%`, `*%`, `&`, `|`, `min`, or `max`) "
                    f"inside `par reduce(...)`, found `{op_tok.lexeme or op_tok.kind.value}`"
                ),
                span=op_tok.span,
            )
        self._expect(TokenKind.RPAREN, "expected `)` after `par reduce` operator")
        var_tok = self._expect_ident_like("expected loop variable after `par reduce(...)`")
        self._expect(TokenKind.KW_IN, "expected `in` after `par reduce` loop variable")
        range_expr = self._parse_expr_with_struct_lit(False)
        if not isinstance(range_expr, RangeExpr):
            raise ZcError.single(
                code="E1005",
                message="expected `..` or `..=` in `par reduce` range",
                span=self._cur().span,
            )
        body = self._parse_block()
        return ParReduceExpr(
            op=op_str,
            var=var_tok.lexeme,
            start=range_expr.start,
            end=range_expr.end,
            body=body,
            span=par_tok.span.merge(body.span),
            inclusive=range_expr.inclusive,
            exec_space=exec_space,
            gpu_index=gpu_index,
            tile=tile,
            halo=halo,
            threads=threads,
        )

    def _parse_return_stmt(self) -> ReturnStmt:
        kw = self._expect(TokenKind.KW_RETURN)
        val: Optional[Expr] = None
        if not (
            self._at(TokenKind.SEMI)
            or self._at(TokenKind.RBRACE)
            or self._at(TokenKind.EOF)
            or self._newline_before_cur()
        ):
            val = self._parse_expr()
        end_span = self._consume_stmt_term("`return`")
        return ReturnStmt(value=val, span=kw.span.merge(end_span))

    # ------------------------------------------------------------------
    # Expressions
    # ------------------------------------------------------------------

    def _parse_expr(self) -> Expr:
        self._enter_recursion()
        try:
            tok = self._cur()
            if tok.kind in (TokenKind.KW_MATCH, TokenKind.KW_SWITCH):
                return self._parse_match_expr()
            if tok.kind == TokenKind.KW_COLD and self._peek(1).kind == TokenKind.KW_IF:
                ckw = self._advance()
                return self._parse_if_expr(branch_hint="cold", start_span_override=ckw.span)
            if tok.kind == TokenKind.KW_HOT and self._peek(1).kind == TokenKind.KW_IF:
                hkw = self._advance()
                return self._parse_if_expr(branch_hint="hot", start_span_override=hkw.span)
            if tok.kind == TokenKind.KW_IF:
                return self._parse_if_expr()
            if tok.kind == TokenKind.KW_COMPTIME:
                return self._parse_comptime_expr()
            if tok.kind == TokenKind.KW_REGION:
                return self._parse_region_expr()
            if tok.kind == TokenKind.KW_RAW and self._peek(1).kind == TokenKind.LBRACE:
                return self._parse_raw_block_expr()
            if tok.kind == TokenKind.KW_PARALLEL:
                return self._parse_parallel_expr()
            if self._is_par_reduce_start():
                return self._parse_par_reduce_expr()
            if tok.kind in (TokenKind.PIPE, TokenKind.PIPE_PIPE):
                return self._parse_closure_expr()
            return self._parse_pipe_expr()
        finally:
            self._recursion_depth -= 1

    def _parse_single_inline_stmt(self, *, require_same_line_as: Optional[Token] = None) -> Tuple[Stmt, bool]:
        """Parse one statement for `if cond => stmt` or `switch` arm; return `(stmt, is_expr_stmt)`."""
        tok = self._cur()
        if require_same_line_as is not None and tok.span.start_line != require_same_line_as.span.end_line:
            raise ZcError.single(
                code="E1005",
                message="single-line `if ... =>` requires a statement on the same line",
                span=tok.span,
                hint="place the statement on the same line as `=>`, or use `{ ... }` for a multi-line body",
            )
        if tok.kind == TokenKind.KW_RETURN:
            rkw = self._advance()
            val: Optional[Expr] = None
            if not (
                self._at(TokenKind.SEMI)
                or self._at(TokenKind.RBRACE)
                or self._at(TokenKind.COMMA)
                or self._at(TokenKind.EOF)
                or self._newline_before_cur()
            ):
                val = self._parse_expr()
            end_s = val.span if val is not None else rkw.span
            st: Stmt = ReturnStmt(value=val, span=rkw.span.merge(end_s))
            is_expr = False
        elif tok.kind in (TokenKind.KW_BREAK, TokenKind.KW_STOP):
            bkw = self._advance()
            lbl: Optional[str] = None
            end_s = bkw.span
            if not self._newline_before_cur() and self._is_ident_like():
                ltok = self._advance()
                lbl = ltok.lexeme
                end_s = ltok.span
            st = BreakStmt(span=bkw.span.merge(end_s), label=lbl)
            is_expr = False
        elif tok.kind == TokenKind.KW_CONTINUE or self._is_next_stmt_start():
            ckw = self._advance()
            lbl = None
            end_s = ckw.span
            if not self._newline_before_cur() and self._is_ident_like():
                ltok = self._advance()
                lbl = ltok.lexeme
                end_s = ltok.span
            st = ContinueStmt(span=ckw.span.merge(end_s), label=lbl)
            is_expr = False
        elif tok.kind == TokenKind.FAT_ARROW:
            arrow = self._advance()
            ylbl: Optional[str] = None
            end_s = arrow.span
            if self._at(TokenKind.COLON):
                self._advance()
                ltok = self._expect_ident_like("expected block label name after `=> :`")
                ylbl = ltok.lexeme
                end_s = ltok.span
            yval: Optional[Expr] = None
            if ylbl is not None and (
                self._at(TokenKind.SEMI)
                or self._at(TokenKind.RBRACE)
                or self._at(TokenKind.COMMA)
                or self._at(TokenKind.EOF)
                or self._newline_before_cur()
            ):
                yval = None
            else:
                yval = self._parse_expr()
                end_s = yval.span
            st = BlockYieldStmt(value=yval, span=arrow.span.merge(end_s), label=ylbl)
            is_expr = False
        else:
            e = self._parse_expr()
            if (
                not self._newline_before_cur()
                and (self._at(TokenKind.EQ) or self._cur().kind in _COMPOUND_ASSIGN_OPS)
            ):
                if not is_lvalue(e):
                    raise ZcError.single(
                        code="E1006",
                        message="invalid assignment target",
                        span=e.span,
                    )
                op_tok = self._advance()
                op_str = _COMPOUND_ASSIGN_OPS.get(op_tok.kind)
                rhs = self._parse_expr()
                st = AssignStmt(
                    target=e,  # type: ignore[arg-type]
                    value=rhs,
                    span=e.span.merge(rhs.span),
                    op=op_str,
                )
                is_expr = False
            else:
                st = ExprStmt(expr=e, span=e.span)
                is_expr = True

        if require_same_line_as is not None and st.span.end_line != require_same_line_as.span.end_line:
            raise ZcError.single(
                code="E1005",
                message="single-line `if ... =>` body must fit on the same line",
                span=st.span,
                hint="use `{ ... }` for multi-line `if` bodies",
            )
        return st, is_expr

    def _parse_match_expr(self) -> MatchExpr:
        kw = self._advance()  # match | switch
        scrutinee = self._parse_expr_with_struct_lit(False)
        self._expect(TokenKind.LBRACE)
        arms: List[MatchArm] = []
        while not self._at(TokenKind.RBRACE):
            pat = self._parse_pattern()
            alt_pats: List[Pattern] = [pat]
            while self._at(TokenKind.PIPE):
                self._advance()
                alt_pats.append(self._parse_pattern())
            self._expect(TokenKind.FAT_ARROW, f"expected `=>` after `{kw.lexeme}` pattern")
            if self._at(TokenKind.LBRACE):
                body: Expr = self._parse_block()
            elif (
                self._at(TokenKind.KW_RETURN)
                or self._at(TokenKind.KW_BREAK)
                or self._at(TokenKind.KW_STOP)
                or self._at(TokenKind.KW_CONTINUE)
                or self._at(TokenKind.FAT_ARROW)
                or self._is_next_stmt_start()
            ):
                st, _ = self._parse_single_inline_stmt()
                body = Block(stmts=(st,), tail_expr=None, span=st.span)
            else:
                e = self._parse_expr()
                if (
                    not self._newline_before_cur()
                    and (self._at(TokenKind.EQ) or self._cur().kind in _COMPOUND_ASSIGN_OPS)
                ):
                    if not is_lvalue(e):
                        raise ZcError.single(
                            code="E1006",
                            message="invalid assignment target",
                            span=e.span,
                        )
                    op_tok = self._advance()
                    op_str = _COMPOUND_ASSIGN_OPS.get(op_tok.kind)
                    rhs = self._parse_expr()
                    astmt = AssignStmt(
                        target=e,  # type: ignore[arg-type]
                        value=rhs,
                        span=e.span.merge(rhs.span),
                        op=op_str,
                    )
                    body = Block(stmts=(astmt,), tail_expr=None, span=astmt.span)
                else:
                    body = e
            for alt in alt_pats:
                if len(alt_pats) > 1 and any(isinstance(n, VarPat) for n in _iter_pats(alt)):
                    raise ZcError.single(
                        code="E1005",
                        message="`|` alternatives in a `switch` arm cannot bind variables",
                        span=alt.span,
                    )
                arms.append(
                    MatchArm(
                        pattern=alt,
                        body=body,
                        span=alt.span.merge(body.span),
                    )
                )
            if self._at(TokenKind.COMMA):
                self._advance()
            elif isinstance(body, Block) or self._newline_before_cur():
                continue
            else:
                break
        if not arms:
            raise ZcError.single(
                code="E1005",
                message=f"`{kw.lexeme}` expression requires at least one arm",
                span=kw.span,
            )
        rb = self._expect(TokenKind.RBRACE, f"expected `}}` or `,` after `{kw.lexeme}` arm")
        return MatchExpr(
            scrutinee=scrutinee,
            arms=tuple(arms),
            span=kw.span.merge(rb.span),
        )

    def _parse_int_lit_pat(self) -> LitPat:
        tok = self._cur()
        if tok.kind == TokenKind.CHAR_LIT:
            self._advance()
            assert tok.int_value is not None
            return LitPat(
                kind="byte",
                value=tok.int_value,
                suffix="u8",
                span=tok.span,
            )
        if tok.kind == TokenKind.INT_LIT:
            self._advance()
            assert tok.int_value is not None
            return LitPat(
                kind="int",
                value=tok.int_value,
                suffix=_normalize_int_suffix(tok.int_suffix),
                span=tok.span,
            )
        if tok.kind == TokenKind.MINUS and self._peek().kind == TokenKind.INT_LIT:
            minus_tok = self._advance()
            int_tok = self._advance()
            assert int_tok.int_value is not None
            return LitPat(
                kind="int",
                value=-int_tok.int_value,
                suffix=_normalize_int_suffix(int_tok.int_suffix),
                span=minus_tok.span.merge(int_tok.span),
            )
        raise ZcError.single(
            code="E1005",
            message=f"expected integer or byte literal in range pattern, found `{tok.lexeme or tok.kind.value}`",
            span=tok.span,
        )

    def _parse_pattern(self) -> Pattern:
        self._enter_recursion()
        try:
            tok = self._cur()
            if tok.kind == TokenKind.IDENT and tok.lexeme == "_":
                self._advance()
                return WildcardPat(span=tok.span)

            if tok.kind == TokenKind.KW_NONE:
                self._advance()
                return VarPat(name="None", span=tok.span)

            if tok.kind in (TokenKind.INT_LIT, TokenKind.CHAR_LIT) or (
                tok.kind == TokenKind.MINUS and self._peek().kind == TokenKind.INT_LIT
            ):
                lit = self._parse_int_lit_pat()
                if self._cur().kind in (TokenKind.DOT_DOT, TokenKind.DOT_DOT_EQ):
                    op_tok = self._advance()
                    end_lit = self._parse_int_lit_pat()
                    return RangePat(
                        start=lit,
                        end=end_lit,
                        span=lit.span.merge(end_lit.span),
                        inclusive=(op_tok.kind == TokenKind.DOT_DOT_EQ),
                    )
                return lit

            if tok.kind == TokenKind.KW_TRUE:
                self._advance()
                return LitPat(kind="bool", value=True, suffix=None, span=tok.span)

            if tok.kind == TokenKind.KW_FALSE:
                self._advance()
                return LitPat(kind="bool", value=False, suffix=None, span=tok.span)

            if tok.kind == TokenKind.LPAREN:
                lp = self._advance()
                if self._at(TokenKind.RPAREN):
                    raise ZcError.single(
                        code="E1005",
                        message="empty tuple pattern `()` is not supported",
                        span=lp.span.merge(self._cur().span),
                    )
                first = self._parse_pattern()
                if self._at(TokenKind.COMMA):
                    self._advance()
                    elems: List[Pattern] = [first]
                    while not self._at(TokenKind.RPAREN):
                        elems.append(self._parse_pattern())
                        if self._at(TokenKind.COMMA):
                            self._advance()
                        else:
                            break
                    rp = self._expect(TokenKind.RPAREN)
                    if len(elems) < 2:
                        raise ZcError.single(
                            code="E1005",
                            message="tuple pattern requires at least two elements",
                            span=lp.span.merge(rp.span),
                        )
                    return TuplePat(elems=tuple(elems), span=lp.span.merge(rp.span))
                self._expect(TokenKind.RPAREN)
                return first

            if self._is_ident_like(tok) or tok.kind in (TokenKind.KW_OPTION, TokenKind.KW_RESULT):
                id1 = self._advance()
                if self._at(TokenKind.COLON_COLON) or self._at(TokenKind.DOT):
                    sep = self._advance()
                    id2 = self._expect_ident_like(f"expected variant name after `{sep.lexeme}`")
                    args: Tuple[Pattern, ...] = ()
                    end_span = id2.span
                    if self._at(TokenKind.LPAREN):
                        args, rp_span = self._parse_pattern_args()
                        end_span = rp_span
                    return CtorPat(
                        enum_name=id1.lexeme,
                        ctor_name=id2.lexeme,
                        args=args,
                        span=id1.span.merge(end_span),
                    )
                if tok.kind in (TokenKind.KW_OPTION, TokenKind.KW_RESULT):
                    raise ZcError.single(
                        code="E1005",
                        message=f"expected `::` or `.` after `{id1.lexeme}` in pattern",
                        span=self._cur().span,
                    )
                if self._at(TokenKind.LPAREN):
                    args, rp_span = self._parse_pattern_args()
                    return CtorPat(
                        enum_name=None,
                        ctor_name=id1.lexeme,
                        args=args,
                        span=id1.span.merge(rp_span),
                    )
                return VarPat(name=id1.lexeme, span=id1.span)

            raise ZcError.single(
                code="E1005",
                message=f"expected pattern, found `{tok.lexeme or tok.kind.value}`",
                span=tok.span,
            )
        finally:
            self._recursion_depth -= 1

    def _parse_pattern_args(self) -> Tuple[Tuple[Pattern, ...], SourceSpan]:
        self._expect(TokenKind.LPAREN)
        args: List[Pattern] = []
        while not self._at(TokenKind.RPAREN):
            args.append(self._parse_pattern())
            if self._at(TokenKind.COMMA):
                self._advance()
            else:
                break
        rp = self._expect(TokenKind.RPAREN, "expected `)` or `,` in pattern arguments")
        return tuple(args), rp.span

    def _parse_if_expr(
        self,
        *,
        branch_hint: Optional[str] = None,
        start_span_override: Optional[SourceSpan] = None,
    ) -> IfExpr:
        kw = self._expect(TokenKind.KW_IF)
        start_span = start_span_override or kw.span
        cond_inits, cond, is_bare = self._parse_cond_with_inits()
        then_used_arrow = False
        if self._at(TokenKind.FAT_ARROW):
            then_used_arrow = True
            arrow_tok = self._advance()
            st, is_expr = self._parse_single_inline_stmt(require_same_line_as=arrow_tok)
            if is_expr and self._at(TokenKind.KW_ELSE):
                assert isinstance(st, ExprStmt)
                then_block = Block(stmts=(), tail_expr=st.expr, span=st.span)
            else:
                then_block = Block(stmts=(st,), tail_expr=None, span=st.span)
        else:
            then_block = self._parse_block()
        else_branch: Optional[Union[IfExpr, Block]] = None
        end_span = then_block.span
        if self._at(TokenKind.KW_ELSE):
            else_tok = self._advance()
            if self._at(TokenKind.KW_COLD) and self._peek(1).kind == TokenKind.KW_IF:
                ckw = self._advance()
                self._enter_recursion()
                try:
                    else_branch = self._parse_if_expr(branch_hint="cold", start_span_override=ckw.span)
                finally:
                    self._recursion_depth -= 1
            elif self._at(TokenKind.KW_HOT) and self._peek(1).kind == TokenKind.KW_IF:
                hkw = self._advance()
                self._enter_recursion()
                try:
                    else_branch = self._parse_if_expr(branch_hint="hot", start_span_override=hkw.span)
                finally:
                    self._recursion_depth -= 1
            elif self._at(TokenKind.KW_IF):
                self._enter_recursion()
                try:
                    else_branch = self._parse_if_expr()
                finally:
                    self._recursion_depth -= 1
            elif self._at(TokenKind.FAT_ARROW):
                earrow = self._advance()
                est, is_eexpr = self._parse_single_inline_stmt(require_same_line_as=earrow)
                if is_eexpr:
                    assert isinstance(est, ExprStmt)
                    else_branch = Block(stmts=(), tail_expr=est.expr, span=est.span)
                else:
                    else_branch = Block(stmts=(est,), tail_expr=None, span=est.span)
            elif then_used_arrow and not self._at(TokenKind.LBRACE):
                est, is_eexpr = self._parse_single_inline_stmt(require_same_line_as=else_tok)
                if is_eexpr:
                    assert isinstance(est, ExprStmt)
                    else_branch = Block(stmts=(), tail_expr=est.expr, span=est.span)
                else:
                    else_branch = Block(stmts=(est,), tail_expr=None, span=est.span)
            else:
                else_branch = self._parse_block()
            end_span = else_branch.span
        return IfExpr(
            cond=cond,
            then_block=then_block,
            else_branch=else_branch,
            span=start_span.merge(end_span),
            branch_hint=branch_hint,
            cond_inits=cond_inits,
            is_bare_decl_cond=is_bare,
        )

    def _parse_comptime_expr(self) -> Expr:
        ckw = self._expect(TokenKind.KW_COMPTIME)
        if self._at(TokenKind.KW_IF):
            return self._parse_comptime_if_expr(start_span_override=ckw.span)
        if self._at(TokenKind.LBRACE):
            body = self._parse_block()
            return ComptimeBlockExpr(body=body, span=ckw.span.merge(body.span))
        raise ZcError.single(
            code="E1005",
            message=f"expected `if` or `{{` after `comptime`, found `{self._cur().lexeme or self._cur().kind.value}`",
            span=self._cur().span,
        )

    def _parse_comptime_if_expr(
        self, *, start_span_override: Optional[SourceSpan] = None
    ) -> ComptimeIfExpr:
        kw = self._expect(TokenKind.KW_IF)
        start_span = start_span_override or kw.span
        cond = self._parse_expr_with_struct_lit(False)
        if self._at(TokenKind.FAT_ARROW):
            arrow_tok = self._advance()
            st, is_expr = self._parse_single_inline_stmt(require_same_line_as=arrow_tok)
            if is_expr and self._at(TokenKind.KW_ELSE):
                assert isinstance(st, ExprStmt)
                then_block = Block(stmts=(), tail_expr=st.expr, span=st.span)
            else:
                then_block = Block(stmts=(st,), tail_expr=None, span=st.span)
        else:
            then_block = self._parse_block()
        else_branch: Optional[Union[ComptimeIfExpr, Block]] = None
        end_span = then_block.span
        if self._at(TokenKind.KW_ELSE):
            self._advance()
            if self._at(TokenKind.KW_COMPTIME) and self._peek(1).kind == TokenKind.KW_IF:
                ckw = self._advance()
                self._enter_recursion()
                try:
                    else_branch = self._parse_comptime_if_expr(start_span_override=ckw.span)
                finally:
                    self._recursion_depth -= 1
            elif self._at(TokenKind.KW_IF):
                self._enter_recursion()
                try:
                    else_branch = self._parse_comptime_if_expr()
                finally:
                    self._recursion_depth -= 1
            elif self._at(TokenKind.FAT_ARROW):
                earrow = self._advance()
                est, is_eexpr = self._parse_single_inline_stmt(require_same_line_as=earrow)
                if is_eexpr:
                    assert isinstance(est, ExprStmt)
                    else_branch = Block(stmts=(), tail_expr=est.expr, span=est.span)
                else:
                    else_branch = Block(stmts=(est,), tail_expr=None, span=est.span)
            else:
                else_branch = self._parse_block()
            end_span = else_branch.span
        return ComptimeIfExpr(
            cond=cond,
            then_block=then_block,
            else_branch=else_branch,
            span=start_span.merge(end_span),
        )

    def _parse_region_expr(self) -> RegionExpr:
        kw = self._expect(TokenKind.KW_REGION)
        body = self._parse_block()
        return RegionExpr(body=body, span=kw.span.merge(body.span))

    def _parse_raw_block_expr(self) -> RawBlockExpr:
        kw = self._expect(TokenKind.KW_RAW)
        body = self._parse_block()
        return RawBlockExpr(body=body, span=kw.span.merge(body.span))

    def _parse_parallel_expr(self) -> ParallelExpr:
        kw = self._expect(TokenKind.KW_PARALLEL)
        self._expect(TokenKind.LPAREN)
        self._paren_depth += 1
        try:
            args = self._parse_arg_list()
        finally:
            self._paren_depth -= 1
        rp = self._expect(TokenKind.RPAREN)
        if len(args) != 3:
            raise ZcError.single(
                code="E1005",
                message=f"`parallel` requires 3 arguments (left, right, shared), got {len(args)}",
                span=kw.span.merge(rp.span),
            )
        return ParallelExpr(
            left=args[0],
            right=args[1],
            shared=args[2],
            span=kw.span.merge(rp.span),
        )

    def _parse_closure_expr(self) -> ClosureExpr:
        params: List[ClosureParam] = []
        if self._at(TokenKind.PIPE_PIPE):
            start_span = self._advance().span
        else:
            start_span = self._expect(TokenKind.PIPE).span
            while not self._at(TokenKind.PIPE):
                p_name = self._expect_ident_like("expected closure parameter name")
                p_ty: Optional[TypeExpr] = None
                p_end = p_name.span
                if self._at(TokenKind.COLON):
                    self._advance()
                    p_ty = self._parse_type()
                    p_end = p_ty.span
                params.append(
                    ClosureParam(
                        name=p_name.lexeme,
                        type_expr=p_ty,
                        span=p_name.span.merge(p_end),
                    )
                )
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            self._expect(TokenKind.PIPE, "expected `|` to close closure parameters")

        ret_type: Optional[TypeExpr] = None
        if self._at(TokenKind.ARROW):
            self._advance()
            ret_type = self._parse_type()

        if self._at(TokenKind.LBRACE):
            body: Expr = self._parse_block()
        else:
            body = self._parse_expr()

        return ClosureExpr(
            params=tuple(params),
            return_type=ret_type,
            body=body,
            span=start_span.merge(body.span),
        )

    def _check_bitwise_cmp_mix(self, op: str, left: Expr, right: Expr) -> None:
        if op in _CMP_OPS:
            for side in (left, right):
                if (
                    isinstance(side, BinExpr)
                    and side.op in _BITWISE_OPS
                    and id(side) not in self._paren_expr_ids
                ):
                    raise ZcError.single(
                        code="E1005",
                        message=f"ambiguous precedence mixing bitwise `{side.op}` with comparison `{op}`; parentheses are required",
                        span=left.span.merge(right.span),
                        hint=f"parenthesize the bitwise subexpression, e.g. `(a {side.op} b) {op} c`",
                    )
        elif op in _BITWISE_OPS:
            for side in (left, right):
                if id(side) in self._paren_expr_ids:
                    continue
                if isinstance(side, BinExpr) and side.op in _CMP_OPS:
                    raise ZcError.single(
                        code="E1005",
                        message=f"ambiguous precedence mixing bitwise `{op}` with comparison `{side.op}`; parentheses are required",
                        span=left.span.merge(right.span),
                        hint=f"parenthesize the bitwise subexpression, e.g. `(a {op} b) {side.op} c`",
                    )
                if isinstance(side, ChainedCmpExpr):
                    raise ZcError.single(
                        code="E1005",
                        message=f"ambiguous precedence mixing bitwise `{op}` with comparison; parentheses are required",
                        span=left.span.merge(right.span),
                        hint=f"parenthesize the bitwise subexpression, e.g. `(a {op} b) {side.ops[0]} c`",
                    )

    def _is_ternary_question(self) -> bool:
        if not self._at(TokenKind.QUESTION):
            return False
        if self._paren_depth == 0 and self._newline_before_cur():
            return False
        j = self.idx + 1
        n_toks = len(self.tokens)
        if j >= n_toks:
            return False
        t0 = self.tokens[j]
        if self._paren_depth == 0 and t0.span.start_line > self.tokens[self.idx].span.end_line:
            return False
        if t0.kind in (
            TokenKind.SEMI,
            TokenKind.RPAREN,
            TokenKind.RBRACKET,
            TokenKind.RBRACE,
            TokenKind.COMMA,
            TokenKind.DOT,
            TokenKind.FAT_ARROW,
            TokenKind.COLON,
            TokenKind.EQ,
            TokenKind.EOF,
            TokenKind.PLUS,
            TokenKind.STAR,
            TokenKind.SLASH,
            TokenKind.PERCENT,
            TokenKind.AMP,
            TokenKind.CARET,
            TokenKind.SHL,
            TokenKind.SHR,
            TokenKind.EQ_EQ,
            TokenKind.BANG_EQ,
            TokenKind.LT,
            TokenKind.LT_EQ,
            TokenKind.GT,
            TokenKind.GT_EQ,
            TokenKind.AMP_AMP,
            TokenKind.PIPE_PIPE,
            TokenKind.KW_AND,
            TokenKind.KW_OR,
            TokenKind.QUESTION_QUESTION,
            TokenKind.PLUS_PERCENT,
            TokenKind.MINUS_PERCENT,
            TokenKind.STAR_PERCENT,
            TokenKind.PLUS_PIPE,
            TokenKind.MINUS_PIPE,
            TokenKind.KW_AS,
        ) or t0.kind in _COMPOUND_ASSIGN_OPS:
            return False
        depth = 0
        q_depth = 0
        while j < n_toks:
            tk = self.tokens[j]
            k = tk.kind
            if k in (TokenKind.LPAREN, TokenKind.LBRACKET, TokenKind.LBRACE):
                depth += 1
            elif k in (TokenKind.RPAREN, TokenKind.RBRACKET, TokenKind.RBRACE):
                if depth == 0:
                    return False
                depth -= 1
            elif depth == 0:
                if k == TokenKind.QUESTION:
                    q_depth += 1
                elif k == TokenKind.COLON:
                    if q_depth == 0:
                        return True
                    q_depth -= 1
                elif k in (
                    TokenKind.SEMI,
                    TokenKind.COMMA,
                    TokenKind.FAT_ARROW,
                    TokenKind.COLON_EQ,
                    TokenKind.EQ,
                    TokenKind.EOF,
                ) or k in _COMPOUND_ASSIGN_OPS:
                    return False
                elif (
                    self._paren_depth == 0
                    and j > self.idx + 1
                    and tk.span.start_line > self.tokens[j - 1].span.end_line
                    and (
                        k
                        in (
                            TokenKind.KW_LET,
                            TokenKind.KW_CONST,
                            TokenKind.KW_RETURN,
                            TokenKind.KW_FOR,
                            TokenKind.KW_WHILE,
                            TokenKind.KW_IF,
                            TokenKind.KW_SWITCH,
                            TokenKind.KW_MATCH,
                            TokenKind.KW_STOP,
                            TokenKind.KW_BREAK,
                            TokenKind.KW_CONTINUE,
                        )
                        or (
                            self._is_ident_like(tk)
                            and j + 1 < n_toks
                            and (
                                self.tokens[j + 1].kind
                                in (TokenKind.COLON, TokenKind.COLON_EQ, TokenKind.EQ)
                                or self.tokens[j + 1].kind in _COMPOUND_ASSIGN_OPS
                            )
                        )
                    )
                ):
                    return False
            j += 1
        return False

    def _parse_range_expr(self) -> Expr:
        left = self._parse_bin_expr(0)
        if (
            not (self._paren_depth == 0 and self._newline_before_cur())
            and self._cur().kind in (TokenKind.DOT_DOT, TokenKind.DOT_DOT_EQ)
        ):
            op_tok = self._advance()
            inclusive = op_tok.kind == TokenKind.DOT_DOT_EQ
            if not inclusive and self._at(TokenKind.RBRACKET):
                # open-ended slice `a[lo..]`; the end is filled in by the index parser
                return RangeExpr(start=left, end=None, span=left.span.merge(op_tok.span))  # type: ignore[arg-type]
            right = self._parse_bin_expr(0)
            return RangeExpr(
                start=left,
                end=right,
                span=left.span.merge(right.span),
                inclusive=inclusive,
            )
        return left

    def _parse_ternary_expr(self) -> Expr:
        cond = self._parse_range_expr()
        if self._is_ternary_question():
            self._advance()  # '?'
            prev_sc = self._in_short_circuit_cond
            prev_tt = self._in_ternary_then
            self._in_short_circuit_cond = True
            self._in_ternary_then = True
            try:
                then_expr = self._parse_expr()
            finally:
                self._in_ternary_then = prev_tt
            try:
                self._expect(TokenKind.COLON, "expected `:` in ternary expression `cond ? a : b`")
                self._enter_recursion()
                try:
                    else_expr = self._parse_ternary_expr()
                finally:
                    self._recursion_depth -= 1
            finally:
                self._in_short_circuit_cond = prev_sc
            return TernaryExpr(
                cond=cond,
                then_expr=then_expr,
                else_expr=else_expr,
                span=cond.span.merge(else_expr.span),
            )
        return cond

    def _parse_pipe_expr(self) -> Expr:
        left = self._parse_ternary_expr()
        while self._at(TokenKind.PIPE_GT):
            op_tok = self._advance()
            rhs = self._parse_ternary_expr()
            if isinstance(rhs, CallExpr):
                left = CallExpr(
                    callee=rhs.callee,
                    args=(left,) + rhs.args,
                    span=left.span.merge(rhs.span),
                    turbofish_args=rhs.turbofish_args,
                )
            elif isinstance(rhs, (IdentExpr, FieldExpr, PathExpr)):
                left = CallExpr(
                    callee=rhs,
                    args=(left,),
                    span=left.span.merge(rhs.span),
                )
            else:
                raise ZcError.single(
                    code="E1005",
                    message="right-hand side of `|>` must be a function or call expression",
                    span=op_tok.span.merge(rhs.span),
                    hint="use `x |> fn_name` or `x |> fn_name(arg2, ...)`",
                )
        return left

    def _is_guard_stmt_start(self) -> bool:
        tok = self._cur()
        if tok.kind != TokenKind.IDENT or tok.lexeme != "guard":
            return False
        nxt = self._peek(1)
        if nxt.kind in (
            TokenKind.COLON_EQ,
            TokenKind.EQ,
            TokenKind.COLON,
            TokenKind.LPAREN,
            TokenKind.DOT,
            TokenKind.LBRACKET,
            TokenKind.SEMI,
            TokenKind.COMMA,
            TokenKind.RBRACE,
            TokenKind.EOF,
        ) or nxt.kind in _COMPOUND_ASSIGN_OPS:
            return False
        return True

    def _parse_guard_stmt(self) -> ExprStmt:
        gtok = self._advance()  # 'guard'
        cond = self._parse_expr_with_struct_lit(False)
        self._expect(TokenKind.KW_ELSE, "expected `else` after `guard` condition")
        else_blk = self._parse_block()
        if self._at(TokenKind.SEMI):
            self._advance()
        full_span = gtok.span.merge(else_blk.span)
        neg_cond = UnaryExpr(op="!", operand=cond, span=cond.span)
        if_expr = IfExpr(
            cond=neg_cond,
            then_block=else_blk,
            else_branch=None,
            span=full_span,
            must_diverge=True,
        )
        return ExprStmt(expr=if_expr, span=full_span)

    def _is_contextual_stmt_kw(self, *names: str) -> bool:
        tok = self._cur()
        if tok.kind != TokenKind.IDENT or tok.lexeme not in names:
            return False
        nxt = self._peek(1)
        if nxt.kind in (
            TokenKind.COLON_EQ,
            TokenKind.EQ,
            TokenKind.COLON,
            TokenKind.LPAREN,
            TokenKind.DOT,
            TokenKind.LBRACKET,
            TokenKind.SEMI,
            TokenKind.COMMA,
            TokenKind.RBRACE,
            TokenKind.EOF,
        ) or nxt.kind in _COMPOUND_ASSIGN_OPS:
            return False
        return True

    def _is_defer_stmt_start(self) -> bool:
        return self._is_contextual_stmt_kw("defer", "errdefer")

    def _parse_defer_stmt(self) -> DeferStmt:
        dkw = self._advance()
        is_err = dkw.lexeme == "errdefer"
        if self._at(TokenKind.LBRACE):
            body = self._parse_block()
            if self._at(TokenKind.SEMI):
                self._advance()
            return DeferStmt(body=body, is_errdefer=is_err, span=dkw.span.merge(body.span))
        st, _ = self._parse_single_inline_stmt(require_same_line_as=dkw)
        body = Block(stmts=(st,), tail_expr=None, span=st.span)
        return DeferStmt(body=body, is_errdefer=is_err, span=dkw.span.merge(st.span))

    def _is_ghost_stmt_start(self) -> bool:
        return self._is_contextual_stmt_kw("ghost")

    def _parse_ghost_stmt(self) -> GhostStmt:
        gkw = self._advance()
        if self._at(TokenKind.LBRACE):
            body = self._parse_block()
            if self._at(TokenKind.SEMI):
                self._advance()
            return GhostStmt(body=body, span=gkw.span.merge(body.span))
        if self._is_short_decl_start():
            st = self._parse_short_decl_stmt(())
        else:
            st, _ = self._parse_single_inline_stmt(require_same_line_as=gkw)
        body = Block(stmts=(st,), tail_expr=None, span=st.span)
        return GhostStmt(body=body, span=gkw.span.merge(st.span))

    def _parse_bin_expr(self, min_prec: int) -> Expr:
        left = self._parse_unary_expr()
        while True:
            tok = self._cur()
            if (
                self._paren_depth == 0
                and self._newline_before_cur()
                and tok.kind in (TokenKind.MINUS, TokenKind.PIPE)
            ):
                break
            prec = _BINOP_PRECEDENCE.get(tok.kind)
            if prec is None or prec < min_prec:
                break
            op_tok = self._advance()
            if op_tok.kind == TokenKind.KW_AND:
                op_str = "&&"
            elif op_tok.kind == TokenKind.KW_OR:
                op_str = "||"
            else:
                op_str = op_tok.lexeme

            if op_tok.kind in _CMP_TOKEN_KINDS:
                right = self._parse_bin_expr(7)
                self._check_bitwise_cmp_mix(op_str, left, right)
                if self._cur().kind in _CMP_TOKEN_KINDS:
                    operands: List[Expr] = [left, right]
                    ops: List[str] = [op_str]
                    while self._cur().kind in _CMP_TOKEN_KINDS:
                        op2_tok = self._advance()
                        prev_sc = self._in_short_circuit_cond
                        self._in_short_circuit_cond = True
                        try:
                            rhs2 = self._parse_bin_expr(7)
                        finally:
                            self._in_short_circuit_cond = prev_sc
                        self._check_bitwise_cmp_mix(op2_tok.lexeme, operands[-1], rhs2)
                        ops.append(op2_tok.lexeme)
                        operands.append(rhs2)
                    left = ChainedCmpExpr(
                        operands=tuple(operands),
                        ops=tuple(ops),
                        span=operands[0].span.merge(operands[-1].span),
                    )
                else:
                    left = BinExpr(
                        op=op_str,
                        left=left,
                        right=right,
                        span=left.span.merge(right.span),
                    )
            elif op_tok.kind == TokenKind.QUESTION_QUESTION:
                # Right-associative `??` parsed iteratively so flat chains never overflow recursion
                operands_qq: List[Expr] = [left]
                prev_sc = self._in_short_circuit_cond
                self._in_short_circuit_cond = True
                try:
                    operands_qq.append(self._parse_bin_expr(prec + 1))
                    while self._cur().kind == TokenKind.QUESTION_QUESTION:
                        self._advance()
                        operands_qq.append(self._parse_bin_expr(prec + 1))
                finally:
                    self._in_short_circuit_cond = prev_sc
                folded = operands_qq[-1]
                for lhs_qq in reversed(operands_qq[:-1]):
                    folded = BinExpr(
                        op="??",
                        left=lhs_qq,
                        right=folded,
                        span=lhs_qq.span.merge(folded.span),
                    )
                left = folded
            else:
                next_min = prec + 1
                is_sc_op = op_tok.kind in (
                    TokenKind.AMP_AMP,
                    TokenKind.KW_AND,
                    TokenKind.PIPE_PIPE,
                    TokenKind.KW_OR,
                )
                prev_sc = self._in_short_circuit_cond
                if is_sc_op:
                    self._in_short_circuit_cond = True
                try:
                    right = self._parse_bin_expr(next_min)
                finally:
                    self._in_short_circuit_cond = prev_sc
                self._check_bitwise_cmp_mix(op_str, left, right)
                left = BinExpr(
                    op=op_str,
                    left=left,
                    right=right,
                    span=left.span.merge(right.span),
                )
        return left

    def _parse_unary_expr(self) -> Expr:
        tok = self._cur()
        if tok.kind in (TokenKind.BANG, TokenKind.KW_NOT, TokenKind.MINUS, TokenKind.TILDE, TokenKind.AMP):
            op_tok = self._advance()
            op_str = "!" if op_tok.kind == TokenKind.KW_NOT else op_tok.lexeme
            self._enter_recursion()
            try:
                operand = self._parse_unary_expr()
            finally:
                self._recursion_depth -= 1
            return UnaryExpr(
                op=op_str,
                operand=operand,
                span=op_tok.span.merge(operand.span),
            )
        if tok.kind == TokenKind.KW_MUT:
            mut_tok = self._advance()
            inner = self._parse_postfix_expr()
            if not isinstance(inner, SubSliceExpr) or inner.is_mut:
                raise ZcError.single(
                    code="E1005",
                    message="`mut` in expression position is only allowed on sub-slice expressions `mut buf[a..b]`",
                    span=mut_tok.span.merge(inner.span),
                )
            return SubSliceExpr(
                target=inner.target,
                start=inner.start,
                end=inner.end,
                is_mut=True,
                span=mut_tok.span.merge(inner.span),
                inclusive=inner.inclusive,
            )
        return self._parse_postfix_expr()

    def _parse_turbofish_args(self) -> Tuple[Tuple[Union[TypeExpr, int], ...], SourceSpan]:
        cc = self._expect(TokenKind.COLON_COLON)
        self._expect(TokenKind.LT)
        args: List[Union[TypeExpr, int]] = []
        while not self._at(TokenKind.GT) and not self._at(TokenKind.SHR):
            if self._at(TokenKind.INT_LIT):
                itok = self._advance()
                if itok.int_suffix is not None or itok.int_value is None or itok.int_value <= 0:
                    raise ZcError.single(
                        code="E1005",
                        message="const generic turbofish argument must be a positive unsuffixed integer literal",
                        span=itok.span,
                    )
                args.append(itok.int_value)
            else:
                args.append(self._parse_type())
            if self._at(TokenKind.COMMA):
                self._advance()
            else:
                break
        gt_span = self._expect_gt()
        if not args:
            raise ZcError.single(
                code="E1005",
                message="empty turbofish argument list `::<>` is not allowed",
                span=cc.span.merge(gt_span),
            )
        return tuple(args), gt_span

    def _try_parse_bracket_generic_args(self) -> Optional[Tuple[Union[TypeExpr, int], ...]]:
        """Speculatively parse `[T, N]` generic call args ONLY when followed immediately by `(`."""
        saved_idx = self.idx
        try:
            self._expect(TokenKind.LBRACKET)
            args: List[Union[TypeExpr, int]] = []
            while not self._at(TokenKind.RBRACKET):
                if self._at(TokenKind.INT_LIT):
                    itok = self._advance()
                    if itok.int_suffix is not None or itok.int_value is None or itok.int_value <= 0:
                        self.idx = saved_idx
                        return None
                    args.append(itok.int_value)
                else:
                    args.append(self._parse_type())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            if not self._at(TokenKind.RBRACKET) or not args:
                self.idx = saved_idx
                return None
            self._advance()  # ']'
            if not self._at(TokenKind.LPAREN):
                self.idx = saved_idx
                return None
            return tuple(args)
        except ZcError:
            self.idx = saved_idx
            return None

    def _try_parse_generic_type_path_args(
        self,
    ) -> Optional[Tuple[Tuple[Union[TypeExpr, int], ...], Token]]:
        """Speculatively parse `Type[T1, ...].member(` for static associated calls on generic structs.

        Requires either >= 2 args or a single unambiguous type arg (not a bare int or bare
        unqualified non-primitive identifier) so `arr[i].method()` and `arr[0].method()` are
        never misparsed as `PathExpr`.
        """
        saved_idx = self.idx
        try:
            self._expect(TokenKind.LBRACKET)
            args: List[Union[TypeExpr, int]] = []
            while not self._at(TokenKind.RBRACKET):
                if self._at(TokenKind.INT_LIT):
                    itok = self._advance()
                    if itok.int_suffix is not None or itok.int_value is None or itok.int_value <= 0:
                        self.idx = saved_idx
                        return None
                    args.append(itok.int_value)
                else:
                    args.append(self._parse_type())
                if self._at(TokenKind.COMMA):
                    self._advance()
                else:
                    break
            if not args or not self._at(TokenKind.RBRACKET):
                self.idx = saved_idx
                return None
            self._advance()  # ']'
            if not (self._at(TokenKind.DOT) or self._at(TokenKind.COLON_COLON)):
                self.idx = saved_idx
                return None
            if not self._is_ident_like(self._peek(1)):
                self.idx = saved_idx
                return None
            after_member = self._peek(2).kind
            if after_member not in (TokenKind.LPAREN, TokenKind.LBRACKET, TokenKind.COLON_COLON):
                self.idx = saved_idx
                return None
            if len(args) == 1:
                a0 = args[0]
                if isinstance(a0, int):
                    self.idx = saved_idx
                    return None
                if isinstance(a0, NamedType) and not a0.type_args:
                    self.idx = saved_idx
                    return None
            self._advance()  # '.' or '::'
            member_tok = self._advance()
            return tuple(args), member_tok
        except ZcError:
            self.idx = saved_idx
            return None

    def _parse_postfix_expr(self) -> Expr:
        expr = self._parse_primary_expr()
        while True:
            if (
                not (self._paren_depth == 0 and self._newline_before_cur())
                and self._at(TokenKind.COLON_COLON)
                and self._peek(1).kind == TokenKind.LT
            ):
                tf_args, _ = self._parse_turbofish_args()
                self._expect(TokenKind.LPAREN, "expected `(` after turbofish arguments `::<...>`")
                prev_allow = self._allow_struct_lit
                self._allow_struct_lit = True
                self._paren_depth += 1
                try:
                    args = self._parse_arg_list()
                finally:
                    self._allow_struct_lit = prev_allow
                    self._paren_depth -= 1
                rp = self._expect(TokenKind.RPAREN)
                expr = CallExpr(
                    callee=expr,
                    args=args,
                    span=expr.span.merge(rp.span),
                    turbofish_args=tf_args,
                )
            elif not (self._paren_depth == 0 and self._newline_before_cur()) and self._at(TokenKind.LPAREN):
                self._advance()
                prev_allow = self._allow_struct_lit
                self._allow_struct_lit = True
                self._paren_depth += 1
                try:
                    args = self._parse_arg_list()
                finally:
                    self._allow_struct_lit = prev_allow
                    self._paren_depth -= 1
                rp = self._expect(TokenKind.RPAREN)
                expr = CallExpr(
                    callee=expr,
                    args=args,
                    span=expr.span.merge(rp.span),
                )
            elif not (self._paren_depth == 0 and self._newline_before_cur()) and self._at(TokenKind.LBRACKET):
                if isinstance(expr, (IdentExpr, PathExpr, FieldExpr)):
                    bg_args = self._try_parse_bracket_generic_args()
                    if bg_args is not None:
                        self._expect(TokenKind.LPAREN)
                        prev_allow = self._allow_struct_lit
                        self._allow_struct_lit = True
                        self._paren_depth += 1
                        try:
                            args = self._parse_arg_list()
                        finally:
                            self._allow_struct_lit = prev_allow
                            self._paren_depth -= 1
                        rp = self._expect(TokenKind.RPAREN)
                        expr = CallExpr(
                            callee=expr,
                            args=args,
                            span=expr.span.merge(rp.span),
                            turbofish_args=bg_args,
                        )
                        continue
                if isinstance(expr, IdentExpr):
                    gtp = self._try_parse_generic_type_path_args()
                    if gtp is not None:
                        gtp_args, member_tok = gtp
                        expr = PathExpr(
                            qualifier=expr.name,
                            member=member_tok.lexeme,
                            span=expr.span.merge(member_tok.span),
                            type_args=gtp_args,
                        )
                        continue
                self._advance()
                self._paren_depth += 1
                prev_tt = self._in_ternary_then
                self._in_ternary_then = False
                try:
                    if self._cur().kind in (TokenKind.DOT_DOT, TokenKind.DOT_DOT_EQ):
                        # open-start slice `a[..hi]`, `a[..=hi]`, or full slice `a[..]`
                        op_tok = self._advance()
                        if op_tok.kind == TokenKind.DOT_DOT and self._at(TokenKind.RBRACKET):
                            idx_expr = RangeExpr(
                                start=LitExpr(kind="int", value=0, suffix=None, span=op_tok.span),
                                end=None,  # type: ignore[arg-type]
                                span=op_tok.span,
                                inclusive=False,
                            )
                        else:
                            hi = self._parse_bin_expr(0)
                            idx_expr = RangeExpr(
                                start=LitExpr(kind="int", value=0, suffix=None, span=op_tok.span),
                                end=hi,
                                span=op_tok.span.merge(hi.span),
                                inclusive=op_tok.kind == TokenKind.DOT_DOT_EQ,
                            )
                    else:
                        idx_expr = self._parse_expr_with_struct_lit(True)
                    rb = self._expect(TokenKind.RBRACKET)
                    if isinstance(idx_expr, RangeExpr) and idx_expr.end is None:
                        if isinstance(expr, IdentExpr):
                            expr = SubSliceExpr(
                                target=expr,
                                start=idx_expr.start,
                                end=FieldExpr(target=expr, field="len", span=rb.span),
                                is_mut=False,
                                span=expr.span.merge(rb.span),
                                inclusive=False,
                            )
                        else:
                            self._open_slice_counter += 1
                            tmp_name = f"__zc_os_{self._open_slice_counter}"
                            tmp_ident = IdentExpr(name=tmp_name, span=expr.span)
                            bind_stmt = LetStmt(
                                attrs=(),
                                bind=IdentBind(mult=None, is_mut=False, name=tmp_name, span=expr.span),
                                type_expr=None,
                                init=expr,
                                span=expr.span,
                            )
                            sub_expr = SubSliceExpr(
                                target=tmp_ident,
                                start=idx_expr.start,
                                end=FieldExpr(target=tmp_ident, field="len", span=rb.span),
                                is_mut=False,
                                span=expr.span.merge(rb.span),
                                inclusive=False,
                            )
                            expr = Block(
                                stmts=(bind_stmt,),
                                tail_expr=sub_expr,
                                span=expr.span.merge(rb.span),
                            )
                    elif isinstance(idx_expr, RangeExpr):
                        expr = SubSliceExpr(
                            target=expr,
                            start=idx_expr.start,
                            end=idx_expr.end,
                            is_mut=False,
                            span=expr.span.merge(rb.span),
                            inclusive=idx_expr.inclusive,
                        )
                    else:
                        expr = IndexExpr(
                            target=expr,
                            index=idx_expr,
                            span=expr.span.merge(rb.span),
                        )
                finally:
                    self._paren_depth -= 1
                    self._in_ternary_then = prev_tt
            elif self._at(TokenKind.DOT):
                self._advance()
                member_tok = self._cur()
                if self._is_ident_like(member_tok):
                    self._advance()
                    expr = FieldExpr(
                        target=expr,
                        field=member_tok.lexeme,
                        span=expr.span.merge(member_tok.span),
                    )
                elif member_tok.kind == TokenKind.INT_LIT:
                    self._advance()
                    if member_tok.int_suffix is not None:
                        raise ZcError.single(
                            code="E1005",
                            message="tuple projection index cannot have a type suffix",
                            span=member_tok.span,
                        )
                    assert member_tok.int_value is not None
                    expr = TupleIndexExpr(
                        target=expr,
                        index=member_tok.int_value,
                        span=expr.span.merge(member_tok.span),
                    )
                else:
                    raise ZcError.single(
                        code="E1005",
                        message=f"expected field name or tuple index after `.`, found `{member_tok.lexeme or member_tok.kind.value}`",
                        span=member_tok.span,
                    )
            elif (
                not (self._paren_depth == 0 and self._newline_before_cur())
                and self._at(TokenKind.QUESTION)
                and not self._is_ternary_question()
            ):
                qtok = self._advance()
                expr = TryExpr(expr=expr, span=expr.span.merge(qtok.span))
            elif self._at(TokenKind.KW_AS):
                self._advance()
                ty = self._parse_type()
                expr = CastExpr(
                    expr=expr,
                    target_type=ty,
                    span=expr.span.merge(ty.span),
                )
            elif (
                not (self._paren_depth == 0 and self._newline_before_cur())
                and self._cur().kind == TokenKind.IDENT
                and self._cur().lexeme == "with"
                and self._peek(1).kind == TokenKind.LBRACE
            ):
                self._advance()  # 'with'
                self._advance()  # '{'
                prev_allow = self._allow_struct_lit
                self._allow_struct_lit = True
                tmp_name = f"__zc_with_{self._with_counter}"
                self._with_counter += 1
                stmts_w: List[Stmt] = [
                    LetStmt(
                        attrs=(),
                        bind=IdentBind(mult=None, is_mut=True, name=tmp_name, span=expr.span),
                        type_expr=None,
                        init=expr,
                        span=expr.span,
                    )
                ]
                seen_w: Set[str] = set()
                try:
                    while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
                        f_tok = self._expect_ident_like("expected field name in `with { ... }`")
                        if f_tok.lexeme in seen_w:
                            raise ZcError.single(
                                code="E1005",
                                message=f"duplicate field `{f_tok.lexeme}` in `with` update",
                                span=f_tok.span,
                            )
                        seen_w.add(f_tok.lexeme)
                        if self._at(TokenKind.COLON):
                            self._advance()
                            val_expr = self._parse_expr_with_struct_lit(True)
                        else:
                            val_expr = IdentExpr(name=f_tok.lexeme, span=f_tok.span)
                        stmts_w.append(
                            AssignStmt(
                                target=FieldExpr(
                                    target=IdentExpr(name=tmp_name, span=f_tok.span),
                                    field=f_tok.lexeme,
                                    span=f_tok.span,
                                ),
                                value=val_expr,
                                span=f_tok.span.merge(val_expr.span),
                            )
                        )
                        if self._at(TokenKind.COMMA):
                            self._advance()
                        else:
                            break
                finally:
                    self._allow_struct_lit = prev_allow
                rb_w = self._expect(TokenKind.RBRACE, "expected `}` to close `with { ... }`")
                full_span = expr.span.merge(rb_w.span)
                expr = Block(
                    stmts=tuple(stmts_w),
                    tail_expr=IdentExpr(name=tmp_name, span=rb_w.span),
                    span=full_span,
                )
            else:
                break
        return expr

    def _parse_arg_list(self) -> Tuple[Expr, ...]:
        args: List[Expr] = []
        while not self._at(TokenKind.RPAREN):
            if (
                self._is_ident_like(self._cur())
                and self._peek(1).kind == TokenKind.ARROW
                and self._is_ident_like(self._peek(2))
            ):
                from_tok = self._advance()
                self._advance()  # '->'
                to_tok = self._advance()
                args.append(
                    StateTransitionExpr(
                        from_state=from_tok.lexeme,
                        to_state=to_tok.lexeme,
                        span=from_tok.span.merge(to_tok.span),
                    )
                )
            else:
                args.append(self._parse_expr())
            if self._at(TokenKind.COMMA):
                self._advance()
            else:
                break
        return tuple(args)

    def _try_parse_cond_init_paren(self) -> Optional[Expr]:
        """Parse `(x := expr)`, `(x: T := expr)`, `(x = expr; cond)`, or `(x := expr; cond)` inside `if`/`while` cond."""
        if self._cond_inits_sink is None or not self._at(TokenKind.LPAREN):
            return None
        if not self._is_ident_like(self._peek(1)):
            return None
        p2 = self._peek(2).kind
        if p2 not in (TokenKind.COLON_EQ, TokenKind.EQ, TokenKind.COLON):
            return None

        saved_idx = self.idx
        lp = self._advance()  # '('
        name_tok = self._advance()
        type_expr: Optional[TypeExpr] = None
        if self._at(TokenKind.COLON):
            self._advance()
            try:
                type_expr = self._parse_type()
            except ZcError:
                self.idx = saved_idx
                return None
            if not self._at(TokenKind.COLON_EQ):
                self.idx = saved_idx
                return None

        if self._at(TokenKind.COLON_EQ):
            if self._in_short_circuit_cond:
                raise ZcError.single(
                    code="E1005",
                    message="inline condition binding `:=` cannot appear inside a short-circuited subexpression",
                    span=lp.span.merge(self._cur().span),
                    hint="use a nested `if` instead so short-circuit evaluation is preserved",
                )
            self._advance()
            saved_sink = self._cond_inits_sink
            self._cond_inits_sink = None
            self._paren_depth += 1
            try:
                init_expr = self._parse_expr_with_struct_lit(True)
            finally:
                self._cond_inits_sink = saved_sink
                self._paren_depth -= 1
            cinit = CondInit(
                kind="decl",
                name=name_tok.lexeme,
                type_expr=type_expr,
                init=init_expr,
                span=lp.span.merge(init_expr.span),
            )
            self._cond_inits_sink.append(cinit)
            if self._at(TokenKind.SEMI):
                self._advance()
                self._paren_depth += 1
                try:
                    cond_e = self._parse_expr_with_struct_lit(True)
                finally:
                    self._paren_depth -= 1
                self._expect(TokenKind.RPAREN, "expected `)` after `if`/`while` condition")
                self._paren_expr_ids.add(id(cond_e))
                return cond_e
            rp = self._expect(TokenKind.RPAREN, "expected `)` or `;` after `:=` declaration in condition")
            ident = IdentExpr(name=name_tok.lexeme, span=lp.span.merge(rp.span))
            self._bare_decl_expr_ids.add(id(ident))
            return ident

        if self._at(TokenKind.EQ):
            if self._in_short_circuit_cond:
                raise ZcError.single(
                    code="E1005",
                    message="inline condition assignment `=` cannot appear inside a short-circuited subexpression",
                    span=lp.span.merge(self._cur().span),
                    hint="use a nested `if` instead so short-circuit evaluation is preserved",
                )
            self._advance()
            saved_sink = self._cond_inits_sink
            self._cond_inits_sink = None
            self._paren_depth += 1
            try:
                init_expr = self._parse_expr_with_struct_lit(True)
            finally:
                self._cond_inits_sink = saved_sink
                self._paren_depth -= 1
            cinit = CondInit(
                kind="assign",
                name=name_tok.lexeme,
                type_expr=None,
                init=init_expr,
                span=lp.span.merge(init_expr.span),
            )
            self._cond_inits_sink.append(cinit)
            if not self._at(TokenKind.SEMI):
                raise ZcError.single(
                    code="E1005",
                    message="assignment `=` inside `if`/`while` requires `; <condition>` (e.g. `if (n = f(); n > 0)`)",
                    span=self._cur().span,
                    hint="add `; <bool_condition>` before `)`, or use `==` for comparison",
                )
            self._advance()  # ';'
            self._paren_depth += 1
            try:
                cond_e = self._parse_expr_with_struct_lit(True)
            finally:
                self._paren_depth -= 1
            self._expect(TokenKind.RPAREN, "expected `)` after `if`/`while` condition")
            self._paren_expr_ids.add(id(cond_e))
            return cond_e

        self.idx = saved_idx
        return None

    def _parse_vararray_bracket_expr(self, elem_te: TypeExpr, start_span: SourceSpan) -> Expr:
        """Parse `T[..cap]` (`VarArrayNewExpr`) or `T[..][e0, e1, ...]` (`VarArrayLitExpr`)."""
        self._expect(TokenKind.LBRACKET)
        self._expect(TokenKind.DOT_DOT)
        if self._at(TokenKind.RBRACKET):
            self._advance()
            if not self._at(TokenKind.LBRACKET):
                raise ZcError.single(
                    code="E1005",
                    message="expected `[elements...]` after `T[..]` in expression, or a capacity `T[..cap]`",
                    span=self._cur().span,
                    hint="use `T[..][e0, e1, ...]` for a VarArray literal or `T[..cap]` for a capacity-bounded VarArray",
                )
            self._advance()  # '['
            self._paren_depth += 1
            elems: List[Expr] = []
            try:
                while not self._at(TokenKind.RBRACKET):
                    elems.append(self._parse_expr_with_struct_lit(True))
                    if self._at(TokenKind.COMMA):
                        self._advance()
                    else:
                        break
            finally:
                self._paren_depth -= 1
            rb2 = self._expect(TokenKind.RBRACKET, "expected `]` to close `T[..][...]` literal")
            return VarArrayLitExpr(
                elem_type=elem_te,
                elems=tuple(elems),
                span=start_span.merge(rb2.span),
            )
        self._paren_depth += 1
        try:
            cap = self._parse_expr_with_struct_lit(True)
        finally:
            self._paren_depth -= 1
        rb = self._expect(TokenKind.RBRACKET, "expected `]` after `T[..cap]`")
        return VarArrayNewExpr(
            elem_type=elem_te,
            cap=cap,
            span=start_span.merge(rb.span),
        )

    def _parse_primary_expr(self) -> Expr:
        tok = self._cur()
        if tok.kind == TokenKind.CHAR_LIT:
            self._advance()
            assert tok.int_value is not None
            return LitExpr(
                kind="byte",
                value=tok.int_value,
                suffix="u8",
                span=tok.span,
            )

        if tok.kind == TokenKind.BYTES_LIT:
            self._advance()
            assert tok.bytes_value is not None
            return BytesLitExpr(
                value=tok.bytes_value,
                span=tok.span,
            )

        if tok.kind == TokenKind.INT_LIT:
            self._advance()
            assert tok.int_value is not None
            return LitExpr(
                kind="int",
                value=tok.int_value,
                suffix=_normalize_int_suffix(tok.int_suffix),
                span=tok.span,
            )

        if tok.kind == TokenKind.FLOAT_LIT:
            self._advance()
            assert tok.float_text is not None
            return LitExpr(
                kind="float",
                value=tok.float_text,
                suffix=tok.float_suffix,
                span=tok.span,
            )

        if tok.kind == TokenKind.KW_TRUE:
            self._advance()
            return LitExpr(kind="bool", value=True, suffix=None, span=tok.span)

        if tok.kind == TokenKind.KW_FALSE:
            self._advance()
            return LitExpr(kind="bool", value=False, suffix=None, span=tok.span)

        if tok.kind == TokenKind.KW_NONE:
            self._advance()
            return IdentExpr(name="None", span=tok.span)

        if tok.kind == TokenKind.KW_UNINIT:
            self._advance()
            return UninitExpr(span=tok.span)

        if tok.kind == TokenKind.CSTR_LIT:
            self._advance()
            assert tok.str_value is not None
            return LitExpr(
                kind="str",
                value=tok.str_value,
                suffix="cstr",
                span=tok.span,
            )

        if tok.kind == TokenKind.STR_LIT:
            self._advance()
            assert tok.str_value is not None
            raw_b = tok.bytes_value if tok.bytes_value is not None else tok.str_value.encode("utf-8")
            return BytesLitExpr(
                value=raw_b,
                span=tok.span,
                from_plain_str=True,
                str_value=tok.str_value,
            )

        # Functional casts on keyword primitive types (`i32(x)`, `i64(x)`, `u64(x)`, `bool(x)`)
        # and bounded VarArray constructor `i64[..cap]` / `u64[..cap]` / `i32[..cap]`
        if tok.kind in (TokenKind.KW_I32, TokenKind.KW_I64, TokenKind.KW_U64, TokenKind.KW_BOOL):
            if self._peek(1).kind == TokenKind.LPAREN:
                ptok = self._advance()
                self._advance()  # '('
                self._paren_depth += 1
                try:
                    arg = self._parse_expr_with_struct_lit(True)
                finally:
                    self._paren_depth -= 1
                rp = self._expect(TokenKind.RPAREN, f"expected `)` in functional cast `{ptok.lexeme}(expr)`")
                return CastExpr(
                    expr=arg,
                    target_type=PrimType(name=_PRIM_TYPE_TOKENS[ptok.kind], span=ptok.span),
                    span=ptok.span.merge(rp.span),
                )
            if self._peek(1).kind == TokenKind.LBRACKET and self._peek(2).kind == TokenKind.DOT_DOT:
                ptok = self._advance()
                elem_te = PrimType(name=_PRIM_TYPE_TOKENS[ptok.kind], span=ptok.span)
                return self._parse_vararray_bracket_expr(elem_te, ptok.span)

        # ZC 1.0 channel constructor `pipe T[N]` or `pipe T[P, N]`
        if tok.kind == TokenKind.KW_PIPE:
            saved_idx = self.idx
            try:
                pkw = self._advance()
                elem_ty = self._parse_atom_type()
                if self._at(TokenKind.LBRACKET):
                    self._advance()
                    self._paren_depth += 1
                    try:
                        first_arg = self._parse_expr_with_struct_lit(True)
                        if self._at(TokenKind.COMMA):
                            self._advance()
                            cap_arg = self._parse_expr_with_struct_lit(True)
                            rb = self._expect(TokenKind.RBRACKET)
                            return ChanNewExpr(
                                elem_type=elem_ty,
                                producers=first_arg,
                                cap=cap_arg,
                                span=pkw.span.merge(rb.span),
                            )
                        rb = self._expect(TokenKind.RBRACKET)
                        return ChanNewExpr(
                            elem_type=elem_ty,
                            producers=None,
                            cap=first_arg,
                            span=pkw.span.merge(rb.span),
                        )
                    finally:
                        self._paren_depth -= 1
            except ZcError:
                pass
            self.idx = saved_idx

        if tok.kind in (TokenKind.KW_OPTION, TokenKind.KW_RESULT):
            qtok = self._advance()
            if self._at(TokenKind.COLON_COLON) or self._at(TokenKind.DOT):
                self._advance()
            else:
                raise ZcError.single(
                    code="E1005",
                    message=f"expected `::` or `.` after `{qtok.lexeme}`",
                    span=self._cur().span,
                )
            mtok = self._expect_ident_like(f"expected member name after `{qtok.lexeme}`")
            return PathExpr(
                qualifier=qtok.lexeme,
                member=mtok.lexeme,
                span=qtok.span.merge(mtok.span),
            )

        if self._is_ident_like(tok):
            # Typed hole `_?` (exact adjacent `_` + `?` with no intervening whitespace)
            if (
                tok.kind == TokenKind.IDENT
                and tok.lexeme == "_"
                and self._peek(1).kind == TokenKind.QUESTION
                and self._peek(1).span.start_offset == tok.span.end_offset
            ):
                u_tok = self._advance()
                q_tok = self._advance()
                return HoleExpr(
                    name=None,
                    is_synth=False,
                    span=u_tok.span.merge(q_tok.span),
                )

            # Contextual typed hole `hole()` / `hole("name")` and synthesis hole `synth()` / `synth("hint")`
            if (
                tok.kind == TokenKind.IDENT
                and tok.lexeme in ("synth", "hole")
                and self._peek(1).kind == TokenKind.LPAREN
            ):
                p2 = self._peek(2)
                if p2.kind == TokenKind.RPAREN:
                    h_tok = self._advance()
                    self._advance()  # '('
                    rp = self._advance()  # ')'
                    return HoleExpr(
                        name=None,
                        is_synth=(h_tok.lexeme == "synth"),
                        span=h_tok.span.merge(rp.span),
                    )
                if p2.kind == TokenKind.STR_LIT and self._peek(3).kind == TokenKind.RPAREN:
                    h_tok = self._advance()
                    self._advance()  # '('
                    s_tok = self._advance()
                    rp = self._advance()  # ')'
                    return HoleExpr(
                        name=s_tok.str_value,
                        is_synth=(h_tok.lexeme == "synth"),
                        span=h_tok.span.merge(rp.span),
                    )

            if self._is_par_reduce_start():
                return self._parse_par_reduce_expr()
            # `sizeof(Type)` compile-time byte size
            if tok.lexeme == "sizeof" and self._peek(1).kind == TokenKind.LPAREN:
                skw = self._advance()
                self._advance()  # '('
                self._paren_depth += 1
                try:
                    ty = self._parse_type()
                finally:
                    self._paren_depth -= 1
                rp = self._expect(TokenKind.RPAREN, "expected `)` after `sizeof(Type)`")
                return SizeofExpr(target_type=ty, span=skw.span.merge(rp.span))

            # Functional casts on contextual primitive types (`u1(x)..u64(x)`, `i1(x)..i64(x)`, `f32(x)`, `f64(x)`)
            if _is_castable_prim_name(tok.lexeme) and self._peek(1).kind == TokenKind.LPAREN:
                ptok = self._advance()
                self._advance()  # '('
                self._paren_depth += 1
                try:
                    arg = self._parse_expr_with_struct_lit(True)
                finally:
                    self._paren_depth -= 1
                rp = self._expect(TokenKind.RPAREN, f"expected `)` in functional cast `{ptok.lexeme}(expr)`")
                pname = _normalize_prim_name(ptok.lexeme)
                return CastExpr(
                    expr=arg,
                    target_type=PrimType(name=pname, span=ptok.span),
                    span=ptok.span.merge(rp.span),
                )

            # Bounded VarArray constructor `T[..cap]` or literal `T[..][e0, e1, ...]`
            if (
                self._peek(1).kind == TokenKind.LBRACKET
                and self._peek(2).kind == TokenKind.DOT_DOT
                and (_is_prim_type_ident_name(tok.lexeme) or tok.lexeme[:1].isupper())
            ):
                ttok = self._advance()
                elem_te = (
                    PrimType(name=_normalize_prim_name(ttok.lexeme), span=ttok.span)
                    if _is_prim_type_ident_name(ttok.lexeme)
                    else NamedType(name=ttok.lexeme, span=ttok.span)
                )
                return self._parse_vararray_bracket_expr(elem_te, ttok.span)

            id1 = self._advance()
            if (
                not self._in_ternary_then
                and self._at(TokenKind.COLON)
                and self._peek(1).kind == TokenKind.LBRACE
            ):
                self._advance()  # ':'
                return self._parse_block(
                    label=id1.lexeme,
                    start_span_override=id1.span,
                    from_expr=True,
                )
            if self._allow_struct_lit and (
                self._at(TokenKind.LBRACKET)
                or (
                    self._at(TokenKind.COLON_COLON)
                    and self._peek(1).kind == TokenKind.LT
                )
            ):
                saved_sl_idx = self.idx
                saved_sl_tok = self.tokens[self.idx]
                sl_targs: Optional[Tuple[Union[TypeExpr, int], ...]] = None
                try:
                    if self._at(TokenKind.LBRACKET):
                        self._advance()
                        tmp_args: List[Union[TypeExpr, int]] = []
                        while not self._at(TokenKind.RBRACKET):
                            if self._at(TokenKind.INT_LIT):
                                itok = self._advance()
                                if (
                                    itok.int_suffix is not None
                                    or itok.int_value is None
                                    or itok.int_value <= 0
                                ):
                                    raise ZcError.single(
                                        code="E1005",
                                        message="invalid generic struct arg",
                                        span=itok.span,
                                    )
                                tmp_args.append(itok.int_value)
                            else:
                                tmp_args.append(self._parse_type())
                            if self._at(TokenKind.COMMA):
                                self._advance()
                            else:
                                break
                        if tmp_args and self._at(TokenKind.RBRACKET):
                            self._advance()
                            if self._at(TokenKind.LBRACE):
                                sl_targs = tuple(tmp_args)
                    else:
                        tf_args, _ = self._parse_turbofish_args()
                        if self._at(TokenKind.LBRACE):
                            sl_targs = tf_args
                except ZcError:
                    sl_targs = None
                if sl_targs is not None:
                    self._advance()  # '{'
                    fields_g: List[Tuple[str, Expr]] = []
                    while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
                        f_name = self._expect_ident_like(
                            "expected struct field name in struct literal"
                        )
                        self._expect(
                            TokenKind.COLON,
                            f"expected `:` after struct field `{f_name.lexeme}`",
                        )
                        f_val = self._parse_expr_with_struct_lit(True)
                        fields_g.append((f_name.lexeme, f_val))
                        if self._at(TokenKind.COMMA):
                            self._advance()
                        elif self._newline_before_cur():
                            continue
                        else:
                            break
                    rb = self._expect(
                        TokenKind.RBRACE, "expected `}` or `,` in struct literal"
                    )
                    return StructLitExpr(
                        name=id1.lexeme,
                        fields=tuple(fields_g),
                        span=id1.span.merge(rb.span),
                        type_args=sl_targs,
                    )
                self.idx = saved_sl_idx
                self.tokens[saved_sl_idx] = saved_sl_tok
            if self._at(TokenKind.COLON_COLON) and self._peek(1).kind != TokenKind.LT:
                self._advance()
                id2 = self._expect_ident_like("expected member/variant name after `::`")
                return PathExpr(
                    qualifier=id1.lexeme,
                    member=id2.lexeme,
                    span=id1.span.merge(id2.span),
                )
            if self._allow_struct_lit and self._at(TokenKind.LBRACE):
                self._advance()  # '{'
                fields: List[Tuple[str, Expr]] = []
                while not self._at(TokenKind.RBRACE) and not self._at(TokenKind.EOF):
                    f_name = self._expect_ident_like("expected struct field name in struct literal")
                    self._expect(TokenKind.COLON, f"expected `:` after struct field `{f_name.lexeme}`")
                    f_val = self._parse_expr_with_struct_lit(True)
                    fields.append((f_name.lexeme, f_val))
                    if self._at(TokenKind.COMMA):
                        self._advance()
                    elif self._newline_before_cur():
                        continue
                    else:
                        break
                rb = self._expect(TokenKind.RBRACE, "expected `}` or `,` in struct literal")
                return StructLitExpr(
                    name=id1.lexeme,
                    fields=tuple(fields),
                    span=id1.span.merge(rb.span),
                )
            return IdentExpr(name=id1.lexeme, span=id1.span)

        if tok.kind == TokenKind.KW_VARARRAY:
            kw = self._advance()
            self._expect(TokenKind.LT)
            elem_type = self._parse_type()
            self._expect_gt()
            if self._at(TokenKind.LPAREN):
                self._advance()
                self._paren_depth += 1
                try:
                    cap = self._parse_expr()
                finally:
                    self._paren_depth -= 1
                rp = self._expect(TokenKind.RPAREN)
                return VarArrayNewExpr(
                    elem_type=elem_type,
                    cap=cap,
                    span=kw.span.merge(rp.span),
                )
            if self._at(TokenKind.LBRACKET):
                self._advance()
                self._paren_depth += 1
                elems: List[Expr] = []
                try:
                    while not self._at(TokenKind.RBRACKET):
                        elems.append(self._parse_expr())
                        if self._at(TokenKind.COMMA):
                            self._advance()
                        else:
                            break
                finally:
                    self._paren_depth -= 1
                rb = self._expect(TokenKind.RBRACKET)
                return VarArrayLitExpr(
                    elem_type=elem_type,
                    elems=tuple(elems),
                    span=kw.span.merge(rb.span),
                )
            raise ZcError.single(
                code="E1005",
                message="expected `(cap)` or `[elements...]` after `vararray<T>`",
                span=self._cur().span,
            )

        if tok.kind == TokenKind.KW_CHAN:
            kw = self._advance()
            self._expect(TokenKind.LT)
            elem_type = self._parse_type()
            self._expect_gt()
            self._expect(TokenKind.LPAREN)
            self._paren_depth += 1
            try:
                first_arg = self._parse_expr()
                if self._at(TokenKind.COMMA):
                    self._advance()
                    cap_arg = self._parse_expr()
                    rp = self._expect(TokenKind.RPAREN)
                    return ChanNewExpr(
                        elem_type=elem_type,
                        producers=first_arg,
                        cap=cap_arg,
                        span=kw.span.merge(rp.span),
                    )
                rp = self._expect(TokenKind.RPAREN)
                return ChanNewExpr(
                    elem_type=elem_type,
                    producers=None,
                    cap=first_arg,
                    span=kw.span.merge(rp.span),
                )
            finally:
                self._paren_depth -= 1

        if tok.kind == TokenKind.LPAREN:
            cond_init_res = self._try_parse_cond_init_paren()
            if cond_init_res is not None:
                return cond_init_res
            lp = self._advance()
            if self._at(TokenKind.RPAREN):
                rp = self._advance()
                return LitExpr(
                    kind="unit",
                    value=None,
                    suffix=None,
                    span=lp.span.merge(rp.span),
                )
            self._paren_depth += 1
            prev_tt = self._in_ternary_then
            self._in_ternary_then = False
            try:
                first = self._parse_expr_with_struct_lit(True)
                if self._at(TokenKind.COMMA):
                    self._advance()
                    elems = [first]
                    while not self._at(TokenKind.RPAREN):
                        elems.append(self._parse_expr_with_struct_lit(True))
                        if self._at(TokenKind.COMMA):
                            self._advance()
                        else:
                            break
                    rp = self._expect(TokenKind.RPAREN)
                    if len(elems) < 2:
                        raise ZcError.single(
                            code="E1005",
                            message="tuple expression requires at least two elements",
                            span=lp.span.merge(rp.span),
                        )
                    return TupleExpr(elems=tuple(elems), span=lp.span.merge(rp.span))
                self._expect(TokenKind.RPAREN)
            finally:
                self._paren_depth -= 1
                self._in_ternary_then = prev_tt
            self._paren_expr_ids.add(id(first))
            return first

        if tok.kind == TokenKind.LBRACKET:
            lb = self._advance()
            if self._at(TokenKind.RBRACKET):
                raise ZcError.single(
                    code="E1005",
                    message="empty fixed-size array literal `[]` is not allowed; specify at least one element or `[val; N]`",
                    span=lb.span.merge(self._cur().span),
                )
            self._paren_depth += 1
            prev_tt = self._in_ternary_then
            self._in_ternary_then = False
            try:
                # `[..fill]` inferred-length fill initializer
                if self._at(TokenKind.DOT_DOT):
                    self._advance()
                    fill_expr = self._parse_expr_with_struct_lit(True)
                    if self._at(TokenKind.COMMA):
                        self._advance()
                        if not self._at(TokenKind.RBRACKET):
                            raise ZcError.single(
                                code="E1005",
                                message="default fill `..expr` must be the last item in an array initializer",
                                span=self._cur().span,
                            )
                    rb = self._expect(TokenKind.RBRACKET, "expected `]` after `[..expr]`")
                    return ArrayFillExpr(
                        prefix=(),
                        entries=(),
                        fill=fill_expr,
                        span=lb.span.merge(rb.span),
                    )

                first = self._parse_expr_with_struct_lit(True)
                if self._at(TokenKind.SEMI):
                    self._advance()
                    # `[val; ..]` inferred-length fill initializer
                    if self._at(TokenKind.DOT_DOT):
                        self._advance()
                        rb = self._expect(TokenKind.RBRACKET, "expected `]` to close `[val; ..]`")
                        return ArrayFillExpr(
                            prefix=(),
                            entries=(),
                            fill=first,
                            span=lb.span.merge(rb.span),
                        )
                    cnt_tok = self._cur()
                    rep_count: Union[int, str]
                    if cnt_tok.kind == TokenKind.INT_LIT:
                        self._advance()
                        if cnt_tok.int_suffix is not None or cnt_tok.int_value is None or cnt_tok.int_value <= 0:
                            raise ZcError.single(
                                code="E1005",
                                message="array repeat count `N` in `[val; N]` must be a positive unsuffixed integer literal",
                                span=cnt_tok.span,
                            )
                        rep_count = cnt_tok.int_value
                    elif self._is_ident_like(cnt_tok):
                        self._advance()
                        rep_count = cnt_tok.lexeme
                    else:
                        raise ZcError.single(
                            code="E1005",
                            message="expected positive integer, const generic parameter, or `..` in `[val; N]`",
                            span=cnt_tok.span,
                        )
                    rb = self._expect(TokenKind.RBRACKET, "expected `]` to close `[val; N]`")
                    return ArrayRepeatExpr(
                        value=first,
                        count=rep_count,
                        span=lb.span.merge(rb.span),
                    )

                prefix_elems: List[Expr] = []
                init_entries: List[ArrayInitEntry] = []
                fill_opt: Optional[Expr] = None

                def _record_item(item_expr: Expr) -> None:
                    if self._at(TokenKind.EQ):
                        self._advance()
                        val_expr = self._parse_expr_with_struct_lit(True)
                        if isinstance(item_expr, RangeExpr):
                            init_entries.append(
                                ArrayInitEntry(
                                    start=item_expr.start,
                                    end=item_expr.end,
                                    inclusive=item_expr.inclusive,
                                    value=val_expr,
                                    span=item_expr.span.merge(val_expr.span),
                                )
                            )
                        else:
                            init_entries.append(
                                ArrayInitEntry(
                                    start=item_expr,
                                    end=None,
                                    inclusive=False,
                                    value=val_expr,
                                    span=item_expr.span.merge(val_expr.span),
                                )
                            )
                    else:
                        if init_entries:
                            raise ZcError.single(
                                code="E1005",
                                message="positional array element cannot follow an indexed or range initializer entry",
                                span=item_expr.span,
                            )
                        prefix_elems.append(item_expr)

                _record_item(first)
                while self._at(TokenKind.COMMA):
                    self._advance()
                    if self._at(TokenKind.RBRACKET):
                        break
                    if fill_opt is not None:
                        raise ZcError.single(
                            code="E1005",
                            message="default fill `..expr` must be the last item in an array initializer",
                            span=self._cur().span,
                        )
                    if self._at(TokenKind.DOT_DOT):
                        self._advance()
                        fill_opt = self._parse_expr_with_struct_lit(True)
                    else:
                        nxt_expr = self._parse_expr_with_struct_lit(True)
                        _record_item(nxt_expr)
                rb = self._expect(TokenKind.RBRACKET, "expected `]` or `,` in array literal")
                if init_entries or fill_opt is not None:
                    return ArrayFillExpr(
                        prefix=tuple(prefix_elems),
                        entries=tuple(init_entries),
                        fill=fill_opt,
                        span=lb.span.merge(rb.span),
                    )
                return ArrayLitExpr(elems=tuple(prefix_elems), span=lb.span.merge(rb.span))
            finally:
                self._paren_depth -= 1
                self._in_ternary_then = prev_tt

        if tok.kind == TokenKind.LBRACE:
            return self._parse_block(from_expr=True)

        raise ZcError.single(
            code="E1005",
            message=f"expected expression, found `{tok.lexeme or tok.kind.value}`",
            span=tok.span,
        )


def _iter_pats(p: Pattern):
    yield p
    for sub in getattr(p, "args", ()) or getattr(p, "elems", ()) or ():
        if isinstance(sub, Pattern):
            yield from _iter_pats(sub)


def parse_tokens(tokens: List[Token]) -> Program:
    """Parse a pre-tokenized stream into a `Program` AST."""
    if sys.getrecursionlimit() < 16384:
        sys.setrecursionlimit(16384)
    return Parser(tokens).parse_program()


def parse_source(source: str, filename: str = "<input>") -> Program:
    """Lex and parse ZcLang source code into a `Program` AST."""
    tokens = tokenize(source, filename=filename)
    return parse_tokens(tokens)
