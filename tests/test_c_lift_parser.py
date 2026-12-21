#!/usr/bin/env python3
"""Comprehensive verification suite for ZC's Phase 9A C11/GNU C Lift Frontend.

Covers:
  1. Strict zero-float & zero-Div (`/`) AST audit on `c_lift_ast.py` and `c_lift_parser.py`.
  2. `#define` pure integer/hex/bitshift macro constant harvesting & array-dim resolution.
  3. Typedef-aware disambiguation (`MyInt *p;` vs `x * y;`, casts vs multiplication, shadowing).
  4. Real CRC32 + Adler-32 C11 parsing (`static const uint32_t TABLE[256]`, `restrict`, `<inttypes.h>`).
  5. Real ChaCha20 C11 parsing (unaligned pointer casts `*(const uint32_t *)(p + off)`, ARX, rotations).
  6. Real LZ4 block codec C11 parsing (`*dst++ = *src++`, `end - p`, `do-while`, `goto err` / `err:`).
  7. Real `malloc`/`free` Binary Search Tree (self-referential `struct Node *left, *right`, `sizeof(Node)`).
  8. Real Tagged `union` AST + `void *ctx` callback filter (nested anonymous `union`/`struct`,
     `switch` multi-case fallthrough & `default:`, `typedef int (*FilterFn)(int64_t, void *)`,
     designated initializers, compound literals, `goto cleanup`).
  9. Control flow & operator precedence torture tests (`for (i = 0, j = 0; ...)`, compound assigns,
     ternary, prefix/postfix `++`/`--`, `CFloatLit` raw string, char escapes, `#if 0`, GNU attributes).
 10. Optional `gcc -E` preprocessing (`preprocess=True`), `parse_c_file`, and `parse_c_clang_json`.
"""

from __future__ import annotations

import ast
from pathlib import Path
import shutil
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift_ast import (
    CAssign,
    CBinOp,
    CBlock,
    CBreak,
    CCall,
    CCase,
    CCast,
    CCharLit,
    CComma,
    CContinue,
    CDoWhile,
    CEmptyStmt,
    CEnumDecl,
    CExprStmt,
    CFloatLit,
    CFor,
    CFuncDecl,
    CGlobalVar,
    CGoto,
    CIdent,
    CIf,
    CIndex,
    CInitList,
    CIntLit,
    CLabel,
    CLiftUnit,
    CMacroConst,
    CMember,
    CParam,
    CReturn,
    CSizeof,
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
from zclang.c_lift_parser import (
    CLiftParseError,
    harvest_macro_constants,
    parse_c_clang_json,
    parse_c_file,
    parse_c_source,
)


# ============================================================================
# 1. Strict Zero-Float & Zero-Div AST Audit
# ============================================================================


def test_strict_zero_float_ast_audit() -> None:
    targets = (
        "zclang/c_lift_ast.py",
        "zclang/c_lift_parser.py",
    )
    for rel in targets:
        path = REPO_ROOT.joinpath(rel)
        src = path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=rel)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal found in {rel}:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found in {rel}:{node.lineno}")
            if isinstance(node, ast.Div):
                raise AssertionError(f"true-division `/` operator found in {rel}:{node.lineno}")
    print("[PASS] 1. Strict zero-float & zero-Div AST audit (c_lift_ast.py, c_lift_parser.py)")


# ============================================================================
# 2. Macro Constant Harvester & Array-Dim Resolution
# ============================================================================


def test_macro_constant_harvester() -> None:
    src = r"""
    #ifndef MY_CONSTS_H
    #define MY_CONSTS_H
    #include <stdint.h>
    #include "local_hdr.h"

    #define MASK 0xFFFFFFFFu /* 32-bit unsigned mask */
    #define SHIFT (1u << 16) // 65536
    #define BASE 65521U
    #define NEG_ERR (-1)
    #define BIG64 0xFFFFFFFFFFFFFFFFULL
    #define DERIVED \
        ((SHIFT >> 8) + 4)
    #define CAST_MASK ((uint32_t)0xFF)
    #define ROTL32(v, n) (((v) << (n)) | ((v) >> (32 - (n))))
    #define LABEL_STR "not an int"

    static const uint32_t BUF[DERIVED] = { 0 };
    #endif
    """
    includes, consts = harvest_macro_constants(src)
    assert includes == ("stdint.h", "local_hdr.h"), includes
    cmap = {c.name: c for c in consts}
    assert set(cmap.keys()) == {"MASK", "SHIFT", "BASE", "NEG_ERR", "BIG64", "DERIVED", "CAST_MASK"}, cmap.keys()
    assert cmap["MASK"].value == 0xFFFFFFFF and cmap["MASK"].is_unsigned is True and cmap["MASK"].bit_width == 32
    assert cmap["SHIFT"].value == 65536 and cmap["SHIFT"].is_unsigned is True
    assert cmap["BASE"].value == 65521 and cmap["BASE"].is_unsigned is True
    assert cmap["NEG_ERR"].value == -1 and cmap["NEG_ERR"].is_unsigned is False
    assert cmap["BIG64"].value == (1 << 64) - 1 and cmap["BIG64"].bit_width == 64
    assert cmap["DERIVED"].value == 260
    assert cmap["CAST_MASK"].value == 0xFF and cmap["CAST_MASK"].is_unsigned is True

    unit = parse_c_source(src)
    assert unit.get_macro("MASK") is not None and unit.get_macro("MASK").value == 0xFFFFFFFF
    buf = unit.get_global("BUF")
    assert buf is not None
    assert buf.type.array_dims == (260,), buf.type.array_dims
    assert buf.type.sizeof_bytes() == 260 * 4
    print("[PASS] 2. Macro constant harvester & array-dim resolution")


# ============================================================================
# 3. Typedef-Aware Disambiguation
# ============================================================================


def test_typedef_disambiguation() -> None:
    src = """
    typedef uint32_t MyInt;
    typedef int (*PredFn)(int64_t, void *);
    typedef struct Point { int32_t x; int32_t y; } Point, *PointPtr;
    typedef struct { int32_t a; int32_t b; } Pair, *PairPtr;
    typedef enum { K_A = 0, K_B = 5, K_C } Kind;

    int disambig(int x, int y, void *raw) {
        MyInt *p;
        x * y;
        MyInt cast_val = (MyInt)*p;
        int mul_val = (x)*y;
        {
            int MyInt = 7;
            MyInt * y;
        }
        MyInt *q = (MyInt *)raw;
        Point pt;
        PointPtr pptr = &pt;
        Pair pr;
        PairPtr prp = &pr;
        PredFn fn = 0;
        Kind k = K_C;
        return (int)cast_val + mul_val + (q != 0) + (pptr != 0) + (prp != 0) + (fn != 0) + (int)k;
    }
    """
    unit = parse_c_source(src)
    fn = unit.get_func("disambig")
    assert fn is not None and fn.body is not None
    stmts = fn.body.stmts

    # 1. `MyInt *p;` MUST be a CVarDecl with ptr_depth=1, kind="u32"
    assert isinstance(stmts[0], CVarDecl), stmts[0]
    assert stmts[0].name == "p"
    assert stmts[0].type.kind == "u32" and stmts[0].type.ptr_depth == 1

    # 2. `x * y;` MUST be a CExprStmt(CBinOp("*", x, y))
    assert isinstance(stmts[1], CExprStmt), stmts[1]
    assert isinstance(stmts[1].expr, CBinOp) and stmts[1].expr.op == "*"
    assert isinstance(stmts[1].expr.left, CIdent) and stmts[1].expr.left.name == "x"
    assert isinstance(stmts[1].expr.right, CIdent) and stmts[1].expr.right.name == "y"

    # 3. `(MyInt)*p` MUST be CCast(u32, CUnaryOp("*", p))
    assert isinstance(stmts[2], CVarDecl) and isinstance(stmts[2].init, CCast)
    assert stmts[2].init.target_type.kind == "u32" and stmts[2].init.target_type.ptr_depth == 0
    assert isinstance(stmts[2].init.expr, CUnaryOp) and stmts[2].init.expr.op == "*"

    # 4. `(x)*y` MUST be CBinOp("*", x, y)
    assert isinstance(stmts[3], CVarDecl) and isinstance(stmts[3].init, CBinOp)
    assert stmts[3].init.op == "*"

    # 5. Inner shadowed block: `int MyInt = 7; MyInt * y;` MUST be multiplication!
    inner_blk = stmts[4]
    assert isinstance(inner_blk, CBlock) and len(inner_blk.stmts) == 2
    assert isinstance(inner_blk.stmts[0], CVarDecl) and inner_blk.stmts[0].name == "MyInt"
    assert isinstance(inner_blk.stmts[1], CExprStmt) and isinstance(inner_blk.stmts[1].expr, CBinOp)
    assert inner_blk.stmts[1].expr.op == "*"

    # 6. Outer scope restored: `MyInt *q = (MyInt *)raw;` MUST be CVarDecl again!
    assert isinstance(stmts[5], CVarDecl) and stmts[5].name == "q" and stmts[5].type.ptr_depth == 1
    assert isinstance(stmts[5].init, CCast) and stmts[5].init.target_type.ptr_depth == 1

    # 7. Anonymous typedef struct promoted for BOTH Pair and PairPtr
    pair_decl = unit.get_struct("Pair")
    assert pair_decl is not None and len(pair_decl.fields) == 2
    pair_ptr_td = unit.get_typedef("PairPtr")
    assert pair_ptr_td is not None and pair_ptr_td.target.kind == "struct"
    assert pair_ptr_td.target.name == "Pair" and pair_ptr_td.target.ptr_depth == 1

    # 8. PredFn function-pointer typedef
    pred_td = unit.get_typedef("PredFn")
    assert pred_td is not None and pred_td.target.is_fn_ptr
    assert pred_td.target.ret is not None and pred_td.target.ret.kind == "i32"
    assert len(pred_td.target.params) == 2
    assert pred_td.target.params[0].kind == "i64"
    assert pred_td.target.params[1].is_void_ptr

    # 9. Enum auto-increment check
    kind_enum = unit.get_enum("Kind")
    assert kind_enum is not None
    assert [(it.name, it.resolved_value) for it in kind_enum.items] == [
        ("K_A", 0),
        ("K_B", 5),
        ("K_C", 6),
    ]
    print("[PASS] 3. Typedef-aware disambiguation (decl vs mul, cast vs mul, shadowing, fn-ptr)")


# ============================================================================
# 4. Real CRC32 & Adler-32 C11 Source
# ============================================================================


def test_parse_crc32_adler32() -> None:
    src = r"""
    #include <stdint.h>
    #include <stddef.h>
    #include <stdio.h>
    #include <inttypes.h>

    #define CRC32_POLY 0xEDB88320u
    #define CRC32_INIT 0xFFFFFFFFu
    #define MOD_ADLER 65521u
    #define ADLER_NMAX 5552u

    static const uint32_t CRC32_MINI[16] = {
        0x00000000u, 0x77073096u, 0xEE0E612Cu, 0x990951BAu,
        0x076DC419u, 0x706AF48Fu, 0xE963A535u, 0x9E6495A3u,
        0x0EDB8832u, 0x79DCB8A4u, 0xE0D5E91Eu, 0x97D2D988u,
        0x09B64C2Bu, 0x7EB17CBDu, 0xE7B82D07u, 0x90BF1D91u,
    };

    static int64_t call_counter = 0;

    uint32_t crc32_compute(const uint8_t *restrict data, size_t len) {
        uint32_t crc = CRC32_INIT;
        call_counter += 1;
        for (size_t i = 0; i < len; i++) {
            uint32_t byte = (uint32_t)data[i];
            crc ^= byte;
            for (int b = 0; b < 8; b++) {
                uint32_t mask = -(crc & 1u);
                crc = (crc >> 1) ^ (CRC32_POLY & mask);
            }
        }
        return ~crc;
    }

    uint32_t adler32_compute(const uint8_t *restrict buf, size_t len) {
        uint32_t s1 = 1u;
        uint32_t s2 = 0u;
        const uint8_t *p = buf;
        const uint8_t *end = buf + len;
        while (p < end) {
            s1 = (s1 + (uint32_t)(*p++)) % MOD_ADLER;
            s2 = (s2 + s1) % MOD_ADLER;
        }
        return (s2 << 16) | s1;
    }

    int main(void) {
        const uint8_t msg[] = "123456789";
        uint32_t c = crc32_compute(msg, 9);
        uint32_t a = adler32_compute(msg, 9);
        printf("crc=0x%08" PRIx32 " adler=0x%08" PRIx32 " n=%" PRId64 "\n", c, a, call_counter);
        return 0;
    }
    """
    unit = parse_c_source(src, filename="crc32_adler32.c")
    assert len(unit.macro_consts) == 4
    assert unit.get_macro("CRC32_POLY").value == 0xEDB88320
    assert unit.get_macro("MOD_ADLER").value == 65521

    tbl = unit.get_global("CRC32_MINI")
    assert tbl is not None and tbl.is_static and tbl.is_const
    assert tbl.type.kind == "u32" and tbl.type.array_dims == (16,)
    assert isinstance(tbl.init, CInitList) and len(tbl.init.items) == 16

    st = unit.get_global("call_counter")
    assert st is not None and st.is_static and not st.is_const and st.type.kind == "i64"

    crc_fn = unit.get_func("crc32_compute")
    assert crc_fn is not None and crc_fn.ret_type.kind == "u32"
    assert len(crc_fn.params) == 2
    p0 = crc_fn.params[0]
    assert p0.name == "data" and p0.type.kind == "u8" and p0.type.ptr_depth == 1
    assert p0.type.is_const is True and p0.type.is_restrict is True
    assert crc_fn.params[1].type.kind == "usize"

    main_fn = unit.get_func("main")
    assert main_fn is not None and len(main_fn.params) == 0
    # Verify `<inttypes.h>` string concatenation parsed cleanly!
    printf_stmt = main_fn.body.stmts[3]
    assert isinstance(printf_stmt, CExprStmt) and isinstance(printf_stmt.expr, CCall)
    fmt_arg = printf_stmt.expr.args[0]
    assert isinstance(fmt_arg, CStrLit) and "crc=0x%08x" in fmt_arg.value and "%lld" in fmt_arg.value
    print("[PASS] 4. Real CRC32 & Adler-32 C11 parsing")


# ============================================================================
# 5. Real ChaCha20 Wire Cast & ARX C11 Source
# ============================================================================


def test_parse_chacha20() -> None:
    src = """
    #include <stdint.h>
    #include <stddef.h>
    #include <string.h>

    static inline uint32_t rotl32(uint32_t v, int n) {
        return (v << n) | (v >> (32 - n));
    }

    static inline uint32_t load32_le(const uint8_t *p, size_t off) {
        return *(const uint32_t *)(p + off);
    }

    static inline void quarter_round(uint32_t *s, int a, int b, int c, int d) {
        s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 16);
        s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 12);
        s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 8);
        s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 7);
    }

    void chacha20_block(uint8_t out[64], const uint32_t in_state[16]) {
        uint32_t x[16];
        memcpy(x, in_state, sizeof(x));
        for (int i = 0; i < 10; i++) {
            quarter_round(x, 0, 4, 8, 12);
            quarter_round(x, 1, 5, 9, 13);
            quarter_round(x, 2, 6, 10, 14);
            quarter_round(x, 3, 7, 11, 15);
            quarter_round(x, 0, 5, 10, 15);
            quarter_round(x, 1, 6, 11, 12);
            quarter_round(x, 2, 7, 8, 13);
            quarter_round(x, 3, 4, 9, 14);
        }
        for (int i = 0; i < 16; i++) {
            uint32_t v = x[i] + in_state[i];
            out[i * 4 + 0] = (uint8_t)(v & 0xFFu);
            out[i * 4 + 1] = (uint8_t)((v >> 8) & 0xFFu);
            out[i * 4 + 2] = (uint8_t)((v >> 16) & 0xFFu);
            out[i * 4 + 3] = (uint8_t)((v >> 24) & 0xFFu);
        }
    }
    """
    unit = parse_c_source(src, filename="chacha20.c")
    rotl = unit.get_func("rotl32")
    assert rotl is not None and rotl.is_static and rotl.is_inline

    ld = unit.get_func("load32_le")
    assert ld is not None and ld.body is not None
    ret = ld.body.stmts[0]
    assert isinstance(ret, CReturn)
    # Verify `*(const uint32_t *)(p + off)` exact AST shape!
    assert isinstance(ret.value, CUnaryOp) and ret.value.op == "*" and not ret.value.is_postfix
    cast = ret.value.operand
    assert isinstance(cast, CCast)
    assert cast.target_type.kind == "u32" and cast.target_type.ptr_depth == 1 and cast.target_type.is_const
    assert isinstance(cast.expr, CBinOp) and cast.expr.op == "+"

    blk = unit.get_func("chacha20_block")
    assert blk is not None
    assert blk.params[0].type.array_dims == (64,)
    assert blk.params[1].type.array_dims == (16,) and blk.params[1].type.is_const
    print("[PASS] 5. Real ChaCha20 C11 parsing (wire cast, ARX, rotations)")


# ============================================================================
# 6. Real LZ4 Block Codec (`*dst++ = *src++`, `end - p`, `do-while`, `goto err`)
# ============================================================================


def test_parse_lz4_block() -> None:
    src = """
    #include <stdint.h>
    #include <stddef.h>

    int64_t lz4_decompress_block(
        const uint8_t *restrict src, size_t src_len,
        uint8_t *restrict dst, size_t dst_cap
    ) {
        const uint8_t *ip = src;
        const uint8_t *iend = src + src_len;
        uint8_t *op = dst;
        uint8_t *oend = dst + dst_cap;

        while (ip < iend) {
            uint32_t token = (uint32_t)(*ip++);
            size_t lit_len = (size_t)(token >> 4);
            if (lit_len == 15) {
                uint8_t s;
                do {
                    if (ip >= iend) goto err;
                    s = *ip++;
                    lit_len += (size_t)s;
                } while (s == 255);
            }
            if ((size_t)(iend - ip) < lit_len || (size_t)(oend - op) < lit_len) {
                goto err;
            }
            while (lit_len-- > 0) {
                *op++ = *ip++;
            }
            if (ip >= iend) break;
            if ((size_t)(iend - ip) < 2) goto err;
            uint32_t offset = (uint32_t)ip[0] | ((uint32_t)ip[1] << 8);
            ip += 2;
            if (offset == 0 || (size_t)(op - dst) < (size_t)offset) goto err;
            size_t match_len = (size_t)(token & 0x0Fu) + 4;
            if ((token & 0x0Fu) == 15) {
                uint8_t s;
                do {
                    if (ip >= iend) goto err;
                    s = *ip++;
                    match_len += (size_t)s;
                } while (s == 255);
            }
            if ((size_t)(oend - op) < match_len) goto err;
            const uint8_t *ref = op - offset;
            while (match_len-- > 0) {
                *op++ = *ref++;
            }
        }
        return (int64_t)(op - dst);

    err:
        return -1;
    }
    """
    unit = parse_c_source(src, filename="lz4_block.c")
    fn = unit.get_func("lz4_decompress_block")
    assert fn is not None and fn.body is not None

    # Find `*op++ = *ip++`, `CDoWhile`, `CGoto("err")`, `CLabel("err")`
    found_cursor_copy = False
    found_do_while = False
    goto_count = 0
    found_err_label = False

    def walk_stmt(s: object) -> None:
        nonlocal found_cursor_copy, found_do_while, goto_count, found_err_label
        if isinstance(s, CBlock):
            for st in s.stmts:
                walk_stmt(st)
        elif isinstance(s, CIf):
            walk_stmt(s.then_branch)
            if s.else_branch is not None:
                walk_stmt(s.else_branch)
        elif isinstance(s, CWhile):
            walk_stmt(s.body)
        elif isinstance(s, CDoWhile):
            found_do_while = True
            walk_stmt(s.body)
        elif isinstance(s, CGoto):
            if s.label == "err":
                goto_count += 1
        elif isinstance(s, CLabel):
            if s.name == "err":
                found_err_label = True
            if s.stmt is not None:
                walk_stmt(s.stmt)
        elif isinstance(s, CExprStmt):
            e = s.expr
            if (
                isinstance(e, CAssign)
                and e.op == "="
                and isinstance(e.target, CUnaryOp)
                and e.target.op == "*"
                and isinstance(e.target.operand, CUnaryOp)
                and e.target.operand.op == "++"
                and e.target.operand.is_postfix
                and isinstance(e.value, CUnaryOp)
                and e.value.op == "*"
                and isinstance(e.value.operand, CUnaryOp)
                and e.value.operand.op == "++"
                and e.value.operand.is_postfix
            ):
                found_cursor_copy = True

    walk_stmt(fn.body)
    assert found_cursor_copy, "Did not find `*op++ = *ip++` cursor copy AST"
    assert found_do_while, "Did not find `do { ... } while (...);`"
    assert goto_count == 6, f"Expected 6 `goto err`, got {goto_count}"
    assert found_err_label, "Did not find `err:` label"
    print("[PASS] 6. Real LZ4 block codec parsing (`*op++ = *ip++`, `do-while`, `goto err`)")


# ============================================================================
# 7. Real `malloc`/`free` Binary Search Tree (Self-Referential Struct)
# ============================================================================


def test_parse_malloc_bst() -> None:
    src = """
    #include <stdint.h>
    #include <stdlib.h>

    typedef struct Node {
        int64_t key;
        int64_t val;
        struct Node *left, *right;
        struct Node *next;
    } Node;

    Node *bst_insert(Node *root, int64_t key, int64_t val) {
        if (root == NULL) {
            Node *n = (Node *)malloc(sizeof(Node));
            if (n == NULL) return NULL;
            n->key = key;
            n->val = val;
            n->left = NULL;
            n->right = NULL;
            n->next = NULL;
            return n;
        }
        if (key < root->key) {
            root->left = bst_insert(root->left, key, val);
        } else if (key > root->key) {
            root->right = bst_insert(root->right, key, val);
        } else {
            root->val = val;
        }
        return root;
    }

    int64_t bst_sum(const Node *root) {
        if (root == NULL) return 0;
        return root->val + bst_sum(root->left) + bst_sum(root->right);
    }

    void bst_free(Node *root) {
        if (root == NULL) return;
        bst_free(root->left);
        bst_free(root->right);
        free(root);
    }
    """
    unit = parse_c_source(src, filename="bst.c")
    node_st = unit.get_struct("Node")
    assert node_st is not None and not node_st.is_forward
    fmap = {f.name: f.type for f in node_st.fields}
    assert list(fmap.keys()) == ["key", "val", "left", "right", "next"]
    assert fmap["key"].kind == "i64" and fmap["key"].ptr_depth == 0
    for pname in ("left", "right", "next"):
        assert fmap[pname].kind == "struct" and fmap[pname].name == "Node" and fmap[pname].ptr_depth == 1

    ins = unit.get_func("bst_insert")
    assert ins is not None
    assert ins.ret_type.kind == "struct" and ins.ret_type.name == "Node" and ins.ret_type.ptr_depth == 1
    assert ins.params[0].type.kind == "struct" and ins.params[0].type.ptr_depth == 1

    # Check `malloc(sizeof(Node))`
    if_null = ins.body.stmts[0]
    assert isinstance(if_null, CIf) and isinstance(if_null.then_branch, CBlock)
    decl_n = if_null.then_branch.stmts[0]
    assert isinstance(decl_n, CVarDecl) and isinstance(decl_n.init, CCast)
    call_malloc = decl_n.init.expr
    assert isinstance(call_malloc, CCall) and isinstance(call_malloc.callee, CIdent)
    assert call_malloc.callee.name == "malloc"
    sz = call_malloc.args[0]
    assert isinstance(sz, CSizeof) and sz.target_type is not None
    assert sz.target_type.kind == "struct" and sz.target_type.name == "Node"
    print("[PASS] 7. Real malloc/free BST parsing (self-referential struct, sizeof(Node))")


# ============================================================================
# 8. Real Tagged Union + Nested Anonymous Struct + `void *ctx` Callback + Switch
# ============================================================================


def test_parse_tagged_union_and_callbacks() -> None:
    src = """
    #include <stdint.h>
    #include <stddef.h>

    typedef enum {
        K_INT = 0,
        K_ADD = 1,
        K_SUB = 2,
        K_MUL = 3,
        K_NEG = 4,
    } ExprKind;

    typedef struct {
        ExprKind kind;
        union {
            int64_t imm;
            struct {
                int32_t lhs, rhs;
            } bin;
            int32_t child;
        } u;
    } Expr;

    typedef int (*FilterFn)(int64_t, void *);

    int64_t eval_expr(const Expr *nodes, int32_t idx, int *err_out) {
        int64_t res = 0;
        if (idx < 0) {
            *err_out = 1;
            goto cleanup;
        }
        const Expr *e = &nodes[idx];
        switch (e->kind) {
        case K_INT:
            res = e->u.imm;
            break;
        case K_ADD:
        case K_SUB: {
            int64_t a = eval_expr(nodes, e->u.bin.lhs, err_out);
            int64_t b = eval_expr(nodes, e->u.bin.rhs, err_out);
            res = (e->kind == K_ADD) ? (a + b) : (a - b);
            break;
        }
        case K_MUL:
            res = eval_expr(nodes, e->u.bin.lhs, err_out) * eval_expr(nodes, e->u.bin.rhs, err_out);
            break;
        case K_NEG:
            res = -eval_expr(nodes, e->u.child, err_out);
            break;
        default:
            *err_out = 2;
            goto cleanup;
        }
        return res;

    cleanup:
        return 0;
    }

    size_t count_matching(const int64_t *arr, size_t n, FilterFn pred, void *ctx) {
        size_t hits = 0;
        for (size_t i = 0; i < n; i++) {
            if (pred(arr[i], ctx)) hits++;
        }
        return hits;
    }

    size_t count_inline_cb(const int64_t *arr, size_t n, int (*pred)(int64_t, void *), void *ctx) {
        Expr sample = (Expr){ .kind = K_ADD, .u = { .bin = { .lhs = 0, .rhs = 1 } } };
        (void)sample;
        return count_matching(arr, n, pred, ctx);
    }
    """
    unit = parse_c_source(src, filename="tagged_union.c")

    # Verify enum
    ek = unit.get_enum("ExprKind")
    assert ek is not None and len(ek.items) == 5
    assert ek.items[4].name == "K_NEG" and ek.items[4].resolved_value == 4

    # Verify nested anonymous union + nested anonymous struct inside Expr
    expr_st = unit.get_struct("Expr")
    assert expr_st is not None and len(expr_st.fields) == 2
    assert expr_st.fields[0].name == "kind" and expr_st.fields[0].type.kind == "enum"
    u_field = expr_st.fields[1]
    assert u_field.name == "u" and u_field.type.kind == "union"
    assert len(u_field.type.inline_fields) == 3
    ufmap = {f.name: f for f in u_field.type.inline_fields}
    assert ufmap["imm"].type.kind == "i64"
    assert ufmap["bin"].type.kind == "struct"
    assert [(f.name, f.type.kind) for f in ufmap["bin"].type.inline_fields] == [
        ("lhs", "i32"),
        ("rhs", "i32"),
    ]
    assert ufmap["child"].type.kind == "i32"

    # Verify switch multi-case fallthrough & default:
    ev_fn = unit.get_func("eval_expr")
    assert ev_fn is not None and ev_fn.body is not None
    sw = ev_fn.body.stmts[3]
    assert isinstance(sw, CSwitch)
    assert len(sw.cases) == 6
    assert sw.cases[1].falls_through is True and len(sw.cases[1].stmts) == 0  # K_ADD -> K_SUB
    assert sw.cases[2].falls_through is False  # K_SUB has break
    assert sw.cases[5].is_default is True
    grouped = sw.grouped_cases()
    assert len(grouped) == 5
    assert len(grouped[1][0]) == 2  # K_ADD and K_SUB grouped together!

    # Verify FilterFn parameter & inline fn-ptr parameter
    cm = unit.get_func("count_matching")
    assert cm is not None
    pred_param = cm.params[2]
    assert pred_param.name == "pred" and pred_param.type.is_fn_ptr
    assert pred_param.type.name == "FilterFn"
    assert pred_param.type.ret is not None and pred_param.type.ret.kind == "i32"
    assert [p.kind for p in pred_param.type.params] == ["i64", "void"]
    assert cm.params[3].type.is_void_ptr

    cic = unit.get_func("count_inline_cb")
    assert cic is not None
    inline_pred = cic.params[2]
    assert inline_pred.name == "pred" and inline_pred.type.is_fn_ptr
    assert inline_pred.type.ret is not None and inline_pred.type.ret.kind == "i32"
    assert len(inline_pred.type.params) == 2

    # Verify compound literal + designated initializers
    sample_decl = cic.body.stmts[0]
    assert isinstance(sample_decl, CVarDecl) and isinstance(sample_decl.init, CInitList)
    assert sample_decl.init.target_type is not None and sample_decl.init.target_type.name == "Expr"
    assert sample_decl.init.designators == (".kind", ".u")
    print("[PASS] 8. Real tagged union + nested anon struct/union + void* ctx callback + switch")


# ============================================================================
# 9. Control Flow, Operators, Raw Float Lit, Char Escapes, `#if 0`, GNU Attrs
# ============================================================================


def test_control_flow_and_operators_torture() -> None:
    src = r"""
    #include <stdint.h>

    _Static_assert(sizeof(uint32_t) == 4, "u32 must be 4 bytes");

    #if 0
    this is dead invalid C syntax @@@ $$$ that must be skipped cleanly!
    #endif

    __attribute__((unused))
    static int torture(int n, uint32_t *arr) {
        int i, j;
        uint32_t acc = 0;
        for (i = 0, j = n; i < j; i++, --j) {
            acc += arr[i];
            acc -= 1u;
            acc *= 3u;
            acc /= 2u;
            acc %= 1000u;
            acc &= 0xFFFFu;
            acc |= 0x10u;
            acc ^= 0x55u;
            acc <<= 1;
            acc >>= 1;
            if (acc == 0) continue;
            if (acc > 900) break;
        }
        char nl = '\n';
        char nul = '\0';
        char hex = '\x7f';
        const char *s = "hello " "world";
        double pi = 3.14159;
        float half = 0.5f;
        size_t sz1 = sizeof(uint64_t);
        size_t sz2 = sizeof *arr;
        int r = (acc > 10) ? (int)acc : (int)(sz1 + sz2 + (size_t)nl + (size_t)nul + (size_t)hex);
        (void)s; (void)pi; (void)half;
        return r;
    }
    """
    unit = parse_c_source(src, filename="torture.c")
    macos_sfile = parse_c_source(
        "struct __sFILE_like { int (* _Nullable _close)(void *); char * _Nonnull _p; };",
        filename="macos_stdio_nullability.c",
    )
    assert macos_sfile.get_struct("__sFILE_like") is not None
    fn = unit.get_func("torture")
    assert fn is not None and fn.body is not None

    # `for (i = 0, j = n; i < j; i++, --j)`
    for_stmt = fn.body.stmts[3]
    assert isinstance(for_stmt, CFor)
    assert isinstance(for_stmt.init, CComma) and len(for_stmt.init.exprs) == 2
    assert isinstance(for_stmt.step, CComma) and len(for_stmt.step.exprs) == 2
    assert isinstance(for_stmt.step.exprs[0], CUnaryOp) and for_stmt.step.exprs[0].is_postfix is True
    assert isinstance(for_stmt.step.exprs[1], CUnaryOp) and for_stmt.step.exprs[1].is_postfix is False

    # All 10 compound assignments inside loop body
    assert isinstance(for_stmt.body, CBlock)
    ops_seen = [
        st.expr.op for st in for_stmt.body.stmts if isinstance(st, CExprStmt) and isinstance(st.expr, CAssign)
    ]
    assert ops_seen == ["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="], ops_seen

    # Char escapes & string concatenation
    nl_decl = fn.body.stmts[4]
    nul_decl = fn.body.stmts[5]
    hex_decl = fn.body.stmts[6]
    s_decl = fn.body.stmts[7]
    assert isinstance(nl_decl, CVarDecl) and isinstance(nl_decl.init, CCharLit) and nl_decl.init.value == 10
    assert isinstance(nul_decl, CVarDecl) and isinstance(nul_decl.init, CCharLit) and nul_decl.init.value == 0
    assert isinstance(hex_decl, CVarDecl) and isinstance(hex_decl.init, CCharLit) and hex_decl.init.value == 0x7F
    assert isinstance(s_decl, CVarDecl) and isinstance(s_decl.init, CStrLit) and s_decl.init.value == "hello world"

    # CFloatLit kept strictly as raw string (ZERO Python float!)
    pi_decl = fn.body.stmts[8]
    half_decl = fn.body.stmts[9]
    assert isinstance(pi_decl, CVarDecl) and isinstance(pi_decl.init, CFloatLit)
    assert pi_decl.init.raw == "3.14159" and pi_decl.init.is_f32 is False
    assert isinstance(half_decl, CVarDecl) and isinstance(half_decl.init, CFloatLit)
    assert half_decl.init.raw == "0.5f" and half_decl.init.is_f32 is True

    # sizeof(Type) and sizeof *arr
    sz1_decl = fn.body.stmts[10]
    sz2_decl = fn.body.stmts[11]
    assert isinstance(sz1_decl, CVarDecl) and isinstance(sz1_decl.init, CSizeof)
    assert sz1_decl.init.target_type is not None and sz1_decl.init.target_type.kind == "u64"
    assert isinstance(sz2_decl, CVarDecl) and isinstance(sz2_decl.init, CSizeof)
    assert sz2_decl.init.target_type is None and isinstance(sz2_decl.init.expr, CUnaryOp)

    # Ternary
    r_decl = fn.body.stmts[12]
    assert isinstance(r_decl, CVarDecl) and isinstance(r_decl.init, CTernary)
    print("[PASS] 9. Control flow, operators, raw float lit, char escapes, #if 0, GNU attrs")


# ============================================================================
# 10. Live `gcc -E` Preprocessing, `parse_c_file`, and `parse_c_clang_json`
# ============================================================================


def test_gcc_preprocess_and_clang_json() -> None:
    src = """
    #include <stdint.h>
    #include <stddef.h>
    #include <stdbool.h>

    #define ROTL32(v, n) (((v) << (n)) | ((v) >> (32 - (n))))
    #define MAGIC_SEED 0x9E3779B9u

    uint32_t mix_hash(uint32_t x, const uint8_t *p, size_t n, bool active) {
        if (p == NULL || n == SIZE_MAX || active == false) return 0u;
        x ^= MAGIC_SEED;
        return ROTL32(x, 13);
    }
    """
    if shutil.which("gcc") is not None:
        unit = parse_c_source(src, filename="mix_hash.c", preprocess=True)
        # Macro constant was harvested BEFORE gcc -E expanded it!
        assert unit.get_macro("MAGIC_SEED") is not None
        assert unit.get_macro("MAGIC_SEED").value == 0x9E3779B9
        fn = unit.get_func("mix_hash")
        assert fn is not None and fn.body is not None
        # Verify `p == NULL || n == SIZE_MAX || active == false` survived gcc -E linemarkers!
        assert isinstance(fn.body.stmts[0], CIf)
        # `ROTL32(x, 13)` was expanded by gcc -E into a CBinOp("|", ...)
        ret = fn.body.stmts[2]
        assert isinstance(ret, CReturn) and isinstance(ret.value, CBinOp) and ret.value.op == "|"

        # Test `parse_c_file` with both preprocess=False and preprocess=True
        with tempfile.TemporaryDirectory(prefix="zc_lift_test_") as td:
            fp = Path(td).joinpath("sample.c")
            fp.write_text(src, encoding="utf-8")
            u_standalone = parse_c_file(fp, preprocess=False)
            u_pp = parse_c_file(fp, preprocess=True)
            assert u_standalone.get_func("mix_hash") is not None
            assert u_pp.get_func("mix_hash") is not None

    # Test Clang JSON AST converter (`parse_c_clang_json`) without requiring clang binary
    sample_clang_ast = {
        "kind": "TranslationUnitDecl",
        "inner": [
            {
                "kind": "TypedefDecl",
                "name": "Word32",
                "type": {"qualType": "uint32_t"},
            },
            {
                "kind": "EnumDecl",
                "name": "Status",
                "inner": [
                    {"kind": "EnumConstantDecl", "name": "ST_OK"},
                    {"kind": "EnumConstantDecl", "name": "ST_ERR"},
                ],
            },
            {
                "kind": "RecordDecl",
                "tagUsed": "struct",
                "name": "Pair",
                "completeDefinition": True,
                "inner": [
                    {"kind": "FieldDecl", "name": "a", "type": {"qualType": "Word32"}},
                    {"kind": "FieldDecl", "name": "b", "type": {"qualType": "const uint8_t *restrict"}},
                ],
            },
            {
                "kind": "FunctionDecl",
                "name": "sum_pair",
                "type": {"qualType": "uint32_t (const struct Pair *)"},
                "inner": [
                    {"kind": "ParmVarDecl", "name": "p", "type": {"qualType": "const struct Pair *"}},
                ],
            },
        ],
    }
    cu = parse_c_clang_json(sample_clang_ast, filename="clang_sample.c")
    assert cu.get_typedef("Word32") is not None and cu.get_typedef("Word32").target.kind == "u32"
    assert cu.get_enum("Status") is not None and len(cu.get_enum("Status").items) == 2
    pst = cu.get_struct("Pair")
    assert pst is not None and len(pst.fields) == 2
    assert pst.fields[0].type.kind == "u32"
    assert pst.fields[1].type.kind == "u8" and pst.fields[1].type.is_const and pst.fields[1].type.is_restrict
    sfn = cu.get_func("sum_pair")
    assert sfn is not None and sfn.ret_type.kind == "u32" and len(sfn.params) == 1
    assert sfn.params[0].type.kind == "struct" and sfn.params[0].type.name == "Pair" and sfn.params[0].type.ptr_depth == 1
    print("[PASS] 10. Live gcc -E preprocessing, parse_c_file, and parse_c_clang_json")


def main() -> None:
    test_strict_zero_float_ast_audit()
    test_macro_constant_harvester()
    test_typedef_disambiguation()
    test_parse_crc32_adler32()
    test_parse_chacha20()
    test_parse_lz4_block()
    test_parse_malloc_bst()
    test_parse_tagged_union_and_callbacks()
    test_control_flow_and_operators_torture()
    test_gcc_preprocess_and_clang_json()
    print("\n[ALL PASS] test_c_lift_parser.py (10/10 suites)")


if __name__ == "__main__":
    main()
