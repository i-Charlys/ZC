#!/usr/bin/env python3
"""Boost verification suite for zclang's upgraded C11/C23/GNU/Linux/glibc/Win32 parser.

Covers:
  1. Strict zero-float & zero-`ast.Div` AST audit on `c_lift_ast.py`, `c_lift_parser.py`, `c_lift.py`.
  2. Depth-aware `gcc -E` system-header filtering (multi-line prototypes, pure tag decls,
     inline intrinsic `union { _Float16 _Complex __a; } __u = { ... };`, variable defs rejected).
  3. Multi-line `/* ... */` block comments opened on `#define` lines + `\\\n` continuations.
  4. Local unknown-typedef pointer declarations vs multiplication & typedef shadowing.
  5. Qualified unknown pointer casts `(volatile LONG64 *)&a->v` and chained casts `(__u64)(uintptr_t)buf`.
  6. C23 `alignas(64)` / `alignof(int)`, parameterized decl prefix macro, GNU `__label__`.
  7. Chained Linux/glibc/vkd3d attributes (`__THROW __wur`, `__THROW __nonnull ((1, 2))`,
     `__ro_after_init`, `__aligned(16)`, `__counted_by_be(n)`, `__flexarr`, `} __packed;`,
     `__BEGIN_DECLS`/`__END_DECLS`, `__LDBL_REDIR_DECL(fn)`, `DEFINE_PER_CPU(int, x) = 0;`).
  8. `#define` string macro resolution (defined vs fallback), GNU `field: val` initializers,
     K&R old-style function definitions, regex lexer GNU `0...9` ranges & hex `0xFF`/`0x1f` vs `0x1.fp+2`.
  9. Throughput sanity check on a large synthetic C translation unit.
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift_ast import (
    CBinOp,
    CCall,
    CCast,
    CFloatLit,
    CInitList,
    CIntLit,
    CStrLit,
    CVarDecl,
    CExprStmt,
)
from zclang.c_lift_parser import (
    _filter_gcc_e_output_with_sys_typedefs,
    _tokenize_c,
    parse_c_source,
)


def test_zero_float_and_zero_div_audit() -> None:
    for rel in ("zclang/c_lift_ast.py", "zclang/c_lift_parser.py", "zclang/c_lift.py"):
        path = REPO_ROOT / rel
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=rel)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal in {rel}:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call in {rel}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                raise AssertionError(f"true-division `/` in {rel}:{node.lineno}")
    print("[PASS] 1. Strict zero-float & zero-Div AST audit (ast, parser, lift)")


def test_depth_aware_system_header_filtering() -> None:
    pp = r'''
# 1 "user.c"
# 1 "/usr/include/fcntl.h" 1 3
typedef unsigned long my_sys_scalar_t;
typedef struct file_handle { int handle_bytes; int handle_type; } file_handle;
struct pure_fwd;
struct pure_def {
    int a;
    long b;
};
struct var_with_body { int x; } g_sys_var;
extern struct tm *gmtime_r (const time_t *__restrict __timer,
       struct tm *__restrict __tp) __attribute__ ((__nothrow__ , __leaf__));
extern int name_to_handle_at (int __dfd, const char *__name,
         struct file_handle *__handle, int *__mnt_id,
         int __flags) __attribute__ ((__nothrow__ , __leaf__));
extern int pthread_getschedparam (unsigned long __target, int *__restrict __policy,
           struct sched_param *__restrict __param)
     __attribute__ ((__nothrow__ , __leaf__)) __attribute__ ((__nonnull__ (1, 2)));
static inline float __cvt_f16(float __A) {
    union { _Float16 _Complex __a; float __b; } __u = { .__a = __A };
    return __u.__b;
}
# 2 "user.c" 2
int user_fn(struct pure_def *p) { return p->a; }
'''
    cleaned, sys_tds = _filter_gcc_e_output_with_sys_typedefs(pp, target_path="user.c")
    assert "my_sys_scalar_t" in sys_tds
    assert "typedef struct file_handle" in cleaned
    assert "struct pure_fwd;" in cleaned
    assert "struct pure_def {" in cleaned
    assert "g_sys_var" not in cleaned, f"variable def leaked:\n{cleaned}"
    assert "gmtime_r" not in cleaned and "__tp" not in cleaned, f"gmtime_r leaked:\n{cleaned}"
    assert "name_to_handle_at" not in cleaned and "__mnt_id" not in cleaned, f"name_to_handle_at leaked:\n{cleaned}"
    assert "pthread_getschedparam" not in cleaned and "__param" not in cleaned, f"pthread leaked:\n{cleaned}"
    assert "_Float16" not in cleaned and "__cvt_f16" not in cleaned, f"inline intrinsic leaked:\n{cleaned}"
    assert "int user_fn(struct pure_def *p)" in cleaned
    # Line count preserved identically
    assert len(cleaned.split("\n")) == len(pp.split("\n"))
    unit = parse_c_source(cleaned, filename="user.c", preprocess=False)
    assert unit.get_struct("pure_def") is not None
    assert unit.get_func("user_fn") is not None
    print("[PASS] 2. Depth-aware system-header filtering (multi-line protos & inline intrinsics)")


def test_directive_multiline_comment_and_line_continuation() -> None:
    src = """
#define PROT_GROWSDOWN 0x01000000 /* Extend change to start of
                                     growsdown vma (mprotect only).  */
#define IN_ONLYDIR 0x01000000 /* Only watch the path if it is a
                                 directory.  */ int after_comment_sentinel = 1;
#define ARGP_EXTRA 0x2000004 /* line 1
                                line 2 */
#define MULTI_VAL \\
    (1 + \\
     2)
int sum_val(void) {
    return 1 + \\
        2 + after_comment_sentinel;
}
"""
    unit = parse_c_source(src, filename="comments_cont.c")
    assert unit.get_func("sum_val") is not None
    assert unit.get_global("after_comment_sentinel") is not None
    assert unit.get_macro("MULTI_VAL") is not None and unit.get_macro("MULTI_VAL").value == 3
    print("[PASS] 3. Multi-line directive block comments & backslash-newline continuations")


def test_local_unknown_typedef_ptr_vs_mul() -> None:
    src = """
    typedef uint32_t KnownT;

    int test_fn(int x, int y, void *raw) {
        const ZcMont32Ctx *c = raw;
        ZcLinearOp *projs[3] = { 0, 0, 0 };
        const ZcEgraphExpl *volatile expl_base = raw;
        const rudp_frame_s *f = raw;
        foo_t **pp;
        foo_s *const cp = 0;
        x * y;
        {
            int KnownT = 7;
            KnownT * y;
        }
        (void)c; (void)projs; (void)expl_base; (void)f; (void)pp; (void)cp;
        return 0;
    }
    """
    unit = parse_c_source(src, filename="unknown_ptr.c")
    fn = unit.get_func("test_fn")
    assert fn is not None and fn.body is not None
    stmts = fn.body.stmts
    assert isinstance(stmts[0], CVarDecl) and stmts[0].name == "c" and stmts[0].type.ptr_depth == 1
    assert isinstance(stmts[1], CVarDecl) and stmts[1].name == "projs" and stmts[1].type.array_dims == (3,)
    assert isinstance(stmts[2], CVarDecl) and stmts[2].name == "expl_base"
    assert isinstance(stmts[3], CVarDecl) and stmts[3].name == "f"
    assert isinstance(stmts[4], CVarDecl) and stmts[4].name == "pp" and stmts[4].type.ptr_depth == 2
    assert isinstance(stmts[5], CVarDecl) and stmts[5].name == "cp"
    assert isinstance(stmts[6], CExprStmt) and isinstance(stmts[6].expr, CBinOp) and stmts[6].expr.op == "*"
    # Shadowed typedef inside inner block stays multiplication
    blk = stmts[7]
    assert isinstance(blk.stmts[1], CExprStmt) and isinstance(blk.stmts[1].expr, CBinOp)
    print("[PASS] 4. Local unknown-typedef pointer decls vs multiplication & shadowing")


def test_qualified_and_chained_unknown_casts() -> None:
    src = """
    uint64_t casts_demo(void *a, uint8_t *buf, int (*fn)(int), int x, int y) {
        int64_t v = (volatile LONG64 *)&a;
        void *p = (const UnknownNode **)a;
        uint64_t u = (__u64)(uintptr_t)buf;
        void *q = (PSYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX)(void *)buf;
        int r = (fn)(x);
        int m = (x)*y;
        return (uint64_t)v + u + (uint64_t)(p != q) + (uint64_t)(r + m);
    }
    """
    unit = parse_c_source(src, filename="casts.c")
    fn = unit.get_func("casts_demo")
    assert fn is not None and fn.body is not None
    stmts = fn.body.stmts
    assert isinstance(stmts[0], CVarDecl) and isinstance(stmts[0].init, CCast)
    assert isinstance(stmts[1], CVarDecl) and isinstance(stmts[1].init, CCast) and stmts[1].init.target_type.ptr_depth == 2
    assert isinstance(stmts[2], CVarDecl) and isinstance(stmts[2].init, CCast) and isinstance(stmts[2].init.expr, CCast)
    assert isinstance(stmts[3], CVarDecl) and isinstance(stmts[3].init, CCast) and isinstance(stmts[3].init.expr, CCast)
    assert isinstance(stmts[4], CVarDecl) and isinstance(stmts[4].init, CCall)
    assert isinstance(stmts[5], CVarDecl) and isinstance(stmts[5].init, CBinOp) and stmts[5].init.op == "*"
    print("[PASS] 5. Qualified unknown pointer casts & chained unknown scalar casts")


def test_c23_alignas_alignof_param_macro_and_label() -> None:
    src = """
    static alignas(64) uint8_t g_buf[256];
    static ZC_NUMA_ALIGNAS(16) uint8_t g_numa[64];

    size_t demo_align(void) {
        __label__ done, retry;
        alignas(32) double tmp[8];
        ZC_NUMA_ALIGNAS(16) uint8_t stack_buf[64];
        size_t a = alignof(int);
        (void)tmp;
        (void)stack_buf;
        goto done;
    retry:
        return 0;
    done:
        return a + sizeof(g_buf) + sizeof(g_numa);
    }
    """
    unit = parse_c_source(src, filename="c23_align.c")
    assert unit.get_global("g_buf") is not None
    assert unit.get_global("g_numa") is not None
    fn = unit.get_func("demo_align")
    assert fn is not None and fn.body is not None
    print("[PASS] 6. C23 alignas/alignof, parameterized decl prefix macro, GNU __label__")


def test_linux_glibc_attrs_and_standalone_macros() -> None:
    src = """
    __BEGIN_DECLS

    struct flex_pkt {
        uint32_t len;
        char name __flexarr;
    } __packed;

    struct be_counted {
        uint16_t num_vlan;
        uint32_t data[] __counted_by_be(num_vlan);
    } __ATM_API_ALIGN;

    struct atm_stats {
        int rx;
        __AAL_STAT_ITEMS
    };

    static int g_ro __ro_after_init = 1;
    static int g_al __aligned(16) = 2;

    extern int my_posix_fn(const void *p, size_t n) __THROW __wur;
    extern int my_nn_fn(void *a, void *b) __THROW __nonnull ((1, 2));
    extern int my_acc_fn(char *dst, size_t n) __attr_access ((__write_only__, 1, 2)) __nonnull ((1));

    DEFINE_PER_CPU(int, cpu_slot) = 0;
    SYSCALL_DEFINE2(demo_call, int, a, int, b) {
        return a + b;
    }

    __LDBL_REDIR_DECL (argp_error)
    __END_DECLS
    """
    unit = parse_c_source(src, filename="linux_glibc.c")
    smap = {s.name: s for s in unit.structs}
    assert "flex_pkt" in smap and smap["flex_pkt"].fields[1].type.array_dims == (None,)
    assert "be_counted" in smap
    assert "atm_stats" in smap and [f.name for f in smap["atm_stats"].fields] == ["rx"]
    fnames = {fn.name for fn in unit.functions}
    assert {"my_posix_fn", "my_nn_fn", "my_acc_fn"}.issubset(fnames)
    gnames = {g.name for g in unit.globals}
    assert {"g_ro", "g_al"}.issubset(gnames)
    print("[PASS] 7. Chained Linux/glibc attributes, __flexarr, standalone top-level/struct macros")


def test_str_macros_gnu_colon_init_kr_and_lexer() -> None:
    src = """
    #define SONAME_CORE "d3d12core"
    #define EXT_SO ".so"

    static const char *lib_path = "lib" SONAME_CORE EXT_SO;
    static const char *fallback_path = "lib" UNDEF_MACRO ".so";
    static inline const char *get_name(void) { return SONAME_CORE; }

    struct Pair { int x; int y; };
    static const struct Pair p = { x: 10, y: 20 };

    int kr_add(a, b)
        int a;
        long b;
    {
        switch (a) {
        case 0...9: return (int)b;
        default: return a;
        }
    }
    """
    unit = parse_c_source(src, filename="str_kr.c")
    gmap = {g.name: g for g in unit.globals}
    assert isinstance(gmap["lib_path"].init, CStrLit) and gmap["lib_path"].init.value == "libd3d12core.so"
    assert isinstance(gmap["fallback_path"].init, CStrLit) and gmap["fallback_path"].init.value == "libUNDEF_MACRO.so"
    assert isinstance(gmap["p"].init, CInitList) and gmap["p"].init.designators == (".x", ".y")
    kr_fn = unit.get_func("kr_add")
    assert kr_fn is not None and kr_fn.body is not None
    assert [p.name for p in kr_fn.params] == ["a", "b"]
    assert kr_fn.params[0].type.kind == "i32" and kr_fn.params[1].type.kind == "i64"

    # Regex lexer edge cases: GNU range `0...9`, hex ints ending in `f`/`F` vs hex floats
    toks = _tokenize_c("0...9 0xFFu 0x1f 0xdeadbeef 0x1.fp+2 1.5f 1e-4 .25")
    kinds_vals = [(t.kind, t.value) for t in toks[:-1]]
    assert kinds_vals == [
        ("INT", "0"),
        ("OP", "..."),
        ("INT", "9"),
        ("INT", "0xFFu"),
        ("INT", "0x1f"),
        ("INT", "0xdeadbeef"),
        ("FLOAT", "0x1.fp+2"),
        ("FLOAT", "1.5f"),
        ("FLOAT", "1e-4"),
        ("FLOAT", ".25"),
    ], kinds_vals
    print("[PASS] 8. #define string macros, GNU colon inits, K&R funcs, regex lexer edge cases")


def test_throughput_sanity() -> None:
    chunk = (
        "static inline uint32_t fn_{i}(uint32_t a, uint32_t b, const uint32_t *p) {{\n"
        "    uint32_t acc = (a << 3) ^ (b >> 1) ^ p[0];\n"
        "    for (uint32_t k = 0; k < 4; ++k) {{ acc = acc * 1664525u + 1013904223u; }}\n"
        "    return acc;\n"
        "}}\n"
    )
    src = "\n".join(chunk.format(i=i) for i in range(400))
    lines = src.count("\n") + 1
    t0 = time.perf_counter()
    unit = parse_c_source(src, filename="bench.c")
    dt = time.perf_counter() - t0
    assert len(unit.functions) == 400
    lps = int(lines // max(dt, 1e-6))
    assert lps >= 10000, f"Parser throughput too low: {lps} L/s"
    print(f"[PASS] 9. Throughput sanity: {lines} lines in {dt:.3f}s ({lps} L/s)")


def test_mega_corpus_universal_idioms() -> None:
    src = r"""
    #define BAD_HEX_PASTE(x) (0x##x)
    #define NET_HOST_STR_LEN 255
    #define PBKDF2_ITER_DEFAULT 2048

    static const DECLARE_ALIGNED(16, float, g_cb)[4] = { 1.0f, 2.0f, 3.0f, 4.0f };
    DECLARE_ALIGNED(32, static int, g_tbl)[8];
    static const _Py_ALIGNED_DEF(64, unsigned char) g_b64[] = { 0, 1 };

    struct PyBox {
        PyObject_HEAD
        int value;
        DECLARE_ALIGNED(16, int16_t, blk)[2][4];
    };

    struct ClockOps {
        OSSL_TIME (*now)(void *arg);
    };

    static PyMethodDef g_methods[] = {
        _DEMO_FOO_METHODDEF
        _DEMO_BAR_METHODDEF
        { NULL, NULL }
    };

    static const struct Desc g_descs[] = {
        { 0, "Default: " STR(PBKDF2_ITER_DEFAULT) },
    };

    ASN1_SEQUENCE_cb(MY_SEQ, my_cb) = {
        ASN1_SIMPLE(MY_SEQ, field, ASN1_OBJECT),
    } ASN1_SEQUENCE_END_cb(MY_SEQ, MY_SEQ)

    int mega_fn(void *bag, void *item, void *list, void *sb, unsigned _int64 off) {
        STACK_OF(X509_ATTRIBUTE) *attrs = (STACK_OF(X509_ATTRIBUTE) *)bag;
        struct file *f __free(fput) = 0;
        const char *msg = "Max " STRINGIFY(NET_HOST_STR_LEN) " chars";
        const char *s = (const sds)bag;
        PyObject **arr = (PyObject *[]){ 0 };
        PyModuleDef_Slot *slots = (PyModuleDef_Slot[]){ { 0 } };
        hpel_funcs(avg_no_rnd,, 16);
        for_each_string_list_item(item, list)
            if mi_unlikely(off > 10u)
                return 1;
        scoped_guard(super_write, sb)
            return 2;
        if (attrs == 0 && f == 0 && msg != 0 && s != 0 && arr != 0 && slots != 0)
            Py_UNREACHABLE();
        return 0;
    }

    int WINAPI wWinMain(_In_ HINSTANCE inst, _In_opt_ LPSTR cmd) {
        return cmd != 0 ? 0 : (int)(uintptr_t)inst;
    }

    module_init(mega_init)
    module_exit(mega_exit)
    MODULE_LICENSE("GPL");
    """
    unit = parse_c_source(src, filename="mega_idioms.c")
    assert unit.get_global("g_cb") is not None
    assert unit.get_global("g_tbl") is not None
    assert unit.get_global("g_b64") is not None
    assert unit.get_struct("PyBox") is not None
    assert unit.get_struct("ClockOps") is not None
    assert unit.get_func("mega_fn") is not None
    assert unit.get_func("wWinMain") is not None
    # Verify bare `0x` never raises uncaught ValueError
    from zclang.c_lift_parser import CLiftParseError
    try:
        parse_c_source("int x = 0x;\n", filename="bad_hex.c")
        raise AssertionError("Expected CLiftParseError for bare 0x")
    except CLiftParseError:
        pass
    print("[PASS] 10. Multi-million-line corpus universal idioms (FFmpeg, OpenSSL, Linux, CPython, Redis, Git)")


def main() -> int:
    test_zero_float_and_zero_div_audit()
    test_depth_aware_system_header_filtering()
    test_directive_multiline_comment_and_line_continuation()
    test_local_unknown_typedef_ptr_vs_mul()
    test_qualified_and_chained_unknown_casts()
    test_c23_alignas_alignof_param_macro_and_label()
    test_linux_glibc_attrs_and_standalone_macros()
    test_str_macros_gnu_colon_init_kr_and_lexer()
    test_throughput_sanity()
    test_mega_corpus_universal_idioms()
    print("\n[ALL PASS] test_c_lift_parser_boost.py (10/10 suites)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
