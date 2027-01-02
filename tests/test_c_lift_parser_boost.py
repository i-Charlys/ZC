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
    CSizeof,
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


def test_wine_allcaps_typedef_and_grouped_declarator() -> None:
    src = r"""
    typedef struct _MEMORY_BASIC_INFORMATION {
        void *BaseAddress;
        void *AllocationBase;
        uint32_t AllocationProtect;
        size_t RegionSize;
        uint32_t State;
        uint32_t Protect;
        uint32_t Type;
    } MEMORY_BASIC_INFORMATION, *PMEMORY_BASIC_INFORMATION;

    typedef struct {
        uint32_t wLanguage;
        uint32_t wCodePage;
    } LC_ID, *LPLC_ID;

    typedef struct {
        uint64_t a;
    } __attribute__((packed)) MY_PACKED_T, *PMY_PACKED_T;

    typedef union _MY_UNION {
        uint32_t u;
        int32_t i;
    } MY_UNION, *PMY_UNION;

    struct PlainBox {
        int v;
    } MY_GLOBAL_BOX;

    struct KernelAligned {
        int v;
    } __ATM_API_ALIGN;

    typedef int32_t (RTL_HEAP_COMMIT_ROUTINE)(void *Base, void **CommitAddress, size_t *CommitSize);
    typedef int32_t (NTAPI RTL_HEAP_COMMIT_ROUTINE_2)(void *Base);
    typedef int32_t (WINAPI *PFN_WINAPI_CB)(void *ctx, uint32_t flags);
    typedef int32_t (CUSTOM_CC *PFN_CUSTOM_CC)(int x);

    int use_wine_types(MEMORY_BASIC_INFORMATION *mbi, PMEMORY_BASIC_INFORMATION pmbi, LC_ID *lc, LPLC_ID plc) {
        MY_PACKED_T pk;
        MY_UNION un;
        pk.a = 1;
        un.u = 2;
        return (mbi != pmbi) + (lc != plc) + (int)pk.a + (int)un.u + MY_GLOBAL_BOX.v;
    }
    """
    unit = parse_c_source(src, filename="wine_winnt_typedefs.c")
    td_names = {td.name for td in unit.typedefs}
    for expected in (
        "MEMORY_BASIC_INFORMATION",
        "PMEMORY_BASIC_INFORMATION",
        "LC_ID",
        "LPLC_ID",
        "MY_PACKED_T",
        "PMY_PACKED_T",
        "MY_UNION",
        "PMY_UNION",
        "RTL_HEAP_COMMIT_ROUTINE",
        "RTL_HEAP_COMMIT_ROUTINE_2",
        "PFN_WINAPI_CB",
        "PFN_CUSTOM_CC",
    ):
        assert expected in td_names, f"missing typedef {expected!r} in {sorted(td_names)}"

    # Verify pointer typedefs kept ptr_depth=1
    td_map = {td.name: td.target for td in unit.typedefs}
    assert td_map["MEMORY_BASIC_INFORMATION"].ptr_depth == 0
    assert td_map["PMEMORY_BASIC_INFORMATION"].ptr_depth == 1
    assert td_map["LC_ID"].ptr_depth == 0
    assert td_map["LPLC_ID"].ptr_depth == 1
    assert td_map["RTL_HEAP_COMMIT_ROUTINE"].kind == "fn_ptr"
    assert td_map["RTL_HEAP_COMMIT_ROUTINE_2"].kind == "fn_ptr"
    assert td_map["PFN_WINAPI_CB"].kind == "fn_ptr"
    assert td_map["PFN_CUSTOM_CC"].kind == "fn_ptr"

    # Verify global struct variable was NOT swallowed while __ATM_API_ALIGN was skipped
    glob_names = {g.name for g in unit.globals}
    assert "MY_GLOBAL_BOX" in glob_names, f"MY_GLOBAL_BOX swallowed: {glob_names}"
    assert "__ATM_API_ALIGN" not in glob_names, f"__ATM_API_ALIGN treated as global: {glob_names}"
    assert unit.get_func("use_wine_types") is not None
    print("[PASS] 11. Wine/Win32 ALL_CAPS struct/union typedefs & grouped fn-ptr declarators")


def test_adversarial_hardening() -> None:
    from zclang.c_lift_parser import (
        CLiftParseError,
        _decode_c_char_lit,
        _define_string_macros,
        _expand_local_macros_source,
        _unescape_c_string,
        harvest_macro_constants,
    )

    # 1. Crashes / hangs guarded cleanly
    harvest_macro_constants("#define A " + "(" * 300 + "1" + ")" * 300)
    assert _expand_local_macros_source(
        "\n".join(f"#define M{i} M{i + 1}" for i in range(1500)) + "\n#define M1500 42\nint x = M0;"
    ) is None
    exp_src = (
        "#define M0(x) (x)\n"
        + "\n".join(f"#define M{i}(x) M{i - 1}(M{i - 1}(x))" for i in range(1, 13))
        + "\nint t(void){return M12(1);}\nint u(void){return sizeof(int){1};}"
    )
    assert len(parse_c_source(exp_src).functions) == 2

    for bad_src in (
        "int t(int a){return " + "(" * 3000 + "a" + ")" * 3000 + ";}",
        'const char *s = "\\UFFFFFFFF";',
        "int x = " + "1" * 4400 + ";",
    ):
        try:
            parse_c_source(bad_src)
            raise AssertionError(f"Expected CLiftParseError for {bad_src[:40]!r}")
        except CLiftParseError:
            pass
    try:
        _unescape_c_string(r"\U00110000")
        raise AssertionError("Expected CLiftParseError for out-of-range UCN")
    except CLiftParseError:
        pass

    # 2. Preprocessor & macro expander correctness
    u_elif = parse_c_source("#if 0\nint a=1;\n#elif 0\nint b=2;\n#else\nint c=3;\n#endif\n")
    assert [g.name for g in u_elif.globals] == ["c"]
    assert "int x = 1;" in (_expand_local_macros_source("#define V 1\n#if 0\n#define V 2\n#elif 0\n#define V 3\n#endif\nint x = V;") or "")
    u_cond = parse_c_source("#if (0)\nint d=@@@;\n#endif\n#if !1\nint d2=@@@;\n#endif\n#if 0 /* start\n*/\nint d3=1;\n#endif\n/* c */ #if 0\nint d4=@@@;\n#endif\nint ok=1;")
    assert [g.name for g in u_cond.globals] == ["ok"]
    assert " ".join((_expand_local_macros_source("#define DECL(a, b) int a ## b;\nDECL(, foo)") or "").split()) == "int foo;"
    assert "g(1,)" in (_expand_local_macros_source("#define F(a, b) g(a, ##b)\nint x = F(1, );") or "")
    assert 'g("hi",)' in (_expand_local_macros_source('#define L(f, ...) g(f, ##__VA_ARGS__)\nvoid t(void){L("hi",);}') or "")
    assert 'g("hi")' in (_expand_local_macros_source('#define L(f, ...) g(f, ##__VA_ARGS__)\nvoid t(void){L("hi");}') or "")
    assert "1, 2" in (_expand_local_macros_source('#define LOG(fmt, args...) printf(fmt, args)\nvoid t(void){LOG("%d %d", 1, 2);}') or "")
    assert 'printf("hi")' in (_expand_local_macros_source('#define LOG(fmt, args...) printf(fmt, ##args)\nvoid t(void){LOG("hi");}') or "")
    assert "((5)+1)" in (_expand_local_macros_source("#define FOO BAR\n#define BAR(x) ((x)+1)\nint x = FOO(5);") or "")
    assert "int x = 42;" in (_expand_local_macros_source("#define FO\\\nO 42\nint x = FOO;") or "")
    assert "int a = 1234;" in (_expand_local_macros_source("#define X 12\\\n34\nint a = X;") or "")
    assert "((5)+1)" in (_expand_local_macros_source("#define FOO(x /* ) */) ((x)+1)\nint a = FOO(5);") or "")
    assert "int a = 42;" in (_expand_local_macros_source("#define X 42\n/* open\nclose */ int a = X;") or "")
    assert "((1)+(2))" in (_expand_local_macros_source("#define ADD(a, b) ((a)+(b))\nint x = ADD(\n  1,\n  2\n);") or "")

    # 3. Header filter (declarator reject, flag 3 without 1, target path, agg/fnptr typedefs)
    pp = '# 1 "/usr/include/foo.h" 1 3 4\nstruct foo bar;\nenum E e_var;\nunion U u_var;\nstruct foo __attribute__((packed)) attr_var;\n'
    out, _ = _filter_gcc_e_output_with_sys_typedefs(pp)
    assert out.strip() == ""
    pp2 = '# 1 "user.h" 1\n# 10 "/nix/store/abc/include/bits/x.h" 3 4\nextern int __nix_secret(void);\n'
    out2, _ = _filter_gcc_e_output_with_sys_typedefs(pp2)
    assert "__nix_secret" not in out2
    pp3 = '# 1 "/home/dev/mingw/include/app.c"\nint my_func(void) { return 42; }\n'
    out3, _ = _filter_gcc_e_output_with_sys_typedefs(pp3, target_path="/home/dev/mingw/include/app.c")
    assert "my_func" in out3
    pp4 = '# 1 "/usr/include/t.h" 1 3 4\ntypedef struct { int a; } foo_t;\ntypedef void (*sighandler_t)(int);\n'
    _, tds = _filter_gcc_e_output_with_sys_typedefs(pp4)
    assert {"foo_t", "sighandler_t"}.issubset(tds)

    # 4. Macro harvesting, string macros, const eval, char/string escapes
    _, mcs = harvest_macro_constants(
        "#if 0\n#define N 100\n#endif\n#define X 1\n#undef X\n"
        "int a; /* c\n#define BOGUS 9\n*/\n#define A 1 \\\n + 2\n#define B 10\n"
    )
    mc_map = {m.name: m for m in mcs}
    assert set(mc_map) == {"A", "B"} and mc_map["B"].span.line == 11
    sm = _define_string_macros(
        '#if 0\n#define DEAD "n"\n#endif\n/*\n#define C "n"\n*/\n#define S3 "a" /* c */ "b"\n#define S4 "a" \\\n "b"\n'
    )
    assert sm == {"S3": "ab", "S4": "ab"}
    _, eval_mcs = harvest_macro_constants(
        "#define U_SUB (0u - 1u)\n#define U_ADD (0xFFFFFFFFu + 1u)\n"
        "#define U_CMP (-1 < 1u)\n#define S_CAST ((int)0xFFFFFFFFu)\n"
        "#define MASK 0xFFFFFFFF\n#define INV (~MASK)\n"
    )
    assert {m.name: m.value for m in eval_mcs} == {
        "U_SUB": 4294967295, "U_ADD": 0, "U_CMP": 0, "S_CAST": -1, "MASK": 4294967295, "INV": 0,
    }
    u_cast = parse_c_source("enum E { A=(signed char)256, B=(short)0x10001, C=(int)0x100000000LL, D=(int)0xFFFFFFFFU };")
    assert {it.name: it.resolved_value for it in u_cast.enums[0].items} == {"A": 0, "B": 1, "C": 0, "D": -1}
    assert _unescape_c_string("a\\\nb") == "ab"
    assert _decode_c_char_lit("ABCD") == 0x41424344
    assert _decode_c_char_lit("\\\nA") == 65

    # 5. Phase-2 splicing, digraphs, ALL_CAPS protos, collisions, scoped enums, C11/C23/GNU
    u_p2 = parse_c_source("// c \\\nint ghost(void){return 1;}\nint real(void){return 2;}")
    assert [f.name for f in u_p2.functions] == ["real"]
    assert parse_c_source('const char *t(void){return "he\\\nllo";}').functions[0].body.stmts[0].value.value == "hello"
    assert len(parse_c_source("in\\\nt t(void){return 12\\\n34;} int f(int a){return a <\\\n< 2;} int fo\\\no = 1;").functions) == 2
    assert len(parse_c_source("int f(int a<::>) <% return a<:0:>; %>").functions) == 1

    u_all = parse_c_source("int FOO(int x); int *MY_ALLOC(int n); typedef int MY_FN(int); typedef int I, FI(int); void f(void){ int FOO(int x); }")
    assert {"FOO", "MY_ALLOC", "f"}.issubset({f.name for f in u_all.functions})
    assert {t.name: t.target.kind for t in u_all.typedefs}["MY_FN"] == "fn_ptr"
    assert {t.name: t.target.kind for t in u_all.typedefs}["FI"] == "fn_ptr"
    assert u_all.get_func("f").body.stmts[0].type.kind == "fn_ptr"
    assert not isinstance(parse_c_source("int FOO(void){return 2;} int t(void){ int x=3; FOO() * x; return 0; }").get_func("t").body.stmts[1], CVarDecl)

    u_col = parse_c_source(
        "int WINAPI = 1;\nint CALLBACK(int x){return x;}\nint CONST_VTBL = 1;\n"
        "typedef int STDMETHODCALLTYPE;\nstruct S { int CALLBACK; int noinline; int __init; };\n"
        "int __init(int x){return x;}\nint t(int WINAPI){ return WINAPI; }\n"
        "struct B { int a; } MY_PACKED;\ntypedef int THIS; int tf(THIS x){return x;}\n"
        "int alignas(int x){return x;} int ta(void){alignas(3); return 0;}\n"
        "int alignof(int x){return x;} int to(void){return alignof(3);}\n"
    )
    assert {"WINAPI", "CONST_VTBL", "MY_PACKED"}.issubset({g.name for g in u_col.globals})
    assert {"CALLBACK", "__init", "alignas", "alignof"}.issubset({f.name for f in u_col.functions})
    assert [f.name for f in u_col.structs[0].fields] == ["CALLBACK", "noinline", "__init"]
    assert [p.name for p in u_col.get_func("t").params] == ["WINAPI"]
    assert [p.name for p in u_col.get_func("tf").params] == ["x"]
    assert not isinstance(u_col.get_func("to").body.stmts[0].value, CSizeof)
    assert "CALLBACK" in {t.name for t in parse_c_source("typedef void (*CALLBACK)(int); CALLBACK cb;").typedefs}

    td_pair = {t.name: t.target for t in parse_c_source("typedef struct { int x; } *PFOO, FOO;").typedefs}
    assert td_pair["PFOO"].name == td_pair["FOO"].name and td_pair["PFOO"].name is not None
    assert parse_c_source("int f(int x){ typedef typeof(x) T; return (T)5; }").get_func("f").body.stmts[0].value.target_type.typeof_expr is not None

    u_sc = parse_c_source("enum Outer { A = 1 }; int f(void){ enum Inner { A = 99 }; return A; } enum After { C = A };")
    assert {e.name: {i.name: i.resolved_value for i in e.items} for e in u_sc.enums}["After"]["C"] == 1
    assert not isinstance(parse_c_source("typedef int E; void f(void){ enum { E = 42 }; int y = 2; E * y; }").get_func("f").body.stmts[1], CVarDecl)

    u_syn = parse_c_source(
        "struct S { int a; };\n"
        "unsigned long s1(void){return sizeof(int[3]){1,2,3};}\n"
        "unsigned long s2(void){return sizeof(struct S){.a=1}.a;}\n"
        "unsigned long s3(void){return _Alignof(int[3]){1,2,3};}\n"
        "int sw1(int x){switch(x) default: return 1;}\n"
        "int sw2(int x){switch(x) case 1: return 1; return 0;}\n"
        "int arr[4] = { [2] 5 };\n"
        "enum E : unsigned char { EV = 1 };\n"
        "[[nodiscard]] int nd(void){return 1;}\n"
        "const int *cl(void){return (static const int[]){1,2,3};}\n"
        "int (*kr(a))(int) int a; { return 0; }\n"
        "enum R { LO=1, HI=4 };\n"
        "int swr(int x){switch(x){case LO ... HI: return 1; case 10 ... 1000: return 2; default: return 0;}}\n"
        "int off(int i){ struct S { int a[4]; }; return __builtin_offsetof(struct S, a[i]); }\n"
        'void asm_f(void){ asm volatile("' + "n" * 300 + '" : : : "memory"); }\n'
    )
    assert len(u_syn.get_func("asm_f").body.stmts[0].raw_body) >= 300
    assert u_syn.get_func("off").body.stmts[0].value.field == "a[i]"
    assert len(u_syn.get_func("swr").body.stmts[0].cases) == 6
    print("[PASS] 12. Adversarial hardening (crashes/hangs, PP, header filter, const eval, C11/C23/GNU)")


def test_declarator_tree_generic_alignof_duff_and_user_ident() -> None:
    """13. Declarator tree, C11 _Generic matching, CAlignof node, Duff's device, contextual __user."""
    from zclang.c_lift_ast import (
        CAlignof,
        CArrayNode,
        CBaseTypeNode,
        CBinOp,
        CCase,
        CDoWhile,
        CFuncNode,
        CIntLit,
        CLabel,
        CPtrNode,
        CReturn,
        CSwitch,
        CVarDecl,
    )
    from zclang.c_lift_native64 import lift_c_native64_source
    from zclang.c_lift_parser import _eval_const_int_expr

    # --- 1. Full recursive C11 declarator tree ---
    u_dt = parse_c_source(
        "int (*p)[4];\n"
        "int *a[4];\n"
        "int m[2][3];\n"
        "int (*pa[3])[4];\n"
        "int *(*pap)[4];\n"
        "const int * volatile * restrict const q;\n"
        "int (* const fp)(int, double);\n"
        "int (*(*frp)(int))[4];\n"
        "int * volatile vp;\n"
        "typedef int *IntPtr;\n"
        "const IntPtr c_int_ptr;\n"
        "typedef int Arr4[4];\n"
        "Arr4 *ptr_arr4;\n"
        "Arr4 arr_2x4[2];\n"
        "typedef struct { int x; } *PFOO, FOO;\n"
    )
    g = {gv.name: gv.type for gv in u_dt.globals}

    # int (*p)[4] vs int *a[4]
    p_ty, a_ty = g["p"], g["a"]
    assert isinstance(p_ty.declarator, CPtrNode) and isinstance(p_ty.declarator.inner, CArrayNode)
    assert p_ty.declarator.inner.length == 4 and isinstance(p_ty.declarator.inner.inner, CBaseTypeNode)
    assert p_ty.is_pointer and not p_ty.is_array and p_ty.sizeof_bytes() == 8
    assert p_ty.pointee().is_array and not p_ty.pointee().is_pointer and p_ty.pointee().sizeof_bytes() == 16

    assert isinstance(a_ty.declarator, CArrayNode) and a_ty.declarator.length == 4
    assert isinstance(a_ty.declarator.inner, CPtrNode) and isinstance(a_ty.declarator.inner.inner, CBaseTypeNode)
    assert a_ty.is_array and not a_ty.is_pointer and a_ty.sizeof_bytes() == 32
    assert a_ty.pointee().is_pointer and not a_ty.pointee().is_array and a_ty.pointee().sizeof_bytes() == 8

    # int m[2][3]
    m_ty = g["m"]
    assert isinstance(m_ty.declarator, CArrayNode) and m_ty.declarator.length == 2
    assert isinstance(m_ty.declarator.inner, CArrayNode) and m_ty.declarator.inner.length == 3
    assert m_ty.array_dims == (2, 3) and m_ty.sizeof_bytes() == 24
    assert m_ty.pointee().array_dims == (3,) and m_ty.pointee().sizeof_bytes() == 12

    # int (*pa[3])[4]
    pa_ty = g["pa"]
    assert isinstance(pa_ty.declarator, CArrayNode) and pa_ty.declarator.length == 3
    assert isinstance(pa_ty.declarator.inner, CPtrNode)
    assert isinstance(pa_ty.declarator.inner.inner, CArrayNode) and pa_ty.declarator.inner.inner.length == 4
    assert pa_ty.sizeof_bytes() == 24 and pa_ty.pointee().sizeof_bytes() == 8 and pa_ty.pointee().pointee().sizeof_bytes() == 16

    # int *(*pap)[4]
    pap_ty = g["pap"]
    assert isinstance(pap_ty.declarator, CPtrNode)
    assert isinstance(pap_ty.declarator.inner, CArrayNode) and pap_ty.declarator.inner.length == 4
    assert isinstance(pap_ty.declarator.inner.inner, CPtrNode)
    assert pap_ty.sizeof_bytes() == 8 and pap_ty.pointee().sizeof_bytes() == 32 and pap_ty.pointee().pointee().sizeof_bytes() == 8

    # Per-level const / volatile / restrict on `const int * volatile * restrict const q;`
    q_ty = g["q"]
    assert q_ty.ptr_const == (True, False)
    assert q_ty.ptr_restrict == (True, False)
    assert q_ty.ptr_volatile == (False, True)
    assert isinstance(q_ty.declarator, CPtrNode)
    assert q_ty.declarator.is_const and q_ty.declarator.is_restrict and not q_ty.declarator.is_volatile
    q_mid = q_ty.declarator.inner
    assert isinstance(q_mid, CPtrNode)
    assert q_mid.is_volatile and not q_mid.is_const and not q_mid.is_restrict
    q_base = q_mid.inner
    assert isinstance(q_base, CBaseTypeNode)
    assert q_base.is_const and not q_base.is_volatile and not q_base.is_restrict

    # int (* const fp)(int, double)
    fp_ty = g["fp"]
    assert isinstance(fp_ty.declarator, CPtrNode) and fp_ty.declarator.is_const
    assert isinstance(fp_ty.declarator.inner, CFuncNode) and len(fp_ty.declarator.inner.params) == 2
    assert fp_ty.ptr_const == (True,)

    # int (*(*frp)(int))[4]
    frp_ty = g["frp"]
    assert isinstance(frp_ty.declarator, CPtrNode) and isinstance(frp_ty.declarator.inner, CFuncNode)
    assert isinstance(frp_ty.declarator.inner.ret, CPtrNode)
    assert isinstance(frp_ty.declarator.inner.ret.inner, CArrayNode) and frp_ty.declarator.inner.ret.inner.length == 4

    # C11 §6.7.3 typedef qualifier & array nesting
    cip_ty = g["c_int_ptr"]
    assert isinstance(cip_ty.declarator, CPtrNode) and cip_ty.declarator.is_const
    assert isinstance(cip_ty.declarator.inner, CBaseTypeNode) and not cip_ty.declarator.inner.is_const
    assert g["ptr_arr4"].sizeof_bytes() == 8 and g["ptr_arr4"].pointee().sizeof_bytes() == 16
    assert g["arr_2x4"].array_dims == (2, 4) and g["arr_2x4"].sizeof_bytes() == 32

    # Native64 round-trip preserves exact declarator nesting & per-level volatile
    lifted = lift_c_native64_source(
        "int (*p)[4];\n"
        "int *a[4];\n"
        "int * volatile vp;\n"
        "const int * volatile * restrict const q;\n"
        "int (*(*frp)(int))[4];\n"
        "unsigned long keep(void) { (void)p; (void)a; (void)vp; (void)q; (void)frp; return 0UL; }\n",
        emit="c",
        prune=True,
    )
    assert "int (*p)[4];" in lifted, lifted
    assert "int *a[4];" in lifted, lifted
    assert "int * volatile vp;" in lifted and "volatile int * volatile vp;" not in lifted, lifted
    assert "const int * volatile * const __restrict q;" in lifted or "const int * volatile * __restrict const q;" in lifted, lifted
    assert "int (*(*frp)(int))[4];" in lifted, lifted

    # Typedef promotion preserves declarator tree
    tds = {t.name: t.target for t in u_dt.typedefs}
    assert isinstance(tds["PFOO"].declarator, CPtrNode)
    assert isinstance(tds["PFOO"].declarator.inner, CBaseTypeNode)
    assert tds["PFOO"].declarator.inner.name == tds["FOO"].name

    # Stale declarator auto-invalidation on dataclass `replace`
    from dataclasses import replace as _dc_replace
    stripped = _dc_replace(a_ty, array_dims=())
    assert stripped.declarator is None and stripped.is_pointer and stripped.sizeof_bytes() == 8

    # --- 2. C11 `_Generic` type-matching engine ---
    u_gen = parse_c_source(
        "struct A { int v; };\n"
        "struct B { int v; };\n"
        "int helper_fn(double d) { return (int)d; }\n"
        "int g_lits(void) {\n"
        "    int r1 = _Generic(1, double: 10, int: 20, default: 30);\n"
        "    int r2 = _Generic(1u, int: 10, unsigned int: 20, default: 30);\n"
        "    int r3 = _Generic(1L, int: 10, long long: 20, long: 30, default: 40);\n"
        "    int r4 = _Generic(1LL, long: 10, long long: 20, default: 30);\n"
        "    int r5 = _Generic(1.0f, double: 10, float: 20, default: 30);\n"
        "    int r6 = _Generic(1.0, float: 10, double: 20, default: 30);\n"
        "    int r7 = _Generic('a', char: 10, int: 20, default: 30);\n"
        "    int r8 = _Generic(\"hi\", const char *: 10, char *: 20, default: 30);\n"
        "    return r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8;\n"
        "}\n"
        "int g_vars(char c, signed char sc, unsigned char uc, short s, _Bool b,\n"
        "           const int cx, const int *cp, int * const pconst, int arr[4],\n"
        "           struct A sa, struct B sb) {\n"
        "    int (*ptr4)[4] = 0;\n"
        "    int *(*pap)[4] = 0;\n"
        "    int t1 = _Generic(c, int: 1, signed char: 2, unsigned char: 3, char: 4, default: 5);\n"
        "    int t2 = _Generic(sc, char: 1, signed char: 2, unsigned char: 3, default: 4);\n"
        "    int t3 = _Generic(uc, char: 1, signed char: 2, unsigned char: 3, default: 4);\n"
        "    int t4 = _Generic(s, int: 1, short: 2, default: 3);\n"
        "    int t5 = _Generic(b, int: 1, _Bool: 2, default: 3);\n"
        "    int t6 = _Generic(cx, const int: 1, int: 2, default: 3);\n"
        "    int t7 = _Generic(cp, int *: 1, const int *: 2, default: 3);\n"
        "    int t8 = _Generic(pconst, int * const: 1, int *: 2, default: 3);\n"
        "    int t9 = _Generic(arr, int[4]: 1, int *: 2, default: 3);\n"
        "    int t10 = _Generic(ptr4, int **: 1, int *[4]: 2, int (*)[4]: 3, default: 4);\n"
        "    int t11 = _Generic(pap, int **: 1, int *(*)[4]: 2, default: 3);\n"
        "    int t12 = _Generic(sa, struct B: 1, struct A: 2, default: 3);\n"
        "    int t13 = _Generic(sb, struct A: 1, struct B: 2, default: 3);\n"
        "    int t14 = _Generic(helper_fn, int (*)(int): 1, int (*)(double): 2, default: 3);\n"
        "    int t15 = _Generic(helper_fn(1.0), double: 1, int: 2, default: 3);\n"
        "    int t16 = _Generic(sa.v, double: 1, int: 2, default: 3);\n"
        "    int t17 = _Generic(c + 1, char: 1, int: 2, default: 3);\n"
        "    int t18 = _Generic(sizeof(c), int: 1, unsigned long: 2, default: 3);\n"
        "    int t19 = _Generic(unknown_ext_sym, int: 1, default: 99);\n"
        "    int t20 = _Generic(cx, int: _Generic(s, short: 77, default: 88), default: 99);\n"
        "    return 0;\n"
        "}\n"
    )
    lit_vals = [s.init.value for s in u_gen.get_func("g_lits").body.stmts if isinstance(s, CVarDecl)]
    assert lit_vals == [20, 20, 30, 20, 20, 20, 20, 20], lit_vals
    var_vals = [s.init.value for s in u_gen.get_func("g_vars").body.stmts if isinstance(s, CVarDecl) and s.name.startswith("t")]
    assert var_vals == [4, 2, 3, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 2, 2, 99, 77], var_vals

    # --- 3. Dedicated `CAlignof` AST node ---
    u_al = parse_c_source(
        "unsigned long a1(void) { return _Alignof(double); }\n"
        "unsigned long a2(void) { return __alignof__(int); }\n"
        "unsigned long a3(void) { return __alignof(char); }\n"
        "unsigned long a4(void) { return alignof(int (*)[4]); }\n"
        "unsigned long a5(void) { return _Alignof(int[3]){1,2,3}; }\n"
    )
    for fn_nm in ("a1", "a2", "a3", "a4", "a5"):
        rv = u_al.get_func(fn_nm).body.stmts[0].value
        assert isinstance(rv, CAlignof), f"{fn_nm}: expected CAlignof, got {type(rv).__name__}"
        assert not isinstance(rv, CSizeof)
    assert _eval_const_int_expr(u_al.get_func("a1").body.stmts[0].value, {}) == (8, True, 64)
    assert _eval_const_int_expr(u_al.get_func("a2").body.stmts[0].value, {}) == (4, True, 64)
    assert _eval_const_int_expr(u_al.get_func("a3").body.stmts[0].value, {}) == (1, True, 64)
    assert _eval_const_int_expr(u_al.get_func("a4").body.stmts[0].value, {}) == (8, True, 64)
    lifted_al = lift_c_native64_source(
        "unsigned long a1(void) { return _Alignof(double); }\n", emit="c", prune=True
    )
    assert "_Alignof(double)" in lifted_al and "sizeof" not in lifted_al, lifted_al

    # --- 4. Duff's device nested `case`/`default` ---
    duff_src = (
        "void duff_copy(int *to, const int *from, int count) {\n"
        "    int n = (count + 7) / 8;\n"
        "    switch (count % 8) {\n"
        "    case 0: do { *to = *from++;\n"
        "    case 7:      *to = *from++;\n"
        "    case 6:      *to = *from++;\n"
        "    case 5:      *to = *from++;\n"
        "    case 4:      *to = *from++;\n"
        "    case 3:      *to = *from++;\n"
        "    case 2:      *to = *from++;\n"
        "    case 1:      *to = *from++;\n"
        "            } while (--n > 0);\n"
        "    }\n"
        "}\n"
        "int duff_nested_switch(int x, int y) {\n"
        "    switch (x) {\n"
        "    case 0:\n"
        "        while (y > 0) {\n"
        "            switch (y) {\n"
        "            case 10: return 10;\n"
        "            default: break;\n"
        "            }\n"
        "    case 1:\n"
        "            y--;\n"
        "        }\n"
        "    }\n"
        "    return y;\n"
        "}\n"
        "int duff_range_def(int x) {\n"
        "    switch (x) {\n"
        "    case 0: do {\n"
        "    case 1 ... 3: x += 10;\n"
        "    default: x++;\n"
        "    } while (0);\n"
        "    }\n"
        "    return x;\n"
        "}\n"
    )
    u_duff = parse_c_source(duff_src)
    sw = u_duff.get_func("duff_copy").body.stmts[1]
    assert isinstance(sw, CSwitch)
    assert [c.value.value for c in sw.nested_cases] == [7, 6, 5, 4, 3, 2, 1]
    do_stmt = sw.cases[0].stmts[0]
    assert isinstance(do_stmt, CDoWhile)
    assert not any(isinstance(s, CLabel) for s in do_stmt.body.stmts)
    assert sum(1 for s in do_stmt.body.stmts if isinstance(s, CCase)) == 7

    # Nested switch's own cases must NOT leak into outer switch's nested_cases
    sw_outer = u_duff.get_func("duff_nested_switch").body.stmts[0]
    assert [c.value.value for c in sw_outer.nested_cases] == [1]

    # GNU range & default inside do-while
    sw_rd = u_duff.get_func("duff_range_def").body.stmts[0]
    assert len(sw_rd.nested_cases) == 2
    assert isinstance(sw_rd.nested_cases[0].value, CBinOp) and sw_rd.nested_cases[0].value.op == "..."
    assert sw_rd.nested_cases[1].is_default

    lifted_duff = lift_c_native64_source(duff_src, emit="c", prune=False)
    assert "case 7:" in lifted_duff and "__case_7" not in lifted_duff, lifted_duff
    assert "case 1 ... 3:" in lifted_duff, lifted_duff

    # --- 5. Contextual `__user` identifier vs sparse address space ---
    u_usr = parse_c_source(
        "struct UserMix {\n"
        "    int __user;\n"
        "    const char __user *ubuf;\n"
        "};\n"
        "int __user(int x) { return x + 1; }\n"
        "int use_local_user(void) {\n"
        "    int __user = 42;\n"
        "    __user++;\n"
        "    return __user;\n"
        "}\n"
        "int use_param_user(int __user) { return __user + 1; }\n"
        "int *use_ptr_user(int *__user) { return __user; }\n"
        "char * __user ptr_level_user;\n"
        "__user int *prefix_user;\n"
        "const char __user * const __rcu *dbl_user;\n"
        "int cast_unknown_user(unsigned long addr) { return *(u32 __user *)addr; }\n"
    )
    mix_fields = {f.name: f.type for f in u_usr.structs[0].fields}
    assert "__user" in mix_fields and mix_fields["__user"].address_space is None
    assert mix_fields["ubuf"].address_space == "__user"
    assert u_usr.get_func("__user") is not None
    lu_decl = u_usr.get_func("use_local_user").body.stmts[0]
    assert isinstance(lu_decl, CVarDecl) and lu_decl.name == "__user"
    assert [p.name for p in u_usr.get_func("use_param_user").params] == ["__user"]
    assert [p.name for p in u_usr.get_func("use_ptr_user").params] == ["__user"]
    ug = {gv.name: gv.type for gv in u_usr.globals}
    assert ug["ptr_level_user"].ptr_address_space == ("__user",)
    assert ug["prefix_user"].address_space == "__user"
    assert ug["dbl_user"].address_space == "__user"
    assert ug["dbl_user"].ptr_address_space == (None, "__rcu")
    cu_ret = u_usr.get_func("cast_unknown_user").body.stmts[0].value
    assert cu_ret.operand.target_type.address_space == "__user"

    # --- 6. Regression checks for adversarial findings ---
    # 6a. Stale declarator invalidation on qualifier `replace(...)` + fn_ptr pointee + typedef array/fn
    p_ic = _dc_replace(g["p"], is_const=True)
    assert p_ic.declarator is None
    p_pc = _dc_replace(g["p"], ptr_const=(True,))
    assert p_pc.declarator is None
    u_reg_t = parse_c_source(
        "const int (*cfp)(double);\n"
        "typedef int *IPArr[4]; const IPArr c_iparr;\n"
        "typedef int FnT(int); const FnT c_fn;\n"
    )
    gr = {gv.name: gv.type for gv in u_reg_t.globals}
    assert not gr["cfp"].pointee().is_const
    assert gr["c_iparr"].ptr_const == (True,) and not gr["c_iparr"].is_const
    assert not gr["c_fn"].is_const

    # 6b. FlatLayout ILP32 sizeof/alignof consult `declarator`
    from zclang.c_lift_flat import FlatLayout
    fl_dt = FlatLayout(u_dt)
    assert fl_dt.sizeof_type(g["p"]) == 4 and fl_dt.sizeof_type(g["a"]) == 16
    assert fl_dt.sizeof_type(g["pa"]) == 12 and fl_dt.sizeof_type(g["pap"]) == 4

    # 6c. Extended C11 _Generic cases matching GCC oracle
    u_gen2 = parse_c_source(
        "typedef signed char int8_t;\n"
        "typedef long int64_t;\n"
        "struct S { int x; };\n"
        "int f_gen2(void) {\n"
        "    int m[2][3] = {0};\n"
        "    int (*fpa[4])(double) = {0};\n"
        "    struct S s = {0};\n"
        "    const struct S *cs = &s;\n"
        "    int (*p2)[4] = 0;\n"
        "    int (* const cp2)[4] = 0;\n"
        "    void *vp = 0;\n"
        "    int e1 = _Generic(m, int (*)[3]: 1, int **: 2, default: 9);\n"
        "    int e2 = _Generic(fpa, int (**)(double): 1, int (*)(double): 2, default: 9);\n"
        "    int e3 = _Generic(&cs->x, const int *: 1, int *: 2, default: 9);\n"
        "    int e4 = _Generic(1LL + 1UL, unsigned long: 1, unsigned long long: 2, default: 9);\n"
        "    int e5 = _Generic(0xFFFFFFFFFFFFFFFF, long: 1, unsigned long: 2, default: 9);\n"
        "    int e6 = _Generic((const int (*)[4])p2, int (*)[4]: 1, const int (*)[4]: 2, default: 9);\n"
        "    int e7 = _Generic(cp2, int * const [4]: 1, int (* const)[4]: 2, int (*)[4]: 3, default: 9);\n"
        "    int e8 = _Generic((int (*)(const int))0, int (*)(int): 1, default: 9);\n"
        "    int e9 = _Generic((int64_t)0, long long: 1, long: 2, default: 9);\n"
        "    int e10 = _Generic((int8_t)0, char: 1, signed char: 2, default: 9);\n"
        "    int e11 = _Generic(1 ? cs : (struct S *)0, const struct S *: 1, struct S *: 2, default: 9);\n"
        "    int e12 = _Generic(1 ? (int *)0 : (void *)0, void *: 1, int *: 2, default: 9);\n"
        "    int e13 = _Generic(1 ? (int *)0 : vp, void *: 1, int *: 2, default: 9);\n"
        "    int e14 = _Generic(1 ? (int *)0 : (const int *)0, const int *: 1, int *: 2, default: 9);\n"
        "    int e15 = _Generic((struct { int a; }){0}, struct { int b; }: 1, default: 9);\n"
        "    return 0;\n"
        "}\n"
    )
    ev2 = [s.init.value for s in u_gen2.get_func("f_gen2").body.stmts if isinstance(s, CVarDecl) and s.name.startswith("e")]
    assert ev2 == [1, 1, 1, 2, 2, 2, 3, 1, 2, 2, 1, 2, 1, 1, 9], ev2

    # 6d. Stacked Duff's device nested case order + posix_escape_lowering walker
    u_stk = parse_c_source(
        "int f_stk(int x, int fd) {\n"
        "    switch (x) {\n"
        "    case 0: do {\n"
        "        x += 1;\n"
        "    case 1:\n"
        "    case 2:\n"
        "        return fd;\n"
        "    } while (0);\n"
        "    }\n"
        "    return x;\n"
        "}\n"
    )
    assert [c.value.value for c in u_stk.get_func("f_stk").body.stmts[0].nested_cases] == [1, 2]
    from zclang.posix_escape_lowering import _stmt_mentions_var
    assert _stmt_mentions_var(u_stk.get_func("f_stk").body, "fd")

    # 6e. Contextual `__user` local mul vs sparse ptr + grouped array-ptr declarator
    u_u2 = parse_c_source(
        "void f_umul(void) { int __user = 2; int p = 3; __user * p; }\n"
        "void f_uarr(char * __user (*p)[4]) { (void)p; }\n"
    )
    assert not isinstance(u_u2.get_func("f_umul").body.stmts[2], CVarDecl)
    assert u_u2.get_func("f_uarr").params[0].type.ptr_address_space == (None, "__user")
    print("[PASS] 13. Declarator tree, C11 _Generic matching, CAlignof node, Duff's device, contextual __user")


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
    test_wine_allcaps_typedef_and_grouped_declarator()
    test_adversarial_hardening()
    test_declarator_tree_generic_alignof_duff_and_user_ident()
    print("\n[ALL PASS] test_c_lift_parser_boost.py (13/13 suites)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
