#!/usr/bin/env python3
"""Regression suite for vkd3d-proton C parser idioms and production C lifter fixes.

Covers:
  Parser idioms (zclang/c_lift_parser.py):
    1. Counted-by / GCC/Clang macro attributes (`vkd3d_counted_by`, `__counted_by`,
       `*_counted_by`, `VKD3D_PRINTF_FUNC`, `VKD3D_NORETURN`, `VKD3D_UNUSED`).
    2. Adjacent macro string concatenation (`"lib" SONAME_D3D12CORE ".so"`,
       `SONAME_D3D12CORE " suffix"`, `PREFIX_STR "fmt" SUFFIX_STR`).
    3. COM / Win32 calling convention & vtable macros (`STDMETHODCALLTYPE`, `WINAPI`,
       `APIENTRY`, `CALLBACK`, `STDMETHOD_`, `STDMETHOD`, `THIS_`, `THIS`,
       `CONST_VTBL`, `VKD3D_METHODENTRY`).
    4. Nested designated initializers inside macro invocations & compound literals
       (`.a = 1`, `.a.b = 2`, `.b[0] = 3`, `[idx] = val`).

  Lifter bugs (zclang/c_lift.py):
    1. Address-of-indexed-array then indexed: `(&ctx->buffer[56])[0]`, `(&arr[k])[i]`.
    2. Pointer-cast dereference reads: `*(const uint32_t *)&ptr[k]`,
       `*(uint32_t *)(ptr + k)`, `*(const uint64_t *)&buf[off]`.
    3. Law of Exclusivity E2012 self-aliasing on struct field slice argument:
       `body(ctx, ctx->buffer, 64)`, `body(ctx, &ctx->buffer[0], 64)`,
       `body_rw(ctx, ctx->buffer, 64)`, reversed arg order, local `&ctx`.
    4. End-to-end RFC 1321 MD5-shaped C snippet verified by
       `python3 -m zclang --strict-syntax --check-only`.
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift import lift_c_source
from zclang.c_lift_ast import CCall, CInitList, CStrLit
from zclang.c_lift_parser import parse_c_source


def _check_zc_strict(zc_source: str, label: str) -> None:
    # A directory, not an open temporary file: Windows will not let the compiler read one.
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "lifted.zc"
        path.write_text(zc_source, encoding="utf-8")
        proc = subprocess.run(
            [sys.executable, "-m", "zclang", "--strict-syntax", "--check-only", str(path)],
            capture_output=True,
            text=True,
            cwd=str(REPO_ROOT),
        )
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] zclang --strict-syntax --check-only failed (rc={proc.returncode}):\n"
            f"STDERR:\n{proc.stderr}\n"
            f"SOURCE:\n{zc_source}"
        )


def test_parser_counted_by_and_attr_macros() -> None:
    src = """
    #include <stdint.h>
    #include <stddef.h>

    struct vkd3d_shader_code {
        uint32_t count;
        uint32_t data[] vkd3d_counted_by(count);
        uint8_t *raw __counted_by(byte_size);
        size_t byte_size;
        struct item *items custom_counted_by(item_count);
        uint32_t item_count;
        const char *tag VKD3D_UNUSED;
        unsigned flags : 4 VKD3D_UNUSED;
        uint32_t *vkd3d_counted_by(count) ptr_mid;
    };

    static VKD3D_NORETURN void fatal_err(const char *fmt, ...) VKD3D_PRINTF_FUNC(1, 2);
    static void log_msg(const char *fmt VKD3D_UNUSED, const void *buf vkd3d_counted_by(size), size_t size)
        VKD3D_PRINTF_FUNC(1, 2);

    static int global_unused VKD3D_UNUSED = 42;

    static int use_counted(const uint8_t *buf __counted_by(len), size_t len, int extra VKD3D_UNUSED) {
        int local_unused VKD3D_UNUSED = (int)len;
        return get_counted_by(buf, len) + local_unused;
    }
    """
    unit = parse_c_source(src, filename="vkd3d_attrs.c")
    structs = {s.name: s for s in unit.structs}
    assert "vkd3d_shader_code" in structs
    field_names = [f.name for f in structs["vkd3d_shader_code"].fields]
    for expected in ("count", "data", "raw", "byte_size", "items", "item_count", "tag", "flags", "ptr_mid"):
        assert expected in field_names, f"missing field {expected}: {field_names}"

    fn_names = {fn.name for fn in unit.functions}
    assert {"fatal_err", "log_msg", "use_counted"}.issubset(fn_names)

    # Ensure normal function call `get_counted_by(...)` in an expression is NOT swallowed!
    use_fn = next(fn for fn in unit.functions if fn.name == "use_counted")
    calls = []

    def _walk(node: object) -> None:
        if isinstance(node, CCall) and hasattr(node.callee, "name"):
            calls.append(node.callee.name)
        if hasattr(node, "__dataclass_fields__"):
            for k in node.__dataclass_fields__:
                v = getattr(node, k)
                if isinstance(v, (list, tuple)):
                    for item in v:
                        _walk(item)
                else:
                    _walk(v)

    _walk(use_fn.body)
    assert "get_counted_by" in calls, f"get_counted_by call was swallowed: {calls}"
    print("[PASS] 1. Parser: counted-by / GCC/Clang macro attributes")


def test_parser_adjacent_macro_string_concat() -> None:
    src = """
    static const char *s1 = "lib" SONAME_D3D12CORE ".so";
    static const char *s2 = SONAME_D3D12CORE " suffix";
    static const char *s3 = PREFIX_STR "fmt" SUFFIX_STR;

    struct desc {
        const char *name;
    };

    static const struct desc d = {
        .name = "lib" SONAME_D3D12CORE ".so",
    };

    static const char *pick(int flag) {
        log_fn("prefix: " FMT_TAG " end");
        log_fn(PREFIX_STR "fmt" SUFFIX_STR, 1);
        return flag ? ("a" SUF_A) : ("b" SUF_B);
    }
    """
    unit = parse_c_source(src, filename="vkd3d_strconcat.c")
    globs = {g.name: g for g in unit.globals}
    assert isinstance(globs["s1"].init, CStrLit)
    assert globs["s1"].init.value == "libSONAME_D3D12CORE.so"
    assert isinstance(globs["s2"].init, CStrLit)
    assert globs["s2"].init.value == "SONAME_D3D12CORE suffix"
    assert isinstance(globs["s3"].init, CStrLit)
    assert globs["s3"].init.value == "PREFIX_STRfmtSUFFIX_STR"
    assert isinstance(globs["d"].init, CInitList)
    assert isinstance(globs["d"].init.items[0], CStrLit)
    assert globs["d"].init.items[0].value == "libSONAME_D3D12CORE.so"
    assert any(fn.name == "pick" for fn in unit.functions)
    print("[PASS] 2. Parser: adjacent macro string concatenation")


def test_parser_com_win32_calling_conv_and_vtables() -> None:
    src = """
    #include <stdint.h>

    struct D3D12_DESC { uint32_t width; };
    struct IFooVtbl;

    typedef HRESULT (STDMETHODCALLTYPE *PFN_Query)(THIS_ REFIID riid, void **ppv);

    struct IFooVtbl {
        STDMETHOD_(ULONG, AddRef)(THIS);
        STDMETHOD_(ULONG, Release)(THIS);
        STDMETHOD(QueryInterface)(THIS_ REFIID riid, void **ppv);
        STDMETHOD_(HRESULT, CreateResource)(THIS_ const struct D3D12_DESC *desc, void **out);
        HRESULT (STDMETHODCALLTYPE *RawMethod)(THIS_ int x);
        VKD3D_METHODENTRY(CustomSlot);
    };

    struct IFoo {
        CONST_VTBL struct IFooVtbl *lpVtbl;
    };

    static CONST_VTBL struct IFooVtbl g_vtbl = {
        VKD3D_METHODENTRY(AddRef),
        VKD3D_METHODENTRY(Release),
    };

    HRESULT STDMETHODCALLTYPE foo_create(void *iface, REFIID riid, void **out) {
        return 0;
    }

    MY_STATUS STDMETHODCALLTYPE foo_custom_ret(void *iface) {
        return 0;
    }

    BOOL WINAPI DllMain(HINSTANCE inst, DWORD reason, LPVOID reserved) {
        return 1;
    }

    void APIENTRY gl_debug_cb(void) {}

    LRESULT CALLBACK wnd_proc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
        return 0;
    }
    """
    unit = parse_c_source(src, filename="vkd3d_com.c")
    structs = {s.name: s for s in unit.structs}
    vtbl_fields = {f.name: f for f in structs["IFooVtbl"].fields if f.name}
    for m in ("AddRef", "Release", "QueryInterface", "CreateResource", "RawMethod"):
        assert m in vtbl_fields, f"missing vtable field {m}: {list(vtbl_fields)}"
        assert vtbl_fields[m].type.kind == "fn_ptr"

    # `THIS` and `THIS_` preserved as leading pointer parameters
    assert len(vtbl_fields["AddRef"].type.params) == 1
    assert len(vtbl_fields["QueryInterface"].type.params) == 3

    fn_map = {fn.name: fn for fn in unit.functions}
    assert {"foo_create", "foo_custom_ret", "DllMain", "gl_debug_cb", "wnd_proc"}.issubset(fn_map)
    assert fn_map["foo_custom_ret"].ret_type.c_name == "MY_STATUS"
    assert fn_map["foo_create"].ret_type.c_name == "HRESULT"
    assert any(g.name == "g_vtbl" for g in unit.globals)
    print("[PASS] 3. Parser: COM / Win32 calling conventions & vtable macros")


def test_parser_nested_designated_init_in_macros() -> None:
    src = """
    struct VkSub {
        int a;
        int b[4];
    };
    struct VkFoo {
        int sType;
        void *pNext;
        struct VkSub nested;
    };

    static void demo(int x) {
        MACRO({
            .sType = VK_STRUCTURE_TYPE_FOO,
            .pNext = 0,
            .nested = { .a = 1, .b[0] = 2 },
        });
        MACRO_CHAINED(x, { .nested.a = 7, .nested.b[2] = 9, [0] = 1 });
        MACRO_COMPOUND((struct VkFoo){ .sType = 3, .nested = { .a = 4, .b[1] = 5 } });
        MACRO_UNKNOWN_TYPE((VkFoo){ .sType = 6, .nested = { .a = 8, .b[3] = 10 } });
    }
    """
    unit = parse_c_source(src, filename="vkd3d_desig.c")
    demo_fn = next(fn for fn in unit.functions if fn.name == "demo")
    calls = []
    for stmt in demo_fn.body.stmts:
        if hasattr(stmt, "expr") and isinstance(stmt.expr, CCall):
            calls.append(stmt.expr)
    assert len(calls) == 4

    init0 = calls[0].args[0]
    assert isinstance(init0, CInitList), f"expected CInitList, got {type(init0)}"
    assert init0.designators == (".sType", ".pNext", ".nested")
    nested0 = init0.items[2]
    assert isinstance(nested0, CInitList)
    assert nested0.designators == (".a", ".b[0]")

    init1 = calls[1].args[1]
    assert isinstance(init1, CInitList)
    assert init1.designators == (".nested.a", ".nested.b[2]", "[0]")

    init2 = calls[2].args[0]
    assert isinstance(init2, CInitList)
    assert init2.target_type is not None and init2.target_type.name == "VkFoo"
    assert init2.designators == (".sType", ".nested")

    init3 = calls[3].args[0]
    assert isinstance(init3, CInitList)
    assert init3.target_type is not None and init3.target_type.name == "VkFoo"
    print("[PASS] 4. Parser: nested designated initializers in macros & compound literals")


def test_lifter_addr_of_index_then_index() -> None:
    src = """
    #include <stdint.h>

    struct box {
        uint8_t buffer[64];
        uint32_t words[16];
    };

    void write_and_read(struct box *ctx, uint32_t val, uint32_t k, uint32_t i, uint8_t *out) {
        (&ctx->buffer[56])[0] = (uint8_t)(val & 0xFFu);
        (&ctx->buffer[56])[1] = (uint8_t)((val >> 8) & 0xFFu);
        (&ctx->buffer[k])[i] = 7u;
        (&ctx->words[4])[2] = val;
        out[0] = (&ctx->buffer[56])[0];
        out[1] = (&ctx->buffer[k])[i];
    }
    """
    res = lift_c_source(src, filename="addr_index.c")
    zc = res.zc_source
    assert "&ctx.buffer[" not in zc, f"invalid &ctx.buffer[k][i] emitted:\n{zc}"
    assert "ctx.buffer[56u64]" in zc
    assert "ctx.buffer[57u64]" in zc
    assert "ctx.words[6u64]" in zc
    _check_zc_strict(zc, "addr_of_index_then_index")
    print("[PASS] 5. Lifter: (&arr[k])[i] folding (read & write)")


def test_lifter_ptr_cast_deref_read() -> None:
    src = """
    #include <stdint.h>
    #include <stddef.h>

    struct hdr {
        uint8_t buffer[64];
    };

    uint64_t read_loads(const struct hdr *h, const uint8_t *buf, size_t off) {
        const uint8_t *ptr = buf;
        uint32_t a = *(const uint32_t *)&ptr[0];
        uint32_t b = *(const uint32_t *)&ptr[off];
        uint32_t c = *(const uint32_t *)(ptr + 4);
        uint64_t d = *(const uint64_t *)&buf[off];
        uint16_t e = *(const uint16_t *)&buf[2];
        uint32_t f = *(const uint32_t *)&h->buffer[56];
        return (uint64_t)a + (uint64_t)b + (uint64_t)c + d + (uint64_t)e + (uint64_t)f;
    }
    """
    res = lift_c_source(src, filename="cast_read.c")
    zc = res.zc_source
    assert "u32(&" not in zc, f"invalid pointer cast emitted:\n{zc}"
    assert "u64(&" not in zc, f"invalid pointer cast emitted:\n{zc}"
    assert "read_u32_le(" in zc
    assert "read_u64_le(" in zc
    assert "read_u16_le(" in zc
    _check_zc_strict(zc, "ptr_cast_deref_read")
    print("[PASS] 6. Lifter: *(const uint{16,32,64}_t *)&ptr[k] wire reads")


def test_lifter_exclusivity_self_aliasing() -> None:
    src = """
    #include <stdint.h>
    #include <stddef.h>

    struct state {
        uint32_t acc;
        uint8_t buffer[64];
    };

    static void consume_ro(struct state *ctx, const uint8_t *data, size_t n) {
        if (n >= 4) {
            ctx->acc += *(const uint32_t *)&data[0];
        }
    }

    static void consume_rev(const uint8_t *data, struct state *ctx) {
        ctx->acc += *(const uint32_t *)&data[0];
    }

    static void consume_rw(struct state *ctx, uint8_t *data) {
        ctx->acc += data[0];
        data[0] = 0xAAu;
    }

    void run_all(struct state *ctx, size_t off) {
        consume_ro(ctx, ctx->buffer, 64);
        consume_ro(ctx, &ctx->buffer[0], 64);
        consume_ro(ctx, ctx->buffer + off, 64 - off);
        consume_rev(ctx->buffer, ctx);
        consume_rw(ctx, ctx->buffer);
    }

    uint32_t run_local(void) {
        struct state local;
        local.acc = 0;
        local.buffer[0] = 5;
        consume_ro(&local, local.buffer, 64);
        consume_rw(&local, local.buffer);
        return local.acc;
    }
    """
    res = lift_c_source(src, filename="exclusivity.c")
    zc = res.zc_source
    assert "_zc_tmp_arg_" in zc, f"expected spilled copy for E2012 self-aliasing:\n{zc}"
    assert "ctx.buffer = _zc_tmp_arg_" in zc, f"expected SLICE_RW copy-back:\n{zc}"
    _check_zc_strict(zc, "exclusivity_self_aliasing")
    print("[PASS] 7. Lifter: E2012 exclusivity self-aliasing spill & SLICE_RW copy-back")


def test_lifter_md5_rfc1321_shaped_e2e() -> None:
    src = """
    #include <stdint.h>
    #include <stddef.h>

    struct md5_ctx {
        uint32_t lo;
        uint32_t hi;
        uint32_t a, b, c, d;
        uint8_t buffer[64];
    };

    static const uint8_t *body(struct md5_ctx *ctx, const uint8_t *data, size_t size) {
        const uint8_t *ptr = data;
        uint32_t a = ctx->a;
        uint32_t b = ctx->b;
        uint32_t c = ctx->c;
        uint32_t d = ctx->d;
        while (size >= 64) {
            uint32_t x0 = *(const uint32_t *)&ptr[0];
            uint32_t x1 = *(const uint32_t *)(ptr + 4);
            uint32_t x2 = *(const uint32_t *)&ptr[8];
            a = a + x0 + ((b & c) | (~b & d));
            b = b + x1;
            c = c + x2;
            ptr += 64;
            size -= 64;
        }
        ctx->a = a;
        ctx->b = b;
        ctx->c = c;
        ctx->d = d;
        return ptr;
    }

    void md5_final(struct md5_ctx *ctx, uint8_t *result) {
        uint32_t used = ctx->lo & 0x3fu;
        ctx->buffer[used++] = 0x80u;
        if (used > 56u) {
            body(ctx, ctx->buffer, 64);
            used = 0u;
        }
        (&ctx->buffer[56])[0] = (uint8_t)(ctx->lo << 3);
        (&ctx->buffer[56])[1] = (uint8_t)(ctx->lo >> 5);
        (&ctx->buffer[56])[2] = (uint8_t)(ctx->lo >> 13);
        (&ctx->buffer[56])[3] = (uint8_t)(ctx->lo >> 21);
        (&ctx->buffer[56])[4] = (uint8_t)(ctx->hi << 3);
        body(ctx, ctx->buffer, 64);
        body(ctx, &ctx->buffer[0], 64);
        result[0] = (uint8_t)(ctx->a & 0xFFu);
        result[1] = (uint8_t)((ctx->a >> 8) & 0xFFu);
        result[2] = (uint8_t)((ctx->a >> 16) & 0xFFu);
        result[3] = (uint8_t)((ctx->a >> 24) & 0xFFu);
    }
    """
    res = lift_c_source(src, filename="md5_rfc1321.c")
    zc = res.zc_source
    assert "&ctx.buffer[" not in zc
    assert "u32(&" not in zc
    assert "read_u32_le(" in zc
    assert "_zc_tmp_arg_" in zc
    _check_zc_strict(zc, "md5_rfc1321_shaped_e2e")
    print("[PASS] 8. Lifter E2E: RFC 1321 MD5-shaped C snippet passes --strict-syntax --check-only")


def test_parser_leading_unused_local_decl() -> None:
    src = """
    void foo(void) {
        VKD3D_UNUSED const char *type;
        VKD3D_UNUSED unsigned int i;
        VKD3D_UNUSED int fd;
        type = "ok";
        i = 1u;
        fd = -1;
    }
    """
    unit = parse_c_source(src, filename="vkd3d_unused_local.c")
    fn = next(f for f in unit.functions if f.name == "foo")
    names = [s.name for s in fn.body.stmts if hasattr(s, "name")]
    assert names == ["type", "i", "fd"], f"unexpected local decl names: {names}"
    print("[PASS] 9. Parser: leading VKD3D_UNUSED local declarations inside block")


def test_parser_bare_desig_macro_args() -> None:
    src = """
    struct ext_info { int a; };
    static const struct ext_info exts[] = {
        VK_EXTENSION_COND(EXT_DEBUG_UTILS, EXT_debug_utils,
            VKD3D_CONFIG_FLAG_INIT_STATIC(.DEBUG_UTILS = 1, .FAULT = 1)),
    };
    void init_flags(void) {
        vkd3d_config_flag_global_add(
            VKD3D_CONFIG_FLAG_INIT(.SMALL_VRAM_REBAR = 1, .NO_STAGGERED_SUBMIT = 1));
    }
    """
    unit = parse_c_source(src, filename="vkd3d_bare_desig.c")
    assert any(f.name == "init_flags" for f in unit.functions)
    print("[PASS] 10. Parser: bare .FIELD = 1 designated initializers in macro args")


def test_parser_mingw_float16_complex_filter() -> None:
    from zclang.c_lift_parser import _filter_gcc_e_output_with_sys_typedefs

    pp = (
        '# 1 "user.c"\n'
        '# 1 "/usr/lib/gcc/x86_64-w64-mingw32/14/include/avx512fp16intrin.h" 1 3\n'
        "typedef unsigned int uint32_t;\n"
        "static inline float _helper(_Float16 __A) {\n"
        "  union { _Float16 _Complex __a; float __b; } __u = { .__a = __A };\n"
        "  return __u.__b;\n"
        "}\n"
        '# 2 "user.c" 2\n'
        "uint32_t user_fn(uint32_t x) { return x + 1u; }\n"
    )
    cleaned, sys_tds = _filter_gcc_e_output_with_sys_typedefs(pp, target_path="user.c")
    assert "uint32_t" in sys_tds
    assert "_Float16" not in cleaned
    from zclang.c_lift_ast import CType

    unit = parse_c_source(
        cleaned,
        filename="user.c",
        extra_typedefs={k: CType.prim("u32", c_name=k) for k in sys_tds},
    )
    assert any(f.name == "user_fn" for f in unit.functions)
    # Also parse `_Float16 _Complex` directly in user code
    direct = "void f16_test(void) { union { _Float16 _Complex a; float b; } u = { .b = 0.0f }; (void)u; }\n"
    u2 = parse_c_source(direct, filename="f16_direct.c")
    assert any(f.name == "f16_test" for f in u2.functions)
    print("[PASS] 11. Parser: MinGW _Float16 _Complex header filter & direct parse")


def test_lifter_void_ctx_reassign_and_dispatch_allow_raw() -> None:
    # 1. `const void *data` reassigned inside function (MD5_Update pattern)
    src_md5 = """
    #include <stdint.h>
    struct ctx { uint32_t a; uint64_t lo; };
    static const void *body(struct ctx *c, const void *data, unsigned long size) {
        const uint8_t *p = (const uint8_t *)data;
        c->a += (uint32_t)p[0];
        return (const void *)(p + size);
    }
    void update(struct ctx *c, const void *data, unsigned long size) {
        unsigned long avail = 4ul;
        if (size > avail) {
            data = (const unsigned char *)data + avail;
            size -= avail;
        }
        if (size >= 64ul) {
            data = body(c, data, size);
        }
        c->lo += size;
    }
    """
    res_md5 = lift_c_source(src_md5, filename="void_ctx_update.c")
    assert "_data_in" in res_md5.zc_source or "data: const u8[]" in res_md5.zc_source
    # Verify immutable param `data` is shadowed into a mutable local binding
    assert "data: const u8[] := _data_in" in res_md5.zc_source, res_md5.zc_source

    # 2. Mutually recursive functions calling unsupported `vkd3d_free` under allow_raw=True
    src_rt = """
    extern void vkd3d_free(void *p);
    static int b_fn(void *p, int n);
    static int a_fn(void *p, int n) {
        if (n <= 0) { vkd3d_free(p); return 0; }
        return b_fn(p, n - 1);
    }
    static int b_fn(void *p, int n) {
        return a_fn(p, n - 1);
    }
    int entry(int x) { return x + 1; }
    """
    res_rt = lift_c_source(src_rt, filename="rt_dispatch_raw.c", allow_raw=True)
    assert res_rt.report.raw_count >= 1
    assert "fn entry(" in res_rt.zc_source
    print("[PASS] 12. Lifter: VOID_CTX param shadow & mutual-recursion allow_raw fallback")


def main() -> None:
    test_parser_counted_by_and_attr_macros()
    test_parser_adjacent_macro_string_concat()
    test_parser_com_win32_calling_conv_and_vtables()
    test_parser_nested_designated_init_in_macros()
    test_lifter_addr_of_index_then_index()
    test_lifter_ptr_cast_deref_read()
    test_lifter_exclusivity_self_aliasing()
    test_lifter_md5_rfc1321_shaped_e2e()
    test_parser_leading_unused_local_decl()
    test_parser_bare_desig_macro_args()
    test_parser_mingw_float16_complex_filter()
    test_lifter_void_ctx_reassign_and_dispatch_allow_raw()
    print("\n[ALL PASS] test_c_lift_vkd3d_idioms.py (12/12 suites)")


if __name__ == "__main__":
    main()
