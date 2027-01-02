"""Tests for conservative C11 Mark-and-Sweep tree-shaking and `--abi=native64`."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from zclang.c_lift_ast import CAsmStmt, CFuncDecl, CGlobalVar, CLiftUnit, CType
from zclang.c_lift_flat import (
    lift_c_flat_source,
    prune_dead_static_inlines,
    prune_dead_static_inlines_with_stats,
)
from zclang.c_lift_native64 import (
    lift_c_native64_source,
)
from zclang.c_lift_parser import parse_c_source

REPO_ROOT = Path(__file__).resolve().parent.parent


def _has_gcc() -> bool:
    return shutil.which("gcc") is not None


class TestTreeShaking(unittest.TestCase):
    def test_drops_unused_static_inline_bloat_over_10x(self) -> None:
        parts = []
        # 120 unused static inline functions + unused structs/enums/typedefs
        for i in range(120):
            parts.append(
                f"struct dead_s_{i} {{ int x; long y; }};\n"
                f"static inline int dead_fn_{i}(int v) {{ "
                f"int t = v + {i}; return (t ^ (t << 1)) + {i * 3}; }}\n"
            )
        # Live transitive chain + callback + struct init + enum + inline asm operand
        parts.append(
            """
enum live_mode { LIVE_BASE = 7, LIVE_SHIFT = 1 };
enum dead_mode { DEAD_ZERO = 0 };
typedef int (*op_cb_t)(int);
struct ops_tbl { op_cb_t fn; int bias; };

static inline int leaf_helper(int x) { return (x << LIVE_SHIFT) + LIVE_BASE; }
static inline int mid_helper(int x) { return leaf_helper(x) + 1; }
static int cb_impl(int x) { return x * 3; }
static const struct ops_tbl live_ops = { .fn = cb_impl, .bias = 5 };
static const int dead_global = 99;
static const int live_asm_global = 42;
static void __attribute__((section(".init.text"))) init_hook(void) {}
static const char __kstrtab_pub_entry[] __attribute__((section("__ksymtab_strings"))) = "pub_entry";

int pub_entry(int x) {
    int out = mid_helper(x) + live_ops.fn(x) + live_ops.bias;
    __asm__ volatile("" : : "r"(live_asm_global) : "memory");
    return out;
}
"""
        )
        src = "\n".join(parts)
        unit = parse_c_source(src, filename="bloat.c")
        pruned, stats = prune_dead_static_inlines_with_stats(unit)

        self.assertGreater(stats["funcs_before"], 120)
        self.assertLessEqual(stats["funcs_after"], 6)
        self.assertGreater(stats["funcs_before"] // max(1, stats["funcs_after"]), 10)

        kept_funcs = {f.name for f in pruned.functions}
        self.assertIn("pub_entry", kept_funcs)
        self.assertIn("mid_helper", kept_funcs)
        self.assertIn("leaf_helper", kept_funcs)
        self.assertIn("cb_impl", kept_funcs)
        self.assertIn("init_hook", kept_funcs)
        self.assertNotIn("dead_fn_0", kept_funcs)
        self.assertNotIn("dead_fn_119", kept_funcs)

        kept_globals = {g.name for g in pruned.globals}
        self.assertIn("live_ops", kept_globals)
        self.assertIn("live_asm_global", kept_globals)
        self.assertIn("__kstrtab_pub_entry", kept_globals)
        self.assertNotIn("dead_global", kept_globals)

        kept_enums = {e.name for e in pruned.enums}
        self.assertIn("live_mode", kept_enums)
        self.assertNotIn("dead_mode", kept_enums)

        kept_structs = {s.name for s in pruned.structs}
        self.assertIn("ops_tbl", kept_structs)
        self.assertNotIn("dead_s_0", kept_structs)

        # Output byte reduction > 10x
        unpruned_c = lift_c_native64_source(src, prune=False)
        pruned_c = lift_c_native64_source(src, prune=True)
        self.assertGreater(len(unpruned_c) // max(1, len(pruned_c)), 10)

    def test_preserves_static_used_alias_ctor_dtor_and_file_asm(self) -> None:
        class _AnnotatedFunc(CFuncDecl):
            pass

        unit = CLiftUnit(
            filename="attrs.c",
            functions=(
                CFuncDecl(name="dead_static", ret_type=CType.prim("void"), params=(), is_static=True, is_inline=True),
                CFuncDecl(name="sec_static", ret_type=CType.prim("void"), params=(), is_static=True, link_section=".init.text"),
                CFuncDecl(name="asm_ref_static", ret_type=CType.prim("void"), params=(), is_static=True),
                CFuncDecl(name="public_fn", ret_type=CType.prim("void"), params=(), is_static=False),
            ),
            globals=(
                CGlobalVar(name="dead_g", type=CType.prim("i32"), is_static=True),
                CGlobalVar(name="__UNIQUE_ID_ver1", type=CType.prim("i32"), is_static=True),
                CGlobalVar(name="asm_ref_g", type=CType.prim("i32"), is_static=True),
            ),
        )
        # Attach optional file-level asm metadata dynamically to verify conservative root scan
        object.__setattr__(unit, "file_asms", ("call asm_ref_static; mov asm_ref_g(%rip), %eax",))
        pruned = prune_dead_static_inlines(unit)
        fn_names = {f.name for f in pruned.functions}
        g_names = {g.name for g in pruned.globals}
        self.assertEqual(fn_names, {"sec_static", "asm_ref_static", "public_fn"})
        self.assertEqual(g_names, {"__UNIQUE_ID_ver1", "asm_ref_g"})

    def test_flat32_default_intact(self) -> None:
        src = "int read_ptr(int *p) { return *p + 1; }\n"
        out = lift_c_flat_source(src)
        self.assertIn("zc lift --flat", out)
        self.assertIn("p: u32", out)
        self.assertIn("mmu_ld_u32", out)


class TestNative64(unittest.TestCase):
    def test_no_floats_or_true_div_in_native64_module(self) -> None:
        mod_path = REPO_ROOT / "zclang" / "c_lift_native64.py"
        tree = ast.parse(mod_path.read_text(encoding="utf-8"), filename=str(mod_path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"float literal found in c_lift_native64.py line {node.lineno}")
            if isinstance(node, ast.Div):
                self.fail(f"true division `/` found in c_lift_native64.py line {node.lineno}")

    def test_zc_native64_output_shape(self) -> None:
        src = """
#define EXPORT_SYMBOL(x)
#define NOKPROBE_SYMBOL(x)
typedef int (*cmp_func_t)(const void *key, const void *elt);
__attribute__((section(".text.fast")))
void *bsearch(const void *key, const void *base, unsigned long num, unsigned long size, cmp_func_t cmp) {
    unsigned long start = 0;
    unsigned long end = num;
    while (start < end) {
        unsigned long mid = start + (end - start) / 2;
        const void *p = (const unsigned char *)base + mid * size;
        int result = cmp(key, p);
        if (result < 0) end = mid;
        else if (result > 0) start = mid + 1;
        else return (void *)p;
    }
    return (void *)0;
}
EXPORT_SYMBOL(bsearch);
NOKPROBE_SYMBOL(bsearch);
"""
        zc_out = lift_c_flat_source(src, abi="native64")
        self.assertNotIn("ZcMmuArena", zc_out)
        self.assertNotIn("_m:", zc_out)
        self.assertIn('pub extern "C" fn bsearch(', zc_out)
        self.assertIn('#[link_section(section = ".text.fast")]', zc_out)
        self.assertIn("EXPORT_SYMBOL(bsearch)", zc_out)
        self.assertIn("NOKPROBE_SYMBOL(bsearch)", zc_out)
        self.assertIn("*u8", zc_out)

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_differential_gcc_hweight_gcd_bsearch(self) -> None:
        kernel_lib_src = """
#define EXPORT_SYMBOL(x)
#define EXPORT_SYMBOL_GPL(x)
#define NOKPROBE_SYMBOL(x)

static inline unsigned int dead_hdr_0(unsigned int x) { return x + 1u; }
static inline unsigned int dead_hdr_1(unsigned int x) { return x + 2u; }
static inline unsigned int dead_hdr_2(unsigned int x) { return x + 3u; }
static inline unsigned int dead_hdr_3(unsigned int x) { return x + 4u; }
static inline unsigned int live_xor0(unsigned int x) { return x; }

unsigned int __sw_hweight32(unsigned int w) {
    unsigned int res = live_xor0(w);
    res = res - ((res >> 1) & 0x55555555u);
    res = (res & 0x33333333u) + ((res >> 2) & 0x33333333u);
    res = (res + (res >> 4)) & 0x0F0F0F0Fu;
    return (res * 0x01010101u) >> 24;
}
EXPORT_SYMBOL(__sw_hweight32);

unsigned long __sw_hweight64(unsigned long w) {
    return (unsigned long)__sw_hweight32((unsigned int)w)
        + (unsigned long)__sw_hweight32((unsigned int)(w >> 32));
}
EXPORT_SYMBOL(__sw_hweight64);

unsigned long gcd(unsigned long a, unsigned long b) {
    unsigned long r = a | b;
    if (!a || !b)
        return r;
    while (b != 0) {
        unsigned long t = a % b;
        a = b;
        b = t;
    }
    return a;
}
EXPORT_SYMBOL_GPL(gcd);

typedef int (*cmp_func_t)(const void *key, const void *elt);

void *bsearch(const void *key, const void *base, unsigned long num, unsigned long size, cmp_func_t cmp) {
    unsigned long start = 0;
    unsigned long end = num;
    while (start < end) {
        unsigned long mid = start + (end - start) / 2;
        const void *p = (const unsigned char *)base + mid * size;
        int result = cmp(key, p);
        if (result < 0)
            end = mid;
        else if (result > 0)
            start = mid + 1;
        else
            return (void *)p;
    }
    return (void *)0;
}
EXPORT_SYMBOL(bsearch);
NOKPROBE_SYMBOL(bsearch);
"""
        lifted_c = lift_c_native64_source(kernel_lib_src, emit="c", prune=True)
        self.assertNotIn("ZcMmuArena", lifted_c)
        self.assertNotIn("dead_hdr_0", lifted_c)
        self.assertIn("live_xor0", lifted_c)
        self.assertIn("EXPORT_SYMBOL(__sw_hweight32);", lifted_c)
        self.assertIn("EXPORT_SYMBOL_GPL(gcd);", lifted_c)
        self.assertIn("EXPORT_SYMBOL(bsearch);", lifted_c)
        self.assertIn("NOKPROBE_SYMBOL(bsearch);", lifted_c)

        harness = """
#include <stdio.h>
#include <stdint.h>

extern unsigned int __sw_hweight32(unsigned int w);
extern unsigned long __sw_hweight64(unsigned long w);
extern unsigned long gcd(unsigned long a, unsigned long b);
extern void *bsearch(const void *key, const void *base, unsigned long num, unsigned long size,
                     int (*cmp)(const void *, const void *));

static int cmp_i32(const void *a, const void *b) {
    int va = *(const int *)a;
    int vb = *(const int *)b;
    return (va > vb) - (va < vb);
}

int main(void) {
    unsigned int w32[] = { 0u, 1u, 0x55555555u, 0xdeadbeefu, 0xffffffffu };
    unsigned long w64[] = { 0UL, 1UL, 0x0123456789abcdefUL, 0xffffffffffffffffUL };
    unsigned long ga[] = { 0UL, 48UL, 1071UL, 123456UL, 17UL };
    unsigned long gb[] = { 13UL, 18UL, 462UL, 7890UL, 19UL };
    int arr[] = { -50, -3, 0, 7, 19, 42, 100, 999 };
    int keys[] = { -99, -50, 0, 42, 43, 999, 1000 };

    for (unsigned long i = 0; i < sizeof(w32) / sizeof(w32[0]); i++) {
        printf("hw32:%u\\n", __sw_hweight32(w32[i]));
    }
    for (unsigned long i = 0; i < sizeof(w64) / sizeof(w64[0]); i++) {
        printf("hw64:%lu\\n", __sw_hweight64(w64[i]));
    }
    for (unsigned long i = 0; i < sizeof(ga) / sizeof(ga[0]); i++) {
        printf("gcd:%lu\\n", gcd(ga[i], gb[i]));
    }
    for (unsigned long i = 0; i < sizeof(keys) / sizeof(keys[0]); i++) {
        void *res = bsearch(&keys[i], arr, sizeof(arr) / sizeof(arr[0]), sizeof(arr[0]), cmp_i32);
        long idx = res ? (long)(((const int *)res) - arr) : -1L;
        printf("bs:%ld\\n", idx);
    }
    return 0;
}
"""
        cflags = ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror"]
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            ref_c = tdir / "ref.c"
            lft_c = tdir / "lft.c"
            drv_c = tdir / "drv.c"
            ref_bin = tdir / "ref.out"
            lft_bin = tdir / "lft.out"
            ref_c.write_text(kernel_lib_src, encoding="utf-8")
            lft_c.write_text(lifted_c, encoding="utf-8")
            drv_c.write_text(harness, encoding="utf-8")

            r1 = subprocess.run(["gcc", *cflags, "-Wno-unused-function", str(ref_c), str(drv_c), "-o", str(ref_bin)], capture_output=True, text=True)
            self.assertEqual(r1.returncode, 0, msg=f"ref compile failed: {r1.stderr}")
            r2 = subprocess.run(["gcc", *cflags, str(lft_c), str(drv_c), "-o", str(lft_bin)], capture_output=True, text=True)
            self.assertEqual(r2.returncode, 0, msg=f"lifted compile failed: {r2.stderr}\n---\n{lifted_c}")

            out_ref = subprocess.run([str(ref_bin)], capture_output=True, text=True, check=True).stdout
            out_lft = subprocess.run([str(lft_bin)], capture_output=True, text=True, check=True).stdout
            self.assertEqual(out_lft, out_ref)

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_bitfields_union_valist_and_asm_passthrough(self) -> None:
        src = """
#include <stdarg.h>

struct bf_hdr {
    unsigned int tag : 4;
    unsigned int flags : 4;
    unsigned int : 0;
    unsigned int len : 16;
};

union bf_word {
    unsigned long raw;
    struct bf_hdr hdr;
};

unsigned long pack_hdr(unsigned int tag, unsigned int flags, unsigned int len) {
    union bf_word w;
    w.raw = 0UL;
    w.hdr.tag = tag;
    w.hdr.flags = flags;
    w.hdr.len = len;
    return w.raw;
}

int sum_va(int count, ...) {
    va_list ap;
    int total = 0;
    va_start(ap, count);
    for (int i = 0; i < count; i++) {
        total += va_arg(ap, int);
    }
    va_end(ap);
    return total;
}

int asm_noop_inc(int x) {
    int y = x + 1;
    __asm__ volatile("" : "+r"(y) : : "memory");
    return y;
}
"""
        lifted_c = lift_c_native64_source(src, emit="c", prune=True)
        self.assertIn("unsigned int tag : 4;", lifted_c)
        self.assertIn("__asm__ volatile(\"\" : \"+r\"(y) : : \"memory\");", lifted_c)
        self.assertIn("__builtin_va_list ap;", lifted_c)

        drv = """
#include <stdio.h>
extern unsigned long pack_hdr(unsigned int tag, unsigned int flags, unsigned int len);
extern int sum_va(int count, ...);
extern int asm_noop_inc(int x);
int main(void) {
    printf("%lu:%d:%d\\n", pack_hdr(5u, 9u, 1234u), sum_va(4, 10, 20, 30, 40), asm_noop_inc(41));
    return 0;
}
"""
        cflags = ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror"]
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            (tdir / "ref.c").write_text(src, encoding="utf-8")
            (tdir / "lft.c").write_text(lifted_c, encoding="utf-8")
            (tdir / "drv.c").write_text(drv, encoding="utf-8")
            subprocess.run(["gcc", *cflags, str(tdir / "ref.c"), str(tdir / "drv.c"), "-o", str(tdir / "ref.out")], check=True)
            subprocess.run(["gcc", *cflags, str(tdir / "lft.c"), str(tdir / "drv.c"), "-o", str(tdir / "lft.out")], check=True)
            out_ref = subprocess.run([str(tdir / "ref.out")], capture_output=True, text=True, check=True).stdout
            out_lft = subprocess.run([str(tdir / "lft.out")], capture_output=True, text=True, check=True).stdout
            self.assertEqual(out_lft, out_ref)

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_typeof_compiletime_assert_and_unique_id_unused(self) -> None:
        src = """
unsigned long gcd_sym(unsigned long a, unsigned long b);
extern __typeof__(gcd_sym) gcd_sym;
static const unsigned long __UNIQUE_ID___addressable_gcd1 = 0UL;

unsigned long gcd_sym(unsigned long a, unsigned long b) {
    __typeof__(a) __tmp = a;
    volatile __typeof__(a) *p = &a;
    const volatile __typeof__(*p) *q = p;
    extern void __compiletime_assert_43(void);
    if (0)
        __compiletime_assert_43();
    return __tmp + (unsigned long)(*q) + b;
}
"""
        lifted_c = lift_c_native64_source(src, emit="c", prune=True)
        self.assertIn("extern __typeof__(gcd_sym) gcd_sym;", lifted_c)
        self.assertIn("__typeof__(a) __tmp = a;", lifted_c)
        self.assertIn("volatile __typeof__(a) *p = (&a);", lifted_c)
        self.assertIn("extern void __compiletime_assert_43(void);", lifted_c)
        self.assertIn("__attribute__((unused))", lifted_c)

        drv = """
#include <stdio.h>
extern unsigned long gcd_sym(unsigned long a, unsigned long b);
int main(void) {
    printf("%lu\\n", gcd_sym(10UL, 5UL));
    return 0;
}
"""
        cflags = ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror"]
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            (tdir / "lft.c").write_text(lifted_c, encoding="utf-8")
            (tdir / "drv.c").write_text(drv, encoding="utf-8")
            r = subprocess.run(
                ["gcc", *cflags, str(tdir / "lft.c"), str(tdir / "drv.c"), "-o", str(tdir / "lft.out")],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")
            out = subprocess.run([str(tdir / "lft.out")], capture_output=True, text=True, check=True).stdout
            self.assertEqual(out.strip(), "25")

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_multidim_incomplete_array_and_fn_returning_ptr_to_array(self) -> None:
        src = """
extern unsigned char __x86_indirect_thunk_array[][32];
struct kmem_cache;
typedef struct kmem_cache *kmem_buckets[14];
kmem_buckets *kmem_buckets_create(const char *name, unsigned int flags, void (*ctor)(void *));
unsigned long use_arr_api(void) {
    (void)__x86_indirect_thunk_array;
    (void)kmem_buckets_create;
    return 1UL;
}
"""
        lifted_c = lift_c_native64_source(src, emit="c", prune=True)
        self.assertIn("extern unsigned char __x86_indirect_thunk_array[][32];", lifted_c)
        self.assertNotIn("[32][]", lifted_c)
        self.assertIn("(*kmem_buckets_create(", lifted_c)
        self.assertIn("))[14];", lifted_c)

        # Also directly guard reversed AST dims `(32, None)` -> `[][32]`
        from zclang.c_lift_native64 import _format_c_array_suffix
        self.assertEqual(_format_c_array_suffix((32, None)), "[][32]")
        self.assertEqual(_format_c_array_suffix((None, 32)), "[][32]")

        cflags = ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-c"]
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            (tdir / "lft.c").write_text(lifted_c, encoding="utf-8")
            r = subprocess.run(
                ["gcc", *cflags, str(tdir / "lft.c"), "-o", str(tdir / "lft.o")],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_register_asm_reg_and_toposort_type_decls(self) -> None:
        import platform
        from zclang.c_lift_ast import CBlock, CBinOp, CField, CIdent, CReturn, CStructDecl, CTypedefDecl, CUnionDecl, CVarDecl
        from zclang.c_lift_native64 import emit_native64_c

        arch = platform.machine().lower()
        sp_reg = "sp" if arch in ("aarch64", "arm64") else "rsp"
        callee_reg = "x19" if arch in ("aarch64", "arm64") else "r15"

        # 1. Deliberately reversed type order: outer struct BEFORE union and cpumask,
        #    array typedef depending on struct cpumask, and self-referential pointer.
        cpumask_t = CType.struct("cpumask")
        fpregs_t = CType.union("fpregs_state")
        sifields_t = CType.union("__sifields")
        node_ptr_t = CType.struct("list_node", ptr_depth=1)

        gv_sp = CGlobalVar(name="current_stack_pointer", type=CType.prim("u64"))
        object.__setattr__(gv_sp, "asm_reg", sp_reg)
        lv_saved = CVarDecl(name="saved_reg", type=CType.prim("u64"))
        object.__setattr__(lv_saved, "asm_reg", callee_reg)

        unit = CLiftUnit(
            filename="topo_reg.c",
            typedefs=(
                CTypedefDecl(name="cpumask_var_t", target=CType.struct("cpumask").with_array(1)),
            ),
            structs=(
                CStructDecl(
                    name="task_outer",
                    fields=(
                        CField(name="regs", type=fpregs_t),
                        CField(name="_sifields", type=sifields_t),
                        CField(name="mask", type=cpumask_t),
                        CField(name="node", type=node_ptr_t),
                    ),
                ),
                CStructDecl(
                    name="list_node",
                    fields=(CField(name="next", type=node_ptr_t),),
                ),
                CStructDecl(
                    name="cpumask",
                    fields=(CField(name="bits", type=CType.prim("u64").with_array(1)),),
                ),
            ),
            unions=(
                CUnionDecl(
                    name="fpregs_state",
                    fields=(CField(name="x", type=CType.prim("u64")),),
                ),
                CUnionDecl(
                    name="__sifields",
                    fields=(CField(name="sig", type=CType.prim("i32")),),
                ),
            ),
            globals=(gv_sp,),
            functions=(
                CFuncDecl(
                    name="read_regs_and_size",
                    ret_type=CType.prim("u64"),
                    params=(),
                    body=CBlock(
                        stmts=(
                            lv_saved,
                            CReturn(value=CBinOp(op="+", left=CIdent(name="current_stack_pointer"), right=CIdent(name="saved_reg"))),
                        )
                    ),
                ),
            ),
        )
        lifted_c = emit_native64_c(unit)
        self.assertIn(f'register unsigned long current_stack_pointer __asm__("{sp_reg}");', lifted_c)
        self.assertIn(f'register unsigned long saved_reg __asm__("{callee_reg}");', lifted_c)

        # Verify topological ordering in emitted source
        self.assertLess(lifted_c.index("struct cpumask {"), lifted_c.index("typedef struct cpumask cpumask_var_t[1];"))
        self.assertLess(lifted_c.index("union fpregs_state {"), lifted_c.index("struct task_outer {"))
        self.assertLess(lifted_c.index("union __sifields {"), lifted_c.index("struct task_outer {"))
        self.assertLess(lifted_c.index("struct cpumask {"), lifted_c.index("struct task_outer {"))

        # Reading a register variable is the point; clang calls it uninitialized.
        cflags = ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-uninitialized", "-c"]
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            obj = tdir / "topo_reg.o"
            (tdir / "topo_reg.c").write_text(lifted_c, encoding="utf-8")
            r = subprocess.run(["gcc", *cflags, str(tdir / "topo_reg.c"), "-o", str(obj)], capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")
            if shutil.which("nm"):
                nm_out = subprocess.run(["nm", "--defined-only", str(obj)], capture_output=True, text=True, check=True).stdout
                self.assertNotIn("current_stack_pointer", nm_out)
                self.assertIn("read_regs_and_size", nm_out)

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_extern_inline_no_external_symbol(self) -> None:
        src = """
extern __inline__ __attribute__((__gnu_inline__)) unsigned long native_save_fl(void) {
    return 0x246UL;
}
unsigned long call_save_fl(void) {
    return native_save_fl();
}
"""
        lifted_c = lift_c_native64_source(src, emit="c", prune=True)
        self.assertIn("static inline unsigned long native_save_fl(void)", lifted_c)
        self.assertNotIn("extern inline unsigned long native_save_fl", lifted_c)

        cflags = ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-c"]
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            obj = tdir / "irq.o"
            (tdir / "irq.c").write_text(lifted_c, encoding="utf-8")
            r = subprocess.run(["gcc", *cflags, str(tdir / "irq.c"), "-o", str(obj)], capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")
            if shutil.which("nm"):
                nm_out = subprocess.run(["nm", "-g", "--defined-only", str(obj)], capture_output=True, text=True, check=True).stdout
                self.assertNotIn("native_save_fl", nm_out)
                self.assertIn("call_save_fl", nm_out)

    def test_cli_invocation_and_stats_json(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            in_c = tdir / "sample.c"
            out_c = tdir / "sample_out.c"
            stats_j = tdir / "stats.json"
            in_c.write_text(
                "static inline int dead_a(int x) { return x; }\n"
                "static inline int live_a(int x) { return x + 1; }\n"
                "int pub_a(int x) { return live_a(x); }\n",
                encoding="utf-8",
            )
            res = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.c_lift_native64",
                    str(in_c),
                    "-o",
                    str(out_c),
                    "--format",
                    "c",
                    "--stats-json",
                    str(stats_j),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            self.assertTrue(out_c.is_file())
            stats = json.loads(stats_j.read_text(encoding="utf-8"))
            self.assertEqual(stats["abi"], "native64")
            self.assertEqual(stats["funcs_before"], 3)
            self.assertEqual(stats["funcs_after"], 2)
            self.assertEqual(stats["funcs_pruned"], 1)

    def test_char_and_str_literal_quoting(self) -> None:
        src = r"""
unsigned long my_strlen(const char *s) {
    const char *sc;
    for (sc = s; *sc != '\0'; ++sc) {}
    return (unsigned long)(sc - s);
}
const char *my_fmt(void) {
    return "%s%s%p: %s\n";
}
"""
        lifted_c = lift_c_native64_source(src, filename="str_char_lit.c", emit="c")
        self.assertIn(r"'\0'", lifted_c)
        self.assertIn(r'"%s%s%p: %s\n"', lifted_c)
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            c_p = tdir / "str_char_lit.c"
            o_p = tdir / "str_char_lit.o"
            c_p.write_text(lifted_c, encoding="utf-8")
            r = subprocess.run(
                ["gcc", "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(c_p), "-o", str(o_p)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")

    def test_fail_closed_unsupported_stmt_and_expr(self) -> None:
        from zclang.c_lift_ast import CBlock, CExpr, CExprStmt, CStmt
        from zclang.c_lift_native64 import emit_native64_c, emit_native64_zc

        class _UnknownStmt(CStmt):
            pass

        class _UnknownExpr(CExpr):
            pass

        u_stmt = CLiftUnit(
            filename="bad_stmt.c",
            functions=(
                CFuncDecl(
                    name="f",
                    ret_type=CType.prim("void"),
                    params=(),
                    body=CBlock(stmts=(_UnknownStmt(),)),
                ),
            ),
        )
        with self.assertRaises(NotImplementedError):
            emit_native64_c(u_stmt)
        with self.assertRaises(NotImplementedError):
            emit_native64_zc(u_stmt)

        u_expr = CLiftUnit(
            filename="bad_expr.c",
            functions=(
                CFuncDecl(
                    name="f",
                    ret_type=CType.prim("void"),
                    params=(),
                    body=CBlock(stmts=(CExprStmt(expr=_UnknownExpr()),)),
                ),
            ),
        )
        with self.assertRaises(NotImplementedError):
            emit_native64_c(u_expr)
        with self.assertRaises(NotImplementedError):
            emit_native64_zc(u_expr)

    def test_zc_emitter_real_code_no_commented_out_c(self) -> None:
        src = """
int clamp_pos(int x, int hi) {
    if (x < 0) return 0;
    if (x > hi) return hi;
    return x;
}
"""
        zc_out = lift_c_native64_source(src, emit="zc", prune=True)
        self.assertIn('pub extern "C" fn clamp_pos(', zc_out)
        self.assertIn("return 0", zc_out)
        self.assertNotIn("// return", zc_out)
        self.assertNotIn("// if", zc_out)

        asm_src = "int asm_fn(int x) { __asm__ goto(\"\" :::: out); return x; out: return 0; }\n"
        with self.assertRaises(NotImplementedError):
            lift_c_native64_source(asm_src, emit="zc", prune=True)

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_ptr_to_array_vs_array_of_ptrs_crc32_pattern(self) -> None:
        src = """
static inline unsigned int crc32_le_generic(
    unsigned int crc,
    const unsigned char *p,
    unsigned long len,
    const unsigned int (*tab)[256],
    unsigned int polynomial
) {
    (void)polynomial;
    for (unsigned long i = 0; i < len; i++) {
        crc = (*tab)[(crc ^ p[i]) & 0xffu];
    }
    return crc;
}
static const unsigned int crc32table_le[4][256] = { { 1u, 2u, 3u } };
unsigned int crc32_le_call(unsigned int crc, const unsigned char *p, unsigned long len) {
    return crc32_le_generic(crc, p, len, crc32table_le, 0xedb88320u);
}
"""
        lifted_c = lift_c_native64_source(src, filename="crc_pta.c", emit="c", prune=True)
        self.assertIn("const unsigned int (*tab)[256]", lifted_c)
        self.assertNotIn("const unsigned int *tab[256]", lifted_c)
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            c_p = tdir / "crc_pta.c"
            o_p = tdir / "crc_pta.o"
            c_p.write_text(lifted_c, encoding="utf-8")
            r = subprocess.run(
                ["gcc", "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(c_p), "-o", str(o_p)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_preserve_kernel_gcc_attributes(self) -> None:
        src = """
struct __attribute__((packed)) p_hdr {
    unsigned char a;
    unsigned int b __attribute__((aligned(8)));
};
struct __attribute__((__aligned__(16))) a_box {
    int x;
};
typedef int __attribute__((__may_alias__)) alias_i32;
static __attribute__((always_inline)) inline int ai_helper(int x __attribute__((unused))) {
    return x + 1;
}
static __attribute__((noinline)) int ni_helper(int x) {
    return ai_helper(x);
}
static void dummy_cleanup(int *p) { (void)p; }
__attribute__((noreturn)) void die_forever(void) {
    for (;;) {}
}
__attribute__((section(".init.text"))) int init_entry(void) {
    int v __attribute__((cleanup(dummy_cleanup))) = ni_helper(41);
    alias_i32 a = (alias_i32)v;
    return (int)sizeof(struct p_hdr) + (int)sizeof(struct a_box) + a;
}
"""
        lifted_c = lift_c_native64_source(src, filename="attrs_full.c", emit="c", prune=False)
        for attr_tok in (
            "packed",
            "aligned(8)",
            "aligned(16)",
            "may_alias",
            "always_inline",
            "noinline",
            "noreturn",
            'section(".init.text")',
            "cleanup(dummy_cleanup)",
            "unused",
        ):
            self.assertIn(attr_tok, lifted_c, msg=f"missing attr {attr_tok} in:\n{lifted_c}")
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            c_p = tdir / "attrs_full.c"
            o_p = tdir / "attrs_full.o"
            c_p.write_text(lifted_c, encoding="utf-8")
            # Kernel section names are ELF: on macOS, compile the object for Linux.
            target = ["--target=x86_64-linux-gnu"] if sys.platform == "darwin" else []
            r = subprocess.run(
                ["gcc", *target, "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(c_p), "-o", str(o_p)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_stmt_expr_auto_type_unique_id_min(self) -> None:
        src = """
int linux_min_auto(int remaining, int rowsize) {
    return ({
        __auto_type __UNIQUE_ID_x_8 = (remaining);
        __auto_type __UNIQUE_ID_y_9 = (rowsize);
        __UNIQUE_ID_x_8 < __UNIQUE_ID_y_9 ? __UNIQUE_ID_x_8 : __UNIQUE_ID_y_9;
    });
}
"""
        lifted_c = lift_c_native64_source(src, filename="min_auto.c", emit="c", prune=True)
        self.assertIn("__auto_type __UNIQUE_ID_x_8", lifted_c)
        self.assertNotIn("struct __auto_type", lifted_c)
        drv = """
#include <stdio.h>
extern int linux_min_auto(int remaining, int rowsize);
int main(void) {
    printf("%d:%d\\n", linux_min_auto(12, 16), linux_min_auto(32, 16));
    return 0;
}
"""
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            (tdir / "lft.c").write_text(lifted_c, encoding="utf-8")
            (tdir / "drv.c").write_text(drv, encoding="utf-8")
            r = subprocess.run(
                ["gcc", "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", str(tdir / "lft.c"), str(tdir / "drv.c"), "-o", str(tdir / "out")],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")
            out = subprocess.run([str(tdir / "out")], capture_output=True, text=True, check=True).stdout
            self.assertEqual(out.strip(), "12:16")

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_restrict_param_spacing_and_inline_packed_struct_ptr(self) -> None:
        src = r"""
extern char *stpcpy(char *__restrict dest, const char *__restrict src);
char *stpcpy(char *__restrict dest, const char *__restrict src) {
    while ((*dest++ = *src++) != '\0')
        ;
    return --dest;
}
int memcmp_packed_ex(const void *cs, const void *ct, unsigned long count) {
    const unsigned long *u1 = cs;
    const unsigned long *u2 = ct;
    const struct { __typeof__(*u1) x; } __attribute__((__packed__)) *__pptr = (__typeof__(__pptr))u1;
    const struct { __typeof__(*u2) x; } __attribute__((__packed__)) *__pptr2 = (__typeof__(__pptr2))u2;
    (void)count;
    return (int)(__pptr->x - __pptr2->x);
}
"""
        lifted_c = lift_c_native64_source(src, filename="string_fix.c", emit="c", prune=True)
        self.assertNotIn("__restrictdest", lifted_c)
        self.assertNotIn("__restrictsrc", lifted_c)
        self.assertIn("__restrict dest", lifted_c)
        self.assertIn("__restrict src", lifted_c)
        self.assertIn("struct __attribute__((packed)) {", lifted_c)
        self.assertNotIn("*__pptr __attribute__((packed))", lifted_c)
        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            c_p = tdir / "string_fix.c"
            o_p = tdir / "string_fix.o"
            c_p.write_text(lifted_c, encoding="utf-8")
            r = subprocess.run(
                ["gcc", "-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(c_p), "-o", str(o_p)],
                capture_output=True,
                text=True,
            )
            self.assertEqual(r.returncode, 0, msg=f"gcc failed: {r.stderr}\n---\n{lifted_c}")


if __name__ == "__main__":
    unittest.main()
