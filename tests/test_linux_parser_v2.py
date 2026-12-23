#!/usr/bin/env python3
"""Verification suite for Linux v6.12 parser v2, ELF link_section, and expanded silicon dialects.

Covers:
  1. Strict zero-float & zero-Div AST audit on c_lift_ast.py, c_lift_parser.py, silicon_dialect.py.
  2. Exact fs/d_path.c SYSCALL_DEFINE* __typeof(__builtin_choose_expr(...)) snippet + multi-arg variants.
  3. Nested GCC statement expressions ({ ; ({ ... }); }), (__extension__ ({ ... })), and CAsmStmt retention.
  4. ELF link_section extraction on functions and globals (all attribute spellings, no struct-field leak).
  5. Expanded x86-64 & ARM64 inline asm classification, alt_metadata honesty, boundary safety,
     unique op_id check, and Lean 4 FNV-1a seal parity across every loaded silicon op.
"""

from __future__ import annotations

import ast
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift_ast import (
    CAsmStmt,
    CBinOp,
    CBuiltinChooseExpr,
    CBuiltinTypesCompatible,
    CStmtExpr,
)
from zclang.c_lift_parser import parse_c_source
from zclang.silicon_dialect import (
    EFFECT_BITS,
    IMPURE_EFFECT_MASK,
    LAW_BITS,
    SILICON_MAGIC,
    SILICON_VERSION,
    compute_silicon_op_seal,
    load_default_dialects,
)


class TestLinuxParserV2(unittest.TestCase):
    def test_zero_float_and_zero_div_audit(self) -> None:
        for rel in ("zclang/c_lift_ast.py", "zclang/c_lift_parser.py", "zclang/silicon_dialect.py"):
            path = REPO_ROOT / rel
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=rel)
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"float literal in {rel}:{node.lineno}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                    self.fail(f"float() call in {rel}:{node.lineno}")
                if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                    self.fail(f"true-division `/` in {rel}:{node.lineno}")

    def test_fs_d_path_syscall_define_exact(self) -> None:
        src = r"""
struct pt_regs { unsigned long di; unsigned long si; unsigned long dx; };
struct alloc_tag;
void *kmem_cache_alloc_noprof(void *cachep, unsigned long flags);
static long __se_sys_getcwd(
    __typeof(__builtin_choose_expr((__builtin_types_compatible_p(typeof(( char *)0), typeof(0LL)) || __builtin_types_compatible_p(typeof(( char *)0), typeof(0ULL))), 0LL, 0L)) buf,
    __typeof(__builtin_choose_expr((__builtin_types_compatible_p(typeof(( unsigned long)0), typeof(0LL)) || __builtin_types_compatible_p(typeof(( unsigned long)0), typeof(0ULL))), 0LL, 0L)) size
);
static inline __attribute__((__gnu_inline__)) __attribute__((__unused__)) __attribute__((no_instrument_function))
long __do_sys_getcwd(char * buf, unsigned long size);
long __x64_sys_getcwd(const struct pt_regs *regs);
;
long __x64_sys_getcwd(const struct pt_regs *regs) { return __se_sys_getcwd(regs->di, regs->si); }
static long __se_sys_getcwd(
    __typeof(__builtin_choose_expr((__builtin_types_compatible_p(typeof(( char *)0), typeof(0LL)) || __builtin_types_compatible_p(typeof(( char *)0), typeof(0ULL))), 0LL, 0L)) buf,
    __typeof(__builtin_choose_expr((__builtin_types_compatible_p(typeof(( unsigned long)0), typeof(0LL)) || __builtin_types_compatible_p(typeof(( unsigned long)0), typeof(0ULL))), 0LL, 0L)) size
) {
    long ret = __do_sys_getcwd(( char *) buf, ( unsigned long) size);
    (void)((int)(sizeof(struct { int:(-!!(!(__builtin_types_compatible_p(typeof(( char *)0), typeof(0LL)) || __builtin_types_compatible_p(typeof(( char *)0), typeof(0ULL))) && sizeof(char *) > sizeof(long))); }))),
    (void)((int)(sizeof(struct { int:(-!!(!(__builtin_types_compatible_p(typeof(( unsigned long)0), typeof(0LL)) || __builtin_types_compatible_p(typeof(( unsigned long)0), typeof(0ULL))) && sizeof(unsigned long) > sizeof(long))); })));
    do { } while (0);
    return ret;
}
static inline __attribute__((__gnu_inline__)) __attribute__((__unused__)) __attribute__((no_instrument_function))
long __do_sys_getcwd(char * buf, unsigned long size) {
    void *names_cachep = (void *)0;
    char *page = ({ ; ({ struct alloc_tag * __attribute__((__unused__)) _old = ((void *)0); typeof(kmem_cache_alloc_noprof(names_cachep, 1UL)) _res = kmem_cache_alloc_noprof(names_cachep, ((( unsigned long)(((((1UL))) << (1))|((((1UL))) << (2)))) | (( unsigned long)((((1UL))) << (3))))); do {} while (0); _res; }); });
    (void)page;
    (void)size;
    return buf ? 1L : 0L;
}
"""
        unit = parse_c_source(src, filename="fs/d_path.c")
        se = unit.get_func("__se_sys_getcwd")
        self.assertIsNotNone(se)
        assert se is not None
        self.assertIsNotNone(se.body)
        self.assertEqual(len(se.params), 2)
        p0 = se.params[0]
        self.assertEqual(p0.name, "buf")
        self.assertEqual(p0.type.kind, "typeof")
        self.assertIsInstance(p0.type.typeof_expr, CBuiltinChooseExpr)
        ch = p0.type.typeof_expr
        assert isinstance(ch, CBuiltinChooseExpr)
        self.assertIsInstance(ch.cond, CBinOp)
        assert isinstance(ch.cond, CBinOp)
        self.assertEqual(ch.cond.op, "||")
        self.assertIsInstance(ch.cond.left, CBuiltinTypesCompatible)
        self.assertIsInstance(ch.cond.right, CBuiltinTypesCompatible)

        do_fn = unit.get_func("__do_sys_getcwd")
        self.assertIsNotNone(do_fn)
        assert do_fn is not None and do_fn.body is not None
        self.assertTrue(any(isinstance(getattr(s, "init", None), CStmtExpr) for s in do_fn.body.stmts))

    def test_syscall_multi_arg_and_nested_typeof_variants(self) -> None:
        src = r"""
typedef unsigned int gfp_t;
static long __se_sys_multi(
    __typeof(__builtin_choose_expr((__builtin_types_compatible_p(typeof((const char *)0), typeof(0LL)) && !__builtin_types_compatible_p(gfp_t *, void *)), (1 ? 0LL : 0L), 0ULL)) a,
    __typeof(__typeof(__builtin_choose_expr((__builtin_types_compatible_p(typeof((long)0), typeof(0L)) || __builtin_types_compatible_p(typeof((int)0), typeof(0LL))), 0L, 0LL))) b,
    __typeof__(__builtin_choose_expr(1, 0LL, 0L)) c
) {
    return (long)(a + b + c);
}
"""
        unit = parse_c_source(src, filename="multi_syscall.c")
        fn = unit.get_func("__se_sys_multi")
        self.assertIsNotNone(fn)
        assert fn is not None
        self.assertEqual([p.name for p in fn.params], ["a", "b", "c"])
        self.assertTrue(all(p.type.kind == "typeof" for p in fn.params))
        self.assertIsInstance(fn.params[0].type.typeof_expr, CBuiltinChooseExpr)
        self.assertEqual(fn.params[1].type.kind, "typeof")

    def test_nested_stmt_expr_and_keep_asm(self) -> None:
        src = r"""
int nested_expr_with_asm(int x) {
    int y = ({ ; ({ int t = x + 1; __asm__ volatile("pause" ::: "memory"); t; }); });
    int z = (__extension__ ({ ; ({ int u = y * 2; u; }); }));
    return z;
}
"""
        unit = parse_c_source(src, filename="nested_stmt_expr.c")
        fn = unit.get_func("nested_expr_with_asm")
        self.assertIsNotNone(fn)
        assert fn is not None and fn.body is not None

        found_asm = []

        def walk_stmt(s: object) -> None:
            if isinstance(s, CAsmStmt):
                found_asm.append(s)
            for field_name in getattr(s, "__dataclass_fields__", ()):
                val = getattr(s, field_name)
                if isinstance(val, tuple):
                    for item in val:
                        walk_stmt(item)
                elif val is not None and hasattr(val, "__dataclass_fields__"):
                    walk_stmt(val)

        walk_stmt(fn.body)
        self.assertEqual(len(found_asm), 1)
        self.assertEqual(found_asm[0].template, "pause")
        self.assertTrue(found_asm[0].is_volatile)

    def test_link_section_extraction_functions_and_globals(self) -> None:
        src = r"""
struct S { __attribute__((section(".leak.guard"))) int field; };

__attribute__((section(".init.text")))
static int early_init(void) { return 1; }

__attribute__((__section__(".rodata.str"), unused))
const char banner[] = "zc";

__section__(".data.percpu")
static unsigned long cpu_ticks = 0UL;

__section(".text.unlikely")
int cold_path(int x);

__attribute__((section(".init" ".text")))
int split_sec(void) { return 2; }

int trailing_fn(void) __attribute__((section(".exit.text"))) { return 3; }

int plain_fn(void) { return 0; }

int a __attribute__((section(".sec.a"))) = 1, b __section__(".sec.b") = 2;

__attribute__((section(".init.text")))
int override_fn(void) __attribute__((section(".text.override"))) { return 4; }

extern "C" {
__attribute__((section(".extc.text")))
int extc_fn(void) { return 5; }
}

static __section__(".rodata.mid") const int mid_arr[2] = { 1, 2 };
int plain_global = 7;
"""
        unit = parse_c_source(src, filename="sections.c")
        self.assertEqual(unit.get_func("early_init").link_section, ".init.text")
        self.assertEqual(unit.get_func("cold_path").link_section, ".text.unlikely")
        self.assertEqual(unit.get_func("split_sec").link_section, ".init.text")
        self.assertEqual(unit.get_func("trailing_fn").link_section, ".exit.text")
        self.assertEqual(unit.get_func("plain_fn").link_section, "")
        self.assertEqual(unit.get_func("override_fn").link_section, ".text.override")
        self.assertEqual(unit.get_func("extc_fn").link_section, ".extc.text")

        self.assertEqual(unit.get_global("banner").link_section, ".rodata.str")
        self.assertEqual(unit.get_global("cpu_ticks").link_section, ".data.percpu")
        self.assertEqual(unit.get_global("a").link_section, ".sec.a")
        self.assertEqual(unit.get_global("b").link_section, ".sec.b")
        self.assertEqual(unit.get_global("mid_arr").link_section, ".rodata.mid")
        self.assertEqual(unit.get_global("plain_global").link_section, "")

    def test_expanded_x86_64_and_arm64_asm_classification(self) -> None:
        reg = load_default_dialects()

        # x86-64 per-CPU, lock atomics, bitops, privileged/control ops
        x86_cases = [
            ("movq %%gs:%P1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("movl %%fs:0x28, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock; addl %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock ; subq %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock incl %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock decl %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock; cmpxchgq %2, %1", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock; xaddl %0, %1", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock btsl %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock btrl %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock btcl %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock orl %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock andl %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("lock xorl %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("btq %1, %0", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("bsfl %1, %0", "known_silicon_op", 0, LAW_BITS["pure"]),
            ("bsrq %1, %0", "known_silicon_op", 0, LAW_BITS["pure"]),
            ("tzcntl %1, %0", "known_silicon_op", 0, LAW_BITS["pure"]),
            ("lzcntq %1, %0", "known_silicon_op", 0, LAW_BITS["pure"]),
            ("popcntq %1, %0", "known_silicon_op", 0, LAW_BITS["pure"]),
            ("xchgq %0, %1", "known_silicon_op", EFFECT_BITS["atomic"], 0),
            ("stac", "known_silicon_op", EFFECT_BITS["pagetable"], 0),
            ("clac", "known_silicon_op", EFFECT_BITS["pagetable"], 0),
            ("cpuid", "known_silicon_op", EFFECT_BITS["barrier"], 0),
            ("rdmsr", "known_silicon_op", EFFECT_BITS["mmio"], 0),
            ("wrmsr", "known_silicon_op", EFFECT_BITS["mmio"], 0),
            ("movq %%cr3, %0", "known_silicon_op", EFFECT_BITS["pagetable"], 0),
            ("movq %0, %%cr4", "known_silicon_op", EFFECT_BITS["pagetable"], 0),
            ("movq %%cr8, %0", "known_silicon_op", EFFECT_BITS["irq"], 0),
            ("invlpg (%0)", "known_silicon_op", EFFECT_BITS["pagetable"], 0),
            ("ud2", "known_silicon_op", EFFECT_BITS["irq"], 0),
            ("int3", "known_silicon_op", EFFECT_BITS["irq"], 0),
            ("nop", "known_silicon_op", EFFECT_BITS["barrier"], LAW_BITS["idempotent"]),
            ("pause", "known_silicon_op", EFFECT_BITS["barrier"], LAW_BITS["idempotent"]),
            ("hlt", "known_silicon_op", EFFECT_BITS["irq"], 0),
            ("cli", "known_silicon_op", EFFECT_BITS["irq"], 0),
            ("sti", "known_silicon_op", EFFECT_BITS["irq"], 0),
            ("pushfq", "known_silicon_op", EFFECT_BITS["barrier"], 0),
            ("popfq", "known_silicon_op", EFFECT_BITS["irq"], 0),
            ("mfence", "known_silicon_op", EFFECT_BITS["barrier"], LAW_BITS["idempotent"]),
            ("lfence", "known_silicon_op", EFFECT_BITS["barrier"], LAW_BITS["idempotent"]),
            ("sfence", "known_silicon_op", EFFECT_BITS["barrier"], LAW_BITS["idempotent"]),
            ("rdtsc", "known_silicon_op", EFFECT_BITS["barrier"], 0),
            ("rdtscp", "known_silicon_op", EFFECT_BITS["barrier"], 0),
        ]
        for tpl, want_kind, want_eff, want_law in x86_cases:
            am = reg.match_asm_template(tpl, is_volatile=True)
            self.assertEqual(am.kind, want_kind, f"{tpl!r} -> {am}")
            self.assertEqual(am.effect_mask & want_eff, want_eff, f"{tpl!r} eff={am.effect_mask:#x}")
            if want_eff == 0:
                self.assertEqual(am.effect_mask, 0, f"{tpl!r} expected pure")
            self.assertEqual(am.law_mask, want_law, f"{tpl!r} law={am.law_mask:#x}")

        # ARM64 sysregs, barriers, TLB/cache, LL/SC & LSE atomics, traps
        arm_cases = [
            ("mrs %0, tpidr_el1", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("mrs %0, tpidr_el0", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("mrs %0, sp_el0", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("mrs %0, midr_el1", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("msr daifset, #2", "known_silicon_op", EFFECT_BITS["irq"]),
            ("tlbi vmalle1is", "known_silicon_op", EFFECT_BITS["pagetable"]),
            ("dc civac, %0", "known_silicon_op", EFFECT_BITS["dma"] | EFFECT_BITS["barrier"]),
            ("ic ialluis", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("dsb ish", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("dmb ishst", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("isb", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("ldxr %w0, [%1]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("stxr %w0, %w1, [%2]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("ldaxr %0, [%1]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("stlxr %w0, %1, [%2]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("casal %0, %1, [%2]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("swpal %0, %1, [%2]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("ldaddal %0, %1, [%2]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("stsetl %0, [%1]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("stclrl %0, [%1]", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("clrex", "known_silicon_op", EFFECT_BITS["atomic"]),
            ("brk #0x800", "known_silicon_op", EFFECT_BITS["irq"]),
            ("wfe", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("wfi", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("sev", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("yield", "known_silicon_op", EFFECT_BITS["barrier"]),
            ("eret", "known_silicon_op", EFFECT_BITS["irq"] | EFFECT_BITS["pagetable"]),
        ]
        for tpl, want_kind, want_eff in arm_cases:
            am = reg.match_asm_template(tpl, is_volatile=True)
            self.assertEqual(am.kind, want_kind, f"{tpl!r} -> {am}")
            self.assertEqual(am.effect_mask & want_eff, want_eff, f"{tpl!r} eff={am.effect_mask:#x}")

        # Section metadata & ALTERNATIVE honesty checks
        alt_pure = (
            '.pushsection .altinstructions,"a"\\n'
            ".long 1b - .\\n"
            ".popsection\\n"
        )
        am_alt_pure = reg.match_asm_template(alt_pure, is_volatile=True)
        self.assertEqual(am_alt_pure.kind, "alt_metadata")
        self.assertEqual(am_alt_pure.law_mask, 0)

        smp_lock_add = (
            '.pushsection .smp_locks,"a"\\n.balign 4\\n.long 671f - .\\n.popsection\\n'
            "671:\\n\\tlock; addl %1, %0"
        )
        am_smp = reg.match_asm_template(smp_lock_add, is_volatile=True)
        self.assertEqual(am_smp.kind, "known_silicon_op")
        self.assertEqual(am_smp.effect_mask & EFFECT_BITS["atomic"], EFFECT_BITS["atomic"])

        alt_stac = (
            "664:\\n\\tstac\\n665:\\n"
            '.pushsection .altinstructions,"a"\\n.long 664b - .\\n.popsection\\n'
            '.pushsection .altinstr_replacement,"ax"\\n666:\\n\\tnop\\n667:\\n.popsection\\n'
        )
        am_alt_stac = reg.match_asm_template(alt_stac, is_volatile=True)
        self.assertEqual(am_alt_stac.kind, "known_silicon_op")
        self.assertEqual(am_alt_stac.effect_mask & EFFECT_BITS["pagetable"], EFFECT_BITS["pagetable"])

        alt_unknown = (
            "664:\\n\\tmy_secret_insn %rax\\n665:\\n"
            '.pushsection .altinstructions,"a"\\n.long 664b - .\\n.popsection\\n'
        )
        am_alt_unk = reg.match_asm_template(alt_unknown, is_volatile=True)
        self.assertEqual(am_alt_unk.kind, "opaque_asm")
        self.assertEqual(am_alt_unk.effect_mask & EFFECT_BITS["opaque_asm"], EFFECT_BITS["opaque_asm"])
        self.assertEqual(am_alt_unk.law_mask, 0)

        jump_goto = (
            '1: .byte 0xe9\\n.long %l[l_yes] - 2f\\n2:\\n'
            '.pushsection __jump_table, "aw"\\n.balign 8\\n.long 1b - .\\n.popsection\\n'
        )
        am_jt = reg.match_asm_template(jump_goto, is_volatile=True, is_goto=True)
        self.assertEqual(am_jt.kind, "alt_metadata")
        self.assertEqual(am_jt.law_mask, 0)

        extable_only = '.pushsection "__ex_table","a"\\n.long 1b - .\\n.popsection\\n'
        self.assertEqual(reg.match_asm_template(extable_only).kind, "alt_metadata")
        self.assertEqual(reg.match_asm_template("_ASM_EXTABLE(1b, 2b)").kind, "alt_metadata")

        # Unknown asm & asm goto & false-positive substring guards MUST stay opaque_asm
        for unk in (
            "my_unknown_insn %0, %1",
            "static_guard_op",
            "click_helper",
            "case_label_op",
            "swap_words",
            "noprof_stub",
            "seven_up",
            "subt_vec",
            "addc_op",
        ):
            am_u = reg.match_asm_template(unk, is_volatile=True)
            self.assertEqual(am_u.kind, "opaque_asm", f"false positive for {unk!r} -> {am_u}")
            self.assertEqual(am_u.effect_mask & EFFECT_BITS["opaque_asm"], EFFECT_BITS["opaque_asm"])
            self.assertEqual(am_u.law_mask, 0)

        am_goto_unk = reg.match_asm_template("cmp %0, %1; je %l2", is_volatile=True, is_goto=True)
        self.assertEqual(am_goto_unk.kind, "opaque_asm")
        self.assertEqual(am_goto_unk.op_name, "opaque_asm_goto")

        # Empty compiler barrier still works
        self.assertEqual(reg.match_asm_template("").kind, "compiler_barrier")

    def test_all_silicon_ops_unique_and_lean_seal_parity(self) -> None:
        reg = load_default_dialects()
        seen_ids = set()
        specs = []
        for key, spec in reg.silicon_ops.items():
            if ":" not in key:
                continue
            self.assertNotIn((spec.arch_id, spec.op_id), seen_ids, f"duplicate op_id for {key}")
            seen_ids.add((spec.arch_id, spec.op_id))
            if spec.law_mask != 0:
                self.assertEqual(spec.effect_mask & IMPURE_EFFECT_MASK, 0, f"law contradiction in {key}")
            expected = compute_silicon_op_seal(
                spec.op_id, spec.arch_id, spec.effect_mask, spec.law_mask,
                spec.reads_bytes, spec.writes_bytes, spec.aara_pages, spec.priv_required, 0,
            )
            self.assertEqual(spec.seal, expected, f"seal mismatch in {key}")
            specs.append(spec)

        # Verify every single spec against the Lean-generated C11 header validator
        rows = "\n".join(
            f"    {{ ZC_SILICON_MAGIC, ZC_SILICON_VERSION, {s.op_id}u, {s.arch_id}u, "
            f"{s.effect_mask}u, {s.law_mask}u, {s.reads_bytes}u, {s.writes_bytes}u, "
            f"{s.aara_pages}u, {s.priv_required}u, 0u, {s.seal}u }},"
            for s in specs
        )
        c_code = f"""
#include <stdio.h>
#include "zcvid_silicon_dialect_gen.h"
int main(void) {{
    static const ZcSiliconOpDesc ops[] = {{
{rows}
    }};
    size_t i;
    for (i = 0u; i < sizeof(ops) / sizeof(ops[0]); ++i) {{
        int rc = zc_silicon_op_validate(&ops[i], 0xFFFFFFFFu, 16u);
        if (rc != 0) {{
            fprintf(stderr, "fail idx=%zu op_id=%u rc=%d\\n", i, ops[i].op_id, rc);
            return 1;
        }}
    }}
    printf("%zu\\n", sizeof(ops) / sizeof(ops[0]));
    return 0;
}}
"""
        with tempfile.TemporaryDirectory() as td:
            c_p = Path(td) / "all_seals.c"
            b_p = Path(td) / "all_seals"
            c_p.write_text(c_code, encoding="utf-8")
            subprocess.run(
                ["gcc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", f"-I{REPO_ROOT / 'csrc'}", str(c_p), "-o", str(b_p)],
                check=True,
            )
            out = subprocess.run([str(b_p)], capture_output=True, text=True, check=True).stdout.strip()
            self.assertEqual(int(out), len(specs))

    def test_compound_literal_lvalue_and_offsetof(self) -> None:
        from zclang.c_lift_flat import lift_c_flat_source

        src = r"""
struct Inner { int x; int y; };
struct Outer {
    int tag;
    union {
        struct { int a; int b; };
        struct Inner inr;
    };
};
int test_addr_struct(int x) {
    struct Inner *p = &(struct Inner){ .x = x, .y = x + 1 };
    return p->x + p->y;
}
int test_member_struct(int x) {
    return ((struct Inner){ .x = x, .y = 7 }).y + ((struct Inner){ .x = x, .y = 7 }).x;
}
int test_unsized_arr(int i) {
    return ((int[]){ 10, 20, 30 })[i];
}
int test_addr_scalar(int x) {
    int *p = &(int){ x + 5 };
    return *p;
}
int test_addr_ptr(struct Inner *s) {
    struct Inner **pp = &(struct Inner *){ s };
    return (*pp)->x;
}
int test_rval_scalar(int x) {
    return (int){ x + 5 };
}
int test_rval_ptr(struct Inner *s) {
    struct Inner *q = (struct Inner *){ s };
    return q->y;
}
int test_empty_clit(void) {
    struct Inner *p = &(struct Inner){};
    return p->x + p->y;
}
int test_offsetof_nested(void) {
    return (int)__builtin_offsetof(struct Outer, b) + (int)__builtin_offsetof(struct Outer, inr.y);
}
int main(void) {
    struct Inner s = { 11, 22 };
    if (test_addr_struct(10) != 21) return 1;
    if (test_member_struct(5) != 12) return 2;
    if (test_unsized_arr(0) != 10) return 3;
    if (test_unsized_arr(1) != 20) return 4;
    if (test_unsized_arr(2) != 30) return 5;
    if (test_addr_scalar(7) != 12) return 6;
    if (test_addr_ptr(&s) != 11) return 7;
    if (test_rval_scalar(9) != 14) return 8;
    if (test_rval_ptr(&s) != 22) return 9;
    if (test_empty_clit() != 0) return 10;
    if (test_offsetof_nested() != 16) return 11;
    return 0;
}
"""
        zc = lift_c_flat_source(src, filename="clit_offsetof_e2e.c")
        with tempfile.TemporaryDirectory() as td:
            zc_p = Path(td) / "clit_offsetof_e2e.zc"
            bin_p = Path(td) / "clit_offsetof_e2e"
            zc_p.write_text(zc, encoding="utf-8")
            subprocess.run([str(REPO_ROOT / "bin" / "zc"), str(zc_p), "-o", str(bin_p)], check=True)
            res = subprocess.run([str(bin_p)], check=False)
            self.assertEqual(res.returncode, 0)

    def test_fmtbuf_decl_after_fn_attributes(self) -> None:
        from zclang.c_lift_flat import lift_c_flat_source

        src = r"""
#include <stdio.h>
__attribute__((section(".init.text")))
int fmt_in_section(char *out, int n, int v) {
    return snprintf(out, (size_t)n, "v=%d", v);
}
"""
        zc = lift_c_flat_source(src, filename="fmtbuf_attr.c")
        self.assertIn('#[link_section(section = ".init.text")]', zc)
        self.assertNotRegex(zc, r"(?m)^_fb_\d+: FmtBuf")
        with tempfile.TemporaryDirectory() as td:
            zc_p = Path(td) / "fmtbuf_attr.zc"
            c_p = Path(td) / "fmtbuf_attr_gen.c"
            zc_p.write_text(zc, encoding="utf-8")
            subprocess.run(
                [str(REPO_ROOT / "bin" / "zc"), "fmt", "--check", str(zc_p)],
                check=True,
            )
            subprocess.run(
                [
                    str(REPO_ROOT / "bin" / "zc"),
                    "--strict-syntax",
                    "--emit-lib",
                    "--emit-c",
                    str(c_p),
                    str(zc_p),
                ],
                check=True,
            )
            self.assertTrue(c_p.is_file())


if __name__ == "__main__":
    unittest.main()
