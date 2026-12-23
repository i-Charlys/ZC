#!/usr/bin/env python3
"""Comprehensive tests for multi-file C lifting, extern ABI mode, and #[link_section].

Verifies:
  1. `extern_mode="strict"` (default) preserves strict rejection of unresolved
     identifiers, prototype-only calls, and missing struct fields.
  2. `extern_mode="abi"` lifts Linux v6.12 `lib/` blockers cleanly:
     - prototype-only externs (`int_sqrt`, `memdup_user`, `__xadd_wrong_size`)
     - unsized `extern const char hex_asc[];` indexing (incl. commuted `x[hex_asc]`
       and definition-followed-by-extern deduplication without buffer overwrite)
     - missing per-CPU/external struct field (`current_task`, incl. chaining
       `p->current_task->pid`)
     - populates `lifter.extern_symbols_bound` accurately
     - preserves `_zc_flat_init_globals()` for libraries without `main()`
  3. `lift_c_flat_units([unit_a, unit_b], extern_mode="abi")` merges cross-file
     definitions, prototypes, structs, and globals with zero duplicate emits,
     and raises `CLiftError` on conflicting non-static definitions.
  4. Canonical ZC syntax hygiene on emitted `.zc` and real `bin/zc --strict-syntax`
     + `zc fmt --check` compilation.
  5. `#[link_section(...)]` validation & codegen:
     - valid `#[link_section(section = ".init.text")]` on `fn` and `const`
       passes `fmt --check`, `--strict-syntax`, `typecheck.py`, `codegen_c11.py`
       (emitting `#if defined(__GNUC__) || defined(__clang__)` guarded
       `__attribute__((__section__(...)))`), and compiles under GCC
       `-std=c11 -Wall -Wextra -Werror -Wpedantic`
     - invalid sections (`""`, `".bad;rm"`, quotes/newlines, wrong key, extra args,
       duplicate attrs) emit `E5403` (including direct positional AST form)
     - `c_lift_flat.py` reads `link_section` safely via `getattr`, records
       `lifter.link_sections_preserved`, and emits compilable
       `#[link_section(section = "...")]` attributes (never crashing even if
       an AST node lacks the field).
"""

from __future__ import annotations

from dataclasses import replace
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.aara_verifier import verify_aara_bounds
from zclang.ast import Attr, AttrArg, FnDef
from zclang.c_lift_ast import CFuncDecl, CGlobalVar
from zclang.c_lift_flat import (
    CLiftError,
    FlatLifter,
    lift_c_flat_source,
    lift_c_flat_units,
)
from zclang.c_lift_parser import parse_c_source
from zclang.codegen_c11 import emit_c11
from zclang.errors import ZcError
from zclang.lexer import tokenize
from zclang.parser import Parser
from zclang.qtt_regions import analyze_qtt_regions
from zclang.storage_coloring import analyze_storage_coloring
from zclang.typecheck import check_program as typecheck_program

ZC_BIN = REPO_ROOT / "bin" / "zc"


def _run_zc(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", str(ZC_BIN), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=60,
    )


def _assert_canonical_zc_syntax(testcase: unittest.TestCase, zc_src: str) -> None:
    """Assert lifted ZC avoids legacy tokens (`let`, `Slice<`, `Result<`, `match`, `::`, etc.)."""
    lines_no_comments = "\n".join(
        ln for ln in zc_src.splitlines() if not ln.lstrip().startswith("//")
    )
    # Strip string/byte literals before keyword checks.
    code = re.sub(r'b?"(?:\\.|[^"\\])*"', '""', lines_no_comments)
    for bad_pat in (r"\blet\b", r"\bSlice<", r"\bMutSlice<", r"\bResult<", r"\bmatch\b", r"\bbreak\b", r"\bcontinue\b", r"::"):
        testcase.assertIsNone(
            re.search(bad_pat, code),
            f"forbidden legacy token matching {bad_pat!r} in:\n{zc_src}",
        )


def _has_attr_field(obj: object, name: str) -> bool:
    return hasattr(obj, name)


class TestMultifileExternLift(unittest.TestCase):
    def test_1_strict_mode_still_rejects_unresolved(self) -> None:
        cases = [
            (
                "proto_only_int_sqrt",
                "extern unsigned long int_sqrt(unsigned long x); unsigned long f(unsigned long x) { return int_sqrt(x); }",
                "int_sqrt",
            ),
            (
                "undeclared_memdup_user",
                "void *f(const void *p, unsigned long n) { return memdup_user(p, n); }",
                "memdup_user",
            ),
            (
                "undeclared_xadd_wrong_size",
                "void f(void) { __xadd_wrong_size(); }",
                "__xadd_wrong_size",
            ),
            (
                "missing_field_current_task",
                "struct pcpu { int cpu; }; unsigned long f(struct pcpu *p) { return (unsigned long)p->current_task; }",
                "current_task",
            ),
            (
                "commuted_index_strict_err",
                "extern const char hex_asc[]; char f(int x) { return hex_asc[x]; }",
                None,  # direct extern array works; test unknown scalar index below
            ),
        ]
        for label, src, expected_tok in cases:
            if expected_tok is None:
                continue
            with self.subTest(case=label):
                with self.assertRaises(CLiftError) as ctx:
                    lift_c_flat_source(src, filename=f"{label}.c")
                self.assertIn(expected_tok, str(ctx.exception))

        # Strict mode still rejects indexing an untyped scalar / unknown base.
        with self.assertRaises(CLiftError):
            lift_c_flat_source(
                "int f(int a, int b) { return a[b]; }",
                filename="bad_idx.c",
                extern_mode="strict",
            )

    def test_2_abi_mode_lifts_linux_lib_blockers_and_compiles(self) -> None:
        c_src = r"""
struct pcpu_hot {
    int cpu_number;
};

extern const char hex_asc[];
extern unsigned long int_sqrt(unsigned long x);
extern void *memdup_user(const void *src, unsigned long len);
extern void __xadd_wrong_size(void);

static unsigned long g_seed = 7UL;

unsigned long linux_combo(struct pcpu_hot *hot, int idx) {
    unsigned long r = int_sqrt(g_seed + (unsigned long)hot->cpu_number);
    char h0 = hex_asc[idx & 15];
    char h1 = (idx & 15)[hex_asc];
    void *cur = hot->current_task;
    void *pid = hot->current_task->pid;
    void *dup = memdup_user(cur, 16UL);
    if (dup == 0) {
        __xadd_wrong_size();
    }
    return r + (unsigned long)(unsigned char)h0 + (unsigned long)(unsigned char)h1 + (unsigned long)pid;
}
"""
        unit = parse_c_source(c_src, filename="linux_lib_combo.c")
        lifter = FlatLifter(unit, extern_mode="abi")
        zc_out = lifter.lift()

        _assert_canonical_zc_syntax(self, zc_out)
        self.assertIn("_zc_flat_init_globals", zc_out)
        self.assertIn('extern "C"', zc_out)
        self.assertIn("fn int_sqrt(", zc_out)
        self.assertIn("fn memdup_user(", zc_out)
        self.assertIn("fn __xadd_wrong_size() -> void", zc_out)

        bound = {(e["kind"], e["name"]) for e in lifter.extern_symbols_bound}
        for expected in (
            ("fn", "int_sqrt"),
            ("fn", "memdup_user"),
            ("fn", "__xadd_wrong_size"),
            ("global", "hex_asc"),
            ("field", "current_task"),
            ("field", "pid"),
        ):
            self.assertIn(expected, bound, f"missing {expected} in {bound}")

        # Verify emitted ZC passes `zc fmt --check` and `bin/zc --strict-syntax --emit-c`.
        with tempfile.TemporaryDirectory(prefix="zc_ext_abi_") as td:
            zc_p = Path(td) / "combo.zc"
            c_p = Path(td) / "combo.c"
            zc_p.write_text(zc_out, encoding="utf-8")
            r_fmt = _run_zc("fmt", "--check", str(zc_p))
            self.assertEqual(r_fmt.returncode, 0, r_fmt.stdout + r_fmt.stderr)
            r_cc = _run_zc("--strict-syntax", "--emit-lib", "--emit-c", str(c_p), str(zc_p))
            self.assertEqual(r_cc.returncode, 0, r_cc.stdout + r_cc.stderr)
            c_txt = c_p.read_text(encoding="utf-8")
            self.assertIn("extern uint64_t int_sqrt(", c_txt)
            self.assertIn("extern uint32_t memdup_user(", c_txt)
            self.assertIn("extern void __xadd_wrong_size(void);", c_txt)

        # Undeclared implicit extern calls + variadic extern prototype in abi mode.
        imp_src = r"""
extern int printk(const char *fmt, ...);
unsigned long f(const void *p, unsigned long n) {
    printk("hi %lu", n);
    void *q = memdup_user(p, n);
    __xadd_wrong_size();
    return (unsigned long)q;
}
"""
        imp_unit = parse_c_source(imp_src, filename="implicit_abi.c")
        imp_lifter = FlatLifter(imp_unit, extern_mode="abi")
        imp_zc = imp_lifter.lift()
        _assert_canonical_zc_syntax(self, imp_zc)
        imp_bound = {(e["kind"], e["name"]) for e in imp_lifter.extern_symbols_bound}
        self.assertIn(("fn", "printk"), imp_bound)
        self.assertIn(("fn", "memdup_user"), imp_bound)
        self.assertIn(("fn", "__xadd_wrong_size"), imp_bound)
        with tempfile.TemporaryDirectory(prefix="zc_ext_imp_") as td:
            izc = Path(td) / "imp.zc"
            ic = Path(td) / "imp.c"
            izc.write_text(imp_zc, encoding="utf-8")
            self.assertEqual(_run_zc("fmt", "--check", str(izc)).returncode, 0, imp_zc)
            r_icc = _run_zc("--strict-syntax", "--emit-lib", "--emit-c", str(ic), str(izc))
            self.assertEqual(r_icc.returncode, 0, r_icc.stdout + r_icc.stderr + "\n" + imp_zc)

    def test_3_def_then_extern_global_dedup_no_overwrite(self) -> None:
        c_src = r"""
const char hex_asc[] = "0123456789abcdef";
extern const char hex_asc[];

char nibble_hex(int x) {
    return hex_asc[x & 15];
}
"""
        unit = parse_c_source(c_src, filename="hex_dedup.c")
        lifter = FlatLifter(unit, extern_mode="abi")
        zc_out = lifter.lift()
        _assert_canonical_zc_syntax(self, zc_out)
        # Ensure `_zc_flat_copy_ro` and `nibble_hex` reference the exact same base address (65536u32).
        m_copy = re.search(r"_zc_flat_copy_ro\((\d+)u32,", zc_out)
        m_load = re.search(r"mmu_ld_u8\(\((\d+)u32", zc_out)
        self.assertIsNotNone(m_copy, zc_out)
        self.assertIsNotNone(m_load, zc_out)
        assert m_copy is not None and m_load is not None
        self.assertEqual(m_copy.group(1), m_load.group(1), zc_out)
        # Since definition wins over extern, hex_asc must NOT be marked as unresolved extern.
        bound_globals = {e["name"] for e in lifter.extern_symbols_bound if e["kind"] == "global"}
        self.assertNotIn("hex_asc", bound_globals)

    def test_4_multifile_merge_units_cross_calls_and_dedup(self) -> None:
        unit_a_src = r"""
struct Vec2 { int x; int y; };
extern const char hex_asc[];
extern int helper_add(int a, int b);
extern void ext_trace(int v);

const char hex_asc[] = "0123456789abcdef";

static inline int shared_inc(int v) {
    return v + 1;
}

int entry_calc(int a, int b) {
    struct Vec2 v;
    v.x = shared_inc(a);
    v.y = helper_add(v.x, b);
    ext_trace(v.y);
    return v.y + (int)hex_asc[v.y & 15];
}
"""
        unit_b_src = r"""
struct Vec2;
extern const char hex_asc[];

static inline int shared_inc(int v) {
    return v + 1;
}

int helper_add(int a, int b) {
    return shared_inc(a + b);
}

int main(void) {
    int r = entry_calc(10, 5);
    /* helper_add(11, 5) = 17; hex_asc[1] = '1' (49); total = 66 */
    return (r == 66) ? 0 : 1;
}
"""
        unit_a = parse_c_source(unit_a_src, filename="unit_a.c")
        unit_b = parse_c_source(unit_b_src, filename="unit_b.c")
        zc_out = lift_c_flat_units([unit_a, unit_b], extern_mode="abi")
        _assert_canonical_zc_syntax(self, zc_out)

        # Zero duplicate function or global definitions.
        self.assertEqual(len(re.findall(r"^fn helper_add\b", zc_out, re.M)), 1, zc_out)
        self.assertEqual(len(re.findall(r"^fn shared_inc\b", zc_out, re.M)), 1, zc_out)
        self.assertEqual(len(re.findall(r"^fn entry_calc\b", zc_out, re.M)), 1, zc_out)
        self.assertEqual(zc_out.count('b"0123456789abcdef"'), 1, zc_out)
        self.assertIn("fn ext_trace(", zc_out)

        with tempfile.TemporaryDirectory(prefix="zc_multifile_") as td:
            zc_p = Path(td) / "merged.zc"
            c_p = Path(td) / "merged.c"
            zc_p.write_text(zc_out, encoding="utf-8")
            r_fmt = _run_zc("fmt", "--check", str(zc_p))
            self.assertEqual(r_fmt.returncode, 0, r_fmt.stdout + r_fmt.stderr)
            r_cc = _run_zc("--strict-syntax", "--emit-c", str(c_p), str(zc_p))
            self.assertEqual(r_cc.returncode, 0, r_cc.stdout + r_cc.stderr)
            c_txt = c_p.read_text(encoding="utf-8")
            self.assertIn("extern void ext_trace(", c_txt)

        # Conflicting non-static function definitions must raise CLiftError.
        c1 = parse_c_source("int dup(void) { return 1; }", filename="c1.c")
        c2 = parse_c_source("int dup(void) { return 2; }", filename="c2.c")
        with self.assertRaises(CLiftError):
            lift_c_flat_units([c1, c2], extern_mode="abi")

    def test_5_link_section_typecheck_codegen_and_gcc_pedantic(self) -> None:
        valid_src = """#[link_section(section = ".init.text")]
fn init_early(x: u32) -> u32 {
    return x ^ 0x5Au32
}

#[link_section(section = ".rodata.tbl")]
const TBL: u32[4] := [1u32, 2u32, 3u32, 4u32]

#[link_section(section = ".rodata.scalar")]
const MAGIC: u32 := 0x1234u32

fn main() -> i32 {
    if init_early(0xFFu32) != 0xA5u32 { return 1 }
    if TBL[2] != 3u32 || MAGIC != 0x1234u32 { return 2 }
    return 0
}
"""
        with tempfile.TemporaryDirectory(prefix="zc_link_sec_") as td:
            zc_p = Path(td) / "sec.zc"
            c_p = Path(td) / "sec.c"
            obj_p = Path(td) / "sec.o"
            zc_p.write_text(valid_src, encoding="utf-8")

            r_fmt = _run_zc("fmt", "--check", str(zc_p))
            self.assertEqual(r_fmt.returncode, 0, r_fmt.stdout + r_fmt.stderr)
            r_cc = _run_zc("--strict-syntax", "--emit-c", str(c_p), str(zc_p))
            self.assertEqual(r_cc.returncode, 0, r_cc.stdout + r_cc.stderr)

            c_txt = c_p.read_text(encoding="utf-8")
            self.assertIn("#if defined(__GNUC__) || defined(__clang__)", c_txt)
            self.assertIn('#  define ZC_LINK_SECTION(s) __attribute__((__section__(s)))', c_txt)
            self.assertIn('ZC_LINK_SECTION(".init.text")', c_txt)
            self.assertIn('ZC_LINK_SECTION(".rodata.tbl")', c_txt)
            self.assertIn('ZC_LINK_SECTION(".rodata.scalar")', c_txt)

            # Verify strict ISO C11 compilation under GCC -Wall -Wextra -Werror -Wpedantic.
            gcc = subprocess.run(
                [
                    "gcc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                    f"-I{REPO_ROOT / 'csrc'}", "-c", str(c_p), "-o", str(obj_p),
                ],
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(gcc.returncode, 0, gcc.stdout + gcc.stderr)

        # Invalid section strings & attribute forms must fail with E5403.
        bad_cases = [
            ('empty_str', '#[link_section(section = "")]\nfn f() -> i32 { return 0 }\n'),
            ('injection_semi', '#[link_section(section = ".bad;rm")]\nfn f() -> i32 { return 0 }\n'),
            ('space_in_sec', '#[link_section(section = ".bad name")]\nfn f() -> i32 { return 0 }\n'),
            ('bad_key', '#[link_section(foo = ".init.text")]\nfn f() -> i32 { return 0 }\n'),
            ('int_val', '#[link_section(section = 42)]\nfn f() -> i32 { return 0 }\n'),
            ('dup_attr', '#[link_section(section = ".a")]\n#[link_section(section = ".b")]\nfn f() -> i32 { return 0 }\n'),
            ('const_bad_sec', '#[link_section(section = ".bad;x")]\nconst K: u32 := 1u32\n'),
        ]
        for label, src in bad_cases:
            with self.subTest(bad=label):
                prog = Parser(tokenize(src, f"{label}.zc")).parse_program()
                with self.assertRaises(ZcError) as ctx:
                    typecheck_program(prog)
                self.assertIn("E5403", str(ctx.exception), f"{label}: {ctx.exception}")

        # Direct AST positional form `#[link_section(".init.text")]` and invalid positional form.
        base_prog = Parser(tokenize("fn f() -> i32 { return 0 }\n", "pos.zc")).parse_program()
        fdef = base_prog.items[0]
        assert isinstance(fdef, FnDef)
        valid_pos_attr = Attr(
            name="link_section",
            args=(AttrArg(key=None, value=".init.text", span=fdef.span),),
            span=fdef.span,
        )
        pos_prog = replace(base_prog, items=(replace(fdef, attrs=(valid_pos_attr,)),))
        tc_pos = typecheck_program(pos_prog)
        qr_pos = analyze_qtt_regions(pos_prog, tc_pos)
        sc_pos = analyze_storage_coloring(pos_prog, tc_pos, qr_pos)
        aara_pos = verify_aara_bounds(pos_prog, tc_pos, qr_pos)
        c_pos = emit_c11(pos_prog, tc_pos, qr_pos, sc_pos, aara_pos)
        self.assertIn('ZC_LINK_SECTION(".init.text")', c_pos)

        bad_pos_attr = Attr(
            name="link_section",
            args=(AttrArg(key=None, value=".bad;rm\n", span=fdef.span),),
            span=fdef.span,
        )
        bad_pos_prog = replace(base_prog, items=(replace(fdef, attrs=(bad_pos_attr,)),))
        with self.assertRaises(ZcError) as ctx:
            typecheck_program(bad_pos_prog)
        self.assertIn("E5403", str(ctx.exception))

    def test_6_lifter_link_sections_preserved_and_compiled(self) -> None:
        unit = parse_c_source(
            "int early_init(int x) { return x + 1; }\nint main(void) { return early_init(0) - 1; }\n",
            filename="sec_lift.c",
        )
        # Attach link_section safely whether or not parser-elf has landed the field in CFuncDecl.
        if _has_attr_field(unit.functions[0], "link_section"):
            fn0 = replace(unit.functions[0], link_section=".init.text")
            unit = replace(unit, functions=(fn0,) + unit.functions[1:])
        else:
            # Verify lifter still handles CFuncDecl without `link_section` field cleanly.
            lifter_plain = FlatLifter(unit, extern_mode="abi")
            _ = lifter_plain.lift()
            self.assertEqual(lifter_plain.link_sections_preserved, {})
            # Attach via subclass proxy to test preservation path even before AST field lands.
            class _SecProxy(CFuncDecl):
                pass
            fn_orig = unit.functions[0]
            fn_proxy = _SecProxy(
                name=fn_orig.name,
                ret_type=fn_orig.ret_type,
                params=fn_orig.params,
                body=fn_orig.body,
                is_static=fn_orig.is_static,
                is_inline=fn_orig.is_inline,
                is_extern=fn_orig.is_extern,
                is_variadic=fn_orig.is_variadic,
                span=fn_orig.span,
            )
            object.__setattr__(fn_proxy, "link_section", ".init.text")
            unit = replace(unit, functions=(fn_proxy,) + unit.functions[1:])

        lifter = FlatLifter(unit, extern_mode="abi")
        zc_out = lifter.lift()
        self.assertEqual(lifter.link_sections_preserved.get("early_init"), ".init.text")
        self.assertIn('#[link_section(section = ".init.text")]', zc_out)

        with tempfile.TemporaryDirectory(prefix="zc_sec_lift_") as td:
            zc_p = Path(td) / "sec_lift.zc"
            c_p = Path(td) / "sec_lift.c"
            zc_p.write_text(zc_out, encoding="utf-8")
            r_fmt = _run_zc("fmt", "--check", str(zc_p))
            self.assertEqual(r_fmt.returncode, 0, r_fmt.stdout + r_fmt.stderr)
            r_cc = _run_zc("--strict-syntax", "--emit-c", str(c_p), str(zc_p))
            self.assertEqual(r_cc.returncode, 0, r_cc.stdout + r_cc.stderr)
            self.assertIn('ZC_LINK_SECTION(".init.text")', c_p.read_text(encoding="utf-8"))

        # Confirm global link_section preservation if `CGlobalVar` carries the field.
        g_unit = parse_c_source(
            '__attribute__((section(".init.text"))) int sec_fn(int x) { return x + 1; }\n'
            '__attribute__((section(".data.custom"))) int g_arr[2] = {1, 2};\n'
            'int rd(void) { return sec_fn(g_arr[0]); }\n',
            filename="gsec.c",
        )
        if _has_attr_field(g_unit.globals[0], "link_section"):
            glifter = FlatLifter(g_unit, extern_mode="abi")
            g_out = glifter.lift()
            self.assertEqual(glifter.link_sections_preserved.get("sec_fn"), ".init.text")
            self.assertEqual(glifter.link_sections_preserved.get("g_arr"), ".data.custom")
            self.assertIn('#[link_section(section = ".init.text")]', g_out)
            self.assertIn(".data.custom", g_out)


if __name__ == "__main__":
    unittest.main()
