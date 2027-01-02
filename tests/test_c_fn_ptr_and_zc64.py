#!/usr/bin/env python3
"""C function pointers `*fn(...)` and the `--abi=native64 --format zc` translator."""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang import c_lift_layout  # noqa: E402
from zclang.c_lift import CLiftError, lift_c_unit  # noqa: E402
from zclang.c_lift_parser import parse_c_source  # noqa: E402
from zclang.c_lift_zc64 import ZC64Error, translate_unit  # noqa: E402

CC = shutil.which("gcc") or shutil.which("cc")

# A library function with a callback and no caller of its own, plus the C
# constructs of lib/sort.c: sentinels, a local struct, do-while, for, comma.
LIB_C = r"""
typedef unsigned long size_t;
typedef int (*cmp_t)(const void *, const void *);
typedef void (*visit_t)(void *, int);
struct ops { cmp_t cmp; visit_t visit; };

static int do_cmp(const void *a, const void *b, const void *priv)
{
    return ((const struct ops *)priv)->cmp(a, b);
}

static void swap_bytes(void *a, void *b, size_t n)
{
    do {
        char t = ((char *)a)[--n];
        ((char *)a)[n] = ((char *)b)[n];
        ((char *)b)[n] = t;
    } while (n);
}

void isort(void *base, size_t num, size_t size, cmp_t cmp, visit_t visit)
{
    struct ops o = { .cmp = cmp, .visit = visit };
    size_t i, j;
    for (i = 1; i < num; i++) {
        for (j = i; j > 0; j--) {
            if (do_cmp(base + (j - 1) * size, base + j * size, &o) <= 0)
                break;
            swap_bytes(base + (j - 1) * size, base + j * size, size);
        }
    }
    if (visit == (visit_t)0)
        return;
    for (i = 0, j = 0; i < num; i++, j += 2) {
        if (i & 1)
            continue;
        visit(base + i * size, (int)(j > 4 ? j : i));
    }
}
"""

MAIN_C = r"""
#include <stdint.h>
#include <stdio.h>
void isort(void *, unsigned long, unsigned long,
           int (*)(const void *, const void *), void (*)(void *, int));
static long log_sum;
static int cmp_int(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
static void visit(void *p, int i) { log_sum = log_sum * 31 + *(int *)p * 7 + i; }
int main(void)
{
    for (int n = 0; n < 40; ++n) {
        int a[40];
        for (int i = 0; i < n; ++i)
            a[i] = (i * 7919 + n) % 101 - 50;
        isort(a, n, sizeof(int), cmp_int, n % 3 ? visit : 0);
        for (int i = 0; i < n; ++i)
            printf("%d ", a[i]);
        printf("| %ld\n", log_sum);
    }
    return 0;
}
"""


def _zc(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(REPO_ROOT / "bin" / "zc"), *args],
        capture_output=True, text=True, timeout=120,
    )


def _compile_zc(source: str, work: Path) -> subprocess.CompletedProcess[str]:
    (work / "m.zc").write_text(source, encoding="utf-8")
    return _zc(["--emit-lib", "--emit-c", str(work / "m.c"), str(work / "m.zc")])


ARRAYS_C = r"""
typedef unsigned int u32; typedef unsigned char u8;
struct pt { int x, y; };
struct box { struct pt a, b; char name[6]; u32 v[4]; };
static u32 rot(u32 x, int n) { return (x << n) | (x >> (32 - n)); }
static u32 mix(const u32 *in)
{
	u32 w[16];
	u32 acc[4] = { 1, 2, 3 };
	int i;
	for (i = 0; i < 16; i++)
		w[i] = in[i & 3] + i;
	for (i = 0; i < (int)(sizeof(w) / sizeof(w[0])); i++)
		acc[i & 3] ^= rot(w[i], (i & 7) + 1);
	return acc[0] + 3 * acc[1] + 5 * acc[2] + 7 * acc[3];
}
unsigned long run(struct box *bx, u32 seed)
{
	char tag[] = "hey";
	u32 in[4] = { seed, seed * 3, seed ^ 0xff, 7 };
	const u32 *p = in;
	const char *names[2] = { tag, bx->name };
	struct pt tmp[2] = { 0 };
	struct pt q;
	int j = 0;
	unsigned long h = mix(p);
	q = bx->a;
	bx->a = bx->b;
	bx->b = q;
	tmp[1] = bx->a;
	bx->v[seed & 3] += tmp[1].x + tmp[0].y;
	bx->name[j++] = tag[1];
	in[j++] += 2;
	h = h * 31 + bx->a.x + bx->a.y * 3 + bx->b.x * 5 + bx->v[seed & 3] + in[1] + names[0][0] + names[1][0] + sizeof(bx->v) + sizeof(tag) + *&in[2] + j;
	return h;
}
"""

GLOBALS_C = r"""typedef unsigned long size_t;
struct ops { int (*f)(int); const char *name; long n; char tag[5]; struct ops *next; };
static int twice(int x) { return 2 * x; }
static int thrice(int x) { return 3 * x; }
static struct ops second = { thrice, "three", 3, "cd", 0 };
struct ops tbl[] = { { twice, "two", sizeof(struct ops), "ab", &second }, { .name = "none", .n = -1 } };
struct { long a; int b; } anon = { 5, 6 };
int counter = 3;
static int *pc = &counter;
long big = sizeof(struct ops) * 2;
static const char *names[] = { "x", "yz", 0 };
static const struct ops frozen = { .n = 11 };
static struct ops empty;
static int desi[4] = { [2] = 9, [0] = 1 };

struct list { struct list *next, *prev; };
struct list head = { &head, &head };
extern struct ops other;
extern struct ops more[];
static struct ops kept __attribute__((section(".data.kept"), used)) = { .n = 21 };
static struct ops *addr(void) { return &other; }

long run(long k)
{
	long r = 0;
	size_t i;
	for (i = 0; i < sizeof(tbl) / sizeof(tbl[0]); i++) {
		if (tbl[i].f)
			r += tbl[i].f((int)k);
		r += tbl[i].n + tbl[i].name[0];
	}
	r += tbl[0].next->f(2) + tbl[0].next->name[1];
	r += anon.a * anon.b + *pc + big + names[1][1] + frozen.n + empty.n;
	r += desi[0] + desi[2] * 10 + sizeof(names);
	struct ops *p = &second;
	p->n += k;
	r += second.n;
	empty.n = k;
	r += empty.n;
	anon.b += 1;
	r += anon.b;
	counter++;
	r += *pc;
	r += other.n + more[1].n + addr()->n + kept.n;
	r += head.next == &head && head.prev->next == &head;
	return r;
}
"""

GLOBALS_MAIN_C = r"""#include <stdio.h>
long run(long k);
struct ops { int (*f)(int); const char *name; long n; char tag[5]; struct ops *next; };
struct ops other = { .n = 100 }, more[2] = { { .n = 1 }, { .n = 1000 } };
extern int counter;
int main(void) { long s = 0; for (long k = -5; k < 50; k++) { long r = run(k); s = s * 31 + r; } printf("%ld %d\n", s, counter); return 0; }
"""

ARRAYS_MAIN_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct pt { int x, y; };
struct box { struct pt a, b; char name[6]; unsigned v[4]; };
unsigned long run(struct box *bx, unsigned seed);
int main(void) {
	unsigned long h = 0;
	srand(5);
	for (int i = 0; i < 2000; i++) {
		struct box b;
		for (unsigned k = 0; k < sizeof b; k++) ((unsigned char *)&b)[k] = rand();
		h = h * 20003 + run(&b, rand());
		for (unsigned k = 0; k < sizeof b; k++) h = h * 31 + ((unsigned char *)&b)[k];
	}
	printf("%lx\n", h);
	return 0;
}
"""


class TestCFunctionPointers(unittest.TestCase):
    def test_call_outside_raw_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            res = _compile_zc(
                "pub fn f(g: *fn(u64) -> u64) -> u64 {\n    return g(1u64)\n}\n", Path(d))
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("E2008", res.stdout + res.stderr)

    def test_pointer_to_integer_outside_raw_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            res = _compile_zc("pub fn f(p: *u8) -> u64 {\n    return p as u64\n}\n", Path(d))
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("E2008", res.stdout + res.stderr)

    def test_deterministic_function_cannot_call_through_a_pointer(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            res = _compile_zc(
                "#[deterministic]\n"
                "pub fn f(g: *fn(u64) -> u64) -> u64 {\n    raw {\n        return g(1u64)\n    }\n}\n",
                Path(d))
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("E5301", res.stdout + res.stderr)

    def test_trailing_if_where_every_branch_returns(self) -> None:
        src = (
            "pub fn f(a: u64) -> u64 {\n    raw {\n        if a != 0u64 {\n            return 1u64\n"
            "        } else {\n            return 2u64\n        }\n    }\n}\n"
        )
        with tempfile.TemporaryDirectory() as d:
            res = _compile_zc(src, Path(d))
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertNotIn("None", (Path(d) / "m.c").read_text(encoding="utf-8"))

    def test_closures_cannot_cross_extern_c(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            res = _compile_zc(
                'pub extern "C" fn f(g: fn(u64) -> u64) -> u64 {\n    return g(1u64)\n}\n', Path(d))
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("E2005", res.stdout + res.stderr)


class TestNative64Zc(unittest.TestCase):
    def test_every_defined_function_is_emitted(self) -> None:
        zc = translate_unit(parse_c_source(LIB_C), source=LIB_C)
        for name in ("do_cmp", "swap_bytes", "isort"):
            self.assertIn(f"fn {name}(", zc)

    @unittest.skipUnless(CC, "no C compiler")
    @unittest.skipIf(sys.platform == "darwin", "reads ELF section names, which Mach-O does not have")
    def test_exported_symbol_keeps_its_section(self) -> None:
        src = '__attribute__((section(".text.fast"))) unsigned long id(unsigned long x) { return x; }\n'
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(translate_unit(parse_c_source(src), source=src), work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            build = subprocess.run(
                [CC, "-std=gnu11", "-O2", "-S", f"-I{REPO_ROOT / 'csrc'}", "-o", "-", str(work / "m.c")],
                capture_output=True, text=True, timeout=120, check=True,
            )
        public = build.stdout.split("\nid:", 1)[0]
        self.assertIn(".text.fast", public.rsplit(".globl", 1)[0].rsplit(".size", 1)[-1])

    def test_linkage_attribute_is_not_dropped(self) -> None:
        src = "void __attribute__((constructor)) f(void) { }\n"
        with self.assertRaises(ZC64Error):
            translate_unit(parse_c_source(src), source=src)

    def test_unreachable_header_function_is_not_translated(self) -> None:
        src = (
            "static inline void never(void) { __asm__(\"nop\"); }\n"
            "static int helper(int x) { return x; }\n"
            "int api(int x) { return helper(x); }\n"
        )
        zc = translate_unit(parse_c_source(src), source=src)
        self.assertNotIn("never", zc)
        self.assertIn("fn helper(", zc)

    def test_gnu_extern_inline_makes_no_symbol(self) -> None:
        src = (
            "extern inline __attribute__((__gnu_inline__)) int never(void) { return 1; }\n"
            "int api(void) { return 2; }\n"
        )
        self.assertNotIn("never", translate_unit(parse_c_source(src), source=src))

    def test_global_without_a_translation_is_not_dropped(self) -> None:
        with self.assertRaises(ZC64Error):
            translate_unit(parse_c_source("int x; int *refs[1] = { &x };"))

    @unittest.skipUnless(CC, "no C compiler")
    def test_globals_keep_their_symbols_and_values(self) -> None:
        src = (
            "enum { STEP = 3 };\n"
            "const char hex[] = \"0123456789abcdef\";\n"
            "unsigned char tbl[6] = { 1, STEP | 4, 250 };\n"
            "int counter = -5;\n"
            "static unsigned long calls;\n"
            "int step(unsigned long i) { calls++; counter += STEP; return counter + tbl[i] + (int)calls; }\n"
        )
        main = (
            "#include <stdio.h>\n"
            "extern const char hex[17]; extern unsigned char tbl[6]; extern int counter;\n"
            "int step(unsigned long);\n"
            "int main(void) { int a = step(1), b = step(2);\n"
            "  printf(\"%d %d %d %s %d %d\\n\", a, b, counter, hex, tbl[1], tbl[5]); return 0; }\n"
        )
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(translate_unit(parse_c_source(src), source=src), work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            (work / "orig.c").write_text(src, encoding="utf-8")
            (work / "main.c").write_text(main, encoding="utf-8")
            out = []
            for lib in ("orig.c", "m.c"):
                exe = work / lib.replace(".c", "")
                subprocess.run(
                    [CC, "-std=gnu11", "-O2", f"-I{REPO_ROOT / 'csrc'}", "-o", str(exe),
                     str(work / "main.c"), str(work / lib), "-lpthread", "-lm"],
                    capture_output=True, text=True, timeout=120, check=True,
                )
                out.append(subprocess.run([str(exe)], capture_output=True, text=True,
                                          timeout=60, check=True).stdout)
        self.assertEqual(out[0], out[1])

    def test_exported_name_is_never_renamed(self) -> None:
        with self.assertRaises(ZC64Error):
            translate_unit(parse_c_source("int next(int x) { return x; }"))

    @unittest.skipUnless(CC, "no C compiler")
    def test_statement_expressions_and_unaligned_reads(self) -> None:
        src = (
            "typedef unsigned long long u64;\n"
            "static u64 load(const void *p) { return (u64)(({ const struct { u64 x; } __attribute__((__packed__)) "
            "*__pptr = (typeof(__pptr))(p); __pptr->x; })); }\n"
            "u64 both(const unsigned char *p) { u64 a = load(p + 1); return a + ({ int __r = 2; __r * 3; }) "
            "+ ({ int __r = 5; __r; }); }\n"
        )
        main = (
            "#include <stdio.h>\nunsigned long long both(const unsigned char *p);\n"
            "int main(void) { unsigned char b[32]; for (int i = 0; i < 32; i++) b[i] = (unsigned char)(i * 37 + 5);\n"
            "  printf(\"%llu\\n\", both(b)); return 0; }\n"
        )
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(translate_unit(parse_c_source(src), source=src), work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            (work / "orig.c").write_text(src, encoding="utf-8")
            (work / "main.c").write_text(main, encoding="utf-8")
            out = []
            for lib in ("orig.c", "m.c"):
                exe = work / lib.replace(".c", "")
                subprocess.run(
                    [CC, "-std=gnu11", "-O2", f"-I{REPO_ROOT / 'csrc'}", "-o", str(exe),
                     str(work / "main.c"), str(work / lib), "-lpthread", "-lm"],
                    capture_output=True, text=True, timeout=120, check=True,
                )
                out.append(subprocess.run([str(exe)], capture_output=True, text=True,
                                          timeout=60, check=True).stdout)
        self.assertEqual(out[0], out[1])

    def test_volatile_access_stays_volatile(self) -> None:
        zc = translate_unit(parse_c_source("void f(volatile int *p) { while (*p) *p = 0; }"))
        self.assertIn("volatile_read(p)", zc)
        self.assertIn("volatile_write(p,", zc)
        self.assertNotIn("raw_read", zc)
        with tempfile.TemporaryDirectory() as d:
            res = _compile_zc(zc, Path(d))
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("*(const volatile int32_t *)", (Path(d) / "m.c").read_text(encoding="utf-8"))

    def test_unsupported_volatile_forms_are_refused(self) -> None:
        for src in ("int f(int * volatile *p) { return **p; }", "int f(void) { volatile int x = 1; return x; }"):
            with self.assertRaises(ZC64Error, msg=src):
                translate_unit(parse_c_source(src))

    def test_signed_overflow_wraps_like_kernel_c(self) -> None:
        zc = translate_unit(parse_c_source("int f(int a, int b) { return -a + b * 3 - 1; }"))
        for op in ("+%", "*%", "-%"):
            self.assertIn(op, zc)

    def test_branches_c_never_takes_are_not_translated(self) -> None:
        source = (
            "static int unused_helper(int x) { int a[2][2]; return a[x][x]; }\n"
            "static inline int pick(int n) {\n"
            "    if (__builtin_constant_p(n) && n) return unused_helper(n);\n"
            "    return n + 1;\n"
            "}\n"
            "int entry(int n) { return pick(n); }\n"
        )
        zc = translate_unit(parse_c_source(source), source=source)
        self.assertNotIn("unused_helper", zc)

    def test_inline_asm_behaves_like_the_original(self) -> None:
        source = (
            "static inline unsigned long first_bit(unsigned long w) {\n"
            '    asm("rep; bsf %1,%0" : "=r" (w) : "rm" (w)); return w; }\n'
            "static inline void set_bit_(long nr, unsigned long *a) {\n"
            '    asm volatile("btsq %1,%0" : : "m" (*(volatile long *)a), "Ir" (nr) : "memory"); }\n'
            "unsigned long entry(unsigned long *bits, unsigned long w, long nr) {\n"
            "    set_bit_(nr, bits); return first_bit(w) + bits[0]; }\n"
        )
        zc = translate_unit(parse_c_source(source), source=source)
        self.assertIn('asm("rep; bsf %1,%0"', zc)
        self.assertIn("asm_volatile(", zc)

    def test_inline_asm_rules(self) -> None:
        zc = str(Path(__file__).resolve().parents[1] / "bin" / "zc")
        cases = {
            "only allowed inside a `raw": 'fn f() { asm_volatile("nop") }',
            "GCC order": 'fn f(x: u64) { y: u64 := 0u64\n raw { asm("nop", asm_in("r", x), asm_out("=r", as_ptr(y))) } }',
            "read-only pointer": 'fn f(p: const *u64) { raw { asm("nop", asm_out("=r", p)) } }',
        }
        with tempfile.TemporaryDirectory() as tmp:
            for message, code in cases.items():
                source = Path(tmp) / "bad.zc"
                source.write_text(code + "\n")
                run = subprocess.run([zc, "--check-only", str(source)], capture_output=True, text=True)
                self.assertNotEqual(run.returncode, 0, code)
                self.assertIn(message, run.stdout + run.stderr)

    def test_endless_loop_as_the_whole_body_still_checks(self) -> None:
        source = "int f(int n) { for (;;) { if (n > 3) return n; n++; } }\n"
        zc = str(Path(__file__).resolve().parents[1] / "bin" / "zc")
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "f.zc"
            out.write_text(translate_unit(parse_c_source(source), source=source))
            run = subprocess.run([zc, "--emit-lib", "--emit-c", str(Path(tmp) / "f.c"), str(out)], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_weak_definition_stays_replaceable(self) -> None:
        source = "__attribute__((__weak__)) int hook(int x);\n__attribute__((__weak__)) int hook(int x)\n{\n    return x + 1;\n}\n"
        zc = translate_unit(parse_c_source(source), source=source)
        self.assertIn("#[weak]", zc)
        compiler = str(Path(__file__).resolve().parents[1] / "bin" / "zc")
        with tempfile.TemporaryDirectory() as tmp:
            out, gen = Path(tmp) / "w.zc", Path(tmp) / "w.c"
            out.write_text(zc)
            subprocess.run([compiler, "--emit-lib", "--emit-c", str(gen), str(out)], check=True, capture_output=True)
            self.assertIn("__attribute__((__weak__)) int32_t hook(", gen.read_text())

    def test_weak_function_used_by_its_own_file_is_refused(self) -> None:
        source = "__attribute__((weak)) int hook(int x) { return x; }\nint f(int x) { return hook(x); }\n"
        with self.assertRaises(ZC64Error):
            translate_unit(parse_c_source(source), source=source)

    def test_raw_only_where_zc_needs_it(self) -> None:
        source = "int plain(int a, int b) { return a * b + 1; }\nint follow(const int *p) { return *p; }\n"
        zc = translate_unit(parse_c_source(source), source=source)
        plain, follow = zc.split("fn follow")
        self.assertNotIn("raw {", plain.split("fn plain")[1])
        self.assertIn("raw {", follow)

    def test_member_stores_and_addresses(self) -> None:
        source = (
            "struct inner { int a; };\n"
            "struct outer { char tag; struct inner in; unsigned long n; };\n"
            "void f(struct outer *o) { o->in.a += 5; o->n++; }\n"
        )
        zc = translate_unit(parse_c_source(source), source=source)
        self.assertIn("as_ptr(", zc)
        compiler = str(Path(__file__).resolve().parents[1] / "bin" / "zc")
        with tempfile.TemporaryDirectory() as tmp:
            out, gen = Path(tmp) / "m.zc", Path(tmp) / "m.c"
            out.write_text(zc)
            run = subprocess.run([compiler, "--emit-lib", "--emit-c", str(gen), str(out)], capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertIn("->n", gen.read_text())

    @unittest.skipUnless(CC, "no C compiler")
    def test_struct_layout_comes_from_the_compiler(self) -> None:
        # Attributes, bitfields, unions and anonymous members move offsets; the
        # ZC output must read the same bytes as the C.
        src = (
            "struct odd { char a; long b; } __attribute__((packed));\n"
            "struct mix { char tag; long bits : 5; int arr[3]; union { long l; int half; }; struct { short q; } in;\n"
            "             long far __attribute__((aligned(64))); };\n"
            "long read_all(struct odd *o, struct mix *m) {\n"
            "    return o->b + m->tag + m->arr[2] + m->half + m->in.q + m->far + (long)sizeof(struct mix); }\n"
        )
        main = (
            "#include <stdio.h>\n#include <string.h>\n" + src.split("long read_all")[0]
            + "long read_all(struct odd *o, struct mix *m);\n"
            "int main(void) { struct odd o; struct mix m; unsigned char *p = (unsigned char *)&m;\n"
            "  for (unsigned i = 0; i < sizeof m; i++) p[i] = (unsigned char)(i * 7 + 1);\n"
            "  memcpy(&o, p + 3, sizeof o); printf(\"%ld\\n\", read_all(&o, &m)); return 0; }\n"
        )
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(translate_unit(parse_c_source(src), source=src), work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            (work / "orig.c").write_text(src, encoding="utf-8")
            (work / "main.c").write_text(main, encoding="utf-8")
            out = []
            for lib in ("orig.c", "m.c"):
                exe = work / lib.replace(".c", "")
                subprocess.run(
                    [CC, "-std=gnu11", "-O2", f"-I{REPO_ROOT / 'csrc'}", "-o", str(exe),
                     str(work / "main.c"), str(work / lib), "-lpthread", "-lm"],
                    capture_output=True, text=True, timeout=120, check=True,
                )
                out.append(subprocess.run([str(exe)], capture_output=True, text=True,
                                          timeout=60, check=True).stdout)
        self.assertEqual(out[0], out[1])

    @unittest.skipUnless(shutil.which("clang") and os.name == "posix", "needs clang")
    def test_layout_is_read_from_clang_for_either_cpu(self) -> None:
        # clang comments its directives, and arm64 spells the widths differently.
        src = (
            "struct v { int a; short h; long b; const char *p; void *q; };\n"
            'static int arr[3]; struct v v = { 7, 2, 0x1122334455667788L, "x#//", &arr[2] };\n'
        )
        with tempfile.TemporaryDirectory() as d:
            for arch in ("x86_64", "aarch64"):
                cc = Path(d) / arch
                cc.write_text(f'#!/bin/sh\nexec clang --target={arch}-linux-gnu "$@"\n')
                cc.chmod(0o755)
                with mock.patch.dict(os.environ, CC=str(cc)):
                    self.assertEqual(c_lift_layout.ask(src, ["sizeof(struct v)"]), [32])
                    asm = c_lift_layout.compile_data(src, ["v"])
                obj = c_lift_layout.read_object(asm, "v")
                self.assertEqual(bytes(obj.data[:16]), bytes.fromhex("07000000020000008877665544332211"))
                self.assertEqual(obj.addresses[24], ("arr", 8))
                self.assertEqual(c_lift_layout.string_at(asm, obj.addresses[16][0]), b"x#//")

    @unittest.skipUnless(CC, "no C compiler")
    def test_local_arrays_struct_copies_and_members(self) -> None:
        src = ARRAYS_C
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(translate_unit(parse_c_source(src), source=src), work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            (work / "orig.c").write_text(src, encoding="utf-8")
            (work / "main.c").write_text(ARRAYS_MAIN_C, encoding="utf-8")
            out = []
            for lib in ("orig.c", "m.c"):
                exe = work / lib.replace(".c", "")
                subprocess.run(
                    [CC, "-std=gnu11", "-O2", "-fno-strict-aliasing", f"-I{REPO_ROOT / 'csrc'}", "-o", str(exe),
                     str(work / "main.c"), str(work / lib), "-lpthread", "-lm"],
                    capture_output=True, text=True, timeout=120, check=True,
                )
                out.append(subprocess.run([str(exe)], capture_output=True, text=True,
                                          timeout=60, check=True).stdout)
        self.assertEqual(out[0], out[1])

    def test_global_structs_and_addresses_in_data(self) -> None:
        source = GLOBALS_C
        if sys.platform == "darwin":  # an ELF section name means nothing to Mach-O
            source = source.replace('section(".data.kept"), ', "")
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(translate_unit(parse_c_source(source), source=source), work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            (work / "orig.c").write_text(source, encoding="utf-8")
            (work / "main.c").write_text(GLOBALS_MAIN_C, encoding="utf-8")
            out = []
            for lib in ("orig.c", "m.c"):
                exe = work / lib.replace(".c", "")
                subprocess.run(
                    [CC, "-std=gnu11", "-O2", "-fno-strict-aliasing", "-w", f"-I{REPO_ROOT / 'csrc'}",
                     "-o", str(exe), str(work / "main.c"), str(work / lib), "-lpthread", "-lm"],
                    capture_output=True, text=True, timeout=120, check=True,
                )
                out.append(subprocess.run([str(exe)], capture_output=True, text=True,
                                          timeout=60, check=True).stdout)
        self.assertEqual(out[0], out[1])

    def test_mutable_global_needs_raw(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            res = _compile_zc(
                "static mut x: i32 := 0\npub fn f() -> i32 {\n    return x\n}\n", Path(d))
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("E2008", res.stdout + res.stderr)

    def test_unsupported_construct_fails_loudly(self) -> None:
        with self.assertRaises(ZC64Error):
            translate_unit(parse_c_source("int f(int x) { goto out; out: return x; }"))

    def test_flat_lifter_refuses_to_drop_an_external_higher_order_function(self) -> None:
        src = "void each(void *base, void (*fn)(void *)) { fn(base); }\n"
        with self.assertRaises(CLiftError):
            lift_c_unit(parse_c_source(src))

    @unittest.skipUnless(CC, "no C compiler")
    def test_translation_behaves_like_the_original(self) -> None:
        zc = translate_unit(parse_c_source(LIB_C), source=LIB_C)
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(zc, work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            (work / "orig.c").write_text(LIB_C.replace(
                "typedef unsigned long size_t;", "#include <stddef.h>"), encoding="utf-8")
            (work / "main.c").write_text(MAIN_C, encoding="utf-8")
            out = []
            for lib in ("orig.c", "m.c"):
                exe = work / lib.replace(".c", "")
                build = subprocess.run(
                    [CC, "-std=gnu11", "-O1", f"-I{REPO_ROOT / 'csrc'}", "-o", str(exe),
                     str(work / "main.c"), str(work / lib), "-lpthread", "-lm"],
                    capture_output=True, text=True, timeout=120,
                )
                self.assertEqual(build.returncode, 0, build.stderr)
                out.append(subprocess.run([str(exe)], capture_output=True, text=True,
                                          timeout=60, check=True).stdout)
        self.assertEqual(out[0], out[1])

    def test_lifted_c_loop_of_unknown_length_does_not_stop_short(self) -> None:
        zc = str(Path(__file__).resolve().parents[1] / "bin" / "zc")
        with tempfile.TemporaryDirectory() as tmp:
            source, lifted, binary = (Path(tmp) / n for n in ("long.c", "long.zc", "long"))
            source.write_text(
                "#include <stdio.h>\n"
                "int main(void) { unsigned long i = 0, n = 0;\n"
                "  while (i < 3000000001UL) { i++; n += (i % 2 || i); }\n"
                '  printf("%lu\\n", n); return 0; }\n'
            )
            subprocess.run([zc, "lift", str(source), "-o", str(lifted), "--preprocess"], check=True, capture_output=True)
            subprocess.run([zc, str(lifted), "-o", str(binary), "--opt", "O2"], check=True, capture_output=True)
            out = subprocess.run([str(binary)], check=True, capture_output=True, text=True).stdout
        self.assertEqual(out, "3000000001\n")


if __name__ == "__main__":
    unittest.main()
