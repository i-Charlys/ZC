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


SWITCH_C = r"""
enum kind { K_A, K_B, K_C = 7, K_D };
static int helper(int *n) { return (*n)++; }
int plain(int x)
{
	switch (x) {
	case 1: return 10;
	case 2:
	case 3: return 20;
	case -4: return 30;
	default: return 40;
	}
}
int breaks(int x)
{
	int r = 1;
	switch (x & 7) {
	case 0: r = 5; break;
	case 1: { r = 6; r *= 3; break; }
	case 2: break;
	case 3:
		if (x > 20)
			r = 100;
		break;
	}
	return r;
}
int empty_arm_keeps_default_away(int x)
{
	int r = 0;
	switch (x) {
	case 1: break;
	default: r = 9; break;
	case 2: r = 2; break;
	}
	return r;
}
int falls(int x)
{
	int r = 0;
	switch (x % 6) {
	case 0: r += 1;
	case 1: r += 2;
	case 2: r += 4; break;
	case 3: r += 8;
		__attribute__((__fallthrough__));
	default: r += 16;
	case 4: r += 32;
	}
	return r;
}
int early_break(int x)
{
	int r = 0;
	switch (x) {
	case 1:
		if (x) { r = 3; break; }
		r = 4;
		break;
	case 2: r = 5;
	case 3:
		for (r = 0; r < 10; r++)
			if (r == x)
				break;
		break;
	default:
		r = -1;
	}
	return r * 2;
}
int loop_continue(int n)
{
	int i, r = 0;
	for (i = 0; i < n; i++) {
		switch (i % 5) {
		case 0: continue;
		case 1: r += 1; break;
		case 2: r += 2;
		case 3: if (r & 1) continue; r += 100; break;
		default: r ^= 5;
		}
		r = r * 3 + 1;
	}
	return r;
}
int loop_continue_chain(int n)
{
	int r = 0;
	while (n-- > 0) {
		switch (n & 3) {
		case 0: continue;
		case 1: r += n; break;
		default: r -= 1; break;
		}
		r += 2;
	}
	do {
		switch (r & 3) {
		case 3: r += 1; continue;
		default: r += 2;
		}
	} while (r & 3);
	return r;
}
int nested(int a, int b)
{
	int r = 0;
	switch (a & 3) {
	case 0:
		switch (b & 3) {
		case 0: r = 1; break;
		case 1: r = 2;
		case 2: r += 3; break;
		default: return -7;
		}
		r += 100;
		break;
	case 1:
		switch (b) { case 5: r = 5; break; default: r = 6; }
	case 2:
		r += 200;
	}
	return r;
}
int side_effect(int x)
{
	int n = x, r = 0;
	switch (helper(&n) & 3) {
	case 0: r = 1; break;
	case 1: r = 2; break;
	default: r = 3;
	}
	return r * 100 + n;
}
int types(unsigned char c, long v, unsigned int u)
{
	int r = 0;
	switch (c) {
	case 'a' ... 'f': r = 1; break;
	case 200: r = 2; break;
	case 0 ... 9: r = 3; break;
	}
	switch (v) {
	case -1L: r += 10; break;
	case 0x100000000L: r += 20; break;
	case 100 ... 100000: r += 30; break;
	}
	switch (u) {
	case 0xffffffffu: r += 100; break;
	case -2: r += 200; break;
	case 3u: r += 300; break;
	}
	return r;
}
int enums(enum kind k)
{
	switch (k) {
	case K_A: return 1;
	case K_B: return 2;
	case K_C: return 3;
	case K_D: return 4;
	}
	return 0;
}
static void store(int *p, int x)
{
	switch (x) {
	case 0: *p += 1;
	case 1: *p += 2; return;
	case 2: return;
	}
	*p += 50;
}
int through_pointer(int x) { int v = 0; store(&v, x); return v; }
int preamble(int x)
{
	switch (x) {
		int t;
	case 1: t = 4; return t;
	default: return 2;
	}
}
int only_default(int x) { switch (x) { default: x += 1; } return x; }
int nothing(int x) { switch (x) { case 1: break; } return x; }
int last_statement(int x)
{
	switch (x) {
	case 0: return 1;
	case 1:
	default:
		return x;
	}
}
"""

SWITCH_MAIN_C = r"""
#include <stdio.h>
int plain(int), breaks(int), empty_arm_keeps_default_away(int), falls(int), early_break(int);
int loop_continue(int), loop_continue_chain(int), nested(int, int), side_effect(int);
int types(unsigned char, long, unsigned int), enums(int), through_pointer(int), preamble(int);
int only_default(int), nothing(int), last_statement(int);
int main(void)
{
	long vs[] = { -2, -1, 0, 1, 100, 500, 100000, 100001, 0x100000000L };
	unsigned us[] = { 0, 3, 0xffffffffu, 0xfffffffeu, 7 };
	for (int x = -6; x < 40; x++) {
		printf("%d: %d %d %d %d %d %d %d %d", x, plain(x), breaks(x), empty_arm_keeps_default_away(x),
		       falls(x), early_break(x), loop_continue(x), loop_continue_chain(x), side_effect(x));
		printf(" %d %d %d %d %d %d", enums(x), through_pointer(x), preamble(x), only_default(x), nothing(x), last_statement(x));
		for (int b = 0; b < 8; b++)
			printf(" %d", nested(x, b));
		printf("\n");
	}
	for (int c = 0; c < 256; c++)
		printf("%d ", types(c, vs[c % 9], us[c % 5]));
	return 0;
}
"""

BUILTIN_C = r"""
typedef unsigned long size_t;
unsigned int swap32(unsigned int x) { return __builtin_bswap32(x) + __builtin_bswap16((unsigned short)x); }
unsigned long swap64(unsigned long x) { return __builtin_bswap64(x); }
void copy(void *d, const void *s, size_t n) { __builtin_memcpy(d, s, n); }
void fill(char *d) { __builtin_memset(d, 'x', 3); __builtin_memmove(d + 1, d, 2); }
int cmp(const void *a, const void *b) { return __builtin_memcmp(a, b, 4); }
size_t mul(size_t a, size_t b) { size_t r; if (__builtin_mul_overflow(a, b, &r)) return 1; return r; }
int addi(int a, int b) { int r; return __builtin_add_overflow(a, b, &r) ? -1 : r; }
unsigned int subu(unsigned int a, unsigned short b) { unsigned int r = 0; if (__builtin_sub_overflow(a, b, &r)) r = 7; return r; }
int checked(int x) { if (x > 3) return x; __builtin_unreachable(); }
int ladder(int x) { if (x > 0) return 1; else if (x < 0) return 2; else return 3; }
"""

BUILTIN_MAIN_C = r"""
#include <stdio.h>
#include <string.h>
unsigned int swap32(unsigned int); unsigned long swap64(unsigned long);
void copy(void *, const void *, unsigned long); void fill(char *); int cmp(const void *, const void *);
unsigned long mul(unsigned long, unsigned long); int addi(int, int); unsigned int subu(unsigned int, unsigned short);
int checked(int), ladder(int);
int main(void)
{
	unsigned long v[] = { 0, 1, 2, 3, 100, 70000, 0x7fffffff, 0x80000000, 0xffffffff, 1UL << 40, ~0UL };
	for (int i = 0; i < 11; i++)
		for (int j = 0; j < 11; j++)
			printf("%lu %d %u ", mul(v[i], v[j]), addi(v[i], v[j]), subu(v[i], v[j]));
	char b[8] = "abcdefg";
	copy(b + 4, "zz", 2); fill(b);
	printf("%u %lu %s %d %d %d\n", swap32(0x11223344), swap64(0x1122334455667788UL), b, cmp(b, "xxxd") > 0, checked(9), ladder(-1));
	return 0;
}
"""

VALUES_C = r"""
typedef unsigned long size_t;
size_t strlen(const char *);
static int twice(int x) { return x * 2; }
static int apply(int (*f)(int), int x) { return f(x); }
struct cb { int (*f)(int); };
extern void ext_cb(int (*f)(int, int), int);
static int sum(int a, int b) { return a + b; }
int pick(int c, int x)
{
	int (*f)(int) = c ? twice : &twice;
	return apply(f, x) + apply(&twice, 1) + (f == twice);
}
int call_apply(int x) { int (*g)(int (*)(int), int) = apply; return g(twice, x); }
void install(struct cb *cb) { cb->f = twice; ext_cb(sum, 3); }
const char *name(int i) { if (i == 1) return "one\t\"q\" \\ " "\x1" "2" "\0" "7"; if (i == 2) return "é \001" "3"; return __func__; }
int letter(int i) { return "abcdef"[i]; }
int noise(int x)
{
	int a, b;
	(void)(&a == &b);
	1;
	sizeof(x);
	({ int t = x + 1; (void)t; 1; });
	return x;
}
"""

VALUES_MAIN_C = r"""
#include <stdio.h>
#include <string.h>
struct cb { int (*f)(int); };
int pick(int, int), call_apply(int), letter(int), noise(int);
void install(struct cb *);
const char *name(int);
static int (*kept)(int, int); static int keptn;
void ext_cb(int (*f)(int, int), int n) { kept = f; keptn = n; }
int main(void)
{
	struct cb c;
	install(&c);
	printf("%d %d %d %d %d %d\n", pick(0, 5), pick(1, 7), call_apply(9), c.f(4), kept(keptn, 2), noise(3));
	for (int i = 0; i < 3; i++) {
		const char *s = name(i);
		for (int j = 0; j < (i == 1 ? 15 : 20); j++) {
			printf("%02x ", (unsigned char)s[j]);
			if (!s[j] && i != 1) break;
		}
		printf("\n");
	}
	for (int i = 0; i < 6; i++)
		printf("%c", letter(i));
	return 0;
}
"""

STRUCT_VALUE_C = r"""
struct pair { long a, b; int c[4]; };
struct pair make(long a) { struct pair p = { 0 }; p.a = a; p.b = a + 1; return p; }
long bump(struct pair p, long n) { p.a += n; p.c[1] = 3; return p.a + p.b + p.c[1]; }
static long zero(struct pair p) { struct pair *q = &p; q->b = 0; return p.a + p.b; }
long run(long x)
{
	struct pair s = make(x);
	long r = bump(s, 10) + zero(s);
	return r * 100 + s.a + s.b;
}
struct inner { int v[3]; }; struct outer { struct inner in; const int *p; };
int through_const(const struct outer *o) { const int *a = o->in.v; const int * const *pp = &o->p; return a[1] + **pp; }
"""

STRUCT_VALUE_MAIN_C = r"""
#include <stdio.h>
struct pair { long a, b; int c[4]; };
struct pair make(long); long bump(struct pair, long); long run(long);
struct inner { int v[3]; }; struct outer { struct inner in; const int *p; };
int through_const(const struct outer *);
int main(void) { int n = 7; struct outer o = { { { 1, 2, 3 } }, &n }; printf("%d ", through_const(&o)); struct pair s = make(4); printf("%ld %ld %ld %ld\n", bump(s, 1), s.a, run(2), run(-5)); return 0; }
"""

GOTO_C = r"""
int cleanup(int x)
{
	int r = 0;
	if (x < 0)
		goto out;
	r += 1;
	if (x == 1)
		goto err_two;
	r += 2;
	if (x == 2)
		goto err_one;
	r += 4;
	goto out;
err_one:
	r += 100;
err_two:
	r += 1000;
out:
	return r;
}
int retry(int n)
{
	int tries = 0, total = 0;
again:
	tries++;
	total += n;
	if (total < 20 && tries < 10)
		goto again;
	return total * 100 + tries;
}
int in_loop(int n)
{
	int i, r = 0;
	for (i = 0; i < n; i++) {
		int a = i * 2;
		if (i == 2)
			goto skip;
		if (i == 7)
			break;
		if (i == 5)
			continue;
		r += a;
skip:
		r += 1;
	}
	return r;
}
int from_switch(int x)
{
	int r = 0;
	switch (x & 3) {
	case 0:
		goto done;
	case 1:
		r = 5;
		break;
	default:
		r = 7;
	}
	r *= 2;
done:
	return r + 1;
}
int late_decl(int x)
{
	if (x > 3)
		goto tail;
	x += 10;
	int doubled = x * 2;
	int unset;
	unset = 1;
	x += doubled;
tail:
	if (x < 100) {
		doubled = x + 1;
		unset = 2;
	} else {
		doubled = 0;
		unset = 0;
	}
	return doubled + unset;
}
int labelled_loop(int n)
{
	int r = 0, i = 0;
	while (i < n) {
		i++;
		for (;;) {
			r++;
			if (r % 7 == 0)
				goto next;
			if (r > 3 * i)
				break;
		}
		r += 10;
next:
		;
	}
	return r;
}
int tail_retry(int n)
{
more:
	if (n < 50) {
		n += 7;
		goto more;
	}
	return n;
}
void unused_label(int *p)
{
	*p += 1;
out: __attribute__((__unused__))
	*p += 2;
}
"""

GOTO_MAIN_C = r"""
#include <stdio.h>
int cleanup(int), retry(int), in_loop(int), from_switch(int), late_decl(int), labelled_loop(int), tail_retry(int);
void unused_label(int *);
int main(void)
{
	for (int x = -3; x < 30; x++) {
		int v = x;
		unused_label(&v);
		printf("%d %d %d %d %d %d %d %d\n", cleanup(x), retry(x), in_loop(x), from_switch(x), late_decl(x), labelled_loop(x),
		       tail_retry(x), v);
	}
	return 0;
}
"""

POINTER_C = r"""
typedef unsigned long size_t;
struct wide { long a[3]; char c; };
static int table[64];
static struct wide wides[16];
long ints(int i, int j) { return &table[i] - &table[j]; }
long structs(int i, int j) { return &wides[i] - &wides[j]; }
long bytes(const char *a, const char *b) { return a - b; }
long voids(void *a, void *b) { return a - b; }
long ptrs(int **a, int **b) { return a - b; }
int commuted(int i) { int *p = i + table; return (int)(p - table); }
size_t length(const char *s) { const char *p = s; while (*p) p++; return p - s; }
"""

POINTER_MAIN_C = r"""
#include <stdio.h>
#include <stddef.h>
long ints(int, int), structs(int, int), bytes(const char *, const char *), voids(void *, void *), ptrs(int **, int **);
int commuted(int); size_t length(const char *);
int main(void)
{
	char buf[32]; int *v[8];
	for (int i = 0; i < 12; i += 3)
		for (int j = 0; j < 12; j += 5)
			printf("%ld %ld %ld %ld %ld %d ", ints(i, j), structs(i, j), bytes(buf + i, buf + j), voids(buf + i, buf + j), ptrs(v + i % 8, v + j % 8), commuted(i));
	printf("%zu\n", length("hello"));
	return 0;
}
"""

VOLATILE_C = r"""
struct node { struct node *next; int v; };
static struct node c = { 0, 3 }, b = { &c, 2 }, a = { &b, 1 };
static int *cursor;
int walk(void)
{
	struct node *n = &a;
	int sum = 0;
	while (n) {
		sum = sum * 10 + *(const volatile typeof(n->v) *)&(n->v);
		n = *(const volatile typeof(n->next) *)&(n->next);
	}
	return sum;
}
void set_cursor(int *p)
{
	*(volatile typeof(cursor) *)&(cursor) = p;
	**(const volatile typeof(cursor) *)&(cursor) += 5;
}
struct node *peek(struct node **from) { return *(const volatile typeof(*from) *)&(*from); }
void store(struct node **to, struct node *n) { *(volatile typeof(*to) *)&(*to) = n; }
"""

VOLATILE_MAIN_C = r"""
#include <stdio.h>
struct node { struct node *next; int v; };
int walk(void); void set_cursor(int *); struct node *peek(struct node **); void store(struct node **, struct node *);
int main(void)
{
	int x = 1; struct node n = { 0, 9 }, *slot = 0;
	set_cursor(&x); set_cursor(&x); store(&slot, &n);
	printf("%d %d %d\n", walk(), x, peek(&slot)->v);
	return 0;
}
"""

OFFSETOF_C = r"""
struct inner { char c; long v[3]; };
struct outer { int a; struct inner in; struct outer *next; };
int get_a(struct inner *i) { return ((struct outer *)((char *)(i) - __builtin_offsetof(struct outer, in)))->a; }
unsigned long where_at(void) { return __builtin_offsetof(struct outer, in.v) * 1000 + __builtin_offsetof(struct outer, next); }
"""

OFFSETOF_MAIN_C = r"""
#include <stdio.h>
struct inner { char c; long v[3]; };
struct outer { int a; struct inner in; struct outer *next; };
int get_a(struct inner *i); unsigned long where_at(void);
int main(void) { struct outer o = { 42 }; printf("%d %lu\n", get_a(&o.in), where_at()); return 0; }
"""

STATIC_LOCAL_C = r"""
struct state { long a, b; };
struct empty { };
int counter(void) { static int n = 5; return ++n; }
int twice(void) { int r = 0; { static int k; k += 2; r += k; } { static int k = 100; k += 3; r += k; } return r; }
long zeroed_out(long x) { static struct state s; s.a += x; s.b += s.a; return s.b; }
int lookup(int i) { static const unsigned int t[4] = { 3, 5, 7, 11 }; return t[i & 3]; }
int letter_at(int i) { static const char word[] = "abc"; return word[i]; }
int once(void) { static _Bool __attribute__((__section__(".data..once"))) done; if (done) return 0; done = 1; return 1; }
int keys(void) { static struct empty a_key; static struct empty b_key = {}; return &a_key != &b_key; }
int a_b(void) { static int a, b = 4; a++; b += a; return a * 100 + b; }
"""

STATIC_LOCAL_MAIN_C = r"""
#include <stdio.h>
int counter(void), twice(void), lookup(int), letter_at(int), once(void), keys(void), a_b(void); long zeroed_out(long);
int main(void)
{
	for (int i = 0; i < 6; i++)
		printf("%d %d %ld %d %d %d %d %d\n", counter(), twice(), zeroed_out(i), lookup(i), letter_at(i % 3), once(), keys(), a_b());
	return 0;
}
"""

VARIADIC_C = r"""
extern int record(const char *fmt, ...);
void report(unsigned long big, unsigned char small, short neg, _Bool flag, const char *name)
{
	record("%lu %d %d %d %s|", big, small, neg, flag, name);
	record("none|");
	record("%c %d %u %ld %s\n", 'x', -1, 4000000000u, 1L << 40, "lit");
}
"""

VARIADIC_MAIN_C = r"""
#include <stdarg.h>
#include <stdio.h>
int record(const char *fmt, ...) { va_list ap; va_start(ap, fmt); vprintf(fmt, ap); va_end(ap); return 0; }
void report(unsigned long, unsigned char, short, _Bool, const char *);
int main(void)
{
	report(1UL << 40, 200, -3, 1, "abc");
	report(0, 0, 32767, 0, "");
	return 0;
}
"""

BITS_C = r"""
int bits(unsigned int a, unsigned long b)
{
	return __builtin_clz(a | 1) + 64 * __builtin_ctzl(b | 8) + 4096 * __builtin_popcountll(b)
		+ 262144 * __builtin_ffs(a) + (int)sizeof(struct { _Static_assert(1, "x"); });
}
"""

BITS_MAIN_C = r"""
#include <stdio.h>
int bits(unsigned int, unsigned long);
int main(void)
{
	for (unsigned long i = 0; i < 70; i += 7)
		printf("%d\n", bits((unsigned)(i * 2654435761u), i * 0x9e3779b97f4a7c15ul));
	return 0;
}
"""

AUTO_TYPE_C = r"""
int pick(int a, const unsigned char *p)
{
	__auto_type x = a + 1;
	__auto_type q = p + 1;
	__auto_type c = *q;
	__auto_type same = (c == 200);
	__auto_type big = 1UL << 40;
	c += 100;
	same -= 3;
	return x + c + same + (int)(big >> 38);
}
unsigned int load(const unsigned char *p)
{
	const struct { typeof(*(const unsigned int *)p) x; } __attribute__((packed)) *w = (typeof(w))(p + 1);
	return w->x;
}
"""

AUTO_TYPE_MAIN_C = r"""
#include <stdio.h>
int pick(int, const unsigned char *); unsigned int load(const unsigned char *);
int main(void)
{
	unsigned char b[12] = { 7, 200, 3, 4, 250, 6, 7, 8, 9, 10, 11, 12 };
	for (int i = 0; i < 6; i++)
		printf("%d %u\n", pick(i, b + i), load(b + i));
	return 0;
}
"""

SHORT_CIRCUIT_C = r"""
static int bump(int *n, int v) { (*n)++; return v; }
int both(int a, int b) { int n = 0; int r = a && (n = n + b) > 0; return 100 * r + n; }
int either_(int a, int b) { int n = 0; if (a || n++ == b) n += 10; return n; }
int chain(int a) { int i = 0, n = 0; while (i < 10 && (n += ++i) < a) ; return 1000 * i + n; }
int elif_(int a) { int n = 0; if (a == 0) n = 1; else if (a > 1 && n++ == 0) n += 5; else n = 9; return n; }
int pick(int a) { int i = 3, j = 7; int r = a ? i++ : j--; return 100 * r + 10 * i + j; }
const char *either_end(const char *p, const char *q, int n) { return n ? p++ : ++q; }
int statement(int a) { int n = 0; a > 2 && n++; a > 4 || (n += 10); a ? n++ : (n += 100); return n; }
int calls(int a, int b) { int n = 0; int r = bump(&n, a) && bump(&n, b) && bump(&n, 1); return 10 * r + n; }
"""

SHORT_CIRCUIT_MAIN_C = r"""
#include <stdio.h>
int both(int, int), either_(int, int), chain(int), elif_(int), pick(int), statement(int), calls(int, int);
const char *either_end(const char *, const char *, int);
int main(void)
{
	static const char s[] = "abcdefgh";
	for (int a = 0; a < 8; a++)
		for (int b = 0; b < 3; b++)
			printf("%d %d %d %d %d %d %d %c\n", both(a, b), either_(a, b), chain(a * 9), elif_(a),
			       pick(a), statement(a), calls(a, b), *either_end(s + a % 4, s + 4, b));
	return 0;
}
"""

ELSE_IF_EFFECT_C = r"""
int comma(int a) { int n = 0; if (a == 0) n = 1; else if ((n++, a > 2)) n += 5; return 10 * a + n; }
int post(int a) { int n = 0; if (a == 0) n = 1; else if (n++ == a) n += 5; else if (n++ > 0) n += 100; return 10 * a + n; }
"""

ELSE_IF_EFFECT_MAIN_C = r"""
#include <stdio.h>
int comma(int), post(int);
int main(void)
{
	for (int a = 0; a < 5; a++)
		printf("%d %d\n", comma(a), post(a));
	return 0;
}
"""

COMPOUND_C = r"""
struct inner { int x; int y; };
struct box { int kind; struct inner in; unsigned long count; const char *name; union { int as_int; unsigned int as_uint; }; };
struct pair { int a; int b; };
static int next(int *n) { return ++*n; }
void reset(struct box *b, int k) { *b = (struct box){ .kind = k, .in.y = k + 1, .count = 3, .name = "box", .as_uint = 7u }; }
void braces(struct box *b) { struct box t = { 1, { 2 }, 0 }; *b = (struct box){ .in = { .x = t.in.x, .y = t.kind }, .kind = t.count }; }
void swap(struct pair *p) { *p = (struct pair){ .a = p->b, .b = p->a }; }
struct pair make(int a) { return (struct pair){ a, a * a }; }
int pick(int a) { int n = 0; struct pair p = a ? (struct pair){ .a = next(&n) } : (struct pair){ .b = next(&n) + 5 }; return 100 * p.a + 10 * p.b + n; }
void zero(struct box *b) { *b = (struct box){ 0 }; b->in = (struct inner){ }; }
"""

COMPOUND_MAIN_C = r"""
#include <stdio.h>
struct inner { int x; int y; };
struct box { int kind; struct inner in; unsigned long count; const char *name; union { int as_int; unsigned int as_uint; }; };
struct pair { int a; int b; };
void reset(struct box *, int), braces(struct box *), swap(struct pair *), zero(struct box *);
struct pair make(int);
int pick(int);
static void show(const struct box *b)
{
	printf("%d %d %d %lu %s %d\n", b->kind, b->in.x, b->in.y, b->count, b->name ? b->name : "-", b->as_int);
}
int main(void)
{
	struct box b = { 9, { 9, 9 }, 9, "x", { 9 } };
	struct pair p = { 3, 4 };
	reset(&b, 5); show(&b);
	braces(&b); show(&b);
	zero(&b); show(&b);
	swap(&p);
	printf("%d %d %d %d %d %d\n", p.a, p.b, make(6).a, make(6).b, pick(1), pick(0));
	return 0;
}
"""

ASSIGN_VALUE_C = r"""
char *copy(char *d, const char *s) { while ((*d++ = *s++) != 0) ; return --d; }
int fill(int *a, int n) { int i = 0, sum = 0; while (i < n) sum += (a[i++] = 3); return 100 * sum + i; }
struct cur { int *p; int v; };
int through(struct cur *c, int *out) { int r = (c->p++)[0] + (*out++ = c->v++) + *(c->p); return 1000 * r + c->v; }
"""

ASSIGN_VALUE_MAIN_C = r"""
#include <stdio.h>
struct cur { int *p; int v; };
char *copy(char *, const char *);
int fill(int *, int), through(struct cur *, int *);
int main(void)
{
	char buf[32];
	int a[8] = { 0 }, data[4] = { 5, 6, 7, 8 }, out[2] = { 0 };
	struct cur c = { data, 9 };
	char *end = copy(buf, "translated");
	printf("%s %d %d %d %d %d\n", buf, (int)(end - buf), fill(a, 8), through(&c, out), out[0], (int)(c.p - data));
	return 0;
}
"""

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
            translate_unit(parse_c_source("int f(int x) { int a[2][2]; return a[x][x]; }"))

    def test_flat_lifter_refuses_to_drop_an_external_higher_order_function(self) -> None:
        src = "void each(void *base, void (*fn)(void *)) { fn(base); }\n"
        with self.assertRaises(CLiftError):
            lift_c_unit(parse_c_source(src))

    @unittest.skipUnless(CC, "no C compiler")
    def test_translation_behaves_like_the_original(self) -> None:
        self._same_output(
            LIB_C, LIB_C.replace("typedef unsigned long size_t;", "#include <stddef.h>"), MAIN_C)

    def _same_output(self, source: str, original: str, main: str) -> None:
        zc = translate_unit(parse_c_source(source), source=source)
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(zc, work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            (work / "orig.c").write_text(original, encoding="utf-8")
            (work / "main.c").write_text(main, encoding="utf-8")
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

    @unittest.skipUnless(CC, "no C compiler")
    def test_switch_behaves_like_the_original(self) -> None:
        self._same_output(SWITCH_C, SWITCH_C, SWITCH_MAIN_C)

    def test_switch_without_fallthrough_is_an_if_chain(self) -> None:
        source = "int f(int x) { switch (x) { case 1: return 2; case 3: break; default: return 4; } return 5; }\n"
        zc = translate_unit(parse_c_source(source), source=source)
        self.assertIn("} else if x == 3i32 {", zc)
        self.assertNotIn("for _ in", zc)

    def test_switch_forms_without_a_translation_are_refused(self) -> None:
        sources = (
            "int f(int x) { switch (x) { case 0: if (x) { case 1: return 2; } return 3; } return 4; }",
            "int f(int x) { switch (x) { x = 2; case 0: return x; } return 4; }",
            "int v; int f(int x) { switch (x) { case 0: ; int v = 1; return v; case 1: return v; } return 4; }",
        )
        for source in sources:
            with self.assertRaises(ZC64Error, msg=source):
                translate_unit(parse_c_source(source), source=source)

    @unittest.skipUnless(CC, "no C compiler")
    @unittest.skipIf(sys.platform == "darwin", "native64 is the Linux ABI, where uint64_t is `unsigned long`")
    def test_gcc_builtins_behave_like_the_original(self) -> None:
        self._same_output(BUILTIN_C, BUILTIN_C.replace(
            "typedef unsigned long size_t;", "#include <stddef.h>"), BUILTIN_MAIN_C)

    def test_overflow_builtin_on_mixed_types_is_refused(self) -> None:
        source = "int f(long a, int b) { int r; __builtin_add_overflow(a, b, &r); return r; }\n"
        with self.assertRaises(ZC64Error):
            translate_unit(parse_c_source(source), source=source)

    @unittest.skipUnless(CC, "no C compiler")
    def test_strings_and_function_values_behave_like_the_original(self) -> None:
        self._same_output(VALUES_C, VALUES_C.replace(
            "typedef unsigned long size_t;", "#include <stddef.h>"), VALUES_MAIN_C)

    def test_string_that_is_not_utf8_is_refused(self) -> None:
        source = 'const char *f(void) { return "\\xff"; }\n'
        with self.assertRaises(ZC64Error):
            translate_unit(parse_c_source(source), source=source)

    @unittest.skipUnless(CC, "no C compiler")
    def test_function_named_by_addr_of_stays_callable_from_c(self) -> None:
        source = (
            "fn one(x: i32) -> i32 { x +% 1i32 }\n"
            "pub extern \"C\" static tbl: u64[1] := [addr_of(one)]\n"
            'pub extern "C" fn addr() -> u64 { raw { addr_of(one) } }\n'
        )
        main = (
            "#include <stdint.h>\n"
            "extern const struct { uint64_t data[1]; } tbl; uint64_t addr(void);\n"
            "int main(void) { int (*f)(int) = (int (*)(int))addr();\n"
            "  return !(f(41) == 42 && ((int (*)(int))tbl.data[0])(1) == 2); }\n"
        )
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(source, work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            (work / "main.c").write_text(main, encoding="utf-8")
            subprocess.run(
                [CC, "-std=gnu11", "-O2", f"-I{REPO_ROOT / 'csrc'}", "-o", str(work / "t"),
                 str(work / "main.c"), str(work / "m.c")],
                capture_output=True, text=True, timeout=120, check=True,
            )
            subprocess.run([str(work / "t")], timeout=60, check=True)

    @unittest.skipUnless(CC, "no C compiler")
    def test_struct_parameters_stay_copies_and_const_members_stay_const(self) -> None:
        self._same_output(STRUCT_VALUE_C, STRUCT_VALUE_C, STRUCT_VALUE_MAIN_C)

    def test_plain_char_follows_the_unsigned_char_option(self) -> None:
        source = "typedef char name_t; int f(name_t *p, signed char *q) { return *p + *q; }\n"
        signed = translate_unit(parse_c_source(source), source=source)
        self.assertIn("fn f(p: *i8, q: *i8)", signed)
        unsigned = translate_unit(parse_c_source(source, unsigned_char=True), source=source)
        self.assertIn("fn f(p: *u8, q: *i8)", unsigned)

    @unittest.skipUnless(CC, "no C compiler")
    def test_goto_behaves_like_the_original(self) -> None:
        self._same_output(GOTO_C, GOTO_C, GOTO_MAIN_C)

    def test_goto_without_a_loop_shape_is_refused(self) -> None:
        sources = (
            "int f(int n) { if (n == 0) goto check; top: n++; check: if (n < 5) goto top; return n; }",
            "int f(int n) { if (n) goto in; if (n > 2) { in: n++; } return n; }",
            "int f(int n) { in: ; void *p = &&in; if (n--) goto *p; return n; }",
        )
        for source in sources:
            with self.assertRaises(ZC64Error, msg=source):
                translate_unit(parse_c_source(source), source=source)

    @unittest.skipUnless(CC, "no C compiler")
    def test_pointer_subtraction_behaves_like_the_original(self) -> None:
        self._same_output(POINTER_C, POINTER_C.replace(
            "typedef unsigned long size_t;", "#include <stddef.h>"), POINTER_MAIN_C)

    @unittest.skipUnless(CC, "no C compiler")
    def test_volatile_pointer_objects_behave_like_the_original(self) -> None:
        self._same_output(VOLATILE_C, VOLATILE_C, VOLATILE_MAIN_C)
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(translate_unit(parse_c_source(VOLATILE_C), source=VOLATILE_C), work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            generated = (work / "m.c").read_text(encoding="utf-8")
        # the qualifier belongs to the pointer that is read, not to what it points at
        self.assertIn("ZcStruct_node * const volatile *)", generated)
        self.assertIn("int32_t * volatile *)", generated)

    @unittest.skipUnless(CC, "no C compiler")
    def test_offsetof_behaves_like_the_original(self) -> None:
        self._same_output(OFFSETOF_C, OFFSETOF_C, OFFSETOF_MAIN_C)

    @unittest.skipUnless(CC, "no C compiler")
    def test_static_locals_behave_like_the_original(self) -> None:
        source = STATIC_LOCAL_C
        if sys.platform == "darwin":  # an ELF section name means nothing to Mach-O
            source = source.replace('__attribute__((__section__(".data..once"))) ', "")
        self._same_output(source, source, STATIC_LOCAL_MAIN_C)
        zc = translate_unit(parse_c_source(source), source=source)
        if sys.platform != "darwin":
            self.assertIn('#[link_section(section = ".data..once")]\nstatic mut once__done: bool', zc)

    @unittest.skipUnless(CC, "no C compiler")
    def test_variadic_calls_pass_the_promoted_types(self) -> None:
        self._same_output(VARIADIC_C, VARIADIC_C, VARIADIC_MAIN_C)
        zc = translate_unit(parse_c_source(VARIADIC_C), source=VARIADIC_C)
        self.assertIn("fn record(a0: const *i8, ...) -> i32", zc)

    @unittest.skipUnless(CC, "no C compiler")
    def test_side_effects_under_short_circuit_happen_only_when_reached(self) -> None:
        self._same_output(SHORT_CIRCUIT_C, SHORT_CIRCUIT_C, SHORT_CIRCUIT_MAIN_C)

    @unittest.skipUnless(CC, "no C compiler")
    def test_else_if_condition_runs_its_side_effect_once(self) -> None:
        self._same_output(ELSE_IF_EFFECT_C, ELSE_IF_EFFECT_C, ELSE_IF_EFFECT_MAIN_C)

    @unittest.skipUnless(CC, "no C compiler")
    def test_struct_compound_literals(self) -> None:
        self._same_output(COMPOUND_C, COMPOUND_C, COMPOUND_MAIN_C)
        refused = "struct s { union { int a; float f; }; int c; }; void f(struct s *p, int v) { *p = (struct s){ v, 2 }; }"
        with self.assertRaises(ZC64Error):
            translate_unit(parse_c_source(refused), source=refused)

    @unittest.skipUnless(CC, "no C compiler")
    def test_value_of_an_assignment_moves_its_pointer_once(self) -> None:
        self._same_output(ASSIGN_VALUE_C, ASSIGN_VALUE_C, ASSIGN_VALUE_MAIN_C)

    @unittest.skipUnless(CC, "no C compiler")
    def test_auto_type_and_unaligned_loads(self) -> None:
        self._same_output(AUTO_TYPE_C, AUTO_TYPE_C, AUTO_TYPE_MAIN_C)

    @unittest.skipUnless(CC, "no C compiler")
    def test_bit_builtins_and_empty_structs(self) -> None:
        self._same_output(BITS_C, BITS_C, BITS_MAIN_C)

    @unittest.skipUnless(CC, "no C compiler")
    def test_variadic_extern_in_zc(self) -> None:
        source = (
            'extern "C" {\n    fn printf(fmt: cstr, ...) -> i32\n}\n'
            "fn main() {\n    small: u8 := 200u8\n"
            '    raw { _ := printf("%d %s %d %ld\\n", small, "abc", 7, 1i64 << 40) }\n}\n'
        )
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            (work / "m.zc").write_text(source, encoding="utf-8")
            res = _zc([str(work / "m.zc"), "--run"])
            self.assertEqual(res.stdout, "200 abc 7 1099511627776\n", res.stderr)
            bad = source.replace("small: u8 := 200u8", "small := S { a: 1u64 }").replace("fn main", "struct S { a: u64 }\nfn main")
            (work / "bad.zc").write_text(bad, encoding="utf-8")
            res = _zc([str(work / "bad.zc"), "--check-only"])
            self.assertIn("cannot be passed to the variadic function", res.stdout + res.stderr)
            unmarked = source.replace("raw { ", "").replace(" }\n}\n", "\n}\n")
            (work / "unmarked.zc").write_text(unmarked, encoding="utf-8")
            res = _zc([str(work / "unmarked.zc"), "--check-only"])
            self.assertIn("only allowed inside a `raw", res.stdout + res.stderr)

    @unittest.skipUnless(CC, "no C compiler")
    def test_else_if_chain_that_returns_everywhere_compiles(self) -> None:
        source = (
            'pub extern "C" fn f(x: i32) -> i32 {\n'
            "    if x == 1i32 { return 10i32 } else if x == 2i32 { return 20i32 } else { return 40i32 }\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            res = _compile_zc(source, work)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            build = subprocess.run(
                [CC, "-std=gnu11", "-c", f"-I{REPO_ROOT / 'csrc'}", "-o", str(work / "m.o"), str(work / "m.c")],
                capture_output=True, text=True, timeout=120,
            )
        self.assertEqual(build.returncode, 0, build.stderr)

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
