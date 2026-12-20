"""Regression & differential parity tests for the agnostic `c_lift_flat.py` backend."""

from __future__ import annotations

import ast
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zclang.c_lift_flat import lift_c_flat_source


def _check_flat_parity(name: str, c_src: str) -> None:
    zc_src = lift_c_flat_source(c_src, filename=f"{name}.c")
    assert "raw {" not in zc_src and "raw{" not in zc_src
    assert 'extern "C"' not in zc_src
    with tempfile.TemporaryDirectory(prefix=f"zc_flat_{name}_") as td:
        d = pathlib.Path(td)
        c_file = d / f"{name}.c"
        zc_file = d / f"{name}.zc"
        c_bin = d / f"{name}_c"
        zc_bin = d / f"{name}_zc"
        c_file.write_text(c_src, encoding="utf-8")
        zc_file.write_text(zc_src, encoding="utf-8")
        subprocess.run(["gcc", "-O2", str(c_file), "-o", str(c_bin)], check=True)
        c_out = subprocess.check_output([str(c_bin)], text=True)
        comp = subprocess.run(
            [str(ROOT / "bin" / "zc"), "--strict-syntax", str(zc_file), "-o", str(zc_bin)],
            capture_output=True,
            text=True,
        )
        assert comp.returncode == 0, f"{name}: zc compile failed:\n{comp.stderr}\n{zc_src}"
        zc_out = subprocess.check_output([str(zc_bin)], text=True)
        assert c_out == zc_out, f"{name}: parity mismatch:\nC : {c_out!r}\nZC: {zc_out!r}"


def test_zero_float_zero_div_ast_audit() -> None:
    src = (ROOT / "zclang" / "c_lift_flat.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"float literal forbidden in c_lift_flat.py: {node.value}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError("`/` division forbidden in c_lift_flat.py (use `//`)")


def test_flat_union_realloc_voidptr_fnptr() -> None:
    _check_flat_parity(
        "union_realloc_fnptr",
        """
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

typedef int (*Reducer)(int acc, const void *elem);

struct Node {
    int kind;
    union {
        uint32_t u;
        uint8_t bytes[4];
    } payload;
    int (*transform)(int);
};

static int dbl(int x) { return x * 2; }
static int inc(int x) { return x + 1; }

static void advance_ptr(const uint8_t **pp, int step) {
    *pp += step;
}

static int sum_u32_as_bytes(int acc, const void *elem) {
    const uint8_t *b = (const uint8_t *)elem;
    return acc + b[0] + b[1] + b[2] + b[3];
}

static int run_reduce(const void *arr, int n, int elem_sz, Reducer fn) {
    const uint8_t *p = (const uint8_t *)arr;
    int acc = 0;
    for (int i = 0; i < n; i++) {
        acc = fn(acc, p);
        advance_ptr(&p, elem_sz);
    }
    return acc;
}

int main(void) {
    struct Node *arr = (struct Node *)malloc(2 * sizeof(struct Node));
    arr[0].kind = 1;
    arr[0].payload.u = 0x04030201u;
    arr[0].transform = dbl;
    arr[1].kind = 2;
    arr[1].payload.u = 0x08070605u;
    arr[1].transform = inc;

    arr = (struct Node *)realloc(arr, 3 * sizeof(struct Node));
    arr[2].kind = 3;
    arr[2].payload.u = 0x01020304u;
    arr[2].transform = dbl;

    uint32_t raw[3] = { arr[0].payload.u, arr[1].payload.u, arr[2].payload.u };
    int bsum = run_reduce(raw, 3, 4, sum_u32_as_bytes);
    int tsum = arr[0].transform(10) + arr[1].transform(10) + arr[2].transform(arr[0].payload.bytes[2]);
    printf("bsum=%d tsum=%d b0=%u\\n", bsum, tsum, (unsigned)arr[0].payload.bytes[0]);
    free(arr);
    return 0;
}
""",
    )


def test_flat_mem_ops_and_linked_list() -> None:
    _check_flat_parity(
        "mem_ops_list",
        """
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

struct Item {
    int val;
    struct Item *next;
};

int main(void) {
    char buf[32];
    memset(buf, 0, 32);
    memcpy(buf, "hello_world", 12);
    memmove(buf + 6, buf, 5);
    int cmp = memcmp(buf + 6, "hello", 5);
    size_t len = strlen(buf);

    struct Item *head = NULL;
    for (int i = 1; i <= 4; i++) {
        struct Item *n = (struct Item *)calloc(1, sizeof(struct Item));
        n->val = i * 10;
        n->next = head;
        head = n;
    }
    int sum = 0;
    struct Item *cur = head;
    while (cur != NULL) {
        sum += cur->val;
        struct Item *nxt = cur->next;
        free(cur);
        cur = nxt;
    }
    printf("cmp=%d len=%llu sum=%d\\n", cmp, (unsigned long long)len, sum);
    return 0;
}
""",
    )


def test_flat_allocator_fnptrs_and_sccs() -> None:
    _check_flat_parity(
        "flat_alloc_scc",
        """
#include <stdio.h>
#include <stdlib.h>

struct Hooks {
    void *(*alloc_fn)(size_t);
    void (*free_fn)(void *);
};
static struct Hooks g_hooks = { malloc, free };

static int eval_b(int n);
static int eval_a(int n) {
    if (n <= 0) return 1;
    return n + eval_b(n - 1);
}
static int eval_b(int n) {
    if (n <= 0) return 2;
    return 2 * eval_a(n - 1);
}

int main(void) {
    int *p = (int *)g_hooks.alloc_fn(sizeof(int) * 2);
    p[0] = eval_a(5);
    int parsed = 0;
    sscanf("0x1a", "%x", &parsed);
    p[1] = parsed;
    printf("a=%d hex=%d\\n", p[0], p[1]);
    g_hooks.free_fn(p);
    return 0;
}
""",
    )


def test_flat_f32_struct_byval_and_for_continue() -> None:
    _check_flat_parity(
        "flat_f32_byval",
        """
#include <stdio.h>
#include <math.h>
#include <assert.h>

typedef struct {
    float x;
    float y;
} Vec2;

static Vec2 make_vec(float x, float y) {
    Vec2 v;
    v.x = x;
    v.y = y;
    return v;
}

int main(void) {
    Vec2 arr[4];
    for (int i = 0; i < 4; i++) {
        arr[i] = make_vec((float)i * 1.5f, (float)(i + 1));
    }
    Vec2 tmp = arr[1];
    arr[1] = arr[3];
    arr[3] = tmp;
    int acc = 0;
    for (int k = 0; k < 4; k++) {
        if (k == 2) continue;
        acc += (int)floor((double)arr[k].x * 10.0);
    }
    assert(acc > 0);
    printf("acc=%d y1=%d\\n", acc, (int)arr[1].y);
    return 0;
}
""",
    )


def _check_flat_trap(name: str, c_src: str) -> None:
    import subprocess, tempfile
    from pathlib import Path

    with tempfile.TemporaryDirectory(prefix=f"zc_flat_trap_{name}_") as td:
        zc_file = Path(td) / f"{name}.zc"
        zc_exe = Path(td) / f"{name}_zc"
        zc_src = lift_c_flat_source(c_src, filename=f"{name}.c")
        zc_file.write_text(zc_src, encoding="utf-8")
        comp = subprocess.run(["./bin/zc", "--strict-syntax", str(zc_file), "-o", str(zc_exe)], capture_output=True, text=True)
        assert comp.returncode == 0, f"{name} compile failed: {comp.stderr}"
        run = subprocess.run([str(zc_exe)], capture_output=True, text=True)
        assert run.returncode != 0 and "zclang runtime trap" in run.stderr, (
            f"{name} expected runtime trap, got rc={run.returncode} out={run.stdout!r} err={run.stderr!r}"
        )


def test_flat_adversarial_safety_and_abi() -> None:
    _check_flat_parity(
        "flat_adv_abi",
        """
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct { int a; int b; } Pair;
static void mutate_copy(Pair p) { p.a = 999; p.b = 888; }
static Pair make_pair(int a, int b) { Pair p = {a, b}; return p; }
struct BF { unsigned a : 3; unsigned b : 5; int c : 4; };

int main(void) {
    Pair x = {1, 2};
    mutate_copy(x);
    Pair (*fp)(int, int) = make_pair;
    Pair r = fp(10, 20);
    struct BF s = { 5, 19, -3 };
    float z = -0.0f;
    uint32_t zb = 0;
    memcpy(&zb, &z, 4);
    char *e = 0;
    double inf_v = strtod("inf", &e);
    double hex_v = strtod("0x1.8p+1", &e);
    void *a = malloc(40000);
    void *b = malloc(40000);
    free(a);
    free(b);
    void *c = malloc(200000);
    int c_ok = (c != 0);
    free(c);
    printf("x=%d,%d r=%d,%d bf=%u,%u,%d,%zu zb=%08x inf=%d hex=%d c=%d\\n",
           x.a, x.b, r.x, r.y, s.a, s.b, s.c, sizeof(s), zb, (inf_v > 1e300), (int)hex_v, c_ok);
    return 0;
}
""".replace("r.x, r.y", "r.a, r.b"),
    )


def test_flat_runtime_traps() -> None:
    _check_flat_trap(
        "stack_heap_guard",
        """
#include <stdlib.h>
#include <string.h>
static void touch_stack(void) {
    unsigned char big[200000];
    memset(big, 0xAA, sizeof(big));
}
int main(void) {
    unsigned char *h = (unsigned char *)malloc(64);
    touch_stack();
    free(h);
    return 0;
}
""",
    )
    _check_flat_trap(
        "loop_exhaustion",
        """
int main(void) {
    long long s = 0;
    for (int i = 0; i < 1100000; i++) s += 1;
    return (int)s;
}
""",
    )
    _check_flat_trap(
        "free_interior_ptr",
        """
#include <stdlib.h>
int main(void) {
    char *p = (char *)malloc(64);
    free(p + 16);
    return 0;
}
""",
    )
    _check_flat_trap(
        "double_free",
        """
#include <stdlib.h>
int main(void) {
    char *p = (char *)malloc(32);
    free(p);
    free(p);
    return 0;
}
""",
    )


def test_flat_audit2_edge_cases() -> None:
    _check_flat_parity(
        "flat_audit2",
        """
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

struct BF2 { unsigned a : 20; unsigned b : 20; unsigned : 0; unsigned c : 3; };
struct Desig { int a; int b; int c; };
typedef struct { int x; int y; } V;
static V add1(V a) { V r = {a.x + 1, a.y + 1}; return r; }
static V mul2(V a) { V r = {a.x * 2, a.y * 2}; return r; }

int main(void) {
    void *ov = calloc((size_t)1 << 33, (size_t)1 << 31);
    uint32_t sub_bits = 1u;
    float sub = 0.0f;
    memcpy(&sub, &sub_bits, 4);
    float copy = sub;
    uint32_t out = 0;
    memcpy(&out, &copy, 4);
    struct BF2 bf = { 0xABCDEu, 0x12345u, 5u };
    bf.c += 1;
    struct Desig ds = { .c = 30, .a = 10 };
    V nested = add1(mul2((V){ 1, 2 }));
    int nx = mul2((V){ 3, 4 }).x;
    char buf[16] = "abcdefg";
    memmove(buf + 2, buf, 5);
    buf[7] = 0;
    V (*ops[2])(V) = { add1, mul2 };
    V v = { 3, 4 };
    v = ops[0](v);
    v = ops[1](v);
    printf("ov=%d sub=%08x bf=%x,%x,%u,%zu ds=%d,%d,%d n=%d,%d,%d buf=%s v=%d,%d\\n",
           ov == 0, out, bf.a, bf.b, bf.c, sizeof(bf),
           ds.a, ds.b, ds.c, nested.x, nested.y, nx, buf, v.x, v.y);
    return 0;
}
""",
    )


def test_flat_audit3_switch_continue_and_local_static() -> None:
    _check_flat_parity(
        "flat_audit3",
        """
#include <stdio.h>
#include <stdint.h>
#include <string.h>

static int counter(void) {
    static int c = 0;
    c++;
    return c;
}

int main(void) {
    int s = 0;
    for (int i = 0; i < 5; i++) {
        switch (i) {
            case 1: continue;
            case 2: s += 20; break;
            default: s += i;
        }
        s += 1;
    }
    int c1 = counter();
    int c2 = counter();
    int c3 = counter();
    uint64_t sb = 1ULL;
    double dsub = 0.0;
    memcpy(&dsub, &sb, 8);
    double dcopy = dsub;
    uint64_t sb2 = 0;
    memcpy(&sb2, &dcopy, 8);
    printf("s=%d c=%d,%d,%d d=%016llx\\n", s, c1, c2, c3, (unsigned long long)sb2);
    return 0;
}
""",
    )


def test_flat_mmu_null_and_oob_traps() -> None:
    _check_flat_trap(
        "mmu_null_struct_deref",
        """
#include <stdint.h>
struct S {
    uint64_t a;
    uint64_t b;
    int c;
};
int main(void) {
    struct S *p = (struct S *)0;
    return p->c;
}
""",
    )
    _check_flat_trap(
        "mmu_neg_underflow",
        """
#include <stdlib.h>
#include <stdint.h>
int main(void) {
    volatile unsigned char *p = (unsigned char *)malloc(64);
    p[-1000000] = 7;
    return 0;
}
""",
    )
    _check_flat_trap(
        "mmu_heap_oob",
        """
#include <stdlib.h>
int main(void) {
    volatile unsigned char *p = (unsigned char *)malloc(64);
    p[800000] = 1;
    return 0;
}
""",
    )
    _check_flat_trap(
        "mmu_disp_underflow_null",
        """
#include <stdint.h>
#include <stddef.h>
struct S {
    uint64_t f1;
    uint64_t f2;
};
int main(void) {
    volatile char *fp = (volatile char *)0;
    struct S *s = (struct S *)(fp - offsetof(struct S, f2));
    return (int)s->f1;
}
""",
    )
    _check_flat_trap(
        "mmu_disp_overflow_4g",
        """
#include <stdint.h>
int main(void) {
    volatile char *p = (volatile char *)(uintptr_t)0xFFFFFFFCu;
    volatile uint32_t *q = (volatile uint32_t *)(p + 16);
    return (int)(*q);
}
""",
    )
    gt4g_src = """
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void) {
    void *huge = malloc(0x100000010ULL);
    int *ok = (int *)malloc(64);
    if (ok) ok[0] = 42;
    printf("huge_null=%d ok=%d v=%d\\n", huge == 0, ok != 0, ok ? ok[0] : -1);
    free(ok);
    return 0;
}
"""
    zc_src = lift_c_flat_source(gt4g_src, filename="mmu_malloc_gt_4g.c")
    assert "raw {" not in zc_src and "raw{" not in zc_src
    assert 'extern "C"' not in zc_src
    with tempfile.TemporaryDirectory(prefix="zc_flat_mmu_gt4g_") as td:
        d = pathlib.Path(td)
        zf = d / "mmu_malloc_gt_4g.zc"
        zb = d / "mmu_malloc_gt_4g_zc"
        zf.write_text(zc_src, encoding="utf-8")
        comp = subprocess.run(
            [str(ROOT / "bin" / "zc"), "--strict-syntax", str(zf), "-o", str(zb)],
            capture_output=True,
            text=True,
        )
        assert comp.returncode == 0, f"mmu_malloc_gt_4g compile failed:\n{comp.stderr}"
        zc_out = subprocess.check_output([str(zb)], text=True)
        assert zc_out == "huge_null=1 ok=1 v=42\n", f"unexpected output: {zc_out!r}"


def test_flat_v2_optimizations_and_scaling() -> None:
    src = """
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static unsigned char g_big_static[300000];

static const unsigned int g_lut[8] = { 10u, 20u, 30u, 40u, 50u, 60u, 70u, 80u };

struct VTable {
    int (*apply)(int x);
    int (*opt)(int x);
};

static int vt_triple(int x) { return x * 3; }
static const struct VTable g_vt = { vt_triple, NULL };

static int run_vt(const struct VTable *vt, int x) {
    int r = vt->apply(x);
    if (vt->opt != NULL) {
        r += vt->opt(x);
    }
    return r;
}

static uint32_t bump_rng(uint32_t *s) {
    uint32_t x = *s;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *s = x;
    return x;
}

static int eval_sw(int k) {
    switch (k) {
        case 0: return 11;
        case 1: return 22;
        case 2: return 33;
        default: return 44;
    }
}

static int run_cln(int n) {
    int acc = 0;
    if (n < 0) goto err;
    for (int i = 0; i < n; i++) {
        acc += (int)g_lut[(unsigned)i & 7u];
    }
    return acc;
err:
    return -1;
}

int main(void) {
    g_big_static[0] = 7u;
    g_big_static[299999] = 9u;
    uint32_t rng = 0x12345678u;
    uint32_t r1 = bump_rng(&rng);
    int vtr = run_vt(&g_vt, 14);
    int sw = eval_sw(2) + eval_sw(99);
    int cln = run_cln(4) + run_cln(-2);
    size_t lut_sz = sizeof(g_lut);

    /* Demand-growing heap (> 2 MiB) + O(1) allocator churn */
    unsigned char *big_h = (unsigned char *)malloc(2200000u);
    int big_ok = (big_h != NULL);
    if (big_h) {
        memset(big_h, 0x3Cu, 64u);
        big_h[2199999u] = 0x7Au;
        unsigned char chk[64];
        memcpy(chk, big_h, 64u);
        big_ok = big_ok && (memcmp(chk, big_h, 64u) == 0) && (big_h[2199999u] == 0x7Au);
        free(big_h);
    }

    int *ptrs[64];
    int churn_sum = 0;
    for (int r = 0; r < 32; r++) {
        for (int i = 0; i < 64; i++) {
            ptrs[i] = (int *)malloc(32u);
            ptrs[i][0] = r + i;
        }
        for (int i = 63; i >= 0; i--) {
            churn_sum += ptrs[i][0];
            free(ptrs[i]);
        }
    }

    printf("bs=%u,%u r1=%u vt=%d sw=%d cln=%d sz=%zu big=%d ch=%d\\n",
           (unsigned)g_big_static[0], (unsigned)g_big_static[299999],
           r1, vtr, sw, cln, lut_sz, big_ok, churn_sum);
    return 0;
}
"""
    zc_src = lift_c_flat_source(src, filename="flat_v2_opts.c")
    assert "const _ro_g_lut: u32[8]" in zc_src, "expected .rodata const array promotion"
    assert ": &u32" in zc_src, "expected non-escaping scalar &u32 ref promotion"
    assert "_zc_sm" not in zc_src, "expected structured forward tail-cleanup goto (no _zc_sm)"
    assert "_zc_cln" in zc_src, "expected _zc_cln structured cleanup label"
    assert "switch mmu_ld_u32" not in zc_src, "expected const vtable specialization to eliminate indirect tag switch"
    _check_flat_parity("flat_v2_opts", src)

    _check_flat_trap(
        "mmu_bulk_memcpy_oob",
        """
#include <stdlib.h>
#include <string.h>
int main(void) {
    unsigned char *p = (unsigned char *)malloc(64);
    memcpy(p, p, 0xFFFF0000u);
    return 0;
}
""",
    )

    _check_flat_parity(
        "void_cast_and_ul_width",
        """
#include <stdint.h>
#include <stdio.h>
static int bump(int *x, int d) {
    *x += d;
    return *x;
}
int main(void) {
    int acc = 5;
    (void)bump(&acc, 7);
    (void)acc;
    unsigned long mask = ~0ul >> 8;
    uint64_t lmask = (uint64_t)(~0ull >> 16);
    printf("acc=%d mask=0x%016lx lmask=0x%016llx\\n",
           acc, mask, (unsigned long long)lmask);
    return 0;
}
""",
    )


def main() -> int:
    tests = [
        test_zero_float_zero_div_ast_audit,
        test_flat_union_realloc_voidptr_fnptr,
        test_flat_mem_ops_and_linked_list,
        test_flat_allocator_fnptrs_and_sccs,
        test_flat_f32_struct_byval_and_for_continue,
        test_flat_adversarial_safety_and_abi,
        test_flat_runtime_traps,
        test_flat_audit2_edge_cases,
        test_flat_audit3_switch_continue_and_local_static,
        test_flat_mmu_null_and_oob_traps,
        test_flat_v2_optimizations_and_scaling,
    ]
    for fn in tests:
        fn()
        print(f"[PASS] {fn.__name__}")
    print(f"\n[ALL PASS] test_c_lift_flat.py ({len(tests)}/{len(tests)} suites)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
