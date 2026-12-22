"""Regression & differential parity tests for the agnostic `c_lift_flat.py` backend."""

from __future__ import annotations

import ast
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zclang.c_lift_flat import lift_c_flat_file, lift_c_flat_source


def _check_flat_parity(name: str, c_src: str, *, preprocess: bool = False, link_m: bool = False) -> None:
    with tempfile.TemporaryDirectory(prefix=f"zc_flat_{name}_") as td:
        d = pathlib.Path(td)
        c_file = d / f"{name}.c"
        zc_file = d / f"{name}.zc"
        c_bin = d / f"{name}_c"
        zc_bin = d / f"{name}_zc"
        c_file.write_text(c_src, encoding="utf-8")
        if preprocess:
            zc_src = lift_c_flat_file(str(c_file), preprocess=True)
        else:
            zc_src = lift_c_flat_source(c_src, filename=f"{name}.c")
        assert "raw {" not in zc_src and "raw{" not in zc_src
        assert 'extern "C"' not in zc_src
        zc_file.write_text(zc_src, encoding="utf-8")
        gcc_cmd = ["gcc", "-O2", "-fno-builtin-calloc", str(c_file), "-o", str(c_bin)]
        if link_m:
            gcc_cmd.append("-lm")
        subprocess.run(gcc_cmd, check=True)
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
    while (1) { s += 1; }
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
    volatile size_t big_n = (size_t)1 << 33;
    volatile size_t big_s = (size_t)1 << 31;
    void *ov = calloc(big_n, big_s);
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
    if (ov) free(ov);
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


def test_flat_wave1_rangs_1_2_3() -> None:
    # 1. Large counted `for` + monotone `while` loops (> 1,048,576 iters, 0 1M cap)
    large_loop_src = """
#include <stdint.h>
#include <stdio.h>
static uint8_t g_buf[200000];
int main(void) {
    int64_t s1 = 0;
    for (int32_t i = 0; i < 2000000; i++) {
        s1 += (int64_t)(i & 7);
    }
    uint64_t rem = 2000000u;
    int64_t s2 = 0;
    while (rem > 0u) {
        s2 += 1;
        rem -= 1u;
    }
    uint64_t rem2 = 5000u;
    int64_t s3 = 0;
    while (rem2 >= 255u) {
        s3 += 1;
        rem2 -= 255u;
    }
    for (size_t i = 0u; i < 200000u; i++) {
        g_buf[i] = (uint8_t)(i & 0xFFu);
    }
    const uint8_t *p = g_buf;
    const uint8_t *const end = g_buf + 200000u;
    uint64_t s4 = 0u;
    while (p < end && *p != 0xFEu) {
        s4 += (uint64_t)*p;
        p++;
    }
    printf("s1=%lld s2=%lld s3=%lld s4=%llu rem2=%llu\\n",
           (long long)s1, (long long)s2, (long long)s3,
           (unsigned long long)s4, (unsigned long long)rem2);
    return 0;
}
"""
    zc_loops = lift_c_flat_source(large_loop_src, filename="large_loops.c")
    assert "1048576" not in zc_loops, "expected zero 1048576 cap in counted/monotone loops"
    assert "while (rem > u64(0u32))" in zc_loops or "while (rem > 0u64)" in zc_loops
    _check_flat_parity("large_counted_and_monotone_loops", large_loop_src)

    # 2. SROA native array promotion + NRVO/direct-sret + aliasing safety
    sroa_src = """
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
typedef struct {
    int64_t a;
    int64_t b;
} Pair;
static void mix_arr(uint32_t *st, size_t i, size_t j) {
    st[i] += st[j];
    st[j] ^= st[i];
}
static Pair make_pair(int64_t x, int64_t y) {
    Pair p;
    p.a = x;
    p.b = y;
    return p;
}
static Pair swap_by_ptr(const Pair *in) {
    Pair out;
    out.a = in->b;
    out.b = in->a;
    return out;
}
int main(void) {
    uint32_t w[16] = { 1u, 2u, 3u, 4u };
    for (size_t i = 4u; i < 16u; i++) {
        w[i] = (uint32_t)(i * 3u + 1u);
    }
    mix_arr(w, 0u, 4u);
    mix_arr(w, 1u, 5u);
    Pair p = make_pair(10, 20);
    Pair arr[4];
    arr[0] = make_pair(1, 2);
    arr[1] = make_pair(3, 4);
    p = swap_by_ptr(&p);
    arr[0] = swap_by_ptr(&arr[0]);
    printf("w=%u,%u,%u,%u p=%lld,%lld a0=%lld,%lld a1=%lld,%lld\\n",
           w[0], w[4], w[1], w[5],
           (long long)p.a, (long long)p.b,
           (long long)arr[0].a, (long long)arr[0].b,
           (long long)arr[1].a, (long long)arr[1].b);
    return 0;
}
"""
    zc_sroa = lift_c_flat_source(sroa_src, filename="sroa_nrvo.c")
    assert "u32[16]" in zc_sroa and "&u32[16]" in zc_sroa, "expected native array u32[16] / &u32[16] promotion"
    assert "#[always_inline]" in zc_sroa, "expected #[always_inline] on mix_arr"
    assert "requires(i < 16u64 and j < 16u64)" in zc_sroa, "expected inferred requires() on mix_arr"
    mp_start = zc_sroa.index("fn make_pair(")
    mp_end = zc_sroa.index("\nfn ", mp_start + 1)
    make_pair_blk = zc_sroa[mp_start:mp_end]
    assert "_zc_flat_alloca(" not in make_pair_blk, "expected NRVO to eliminate make_pair _zc_flat_alloca"
    assert "mmu_memcpy(_sret" not in make_pair_blk, "expected NRVO to eliminate make_pair mmu_memcpy(_sret, ...)"
    assert "_sret_buf" in zc_sroa, "expected aliasing swap_by_ptr to conservatively retain _sret_buf"
    assert zc_sroa.count("_sret_buf") <= 4, f"expected direct-dest sret on make_pair calls, got {zc_sroa.count('_sret_buf')} _sret_buf refs"
    _check_flat_parity("sroa_native_array_and_nrvo", sroa_src)

    # 3. Proved bounded self-recursion (zero _zc_fuel)
    rec_src = """
#include <stdint.h>
#include <stdio.h>
static int32_t rec_sum(int32_t n, int32_t depth, int32_t *out) {
    if (depth > 64) {
        return -2;
    }
    if (n <= 0) {
        *out = 0;
        return 0;
    }
    int32_t sub = 0;
    int32_t rc = rec_sum(n - 1, depth + 1, &sub);
    if (rc != 0) {
        return rc;
    }
    *out = sub + n;
    return 0;
}
int main(void) {
    int32_t ok_v = 0;
    int32_t rc_ok = rec_sum(20, 0, &ok_v);
    int32_t ov_v = 99;
    int32_t rc_ov = rec_sum(100, 0, &ov_v);
    printf("ok=%d:%d ov=%d:%d\\n", rc_ok, ok_v, rc_ov, ov_v);
    return 0;
}
"""
    zc_rec = lift_c_flat_source(rec_src, filename="bounded_rec.c")
    assert "_zc_fuel" not in zc_rec, "expected bounded recursion to eliminate _zc_fuel"
    assert "#[aara(n = _aara_depth)]" in zc_rec, "expected #[aara(n = _aara_depth)]"
    _check_flat_parity("bounded_recursion_no_fuel", rec_src)

    # 4. Strip mining break/continue/switch across 4096 strip boundary
    strip_src = """
#include <stdint.h>
#include <stdio.h>
int main(void) {
    int32_t x = 0;
    int64_t acc = 0;
    while (1) {
        x += 1;
        if (x > 9000) {
            break;
        }
        if ((x % 3) == 0) {
            continue;
        }
        switch (x & 3) {
            case 0:
                acc += 1;
                break;
            case 1:
                acc += 2;
                break;
            default:
                acc += 3;
                break;
        }
    }
    int32_t y = 0;
    int64_t dacc = 0;
    do {
        y += 1;
        if (y == 5000) {
            break;
        }
        if ((y & 1) == 0) {
            continue;
        }
        dacc += y;
    } while (y < 6000);
    printf("x=%d acc=%lld y=%d dacc=%lld\\n", x, (long long)acc, y, (long long)dacc);
    return 0;
}
"""
    zc_strip = lift_c_flat_source(strip_src, filename="strip_bc.c")
    assert "16777216u32" in zc_strip, "expected single-level 16M bounded loop on unproven loops"
    _check_flat_parity("strip_mining_break_continue", strip_src)

    # 5. Post-SROA RuntimeCaps: pure native program emits zero MMU arena init/close
    pure_src = """
#include <stdint.h>
static uint32_t compute(uint32_t seed) {
    uint32_t w[8] = { seed, 1u, 2u, 3u, 4u, 5u, 6u, 7u };
    for (size_t i = 0u; i < 8u; i++) {
        w[i] = (w[i] * 1664525u) + 1013904223u;
    }
    return w[0] ^ w[7];
}
int main(void) {
    uint32_t v = compute(42u);
    return (int)(v & 0x7Fu);
}
"""
    zc_pure = lift_c_flat_source(pure_src, filename="pure_no_mmu.c")
    assert "mmu_arena_init_sized" not in zc_pure, "expected zero MMU arena init for pure post-SROA program"
    assert "mmu_arena_close" not in zc_pure, "expected zero MMU arena close for pure post-SROA program"
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        c_p = d / "pure.c"
        z_p = d / "pure.zc"
        c_o = d / "pure_c"
        z_o = d / "pure_z"
        c_p.write_text(pure_src, encoding="utf-8")
        z_p.write_text(zc_pure, encoding="utf-8")
        subprocess.run(["gcc", "-std=c11", "-O3", "-include", "stddef.h", str(c_p), "-o", str(c_o)], check=True)
        r_zc = subprocess.run([str(ROOT / "bin" / "zc"), "--strict-syntax", str(z_p), "-o", str(z_o)], capture_output=True, text=True)
        assert r_zc.returncode == 0, f"pure_no_mmu failed:\n{r_zc.stderr}"
        rc_c = subprocess.run([str(c_o)]).returncode
        rc_z = subprocess.run([str(z_o)]).returncode
        assert rc_c == rc_z, f"pure_no_mmu rc mismatch: c={rc_c} z={rc_z}"

    # 6. Sibling AARA-certified while loops declaring same name `c` with different types
    sibling_scope_src = """
#include <stdint.h>
#include <stdio.h>
static uint64_t sibling_while_scope(uint64_t n, uint64_t m) {
    uint64_t acc = 0u;
    while (n > 0u) {
        uint64_t c = n * 3u;
        acc += c;
        n -= 1u;
    }
    while (m > 0u) {
        char c = (char)(m & 0x7Fu);
        acc += (uint64_t)c;
        m -= 1u;
    }
    return acc;
}
int main(void) {
    printf("sw=%llu\\n", (unsigned long long)sibling_while_scope(7u, 11u));
    return 0;
}
"""
    zc_sib = lift_c_flat_source(sibling_scope_src, filename="sibling_aara_scope.c")
    assert zc_sib.count("while (") >= 2, "expected both sibling loops to use AARA while fast-path"
    assert "c: u64 :=" in zc_sib and "c: i8 :=" in zc_sib, "expected distinct block-scoped declarations for c"
    _check_flat_parity("sibling_aara_while_scope", sibling_scope_src)


def test_flat_p0_fail_closed_and_bitcasts() -> None:
    bitcast_src = """
#include <stdint.h>
#include <stdio.h>
#include <string.h>
static uint32_t rt_f32(uint32_t bits) {
    float f = 0.0f;
    uint32_t out = 0u;
    memcpy(&f, &bits, 4);
    float g = f;
    memcpy(&out, &g, 4);
    return out;
}
static uint64_t rt_f64(uint64_t bits) {
    double d = 0.0;
    uint64_t out = 0u;
    memcpy(&d, &bits, 8);
    double e = d;
    memcpy(&out, &e, 8);
    return out;
}
static char g_big1[70005];
static char g_big2[70005];
int main(void) {
    uint32_t f_neg0 = rt_f32(0x80000000u);
    uint32_t f_nan = rt_f32(0x7fc12345u);
    uint32_t f_sub = rt_f32(1u);
    uint64_t d_neg0 = rt_f64(0x8000000000000000ULL);
    uint64_t d_nan = rt_f64(0x7ff80123456789abULL);
    uint64_t d_sub = rt_f64(1ULL);
    memset(g_big1, 'a', 70000u);
    g_big1[70000] = 0;
    memset(g_big2, 'a', 70000u);
    g_big2[69999] = 'b';
    g_big2[70000] = 0;
    size_t sl = strlen(g_big1);
    int sc_eq = strcmp(g_big1, g_big1);
    int sc_lt_raw = strcmp(g_big1, g_big2);
    int sc_lt = (sc_lt_raw < 0) ? -1 : (sc_lt_raw > 0 ? 1 : 0);
    printf("f32=%08x,%08x,%08x f64=%016llx,%016llx,%016llx sl=%zu sc=%d,%d\\n",
           f_neg0, f_nan, f_sub,
           (unsigned long long)d_neg0, (unsigned long long)d_nan, (unsigned long long)d_sub,
           sl, sc_eq, sc_lt);
    return 0;
}
"""
    _check_flat_parity("p0_bitcast_and_long_str", bitcast_src)

    _check_flat_trap(
        "p0_null_indirect_call",
        """
int main(void) {
    void (*fp)(void) = 0;
    fp();
    return 0;
}
""",
    )
    _check_flat_trap(
        "p0_builtin_unreachable",
        """
int main(void) {
    __builtin_unreachable();
    return 0;
}
""",
    )

    ptr_deref_src = """
#include <stdint.h>
#include <stdio.h>
static uint16_t g_u16[4];
static uint32_t g_u32[4];
static uint64_t g_u64[4];
static void write_typed(uint16_t *p16, uint16_t *p16_b, uint32_t *p32, uint64_t *p64, uint64_t *q64, int cond) {
    *p16++ = 0x1234u;
    *p32++ = 0x12345678u;
    *p64++ = 0x0123456789ABCDEFULL;
    *(p32 + 1) = 0xCAFEBABEu;
    *(cond ? p16 : p16_b) = 0xBEEFu;
    *(p64 = q64) = 0x1122334455667788ULL;
}
int main(void) {
    write_typed(g_u16, g_u16 + 2, g_u32, g_u64, g_u64 + 2, 1);
    printf("u16=%04x,%04x,%04x u32=%08x,%08x u64=%016llx,%016llx\\n",
           (unsigned)g_u16[0], (unsigned)g_u16[1], (unsigned)g_u16[2],
           g_u32[0], g_u32[2],
           (unsigned long long)g_u64[0], (unsigned long long)g_u64[2]);
    return 0;
}
"""
    zc_pd = lift_c_flat_source(ptr_deref_src, filename="typed_ptr_deref.c")
    assert "mmu_st_u16(" in zc_pd, "expected mmu_st_u16 for uint16_t* deref stores"
    assert "mmu_st_u32(" in zc_pd, "expected mmu_st_u32 for uint32_t* deref stores"
    assert "mmu_st_u64(" in zc_pd, "expected mmu_st_u64 for uint64_t* deref stores"
    _check_flat_parity("p0_typed_ptr_deref_stores", ptr_deref_src)


def test_flat_ieee754_exact_strtod_and_fmt() -> None:
    long_800 = "1" + ("0" * 790) + "5"
    src = f"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint64_t bits_of(double d) {{
    uint64_t b = 0u;
    memcpy(&b, &d, 8);
    return b;
}}
int main(void) {{
    const char *cases[] = {{
        "-0.0", "+0.0", "inf", "-INFINITY", "nan",
        "0x1p-1074", "0x1.fffffffffffffp1023", "0x1.8p+1",
        "5e-324", "2.4703282292062328e-324", "2.2250738585072011e-308",
        "9007199254740993.0", "1.7976931348623157e308", "1.7976931348623159e308",
        "0.1", "1e-20", "1e20",
        "{long_800}e-791"
    }};
    for (int i = 0; i < 18; i++) {{
        char *ep = 0;
        double v = strtod(cases[i], &ep);
        uint64_t b = bits_of(v);
        if (i == 4) b = (b >> 52u) & 0x7FFu; /* NaN payload is impl-defined */
        printf("s%d=%016llx:%d\\n", i, (unsigned long long)b, (int)(ep - cases[i]));
    }}
    double inf_v = strtod("inf", 0);
    double ninf_v = strtod("-inf", 0);
    double nan_v = strtod("nan", 0);
    double fcases[] = {{
        -0.0, 0.0, 1.5, 2.5, 1e-5, 1e-4, 1e6, 1e-300, 1e300, inf_v, ninf_v, nan_v
    }};
    for (int i = 0; i < 12; i++) {{
        double x = fcases[i];
        printf("f%d=%f|%.0f|%.17f|%e|%E|%g|%G\\n", i, x, x, x, x, x, x, x);
    }}
    return 0;
}}
"""
    _check_flat_parity("m2_ieee754_exact_strtod_fmt", src)


def test_flat_rang4_ool_meta_canary_and_waf() -> None:
    _check_flat_trap(
        "rang4_1byte_heap_oob_canary",
        """
#include <stdlib.h>
int main(void) {
    unsigned char *p = (unsigned char *)malloc(10);
    p[10] = 0x41u;
    free(p);
    return 0;
}
""",
    )
    _check_flat_trap(
        "rang4_waf_quarantine_eviction",
        """
#include <stdlib.h>
int main(void) {
    unsigned char *victim = (unsigned char *)malloc(32);
    free(victim);
    victim[3] = 0x5Au;
    for (int i = 0; i < 70; i++) {
        void *tmp = malloc(32);
        free(tmp);
    }
    return 0;
}
""",
    )
    _check_flat_trap(
        "rang4_forged_inline_header_rejected",
        """
#include <stdint.h>
#include <stdlib.h>
int main(void) {
    unsigned char *p = (unsigned char *)malloc(32);
    uint64_t *fake = (uint64_t *)(p + 16);
    fake[-2] = 16u;
    fake[-1] = 0x5A43414C4C4F4331ULL;
    free(fake);
    return 0;
}
""",
    )


def test_flat_m4_wire_hoist_zero_heap_printf() -> None:
    src = """
#include <stdint.h>
#include <stdio.h>
typedef struct { int64_t lo; int64_t hi; } Rng;
static uint32_t ld_le(const uint8_t *p) {
    return ((uint32_t)p[0]) | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint32_t ld_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | ((uint32_t)p[3]);
}
static void st_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}
static int in_rng(int64_t x, const Rng *r) {
    return (x >= r->lo && x <= r->hi) ? 1 : 0;
}
static uint8_t g_buf[8];
int main(void) {
    st_le(g_buf, 0x12345678u);
    uint32_t a = ld_le(g_buf);
    uint32_t b = ld_be(g_buf);
    Rng r;
    r.lo = -5;
    r.hi = 10;
    int hit = in_rng(3, &r) + in_rng(11, &r);
    printf("le=%08x\\n", a);
    printf("be=%08x\\n", b);
    printf("hit=%d\\n", hit);
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m4_test.c")
    assert "mmu_arena_init_sized(" in zc_txt and ", 0u32)" in zc_txt, "expected zero-heap MMU init"
    assert "mmu_ld_u32(" in zc_txt, "expected wire LE/BE load lowering"
    assert "mmu_st_u32(" in zc_txt, "expected wire LE store lowering"
    assert "_fl_" in zc_txt, "expected same-struct && load hoisting"
    assert zc_txt.count("stdout_write(") == 1, "expected consecutive printf coalescing"
    _check_flat_parity("m4_wire_hoist_zero_heap_printf", src)


def test_flat_m5_bytecopy_zeroinit_bce() -> None:
    src = """
#include <stdint.h>
#include <stdio.h>
static uint32_t hash12(uint32_t v) {
    return (v * 2654435761u) >> 20u;
}
static void copy_bytes(uint8_t *dst, const uint8_t *src, size_t n) {
    while (n > 0u) {
        *dst++ = *src++;
        n--;
    }
}
static uint8_t g_buf[64];
static uint8_t g_out[64];
int main(void) {
    uint32_t ht[4096];
    for (size_t i = 0u; i < 4096u; i++) {
        ht[i] = 0u;
    }
    uint32_t h = hash12(123456u);
    ht[h] = 77u;
    for (size_t i = 0u; i < 16u; i++) {
        g_buf[i] = (uint8_t)(i + 1u);
    }
    copy_bytes(g_out, g_buf, 16u);
    /* Overlapping RLE copy offset=1 */
    g_out[16] = 0x5Au;
    copy_bytes(g_out + 17, g_out + 16, 10u);
    printf("ht=%u out=%u,%u,%u\\n", ht[h], (unsigned)g_out[15], (unsigned)g_out[16], (unsigned)g_out[26]);
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m5_test.c")
    assert "mmu_bytecopy(" in zc_txt, "expected mmu_bytecopy lowering"
    assert "_frl_" not in zc_txt or "ht[u64(i)] = 0u32" not in zc_txt, "expected redundant zero-init loop skipped"
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        zf = d / "m5.zc"
        cf = d / "m5.c"
        zf.write_text(zc_txt, encoding="utf-8")
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)], check=True, cwd=str(ROOT))
        emitted_c = cf.read_text(encoding="utf-8")
        assert 'zc_rt_check_idx((uint64_t)(((uint64_t)(zv_h))), (uint64_t)4096u' not in emitted_c, "expected shift-bounded hash12 index check elided"
    _check_flat_parity("m5_bytecopy_zeroinit_bce", src)


def test_flat_m7_mmu_hoist_wire_inline_and_if_cse() -> None:
    src = """
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

static uint8_t g_in[64];
static uint8_t g_out[64];

struct Node {
    int64_t val;
    struct Node *next;
};
static struct Node g_nodes[3];

static uint32_t ld32_le(const uint8_t *p) {
    return ((uint32_t)p[0]) |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static void st32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static void copy_words(const uint8_t *in_p, uint8_t *out_p, size_t n) {
    for (size_t i = 0u; i < n; i++) {
        uint32_t w = ld32_le(in_p + i * 4u);
        st32_le(out_p + i * 4u, w ^ 0xA5A5A5A5u);
    }
}

static int64_t walk_sum(struct Node *head) {
    struct Node *cur = head;
    int64_t acc = 0;
    for (int i = 0; i < 16; i++) {
        acc += cur->val;
        if (cur->next == NULL) {
            return acc;
        }
        cur = cur->next;
    }
    return acc;
}

int main(void) {
    for (size_t i = 0u; i < 64u; i++) {
        g_in[i] = (uint8_t)(i + 3u);
    }
    copy_words(g_in, g_out, 16u);
    g_nodes[0].val = 10; g_nodes[0].next = &g_nodes[1];
    g_nodes[1].val = 20; g_nodes[1].next = &g_nodes[2];
    g_nodes[2].val = 30; g_nodes[2].next = NULL;
    printf("w=%u s=%lld\\n", ld32_le(g_out + 8u), (long long)walk_sum(&g_nodes[0]));
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m7_test.c")
    assert "mmu_ld_u32(" in zc_txt and "mmu_st_u32(" in zc_txt, "expected 1-stmt wire u32 helpers inlined"
    assert "fn copy_words(" in zc_txt
    cw_block = zc_txt[zc_txt.index("fn copy_words("):zc_txt.index("fn walk_sum(")]
    assert "ld32_le(" not in cw_block and "st32_le(" not in cw_block, "expected wire calls removed inside copy_words"
    ws_block = zc_txt[zc_txt.index("fn walk_sum("):zc_txt.index("fn main(")]
    assert "_ifc_" in ws_block, "expected exiting-if member load hoisted in walk_sum"
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        zf = d / "m7.zc"
        cf = d / "m7.c"
        zf.write_text(zc_txt, encoding="utf-8")
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)], check=True, cwd=str(ROOT))
        emitted_c = cf.read_text(encoding="utf-8")
        assert "zc_mp_" in emitted_c, "expected hoisted linear MMU pointer in counted for-loop"
        assert "zc_mmu_ld_u32_ptr(" in emitted_c and "zc_mmu_st_u32_ptr(" in emitted_c, "expected _ptr helpers emitted"
        assert "UINT64_C(0x100000000)" in emitted_c, "expected non-wrap MMU guard emitted"
        # Verify hoisted MMU loop guard traps on 4 GiB wraparound
        trap_zf = d / "m7_trap.zc"
        trap_bin = d / "m7_trap"
        trap_zf.write_text(
            "fn f(base: u32, n: u64) -> u64 {\n"
            "    s: u64 := 0u64\n"
            "    for i in 0u64..n {\n"
            "        s = s +% u64(mmu_ld_u8(base +% u32(i)))\n"
            "    }\n"
            "    return s\n"
            "}\n"
            "fn main() -> i32 {\n"
            "    mmu_arena_init_sized(65536u32, 0u32)\n"
            "    r: u64 := f(0xFFFFFFF0u32, 64u64)\n"
            "    mmu_arena_close()\n"
            "    return i32(r)\n"
            "}\n",
            encoding="utf-8",
        )
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), str(trap_zf), "-o", str(trap_bin)], check=True, cwd=str(ROOT))
        tr = subprocess.run([str(trap_bin)], capture_output=True, text=True)
        assert tr.returncode != 0, f"expected trap on 4 GiB wrap, got rc={tr.returncode}"
    _check_flat_parity("m7_mmu_hoist_wire_inline_and_if_cse", src)


def test_flat_m8_multipath_aara_while_and_rec_base_guard() -> None:
    src = """
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

static uint8_t g_buf[32];

struct TNode {
    int64_t val;
    struct TNode *left;
    struct TNode *right;
};
static struct TNode g_t[3];

static int64_t scan_mp(const uint8_t *p, size_t n) {
    const uint8_t *end = p + n - 1u;
    const uint8_t *matchlim = p + n;
    int64_t acc = 0;
    while (p <= end) {
        if ((*p & 1u) == 0u) {
            p++;
            continue;
        }
        acc += (int64_t)(*p);
        p += 2;
        while (p < matchlim && *p == 0xAAu) {
            p++;
        }
    }
    return acc;
}

static int64_t tree_sum(const struct TNode *n) {
    if (n == NULL) {
        return 0;
    }
    return n->val + tree_sum(n->left) + tree_sum(n->right);
}

static uint64_t count_even(const uint8_t *p, size_t n) {
    uint64_t c = 0u;
    for (size_t i = 0u; i < n; i++) {
        if ((p[i] & 1u) == 0u) {
            c++;
        }
    }
    return c;
}

int main(void) {
    for (size_t i = 0u; i < 32u; i++) {
        g_buf[i] = (i % 5u == 0u) ? 0xAAu : (uint8_t)(i + 1u);
    }
    g_t[0].val = 5; g_t[0].left = &g_t[1]; g_t[0].right = &g_t[2];
    g_t[1].val = 7; g_t[1].left = NULL; g_t[1].right = NULL;
    g_t[2].val = 9; g_t[2].left = NULL; g_t[2].right = NULL;
    printf("mp=%lld ts=%lld ce=%llu\\n",
           (long long)scan_mp(g_buf, 32u),
           (long long)tree_sum(&g_t[0]),
           (unsigned long long)count_even(g_buf, 32u));
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m8_test.c")
    mp_blk = zc_txt[zc_txt.index("fn scan_mp("):zc_txt.index("fn tree_sum(")]
    assert "16777216u32" not in mp_blk, f"expected multipath AARA while (no 16M cap):\n{mp_blk}"
    assert "while " in mp_blk
    ts_blk = zc_txt[zc_txt.index("fn tree_sum("):zc_txt.index("fn count_even(")]
    assert ("_rc_" in ts_blk) or ("while " in ts_blk and "!= 0u32 {" in ts_blk), f"expected recursive base-case guard in tree_sum:\n{ts_blk}"
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        zf = d / "m8.zc"
        cf = d / "m8.c"
        zf.write_text(zc_txt, encoding="utf-8")
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)], check=True, cwd=str(ROOT))
        emitted_c = cf.read_text(encoding="utf-8")
        ce_idx = next(i for i, ln in enumerate(emitted_c.splitlines()) if "zc_fn_count_even(" in ln and ln.endswith("{"))
        ce_body = "\n".join(emitted_c.splitlines()[ce_idx:ce_idx + 30])
        assert "zc_mp_" in ce_body, "expected IfExpr.cond MMU hoist in count_even"
    _check_flat_parity("m8_multipath_aara_while_and_rec_base_guard", src)


def test_flat_m9_match_u8_tail_rec_and_hoisted_memset() -> None:
    src = """
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct TNode {
    int64_t key;
    struct TNode *left;
    struct TNode *right;
} TNode;

typedef struct Pair {
    int32_t a;
    int32_t b;
} Pair;

static uint8_t g_m[8192];

static uint32_t match_len(const uint8_t *a, const uint8_t *b, const uint8_t *lim) {
    const uint8_t *p = a;
    const uint8_t *q = b;
    while (p < lim && *q == *p) {
        p++;
        q++;
    }
    return (uint32_t)(p - a);
}

static size_t t_count(const TNode *n) {
    if (n == NULL) return 0u;
    return 1u + t_count(n->left) + t_count(n->right);
}

static int t_check(const TNode *n, int *has_p, int64_t *prev) {
    if (n == NULL) return 1;
    if (!t_check(n->left, has_p, prev)) return 0;
    if (*has_p && n->key <= *prev) return 0;
    *has_p = 1;
    *prev = n->key;
    return t_check(n->right, has_p, prev);
}

static Pair mk_pair(int32_t a, int32_t b) {
    Pair p;
    p.a = a;
    p.b = b;
    return p;
}

static int64_t sum_pairs(int32_t n) {
    int64_t acc = 0;
    for (int32_t i = 0; i < n; i++) {
        Pair arr[2];
        arr[0] = mk_pair(i, i + 1);
        arr[1] = mk_pair(i * 2, i - 1);
        acc += (int64_t)(arr[0].a + arr[0].b + arr[1].a + arr[1].b);
    }
    return acc;
}

int main(void) {
    for (int i = 0; i < 8192; i++) g_m[i] = (uint8_t)(i % 3 == 0 ? 0x41u : 0x42u);
    /* Page-boundary spanning identical run + mismatch */
    for (int i = 4080; i < 4120; i++) {
        g_m[i] = 0x5Au;
        g_m[i + 100] = 0x5Au;
    }
    g_m[4113] = 0x77u;
    uint32_t m_short = match_len(g_m, g_m + 3, g_m + 5);
    uint32_t m_page = match_len(g_m + 4080, g_m + 4180, g_m + 4120);
    uint32_t m_ovl = match_len(g_m + 4080, g_m + 4081, g_m + 4112);

    TNode *n1 = (TNode *)malloc(sizeof(TNode));
    TNode *n2 = (TNode *)malloc(sizeof(TNode));
    TNode *n3 = (TNode *)malloc(sizeof(TNode));
    n1->key = 20; n1->left = n2; n1->right = n3;
    n2->key = 10; n2->left = NULL; n2->right = NULL;
    n3->key = 30; n3->left = NULL; n3->right = NULL;
    int hp = 0;
    int64_t pk = 0;
    size_t cnt = t_count(n1);
    int ok = t_check(n1, &hp, &pk);
    free(n2); free(n3); free(n1);

    /* Quarantine FIFO swap (> 64 alloc/free cycles) */
    void *ptrs[80];
    for (int i = 0; i < 80; i++) ptrs[i] = malloc(24u);
    for (int i = 0; i < 80; i++) free(ptrs[i]);
    void *re = malloc(24u);
    free(re);

    printf("m=%u,%u,%u c=%zu o=%d sp=%lld\\n", m_short, m_page, m_ovl, cnt, ok, (long long)sum_pairs(32));
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m9_test.c")
    assert "mmu_match_u8(" in zc_txt, "expected mmu_match_u8 in match_len"
    tc_blk = zc_txt[zc_txt.index("fn t_count("):zc_txt.index("fn t_check(")]
    assert "while " in tc_blk, f"expected accumulator loop in t_count:\n{tc_blk}"
    tk_blk = zc_txt[zc_txt.index("fn t_check("):zc_txt.index("fn mk_pair(")]
    assert "while " in tk_blk, f"expected tail-call loop in t_check:\n{tk_blk}"
    sp_blk = zc_txt[zc_txt.index("fn sum_pairs("):zc_txt.index("fn main(")]
    for_idx = sp_blk.index(": for ")
    assert "mmu_memset(" in sp_blk[:for_idx], f"expected hoisted mmu_memset before loop:\n{sp_blk}"
    assert "mmu_memset(" not in sp_blk[for_idx:], f"unexpected mmu_memset inside loop:\n{sp_blk}"
    _check_flat_parity("m9_match_u8_tail_rec_and_hoisted_memset", src)


def test_flat_m10_signed_accum_ptr_for_and_as_needed() -> None:
    from zclang.driver import link_libs_for_compiler
    if sys.platform.startswith("linux"):
        assert "-Wl,--as-needed" in link_libs_for_compiler("clang")
        assert "-Wl,--as-needed" in link_libs_for_compiler("gcc", target="x86_64-linux-gnu")
    assert "-Wl,--as-needed" not in link_libs_for_compiler("clang", target="aarch64-apple-darwin")

    src = """
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct SNode {
    int64_t val;
    struct SNode *left;
    struct SNode *right;
} SNode;

static uint8_t g_bytes[64];

static int64_t s_sum(const SNode *n) {
    if (n == NULL) return 0;
    int64_t ls = s_sum(n->left);
    int64_t rs = s_sum(n->right);
    return ls + n->val + rs;
}

static uint32_t walk_sum(const uint8_t *buf, size_t len) {
    uint32_t acc = 0u;
    const uint8_t *p = buf;
    const uint8_t *end = buf + len;
    while (p < end) {
        acc = (acc * 131u) + (uint32_t)(*p);
        p++;
    }
    return acc;
}

static uint32_t decode_stream(const uint8_t *src, size_t len) {
    const uint8_t *ip = src;
    const uint8_t *end = src + len;
    uint32_t acc = 0u;
    while (ip < end) {
        uint8_t tok = *ip++;
        if (tok == 255u) {
            uint8_t ex = 255u;
            while (ex == 255u) {
                if (ip >= end) return acc;
                ex = *ip++;
                acc += (uint32_t)ex;
            }
        } else {
            acc ^= (uint32_t)tok;
        }
    }
    return acc;
}

int main(void) {
    for (size_t i = 0; i < 64u; i++) g_bytes[i] = (uint8_t)((i * 37u + 13u) & 0xFFu);
    g_bytes[5] = 255u; g_bytes[6] = 255u; g_bytes[7] = 19u;
    SNode *a = (SNode *)malloc(sizeof(SNode));
    SNode *b = (SNode *)malloc(sizeof(SNode));
    SNode *c = (SNode *)malloc(sizeof(SNode));
    a->val = 100; a->left = b; a->right = c;
    b->val = -25; b->left = NULL; b->right = NULL;
    c->val = 42; c->left = NULL; c->right = NULL;
    int64_t sm = s_sum(a);
    free(b); free(c); free(a);
    printf("sm=%lld w=%u d=%u\\n", (long long)sm, walk_sum(g_bytes, 64u), decode_stream(g_bytes, 64u));
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m10_test.c")
    ss_blk = zc_txt[zc_txt.index("fn s_sum("):zc_txt.index("fn walk_sum(")]
    assert "while " in ss_blk and " + " in ss_blk, f"expected checked signed accumulator loop:\n{ss_blk}"
    ws_blk = zc_txt[zc_txt.index("fn walk_sum("):zc_txt.index("fn decode_stream(")]
    assert ": for " in ws_blk, f"expected counted for-loop promotion in walk_sum:\n{ws_blk}"
    ds_blk = zc_txt[zc_txt.index("fn decode_stream("):zc_txt.index("fn main(")]
    assert "while (ip < end)" in ds_blk or "while ip < end" in ds_blk, f"expected AARA while in decode_stream:\n{ds_blk}"
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        zf = d / "m10.zc"
        cf = d / "m10.c"
        zf.write_text(zc_txt, encoding="utf-8")
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)], check=True, cwd=str(ROOT))
        emitted_c = cf.read_text(encoding="utf-8")
        w_idx = next(i for i, ln in enumerate(emitted_c.splitlines()) if "zc_fn_walk_sum(" in ln and ln.endswith("{"))
        w_body = "\n".join(emitted_c.splitlines()[w_idx:w_idx + 35])
        assert "zc_mp_" in w_body, "expected zc_mp_ linear pointer hoist in promoted walk_sum"
    _check_flat_parity("m10_signed_accum_ptr_for_and_as_needed", src)

    # Signed overflow inside accumulated s_sum must still trap!
    ovf_src = """
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct SNode { int64_t val; struct SNode *left; struct SNode *right; } SNode;
static int64_t s_sum(const SNode *n) {
    if (n == NULL) return 0;
    int64_t ls = s_sum(n->left);
    int64_t rs = s_sum(n->right);
    return ls + n->val + rs;
}
int main(void) {
    SNode *a = (SNode *)malloc(sizeof(SNode));
    SNode *b = (SNode *)malloc(sizeof(SNode));
    a->val = 9223372036854775807LL; a->left = b; a->right = NULL;
    b->val = 10LL; b->left = NULL; b->right = NULL;
    printf("%lld\\n", (long long)s_sum(a));
    return 0;
}
"""
    _check_flat_trap("m10_signed_accum_ovf_trap", ovf_src)


def test_flat_m11_strided_hoist_dead_m_and_malloc_inline() -> None:
    src = """
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

static uint8_t g_buf[128];

static uint32_t sum8_roll(const uint8_t *buf, size_t len) {
    uint32_t s1 = 1u;
    uint32_t s2 = 0u;
    const uint8_t *p = buf;
    size_t rem = len;
    while (rem >= 8u) {
        s1 += (uint32_t)p[0]; s2 += s1;
        s1 += (uint32_t)p[1]; s2 += s1;
        s1 += (uint32_t)p[2]; s2 += s1;
        s1 += (uint32_t)p[3]; s2 += s1;
        s1 += (uint32_t)p[4]; s2 += s1;
        s1 += (uint32_t)p[5]; s2 += s1;
        s1 += (uint32_t)p[6]; s2 += s1;
        s1 += (uint32_t)p[7]; s2 += s1;
        p += 8;
        rem -= 8u;
    }
    while (rem > 0u) {
        s1 += (uint32_t)(*p);
        s2 += s1;
        p++;
        rem--;
    }
    return (s2 << 16) ^ s1;
}

static int64_t pure_rec6(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e, int64_t n) {
    if (n <= 0) return a + b + c + d + e;
    return pure_rec6(a + 1, b, c, d, e, n - 1);
}

typedef int64_t (*Cb)(int64_t x, void *ctx);
static int64_t cb_add(int64_t x, void *ctx) {
    (void)ctx;
    return x + 5;
}
static int64_t run_cb(Cb fn, int64_t x, void *ctx) {
    return fn(x, ctx);
}

static void *alloc_32(void) {
    return malloc(32u);
}

int main(void) {
    for (size_t i = 0u; i < 128u; i++) g_buf[i] = (uint8_t)((i * 29u + 7u) & 0xFFu);
    void *p = alloc_32();
    free(p);
    printf("s=%u r=%lld c=%lld\\n", sum8_roll(g_buf, 125u), (long long)pure_rec6(1, 2, 3, 4, 5, 6), (long long)run_cb(cb_add, 10, NULL));
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m11_test.c")
    assert "#[noinline]\nfn _zc_flat_q_evict(" in zc_txt
    assert "bsz != u32(asz)" in zc_txt
    s_blk = zc_txt[zc_txt.index("fn sum8_roll("):zc_txt.index("fn pure_rec6(")]
    assert "_swf_" in s_blk or ": for " in s_blk, f"expected strided countdown for-loop:\n{s_blk}"
    assert "fn pure_rec6(_zc_fuel: u64," in zc_txt or "fn pure_rec6(_aara_" in zc_txt, f"expected _m dropped from pure_rec6:\n{zc_txt[:3500]}"
    assert "fn cb_add(_m: &_ZcFlatMem" in zc_txt, "address-taken callback must keep _m"
    assert "fn alloc_32(_m: &_ZcFlatMem" in zc_txt, "allocating helper must keep _m"
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        zf = d / "m11.zc"
        cf = d / "m11.c"
        zf.write_text(zc_txt, encoding="utf-8")
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)], check=True, cwd=str(ROOT))
        emitted_c = cf.read_text(encoding="utf-8")
        w_idx = next(i for i, ln in enumerate(emitted_c.splitlines()) if "zc_fn_sum8_roll(" in ln and ln.endswith("{"))
        w_body = "\n".join(emitted_c.splitlines()[w_idx:w_idx + 45])
        assert "zc_mp_" in w_body and "7u" in w_body, f"expected hoisted zc_mp_ with +7u disp:\n{w_body}"
    _check_flat_parity("m11_strided_hoist_dead_m_and_malloc_inline", src)

    # 32-byte (asz=48) WAF trap must still fire when _zc_flat_q_evict is #[noinline]
    waf_src = """
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
int main(void) {
    uint8_t *ptrs[70];
    for (int i = 0; i < 65; i++) ptrs[i] = (uint8_t *)malloc(32u);
    for (int i = 0; i < 65; i++) free(ptrs[i]);
    ptrs[0][15] = 0x5Au;
    uint8_t *q = (uint8_t *)malloc(32u);
    printf("%p\\n", (void *)q);
    return 0;
}
"""
    _check_flat_trap("m11_malloc_inline_48b_waf_trap", waf_src)


def test_flat_m12_gf2_slice4_rec_peel_and_callfree_memcpy() -> None:
    # Build Castagnoli (CRC32C, poly 0x82F63B78) GF(2)-linear table + a non-linear table
    def _crc32c_tab():
        out = []
        for i in range(256):
            c = i
            for _ in range(8):
                c = (c >> 1) ^ 0x82F63B78 if (c & 1) else (c >> 1)
            out.append(c & 0xFFFFFFFF)
        return out

    lin_vals = ", ".join(f"0x{v:08X}u" for v in _crc32c_tab())
    nonlin_vals = ", ".join(f"{(i * i + 1) & 0xFFFFFFFF}u" for i in range(256))
    src = f"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

static const uint32_t CRC32C_TAB[256] = {{ {lin_vals} }};
static const uint32_t NONLIN_TAB[256] = {{ {nonlin_vals} }};
static uint8_t g_data[256];

static uint32_t crc32c_run(const uint8_t *buf, size_t len) {{
    uint32_t c = 0xFFFFFFFFu;
    const uint8_t *p = buf;
    const uint8_t *end = buf + len;
    while (p < end) {{
        uint32_t idx = (c ^ (uint32_t)(*p)) & 0xFFu;
        c = (c >> 8) ^ CRC32C_TAB[idx];
        p++;
    }}
    return c ^ 0xFFFFFFFFu;
}}

static uint32_t nonlin_run(const uint8_t *buf, size_t len) {{
    uint32_t c = 0x12345678u;
    const uint8_t *p = buf;
    const uint8_t *end = buf + len;
    while (p < end) {{
        c = (c >> 8) ^ NONLIN_TAB[(c ^ (uint32_t)(*p)) & 0xFFu];
        p++;
    }}
    return c;
}}

static int64_t tree_eval(int64_t n) {{
    if (n <= 1) return n;
    int64_t a = tree_eval(n - 1);
    int64_t b = tree_eval(n - 2);
    return a + b + 1;
}}

int main(void) {{
    for (size_t i = 0u; i < 256u; i++) g_data[i] = (uint8_t)((i * 73u + 19u) & 0xFFu);
    uint32_t acc = 0u;
    for (size_t n = 0u; n <= 128u; n += 13u) {{
        acc ^= crc32c_run(g_data, n);
        acc ^= nonlin_run(g_data, n);
    }}
    uint8_t buf[256];
    memcpy(buf, g_data, 128u);
    memcpy(buf + 128u, g_data, 127u);
    memmove(buf + 7u, buf + 3u, 65u);
    memmove(buf + 11u, buf + 19u, 65u);
    printf("acc=%u tr=%lld c=%u\\n", acc, (long long)tree_eval(10), crc32c_run(buf, 255u));
    return 0;
}}
"""
    zc_txt = lift_c_flat_source(src, filename="m12_test.c")
    assert "_ro_CRC32C_TAB_s1" in zc_txt and "_ro_CRC32C_TAB_s3" in zc_txt, "expected Castagnoli GF(2) slice4 tables"
    assert "_ro_NONLIN_TAB_s1" not in zc_txt, "non-linear table must NOT be sliced"
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        zf = d / "m12.zc"
        cf = d / "m12.c"
        zf.write_text(zc_txt, encoding="utf-8")
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)], check=True, cwd=str(ROOT))
        emitted_c = cf.read_text(encoding="utf-8")
        assert "zc_fn_tree_eval__step(" in emitted_c, "expected 1-level recursion peel __step"
    _check_flat_parity("m12_gf2_slice4_rec_peel_and_callfree_memcpy", src)


def test_flat_m14_bytecopy_memcmp_and_three_way_cmov() -> None:
    src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

typedef struct N {
    int64_t key;
    int64_t val;
    struct N *left;
    struct N *right;
} N;

static uint8_t g_a[512];
static uint8_t g_b[512];

static void my_bcopy(uint8_t *dst, const uint8_t *src, size_t n) {
    while (n > 0u) {
        *dst++ = *src++;
        n--;
    }
}

static int beq(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0u; i < n; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static int64_t bst_lookup(const N *root, int64_t k) {
    const N *cur = root;
    while (cur != NULL) {
        if (k < cur->key) {
            cur = cur->left;
        } else if (k > cur->key) {
            cur = cur->right;
        } else {
            return cur->val;
        }
    }
    return -1;
}

static int cmp_double_nan(double a, double b) {
    int r = 0;
    if (a < b) {
        r = -1;
    } else if (a > b) {
        r = 1;
    } else {
        r = 9;
    }
    return r;
}

int main(void) {
    for (size_t i = 0u; i < 512u; i++) {
        g_a[i] = (uint8_t)((i * 31u + 7u) & 0xFFu);
        g_b[i] = 0u;
    }
    /* Disjoint n=7, 25, 200 */
    my_bcopy(g_b + 0, g_a + 0, 7u);
    my_bcopy(g_b + 10, g_a + 10, 25u);
    my_bcopy(g_b + 40, g_a + 40, 200u);
    /* Forward overlap dist=1 (RLE), 3, 4, 64 */
    g_b[300] = 0xABu;
    my_bcopy(g_b + 301, g_b + 300, 15u);
    g_b[320] = 1u; g_b[321] = 2u; g_b[322] = 3u;
    my_bcopy(g_b + 323, g_b + 320, 19u);
    g_b[350] = 9u; g_b[351] = 8u; g_b[352] = 7u; g_b[353] = 6u;
    my_bcopy(g_b + 354, g_b + 350, 20u);
    for (size_t i = 0u; i < 64u; i++) g_b[380u + i] = (uint8_t)(i + 3u);
    my_bcopy(g_b + 444, g_b + 380, 68u);
    /* Backward overlap dst < src */
    my_bcopy(g_b + 40, g_b + 50, 80u);

    uint32_t sum = 0u;
    for (size_t i = 0u; i < 512u; i++) sum = sum * 131u + g_b[i];
    int e1 = beq(g_a + 10, g_b + 10, 25u);
    int e2 = beq(g_a + 0, g_b + 0, 20u);

    N n1 = { 10, 100, NULL, NULL };
    N n3 = { 30, 300, NULL, NULL };
    N n2 = { 20, 200, &n1, &n3 };
    int64_t l1 = bst_lookup(&n2, 10);
    int64_t l2 = bst_lookup(&n2, 30);
    int64_t l3 = bst_lookup(&n2, 20);
    int64_t l4 = bst_lookup(&n2, 25);

    double zero = 0.0;
    double nanv = zero / zero;
    int dn1 = cmp_double_nan(nanv, 1.0);
    int dn2 = cmp_double_nan(1.0, 2.0);
    int dn3 = cmp_double_nan(3.0, 2.0);
    int dn4 = cmp_double_nan(2.0, 2.0);
    printf("sum=%u eq=%d,%d bst=%lld,%lld,%lld,%lld dn=%d,%d,%d,%d\n",
           sum, e1, e2, (long long)l1, (long long)l2, (long long)l3, (long long)l4, dn1, dn2, dn3, dn4);
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m14_test.c")
    assert "mmu_bytecopy(" in zc_txt, "expected mmu_bytecopy lowering"
    assert "mmu_memcmp(" in zc_txt, "expected mmu_memcmp lowering for byte-eq for loop"
    bst_fn = zc_txt.split("fn bst_lookup(", 1)[1].split("\nfn ", 1)[0]
    assert " ? " in bst_fn, "expected branchless ternary select in bst_lookup"
    nan_fn = zc_txt.split("fn cmp_double_nan(", 1)[1].split("\nfn ", 1)[0]
    assert " ? " not in nan_fn, "double NaN 3-way comparison must NOT be rewritten to branchless select"
    _check_flat_parity("m14_bytecopy_memcmp_and_three_way_cmov", src)


def test_flat_m15_guarded_three_way_and_rec_entry_peel() -> None:
    src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct N {
    int64_t key;
    int64_t val;
    struct N *left;
    struct N *right;
} N;

static N *ins(N *root, int64_t k, int64_t v) {
    if (root == NULL) {
        N *n = (N *)malloc(sizeof(N));
        if (n == NULL) return NULL;
        n->key = k; n->val = v; n->left = NULL; n->right = NULL;
        return n;
    }
    N *cur = root;
    while (1) {
        if (k < cur->key) {
            if (cur->left == NULL) {
                N *n = (N *)malloc(sizeof(N));
                if (n == NULL) return root;
                n->key = k; n->val = v; n->left = NULL; n->right = NULL;
                cur->left = n;
                return root;
            }
            cur = cur->left;
        } else if (k > cur->key) {
            if (cur->right == NULL) {
                N *n = (N *)malloc(sizeof(N));
                if (n == NULL) return root;
                n->key = k; n->val = v; n->left = NULL; n->right = NULL;
                cur->right = n;
                return root;
            }
            cur = cur->right;
        } else {
            cur->val = v;
            return root;
        }
    }
}

static int64_t tree_sum(const N *r) {
    if (r == NULL) return 0;
    return tree_sum(r->left) + r->val + tree_sum(r->right);
}

static int64_t rec_fib_pair(int32_t d, int64_t x) {
    if (d <= 0) return x;
    return rec_fib_pair(d - 1, x + 1) + rec_fib_pair(d - 1, x + 2);
}

static void free_tree(N *r) {
    if (r == NULL) return;
    free_tree(r->left);
    free_tree(r->right);
    free(r);
}

int main(void) {
    N *root = NULL;
    static const int64_t ks[10] = { 50, 20, 80, 10, 30, 70, 90, 25, 30, 75 };
    for (int i = 0; i < 10; i++) {
        root = ins(root, ks[i], ks[i] * 3 + i);
    }
    int64_t s = tree_sum(root);
    int64_t rf = rec_fib_pair(4, 1);
    free_tree(root);
    printf("s=%lld rf=%lld\n", (long long)s, (long long)rf);
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m15_test.c")
    ins_fn = zc_txt.split("fn ins(", 1)[1].split("\nfn ", 1)[0]
    assert " ? " in ins_fn, "expected guarded 3-way branchless ternary in ins()"
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        zf = d / "m15.zc"
        cf = d / "m15.c"
        zf.write_text(zc_txt, encoding="utf-8")
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)], check=True, cwd=str(ROOT))
        emitted_c = cf.read_text(encoding="utf-8")
        assert "zc_fn_rec_fib_pair__step(" in emitted_c, (
            "expected 2-fn recursive peel (__step)"
        )
    _check_flat_parity("m15_guarded_three_way_and_rec_entry_peel", src)


def test_flat_m17_mmu_b_param_threading() -> None:
    src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

typedef struct {
    int64_t divisor;
    int64_t rem;
} ModCtx;

static int64_t g_vals[64];

static int pred_mod(int64_t x, const ModCtx *m) {
    int64_t r = x % m->divisor;
    if (r < 0) r += m->divisor;
    return r == m->rem ? 1 : 0;
}

static size_t count_mod(const int64_t *arr, size_t n, const ModCtx *m) {
    size_t c = 0u;
    for (size_t i = 0u; i < n; i++) {
        if (pred_mod(arr[i], m)) c++;
    }
    return c;
}

int main(void) {
    for (size_t i = 0u; i < 64u; i++) {
        g_vals[i] = (int64_t)(i * 13u) - 200;
    }
    ModCtx mc;
    mc.divisor = 7;
    mc.rem = 3;
    printf("cnt=%zu\n", count_mod(g_vals, 64u, &mc));
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m17_test.c")
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        zf = d / "m17.zc"
        cf = d / "m17.c"
        zf.write_text(zc_txt, encoding="utf-8")
        subprocess.run([sys.executable, "-B", str(ROOT / "bin" / "zc"), "--emit-c", str(cf), str(zf)], check=True, cwd=str(ROOT))
        emitted_c = cf.read_text(encoding="utf-8")
        assert "zc_fn_pred_mod(uint8_t * ZC_RESTRICT zc_mmu_b," in emitted_c, "expected ZC_RESTRICT zc_mmu_b param on pred_mod"
        assert "zc_fn_count_mod(uint8_t * ZC_RESTRICT zc_mmu_b," in emitted_c, "expected ZC_RESTRICT zc_mmu_b param on count_mod"
    _check_flat_parity("m17_mmu_b_param_threading", src)


def test_flat_m19_bounded_partial_eval_struct_array() -> None:
    src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

typedef enum { T_LIT = 0, T_ADD = 1, T_NEG = 2 } OpTag;
typedef struct {
    OpTag tag;
    union {
        int64_t imm;
        struct { int32_t l; int32_t r; } bin;
        int32_t ch;
    } u;
} Node;
typedef struct { int32_t calls; int32_t cleanups; int32_t visits; } Stats;

static Node mk_lit(int64_t v) { Node n; n.tag = T_LIT; n.u.imm = v; return n; }
static Node mk_add(int32_t l, int32_t r) { Node n; n.tag = T_ADD; n.u.bin.l = l; n.u.bin.r = r; return n; }
static Node mk_neg(int32_t c) { Node n; n.tag = T_NEG; n.u.ch = c; return n; }

static int32_t eval_rec(const Node *arr, int32_t cnt, int32_t idx, int32_t depth, int64_t *out, int32_t *vis) {
    if (idx < 0 || idx >= cnt) return -1;
    if (depth > 32) return -2;
    (*vis)++;
    const Node *nd = &arr[idx];
    switch (nd->tag) {
        case T_LIT:
            *out = nd->u.imm;
            return 0;
        case T_ADD: {
            int64_t lv = 0, rv = 0;
            int32_t rc = eval_rec(arr, cnt, nd->u.bin.l, depth + 1, &lv, vis);
            if (rc != 0) return rc;
            rc = eval_rec(arr, cnt, nd->u.bin.r, depth + 1, &rv, vis);
            if (rc != 0) return rc;
            *out = lv + rv;
            return 0;
        }
        case T_NEG: {
            int64_t cv = 0;
            int32_t rc = eval_rec(arr, cnt, nd->u.ch, depth + 1, &cv, vis);
            if (rc != 0) return rc;
            *out = -cv;
            return 0;
        }
        default:
            return -3;
    }
}

static int32_t eval_pool(const Node *arr, int32_t cnt, int32_t root, int64_t *out, Stats *st) {
    int32_t rc = 0;
    int32_t vis = 0;
    int64_t res = 0;
    st->calls++;
    if (arr == NULL || out == NULL || cnt <= 0) { rc = -4; goto done; }
    if (root < 0 || root >= cnt) { rc = -1; goto done; }
    rc = eval_rec(arr, cnt, root, 0, &res, &vis);
    if (rc != 0) goto done;
    *out = res;
done:
    if (rc != 0 && out != NULL) *out = 0;
    st->visits += vis;
    st->cleanups++;
    return rc;
}

int main(void) {
    Stats st;
    st.calls = 0; st.cleanups = 0; st.visits = 0;
    int64_t acc = 0;
    for (int32_t i = 0; i < 16; i++) {
        int64_t a = (int64_t)i * 3 - 7;
        int64_t b = (int64_t)i + 5;
        Node p[5];
        p[0] = mk_lit(a);
        p[1] = mk_lit(b);
        p[2] = mk_add(0, 1);
        p[3] = mk_neg(1);
        p[4] = mk_add(2, 3);
        int64_t v = 0;
        int32_t rc = eval_pool(p, 5, 4, &v, &st);
        if (rc != 0) return 1;
        acc += v;
    }
    Node bad_cyc[2];
    bad_cyc[0] = mk_neg(1);
    bad_cyc[1] = mk_neg(0);
    int64_t ev = 77;
    int32_t rc_cyc = eval_pool(bad_cyc, 2, 0, &ev, &st);

    Node bad_oob[2];
    bad_oob[0] = mk_lit(1);
    bad_oob[1] = mk_add(0, 99);
    int64_t ov = 88;
    int32_t rc_oob = eval_pool(bad_oob, 2, 1, &ov, &st);

    Node bad_tag[1];
    bad_tag[0].tag = (OpTag)42;
    bad_tag[0].u.imm = 0;
    int64_t tv = 99;
    int32_t rc_tag = eval_pool(bad_tag, 1, 0, &tv, &st);

    printf("acc=%lld cyc=%d/%lld oob=%d/%lld tag=%d/%lld st=%d/%d/%d\n",
           (long long)acc, rc_cyc, (long long)ev, rc_oob, (long long)ov,
           rc_tag, (long long)tv, st.calls, st.cleanups, st.visits);
    return 0;
}
"""
    zc_txt = lift_c_flat_source(src, filename="m19_test.c")
    main_pos = zc_txt.index("fn main()")
    main_body = zc_txt[main_pos:]
    # Inside hot loop (before bad_cyc), eval_pool must be partially evaluated away;
    # bad_cyc must still keep the runtime fallback call to eval_pool.
    cyc_pos = main_body.index("bad_cyc")
    loop_part = main_body[:cyc_pos]
    fallback_part = main_body[cyc_pos:]
    assert "eval_pool(" not in loop_part, "expected hot loop eval_pool to be partially evaluated"
    assert "eval_pool(" in fallback_part, "expected cyclic fallback eval_pool to remain runtime call"
    _check_flat_parity("m19_bounded_partial_eval", src)


def test_flat_m20_cjson_sscanf_float_and_size() -> None:
    src = r"""
#include <stdint.h>
#include <stdio.h>

int main(void) {
    double dv = -1.0;
    float fv = -1.0f;
    char word[32];
    word[0] = '\0';
    int r1 = sscanf("  0.1", "%lg", &dv);
    int r2 = sscanf("  2.5e-2", "%f", &fv);
    int r3 = sscanf("  hello world", "%31s", word);
    double bad = 42.0;
    int r4 = sscanf("xyz", "%lg", &bad);
    printf("r1=%d %.17g r2=%d %.6g r3=%d %s r4=%d %.1f\n", r1, dv, r2, (double)fv, r3, word, r4, bad);
    return 0;
}
"""
    _check_flat_parity("m20_sscanf_float_and_str", src)

    # Full 3,512-line upstream cJSON.c + main.c parity, fmt, strict-syntax, and 0-heap wrap gate
    cjson_dir = ROOT / "tests" / "fixtures" / "cjson"
    with tempfile.TemporaryDirectory(prefix="zc_flat_m20_cjson_") as tmp:
        td = pathlib.Path(tmp)
        tu = td / "cjson_all.c"
        tu.write_text('#include "cJSON.c"\n#include "main.c"\n', encoding="utf-8")
        zf = td / "cjson.zc"
        ec = td / "cjson.zc.c"
        cb = td / "cjson_c"
        zb = td / "cjson_z"
        wb = td / "cjson_w"
        wrap_c = td / "wrap_alloc.c"
        wrap_c.write_text(
            "#include <stddef.h>\n#include <stdlib.h>\n"
            "void *__wrap_malloc(size_t n){(void)n;abort();}\n"
            "void *__wrap_calloc(size_t n,size_t s){(void)n;(void)s;abort();}\n"
            "void *__wrap_realloc(void *p,size_t n){(void)p;(void)n;abort();}\n"
            "void __wrap_free(void *p){if(p)abort();}\n",
            encoding="utf-8",
        )
        zc_bin = [sys.executable, "-B", str(ROOT / "bin" / "zc")]
        subprocess.run(zc_bin + ["lift", "--flat", "--preprocess", "-I", str(cjson_dir), str(tu), "-o", str(zf)], check=True, cwd=str(ROOT), stdout=subprocess.DEVNULL)
        zc_txt = zf.read_text(encoding="utf-8")
        assert "raw {" not in zc_txt and "raw{" not in zc_txt, "unexpected raw{} in cJSON.c"
        assert 'extern "C"' not in zc_txt, 'unexpected extern "C" in cJSON.c'
        subprocess.run(zc_bin + ["fmt", "--check", str(zf)], check=True, cwd=str(ROOT))
        subprocess.run(zc_bin + ["--strict-syntax", "--cc", "gcc", "--emit-c", str(ec), str(zf), "-o", str(zb)], check=True, cwd=str(ROOT), stdout=subprocess.DEVNULL)
        subprocess.run(["gcc", "-std=c11", "-O2", "-I", str(cjson_dir), str(tu), "-lm", "-o", str(cb)], check=True)
        oc = subprocess.run([str(cb)], check=True, capture_output=True)
        oz = subprocess.run([str(zb)], check=True, capture_output=True)
        assert oc.stdout == oz.stdout, f"cJSON stdout mismatch:\nC={oc.stdout!r}\nZ={oz.stdout!r}"
        if sys.platform.startswith("linux"):
            subprocess.run(
                ["gcc", "-std=c11", "-O2", "-DNDEBUG", "-ffunction-sections", "-fdata-sections",
                 "-Wl,--gc-sections", "-Wl,--wrap=malloc", "-Wl,--wrap=calloc", "-Wl,--wrap=realloc", "-Wl,--wrap=free",
                 "-I", str(ROOT / "csrc"), str(ec), str(ROOT / "csrc" / "zclang_std_shim.c"), str(wrap_c), "-o", str(wb)],
                check=True,
            )
            ow = subprocess.run([str(wb)], check=True, capture_output=True)
            assert oz.stdout == ow.stdout, f"cJSON wrap stdout mismatch:\nZ={oz.stdout!r}\nW={ow.stdout!r}"
        elif shutil.which("nm"):
            nm_out = subprocess.check_output(["nm", "-u", str(zb)], text=True)
            syms = {ln.strip().split()[-1].lstrip("_").split("@", 1)[0] for ln in nm_out.splitlines() if ln.strip()}
            heap_imports = sorted(syms & {"malloc", "calloc", "realloc", "free"})
            assert not heap_imports, f"unexpected libc heap imports in {zb}: {heap_imports}"


def test_flat_m21_fast_overlap_strtod_and_leading_exit() -> None:
    # 1. Overlapping forward byte-copy across periods & lengths
    ov_src = r"""
#include <stdint.h>
#include <stdio.h>

static void ov_copy(uint8_t *dst, const uint8_t *src, uint32_t n) {
    while (n > 0u) {
        *dst++ = *src++;
        n--;
    }
}

int main(void) {
    const uint32_t periods[8] = {1u, 2u, 3u, 4u, 7u, 15u, 16u, 17u};
    const uint32_t lens[8] = {1u, 7u, 16u, 31u, 32u, 33u, 64u, 137u};
    uint8_t buf[256];
    uint64_t h = 14695981039346656037ULL;
    for (int pi = 0; pi < 8; pi++) {
        uint32_t p = periods[pi];
        for (int li = 0; li < 8; li++) {
            uint32_t n = lens[li];
            for (uint32_t k = 0u; k < 256u; k++) buf[k] = (uint8_t)(k * 37u + (uint32_t)pi * 13u + 5u);
            ov_copy(buf + p, buf, n);
            for (uint32_t k = 0u; k < p + n + 4u; k++) {
                h ^= (uint64_t)buf[k];
                h *= 1099511628211ULL;
            }
        }
    }
    printf("ov=%016llx\n", (unsigned long long)h);
    return 0;
}
"""
    _check_flat_parity("m21_fast_overlap_bytecopy", ov_src)

    # 2. Leading-exit monotonic while loop (must eliminate 16777216u32 fuel loop)
    le_src = r"""
#include <stdint.h>
#include <stdio.h>

static int decode_ext(const uint8_t *buf, uint32_t len, uint32_t *out) {
    const uint8_t *ip = buf;
    const uint8_t *end = buf + len;
    uint32_t acc = 0u;
    uint8_t extra = 255u;
    while (extra == 255u) {
        if (ip >= end) {
            goto err;
        }
        extra = *ip++;
        acc += (uint32_t)extra;
    }
    *out = acc;
    return 0;
err:
    *out = 9999u;
    return -1;
}

int main(void) {
    uint8_t ok1[4] = {255u, 255u, 17u, 99u};
    uint8_t ok2[1] = {42u};
    uint8_t bad[2] = {255u, 255u};
    uint32_t o1 = 0u, o2 = 0u, o3 = 0u;
    int r1 = decode_ext(ok1, 4u, &o1);
    int r2 = decode_ext(ok2, 1u, &o2);
    int r3 = decode_ext(bad, 2u, &o3);
    printf("r1=%d:%u r2=%d:%u r3=%d:%u\n", r1, o1, r2, o2, r3, o3);
    return 0;
}
"""
    le_zc = lift_c_flat_source(le_src, filename="m21_le.c")
    assert "16777216u32" not in le_zc, "expected leading-exit AARA proof to eliminate 16777216u32 fuel loop"
    _check_flat_parity("m21_leading_exit_aara", le_src)

    # 3. Exact IEEE-754 strtod (Clinger fast-path + normalized BigUInt + fmt_f64 bitlen skip)
    fp_src = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(void) {
    const char *cases[] = {
        "0.1", "-0.0", "3.141592653589793", "1e22", "1e-22",
        "9007199254740991", "1e23", "1e-23", "9007199254740993",
        "5e-324", "2.2250738585072014e-308", "2.225073858507201e-308",
        "1e-300", "1e300", "1.7976931348623157e308", "-1e-300"
    };
    char buf[128];
    for (int i = 0; i < 16; i++) {
        char *ep = NULL;
        double v = strtod(cases[i], &ep);
        snprintf(buf, sizeof(buf), "%1.15g|%1.17g|%.6e|%.6f", v, v, v, v);
        printf("%d:%s\n", i, buf);
    }
    return 0;
}
"""
    _check_flat_parity("m21_exact_strtod_fmt", fp_src)


def test_flat_m22_c11_lang_va_setjmp_computed_goto() -> None:
    # 1. Pointer param `L1`, `&fn`, `CStrLit` indexing/addr-of
    misc_src = r"""
#include <stdint.h>
#include <stdio.h>

struct Box { int v; };

static int add_boxes(struct Box *L, struct Box *L1) {
    return L->v + L1->v;
}

static int apply_fn(int (*fn)(struct Box *, struct Box *), struct Box *a, struct Box *b) {
    return fn(a, b);
}

int main(void) {
    struct Box x = {17};
    struct Box y = {25};
    const char *p = &"hello"[1];
    int (*fp)(struct Box *, struct Box *) = &add_boxes;
    printf("sum=%d ch=%c:%c\n", apply_fn(fp, &x, &y), "abc"[2], *p);
    return 0;
}
"""
    _check_flat_parity("m22_l1_fnaddr_strlit", misc_src)

    # 2. Computed goto table inside for(;;) with sibling blocks reusing same local name with different types
    cg_src = r"""
#include <stdint.h>
#include <stdio.h>

static int vm_run(const uint8_t *code, int len) {
    static const void *const disptab[4] = { &&L0, &&L1, &&L2, &&L3 };
    int pc = 0;
    int acc = 0;
    for (;;) {
        if (pc >= len) return acc;
        uint8_t op = code[pc++];
        {
            L0: {
                int tmp = 10;
                acc += tmp;
                if (pc >= len) return acc;
                op = code[pc++];
                goto *disptab[op & 3u];
            }
            L1: {
                const char *tmp = "XY";
                acc += (int)tmp[pc & 1];
                if (pc >= len) return acc;
                op = code[pc++];
                goto *disptab[op & 3u];
            }
            L2: {
                acc *= 2;
                if (pc >= len) return acc;
                op = code[pc++];
                goto *disptab[op & 3u];
            }
            L3: {
                return acc + 7;
            }
        }
    }
}

int main(void) {
    uint8_t prog[5] = {0u, 1u, 2u, 0u, 3u};
    printf("vm=%d\n", vm_run(prog, 5));
    return 0;
}
"""
    _check_flat_parity("m22_computed_goto_for_inf", cg_src)

    # 3. Pure-ZC variadic va_list passed to helper + va_copy
    va_src = r"""
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>

static void consume_va(va_list ap, int kind) {
    va_list cp;
    va_copy(cp, ap);
    if (kind == 1) {
        int a = va_arg(cp, int);
        long long b = va_arg(cp, long long);
        double c = va_arg(cp, double);
        const char *s = va_arg(cp, const char *);
        void *p = va_arg(cp, void *);
        printf("va=%d:%lld:%.2f:%s:%d\n", a, b, c, s, p == NULL ? 0 : 1);
    }
    va_end(cp);
}

static void dispatch_va(int kind, ...) {
    va_list ap;
    va_start(ap, kind);
    consume_va(ap, kind);
    va_end(ap);
}

int main(void) {
    int x = 1;
    dispatch_va(1, -42, 1234567890123LL, 3.25, "lua54", (void *)&x);
    return 0;
}
"""
    _check_flat_parity("m22_varargs_va_list", va_src)

    # 4. Nested setjmp/longjmp across 3 frames with stack restore
    sj_src = r"""
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>

struct Env {
    jmp_buf b;
    int tag;
};

static int leaf_throw(struct Env *e, int code) {
    longjmp(e->b, code);
    return 999;
}

static int mid_call(struct Env *e, int depth, int code) {
    uint8_t pad[32];
    pad[0] = (uint8_t)depth;
    if (depth == 0) {
        return leaf_throw(e, code) + (int)pad[0];
    }
    return mid_call(e, depth - 1, code) + 1;
}

int main(void) {
    struct Env outer;
    outer.tag = 1;
    int out_r = 0;
    if (setjmp(outer.b) == 0) {
        struct Env inner;
        inner.tag = 2;
        if (setjmp(inner.b) == 0) {
            out_r = mid_call(&inner, 2, 11);
        } else {
            printf("inner_caught\n");
            mid_call(&outer, 2, 22);
        }
    } else {
        out_r = 77;
        printf("outer_caught\n");
    }
    printf("out=%d\n", out_r);
    return 0;
}
"""
    _check_flat_parity("m22_nested_setjmp_longjmp", sj_src)


def test_flat_m23_stdlib_stdio_ctype_errno_rtfmt() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_flat_m23_") as tmp:
        data_file = pathlib.Path(tmp) / "sample.txt"
        data_file.write_text("AB\ncdef\n1234", encoding="utf-8")
        dp = str(data_file).replace("\\", "\\\\")
        src = f"""
#include <ctype.h>
#include <errno.h>
#include <locale.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

static int rt_fmt_call(char *buf, size_t cap, const char *fmt, int d, unsigned x, double f, const char *s) {{
    return snprintf(buf, cap, fmt, d, x, f, s);
}}

int main(void) {{
    errno = 0;
    errno = 22;
    int e = errno;
    const struct lconv *lc = localeconv();
    int ct = (isalpha('A') ? 1 : 0) | (isdigit('7') ? 2 : 0) | (isspace(' ') ? 4 : 0) |
             (isxdigit('f') ? 8 : 0) | (ispunct('!') ? 16 : 0) | (isalpha('0') ? 32 : 0);

    const char *hay = "hello_1234_world";
    const char *mc = (const char *)memchr(hay, '_', 10u);
    size_t sp = strspn("1234abc", "0123456789");
    size_t csp = strcspn("abc_def", "_:");
    const char *pb = strpbrk("abcdef", "xez");
    const char *ss = strstr(hay, "1234");
    int sc = strcoll("abc", "abd") < 0 ? -1 : 1;

    int fe = 0;
    double fm = frexp(12.0, &fe);
    double tv = tan(0.5);
    double l2 = log2(32.0);
    double a2 = atan2(1.0, -1.0);
    double dt = difftime((time_t)105, (time_t)100);

    char fmt_buf[128];
    const char *dyn_fmt = "%d|%04x|%.4f|%s";
    int n_fmt = rt_fmt_call(fmt_buf, sizeof(fmt_buf), dyn_fmt, -42, 0x2au, 3.14159, "ok");
    char a_buf[64];
    const char *afmt = "%a";
    snprintf(a_buf, sizeof(a_buf), afmt, 1.5);

    fprintf(stdout, "e=%d dp=%s ct=%d mc=%c sp=%zu csp=%zu pb=%c ss=%.4s sc=%d\\n",
            e, lc->decimal_point, ct, mc ? *mc : '?', sp, csp, pb ? *pb : '?', ss ? ss : "?", sc);
    fprintf(stdout, "m=%.4f:%d:%.4f:%.2f:%.4f:%.1f\\n", fm, fe, tv, l2, a2, dt);
    const char *msg = "fw_ok\\n";
    fwrite(msg, 1u, 6u, stdout);
    printf("rt=%d:%s:%s\\n", n_fmt, fmt_buf, a_buf);

    FILE *fp = fopen("{dp}", "rb");
    if (!fp) {{
        printf("fopen_fail\\n");
        return 1;
    }}
    int c1 = getc(fp);
    ungetc('Z', fp);
    int c2 = getc(fp);
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 3, SEEK_SET);
    char rbuf[16];
    size_t nr = fread(rbuf, 1u, 4u, fp);
    rbuf[nr] = '\\0';
    fclose(fp);
    printf("io=%c:%c:%ld:%zu:%s\\n", (char)c1, (char)c2, sz, nr, rbuf);
    return 0;
}}
"""
        _check_flat_parity("m23_stdlib_stdio_ctype_errno_rtfmt", src, preprocess=True, link_m=True)


def test_flat_m24_scc_void_return_and_variadic() -> None:
    src = r"""
#include <stdarg.h>
#include <stdio.h>

typedef void (*VoidHook)(int n);

static int g_acc = 0;

static void step_void(int n);
static int step_val(int n);
static int step_va(int n, ...);

static void hook_leaf(int n) {
    if (n <= 0) {
        return;
    }
    g_acc += n;
    step_void(n - 1);
}

static int step_va(int n, ...) {
    va_list ap;
    va_start(ap, n);
    int bonus = va_arg(ap, int);
    va_end(ap);
    g_acc += bonus;
    if (n <= 0) {
        return g_acc;
    }
    return step_val(n - 1) + bonus;
}

static void step_void(int n) {
    if (n <= 0) {
        return;
    }
    VoidHook h = (n % 2 == 0) ? hook_leaf : step_void;
    if (n == 2) {
        (void)step_va(n - 1, 7);
        return;
    }
    h(n - 1);
}

static int step_val(int n) {
    if (n <= 0) {
        return 1;
    }
    step_void(n - 1);
    return step_va(0, 3) + n;
}

int main(void) {
    int r = step_val(4);
    printf("r=%d acc=%d\n", r, g_acc);
    return 0;
}
"""
    _check_flat_parity("m24_scc_void_return_and_variadic", src)


def test_flat_m25_local_shadowing_and_sizeof_var_array() -> None:
    src = r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { VAL_TAG = 99 };

struct Box {
    int x;
};

static int cond(struct Box *b) {
    return b->x + 1;
}

static int block(int k) {
    return k * 3;
}

static int VAL_TAG_helper(void) {
    int VAL_TAG = 7;
    return VAL_TAG * 2;
}

int main(void) {
    struct Box b = { 10 };
    int cond = 1;
    struct Box *block = &b;
    int r1 = (cond != 0) ? block->x : 0;
    int r2 = VAL_TAG_helper();

    uint64_t c = 0x0102030405060708ULL;
    uint64_t t = 0x1112131415161718ULL;
    unsigned int buff[(sizeof(c) / sizeof(unsigned int)) + (sizeof(t) / sizeof(unsigned int))];
    memcpy(buff, &c, (sizeof(c) / sizeof(unsigned int)) * sizeof(unsigned int));
    memcpy(buff + (sizeof(c) / sizeof(unsigned int)), &t, (sizeof(t) / sizeof(unsigned int)) * sizeof(unsigned int));
    unsigned int acc = 0;
    for (unsigned int i = 0; i < (sizeof(buff) / sizeof(unsigned int)); i++) {
        acc += buff[i];
    }

    int64_t tv = 42;
    int eq = (tv == tv) ? 1 : 0;
    int ne = (tv != tv) ? 1 : 0;
    uint32_t lim = 16u;
    int ok = ((uint64_t)lim <= (~(uint64_t)0 / 24u)) ? 1 : 0;

    printf("r1=%d r2=%d sz=%zu acc=%u eq=%d ne=%d ok=%d\n", r1, r2, sizeof(buff), acc, eq, ne, ok);
    return 0;
}
"""
    _check_flat_parity("m25_local_shadowing_and_sizeof_var_array", src)


def test_flat_m26_fnptr_deref_and_cast_self_cmp() -> None:
    src = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef void *(*AllocFn)(void *ud, size_t sz);

struct Ctx {
    AllocFn alloc;
    void *ud;
};

static void *my_alloc(void *ud, size_t sz) {
    int *tag = (int *)ud;
    *tag += (int)sz;
    return malloc(sz);
}

static void *call_param(AllocFn f, void *ud, size_t sz) {
    return (*f)(ud, sz);
}

static void *call_field(struct Ctx *c, size_t sz) {
    return (*c->alloc)(c->ud, sz);
}

int main(void) {
    int acc = 0;
    void *p1 = call_param(my_alloc, &acc, 16u);
    struct Ctx ctx = { my_alloc, &acc };
    void *p2 = call_field(&ctx, 24u);
    free(p1);
    free(p2);

    int64_t t = 123456789LL;
    int64_t big = (1LL << 40) + 7LL;
    int eq1 = ((int64_t)t == t) ? 1 : 0;
    int ne1 = (t != (int64_t)(int64_t)t) ? 1 : 0;
    int tr1 = ((int32_t)big == big) ? 1 : 0;
    printf("acc=%d eq=%d ne=%d tr=%d\n", acc, eq1, ne1, tr1);
    return 0;
}
"""
    _check_flat_parity("m26_fnptr_deref_and_cast_self_cmp", src)


def test_flat_m27_mem_ptr_compound_assign() -> None:
    src = r"""
#include <stdint.h>
#include <stdio.h>

struct Slot {
    int64_t a;
    int64_t b;
};

struct State {
    struct Slot *p;
    uint32_t u;
};

static void step_deref(struct Slot **pp, int k) {
    (*pp) += k;
    (*pp) -= 1;
}

int main(void) {
    struct Slot arr[8];
    for (int i = 0; i < 8; i++) {
        arr[i].a = i * 10 + 1;
        arr[i].b = i * 100 + 2;
    }
    struct State s = { &arr[0], 0xFFFFFFF0u };
    s.p += 3;
    int64_t v1 = s.p->a;
    s.p -= 2;
    int64_t v2 = s.p->b;
    step_deref(&s.p, 4);
    int64_t v3 = s.p->a;
    s.u += 0x20u;
    uint32_t u1 = s.u;
    printf("v1=%lld v2=%lld v3=%lld idx=%ld u=%u\n",
           (long long)v1, (long long)v2, (long long)v3, (long)(s.p - arr), u1);
    return 0;
}
"""
    _check_flat_parity("m27_mem_ptr_compound_assign", src)


def test_flat_m28_goto_inside_while_switch() -> None:
    src = r"""
#include <stdio.h>

static int decode(const char *s, char *out) {
    int n = 0;
    const char *p = s;
    while (*p != '\0') {
        switch (*p) {
            case '\\': {
                int c = 0;
                p++;
                switch (*p) {
                    case 'n': c = '\n'; goto read_save;
                    case 't': c = '\t'; goto read_save;
                    case '\\': c = '\\'; goto read_save;
                    case 'z':
                        p++;
                        while (*p == ' ') {
                            p++;
                        }
                        goto no_save;
                    default:
                        c = *p;
                        goto only_save;
                }
            read_save:
                p++;
            only_save:
                out[n++] = (char)c;
            no_save:
                break;
            }
            case '!':
                p++;
                continue;
            case '#':
                out[n++] = *p++;
                break;
            default:
                out[n++] = *p++;
                break;
        }
    }
    out[n] = '\0';
    return n;
}

int main(void) {
    char buf[64];
    int n = decode("a\\nb!\\tc\\z   d\\\\e\\Xf#g", buf);
    printf("n=%d\n%s\n", n, buf);
    return 0;
}
"""
    _check_flat_parity("m28_goto_inside_while_switch", src)


def test_flat_m29_ternary_c11_promotions() -> None:
    src = r"""
#include <stdint.h>
#include <stdio.h>

struct Buf {
    const unsigned char *p;
    int n;
};

static int fill_eof(struct Buf *b) {
    (void)b;
    return -1;
}

static int zget(struct Buf *b) {
    return (b->n-- > 0) ? (unsigned char)(*b->p++) : fill_eof(b);
}

static int inline_ter(int flag, unsigned char x) {
    return flag ? x : -1;
}

int main(void) {
    const unsigned char data[2] = { 65u, 200u };
    struct Buf b = { data, 2 };
    int c0 = zget(&b);
    int c1 = zget(&b);
    int c2 = zget(&b);
    int t1 = inline_ter(1, 200u);
    int t0 = inline_ter(0, 200u);
    uint32_t m1 = (t0 < 0) ? (int16_t)-5 : (uint32_t)10u;
    double d1 = (t1 > 0) ? (uint8_t)3 : 1.5;
    double d2 = (t0 > 0) ? (uint8_t)3 : 1.5;
    printf("c=%d,%d,%d t=%d,%d m=%u d=%.1f,%.1f\n", c0, c1, c2, t1, t0, m1, d1, d2);
    return 0;
}
"""
    _check_flat_parity("m29_ternary_c11_promotions", src)


def test_flat_m30_goto_sm_alloca_reclaim() -> None:
    src = r"""
#include <stdint.h>
#include <stdio.h>

static int64_t bump(const int64_t *a, const int64_t *b) {
    return *a + *b;
}

static int64_t run_sm(int n) {
    int64_t acc = 0;
    int i = 0;
    while (i < n) {
        switch (i & 1) {
            case 0: {
                if (i >= 0) {
                    int64_t x = (int64_t)i;
                    int64_t y = (int64_t)(i + 3);
                    acc += bump(&x, &y);
                }
                i++;
                goto next_step;
            }
            default: {
                int64_t z = (int64_t)(i * 2);
                acc += bump(&z, &acc) - acc;
                i++;
                goto next_step;
            }
        }
next_step:
        ;
    }
    return acc;
}

int main(void) {
    printf("sm=%lld\n", (long long)run_sm(50000));
    return 0;
}
"""
    _check_flat_parity("m30_goto_sm_alloca_reclaim", src)


def test_flat_m31_scc_float_bit_marshaling() -> None:
    src = r"""
#include <stdint.h>
#include <stdio.h>

typedef double (*DFn)(double x, int n);

static int64_t scc_int(int64_t v, int n);
static float scc_f32(float f, int n);
static double scc_d64(double x, int n);

static double scc_d64(double x, int n) {
    if (n <= 0) return x;
    if (n == 1) return 1;
    DFn fp = (n & 1) ? scc_d64 : scc_d64;
    if (n == 4) return fp(x + 0.5, n - 1);
    return (double)scc_f32((float)(x * 0.5), n - 1) + (double)scc_int((int64_t)n, 0);
}

static float scc_f32(float f, int n) {
    if (n <= 0) return f;
    return (float)scc_d64((double)f - 12.75, n - 1);
}

static int64_t scc_int(int64_t v, int n) {
    if (n <= 0) return v * 2;
    return (int64_t)scc_d64((double)v + 0.125, n - 1);
}

int main(void) {
    double a = scc_d64(370.5, 0);
    double b = scc_d64(-12.75, 1);
    double c = scc_d64(10.5, 4);
    float d = scc_f32(0.125f, 0);
    int64_t e = scc_int(21, 2);
    printf("a=%.4f b=%.4f c=%.4f d=%.4f e=%lld\n", a, b, c, (double)d, (long long)e);
    return 0;
}
"""
    _check_flat_parity("m31_scc_float_bit_marshaling", src)


def test_flat_m32_c_str_raw_bytes() -> None:
    src = """
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const char g_arr[] = "caf\\xc3\\xa9";

int main(void) {
    const char *p_hex = "caf\\xc3\\xa9";
    const char *p_oct = "caf\\303\\251";
    const char *p_lit = "caf\u00e9";
    char loc[] = "a\\xffz";
    printf("sz=%zu,%zu,%zu,%zu,%zu b=%u,%u,%u,%u,%u\\n",
           sizeof(g_arr), strlen(p_hex), strlen(p_oct), strlen(p_lit), sizeof(loc),
           (unsigned)(unsigned char)p_hex[3],
           (unsigned)(unsigned char)p_hex[4],
           (unsigned)(unsigned char)p_oct[3],
           (unsigned)(unsigned char)p_lit[3],
           (unsigned)(unsigned char)loc[1]);
    return 0;
}
"""
    _check_flat_parity("m32_c_str_raw_bytes", src)


def test_driver_rodynamic_flag_policy() -> None:
    from zclang.driver import build_cc_command

    linux_gnu = build_cc_command(
        ["in.c"], "out", cc="clang", target="x86_64-linux-gnu", resolve_in_path=False
    )
    assert "-Wl,-z,rodynamic" not in linux_gnu, f"default ld must not get rodynamic: {linux_gnu}"

    linux_lld = build_cc_command(
        ["in.c"], "out", cc="clang", target="x86_64-linux-gnu", extra_cflags=["-fuse-ld=lld"], resolve_in_path=False
    )
    assert "-Wl,-z,rodynamic" in linux_lld, f"Linux lld must get rodynamic: {linux_lld}"

    linux_mold = build_cc_command(
        ["in.c"], "out", cc="clang", target="x86_64-linux-gnu", extra_cflags=["-fuse-ld=mold"], resolve_in_path=False
    )
    assert "-Wl,-z,rodynamic" in linux_mold, f"Linux mold must get rodynamic: {linux_mold}"

    macos_lld = build_cc_command(
        ["in.c"], "out", cc="clang", target="aarch64-apple-darwin", extra_cflags=["-fuse-ld=lld"], resolve_in_path=False
    )
    assert "-Wl,-z,rodynamic" not in macos_lld, f"macOS must not get rodynamic: {macos_lld}"


def test_flat_m33_ternary_raii_and_unknown_type() -> None:
    """Regression suite for TernaryExpr signed-overflow short-circuit, RAII goto-SM/CFor scope, and fail-closed unknown types."""
    src_ok = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int32_t guarded_mul5(int32_t a) {
    return (a < -429496729) ? a : (a * 5);
}

static int64_t raii_goto_loops(int fail_at) {
    int64_t *v1 = (int64_t *)malloc(16u * sizeof(int64_t));
    int64_t *v2 = (int64_t *)malloc(16u * sizeof(int64_t));
    size_t n1 = 0u, n2 = 0u;
    int64_t res = 0;
    for (int i = 0; i < 8; i++) {
        v1[n1++] = (int64_t)i * 3;
        if (i == fail_at) { res = -100; goto cleanup2; }
        v2[n2++] = (int64_t)i * 5;
    }
    for (size_t i = 0; i < n2; i++) res += v2[i];
cleanup2:
    for (size_t i = 0; i < n1; i++) res += v1[i];
    free(v2);
    free(v1);
    return res;
}

int main(void) {
    printf("m33=%d,%d,%lld,%lld\n",
           guarded_mul5(-826591510),
           guarded_mul5(10),
           (long long)raii_goto_loops(-1),
           (long long)raii_goto_loops(3));
    return 0;
}
"""
    _check_flat_parity("m33_ternary_raii", src_ok)

    # Fail-closed check: unresolved value type (missing typedef/header) must raise CLiftError.
    from zclang.c_lift_flat import CLiftError

    bad_src = "int main(void) { UnknownTypedef x = 100; return (int)x; }\n"
    try:
        lift_c_flat_source(bad_src, filename="m33_bad_typedef.c")
    except CLiftError as exc:
        assert "unknown type" in str(exc) and "UnknownTypedef" in str(exc), f"unexpected error: {exc}"
    else:
        raise AssertionError("expected CLiftError for unresolved value type UnknownTypedef")


def test_flat_m34_overflow_builtins_and_dead_static_prune() -> None:
    """Regression suite for __builtin_{add,sub,mul}_overflow and unreachable static function pruning."""
    src = r"""
#include <stdio.h>
#include <stdint.h>
#include <limits.h>

extern uint32_t nonexistent_extern_helper(uint32_t n);
static inline uint32_t unused_wasm_helper(uint32_t n) {
    return nonexistent_extern_helper(n);
}

int main(void) {
    uint32_t u32r = 0u;
    int32_t i32r = 0;
    uint64_t u64r = 0u;
    int64_t i64r = 0;
    int o1 = __builtin_add_overflow(0xFFFFFFFFu, 1u, &u32r);
    int o2 = __builtin_sub_overflow(0u, 1u, &u32r);
    int o3 = __builtin_mul_overflow(0x10000u, 0x10000u, &u32r);
    int o4 = __builtin_add_overflow(2147483647, 1, &i32r);
    int o5 = __builtin_sub_overflow((-2147483647 - 1), 1, &i32r);
    int o6 = __builtin_mul_overflow(-826591510, 5, &i32r);
    int o7 = __builtin_add_overflow(18446744073709551615ULL, 2ULL, &u64r);
    int o8 = __builtin_sub_overflow(10ULL, 3ULL, &u64r);
    int o9 = __builtin_mul_overflow(0x100000000ULL, 0x100000000ULL, &u64r);
    int o10 = __builtin_mul_overflow((-9223372036854775807LL - 1LL), (int64_t)-1, &i64r);
    int o11 = __builtin_add_overflow((int64_t)100, (int64_t)23, &i64r);
    __auto_type ax = (int64_t)42 + 8;
    __builtin_prefetch(&i64r, 0, 1);
    printf("m34=%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%lld,%lld\n",
           o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, (long long)i64r, (long long)ax);
    return 0;
}
"""
    _check_flat_parity("m34_overflow_and_prune", src)


def test_flat_m35_atomic_builtins() -> None:
    """Regression suite for single-threaded GCC/Clang __atomic_* builtin lowering."""
    src = r"""
#include <stdio.h>
#include <stdint.h>

int main(void) {
    uint32_t x = 10u;
    uint32_t y = 0u;
    __atomic_store_n(&x, 25u, __ATOMIC_SEQ_CST);
    uint32_t l1 = __atomic_load_n(&x, __ATOMIC_SEQ_CST);
    __atomic_load(&x, &y, __ATOMIC_ACQUIRE);
    uint32_t z = 40u;
    __atomic_store(&x, &z, __ATOMIC_RELEASE);
    uint32_t ex1 = __atomic_exchange_n(&x, 100u, __ATOMIC_SEQ_CST);
    uint32_t ex_in = 7u, ex_out = 0u;
    __atomic_exchange(&x, &ex_in, &ex_out, __ATOMIC_SEQ_CST);
    uint32_t exp = 999u;
    int cas_fail = __atomic_compare_exchange_n(&x, &exp, 50u, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    int cas_ok = __atomic_compare_exchange_n(&x, &exp, 50u, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    uint32_t des = 16u;
    int cas_ptr_ok = __atomic_compare_exchange(&x, &exp, &des, 0, __ATOMIC_SEQ_CST, __ATOMIC_RELAXED);
    uint32_t fa = __atomic_fetch_add(&x, 10u, __ATOMIC_SEQ_CST);
    uint32_t fs = __atomic_fetch_sub(&x, 6u, __ATOMIC_SEQ_CST);
    uint32_t fo = __atomic_fetch_or(&x, 1u, __ATOMIC_SEQ_CST);
    uint32_t fx = __atomic_fetch_xor(&x, 3u, __ATOMIC_SEQ_CST);
    uint32_t fn = __atomic_fetch_and(&x, 0x0Fu, __ATOMIC_SEQ_CST);
    uint32_t se_val = ({ uint32_t __at_tmp = 0u; __atomic_load(&x, &__at_tmp, __ATOMIC_SEQ_CST); __at_tmp; });
    printf("m35=%u,%u,%u,%u,%u,%d,%d,%u,%d,%u,%u,%u,%u,%u,%u,%u\n",
           l1, y, ex1, ex_out, exp, cas_fail, cas_ok, x, cas_ptr_ok, fa, fs, fo, fx, fn, __atomic_load_n(&x, __ATOMIC_RELAXED), se_val);
    return 0;
}
"""
    _check_flat_parity("m35_atomics", src)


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
        test_flat_wave1_rangs_1_2_3,
        test_flat_p0_fail_closed_and_bitcasts,
        test_flat_ieee754_exact_strtod_and_fmt,
        test_flat_rang4_ool_meta_canary_and_waf,
        test_flat_m4_wire_hoist_zero_heap_printf,
        test_flat_m5_bytecopy_zeroinit_bce,
        test_flat_m7_mmu_hoist_wire_inline_and_if_cse,
        test_flat_m8_multipath_aara_while_and_rec_base_guard,
        test_flat_m9_match_u8_tail_rec_and_hoisted_memset,
        test_flat_m10_signed_accum_ptr_for_and_as_needed,
        test_flat_m11_strided_hoist_dead_m_and_malloc_inline,
        test_flat_m12_gf2_slice4_rec_peel_and_callfree_memcpy,
        test_flat_m14_bytecopy_memcmp_and_three_way_cmov,
        test_flat_m15_guarded_three_way_and_rec_entry_peel,
        test_flat_m17_mmu_b_param_threading,
        test_flat_m19_bounded_partial_eval_struct_array,
        test_flat_m20_cjson_sscanf_float_and_size,
        test_flat_m21_fast_overlap_strtod_and_leading_exit,
        test_flat_m22_c11_lang_va_setjmp_computed_goto,
        test_flat_m23_stdlib_stdio_ctype_errno_rtfmt,
        test_flat_m24_scc_void_return_and_variadic,
        test_flat_m25_local_shadowing_and_sizeof_var_array,
        test_flat_m26_fnptr_deref_and_cast_self_cmp,
        test_flat_m27_mem_ptr_compound_assign,
        test_flat_m28_goto_inside_while_switch,
        test_flat_m29_ternary_c11_promotions,
        test_flat_m30_goto_sm_alloca_reclaim,
        test_flat_m31_scc_float_bit_marshaling,
        test_flat_m32_c_str_raw_bytes,
        test_flat_m33_ternary_raii_and_unknown_type,
        test_flat_m34_overflow_builtins_and_dead_static_prune,
        test_flat_m35_atomic_builtins,
        test_driver_rodynamic_flag_policy,
    ]
    for fn in tests:
        fn()
        print(f"[PASS] {fn.__name__}")
    print(f"\n[ALL PASS] test_c_lift_flat.py ({len(tests)}/{len(tests)} suites)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
