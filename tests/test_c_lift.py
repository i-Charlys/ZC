#!/usr/bin/env python3
"""Comprehensive test suite for `zc lift` (`zclang/c_lift.py`, Phase 9B).

Verifies:
  1. Strict zero-float & zero-`ast.Div` AST audit on `zclang/c_lift.py`.
  2. Lazy-import preservation (`zc --version` never eagerly imports `zclang.c_lift`).
  3. All 5 real C11 corpus libraries in `tests/c_lift_corpus/` with 0 `raw {}`,
     `zc fmt --check`, `--strict-syntax`, UBSan, Linux `--wrap=malloc` 0-heap trap,
     and 100% bit-identical stdout & exit code vs `gcc -O3`.
  4. 6 fresh unseen C11 programs (not in corpus) exercising all 6 lifting passes:
     - Pointer-walk dot product & `(p, end)` pointer-pair range sum
     - RLE `*dst++ = *src++` + `goto err;` + `memcpy` & cast wire loads/stores
     - Singly-linked list `malloc`/`calloc`/`free` -> `NodeId` poolization + keyword `next`
     - Custom tagged `union` `Shape` -> ZC algebraic `enum` + `void *ctx` defunctionalization
     - File-`static` mutable state -> explicit `&T` params + local `calloc`/`free` -> stack array
     - `do-while` with `continue`, multi-case `switch` fallthrough, exact unsigned wraparound, `printf`
  5. CLI `zc lift <file.c> [-o out.zc] [--report] [--verify] [--preprocess]` + negative control.
"""

from __future__ import annotations

import ast
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift import (
    CLiftError,
    format_lift_report,
    lift_c_file,
    lift_c_source,
    verify_lifted_equivalence,
)

ZC_BIN = REPO_ROOT.joinpath("bin", "zc")
CORPUS_DIR = REPO_ROOT.joinpath("tests", "c_lift_corpus")
CORPUS_FILES = (
    "01_zlib_crc32_adler32.c",
    "02_chacha20_wire.c",
    "03_lz4_block.c",
    "04_bst_pool_malloc.c",
    "05_tagged_union_expr.c",
)


def _zc_cmd() -> list[str]:
    if sys.platform == "win32":
        return [sys.executable, "-B", str(ZC_BIN)]
    return [str(ZC_BIN)]


def _verify_unseen_c(name: str, c_source: str, *, expect_checks=None) -> None:
    """Lift an unseen C11 snippet and verify 100% bit-identical equivalence + 0-malloc + UBSan."""
    res = lift_c_source(c_source, filename=f"{name}.c")
    assert res.report.raw_count == 0, f"{name}: expected 0 raw blocks, got {res.report.raw_count}"
    if expect_checks is not None:
        expect_checks(res)

    with tempfile.TemporaryDirectory(prefix=f"zc_lift_unseen_{name}_") as td:
        c_path = Path(td).joinpath(f"{name}.c")
        c_path.write_text(c_source, encoding="utf-8")
        vres = verify_lifted_equivalence(c_path, res.zc_source)
        assert vres.passed, (
            f"Unseen test `{name}` failed verification:\n"
            f"  errors={vres.errors}\n"
            f"--- Lifted ZC ---\n{res.zc_source}"
        )
        assert vres.bit_identical, f"{name}: output not bit-identical"
        assert vres.fmt_ok, f"{name}: fmt check failed"
        assert vres.ubsan_ok, f"{name}: UBSan failed"
        if sys.platform.startswith("linux"):
            assert vres.zero_malloc_ok is True, f"{name}: --wrap=malloc 0-heap check failed"


# ---------------------------------------------------------------------------
# 1. Strict Zero-Float & Zero-Div AST Audit
# ---------------------------------------------------------------------------


def test_zero_float_ast_audit() -> None:
    path = REPO_ROOT.joinpath("zclang", "c_lift.py")
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    issues = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            issues.append(f"line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            issues.append(f"line {node.lineno}: float() call")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            issues.append(f"line {node.lineno}: / true-division operator")
    assert not issues, f"Zero-float/zero-Div violations in zclang/c_lift.py: {issues}"
    print("[PASS] 1. Strict zero-float & zero-Div AST audit (zclang/c_lift.py)")


# ---------------------------------------------------------------------------
# 2. Lazy-Import Preservation (`zc --version`)
# ---------------------------------------------------------------------------


def test_lazy_import_preservation() -> None:
    probe = (
        "import sys; "
        "from zclang.driver import main; "
        "rc = main(['--version']); "
        "assert rc == 0; "
        "assert 'zclang.c_lift' not in sys.modules, 'zclang.c_lift eagerly imported!'; "
        "assert 'zclang.c_lift_parser' not in sys.modules, 'zclang.c_lift_parser eagerly imported!'; "
        "print('LAZY_OK')"
    )
    proc = subprocess.run(
        [sys.executable, "-B", "-c", probe],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert proc.returncode == 0, f"lazy-import check failed: {proc.stderr}"
    assert "LAZY_OK" in proc.stdout
    print("[PASS] 2. Lazy-import preservation (`zc --version` never imports c_lift)")


# ---------------------------------------------------------------------------
# 3. All 5 Real Corpus Libraries
# ---------------------------------------------------------------------------


def test_all_5_corpus_libraries() -> None:
    for fname in CORPUS_FILES:
        c_path = CORPUS_DIR.joinpath(fname)
        res = lift_c_file(c_path)
        assert res.report.raw_count == 0, f"{fname}: expected 0 raw blocks"
        assert res.report.safe_pct_tenths == 1000, f"{fname}: expected 100.0% safe"
        vres = verify_lifted_equivalence(c_path, res.zc_source)
        assert vres.passed, f"{fname}: differential verification failed: {vres.errors}"
        assert vres.bit_identical and vres.fmt_ok and vres.ubsan_ok
        if sys.platform.startswith("linux"):
            assert vres.zero_malloc_ok is True
    print("[PASS] 3. All 5 real C11 corpus libraries (0 raw{}, fmt, UBSan, 0-malloc, bit-identical)")


# ---------------------------------------------------------------------------
# 4. Unseen 1 — Pointer-Walk Dot Product & `(p, end)` Pointer-Pair Sum
# ---------------------------------------------------------------------------


def test_unseen_1_pointer_walk_dot_product() -> None:
    c_src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

static int64_t dot_product(const int32_t *a, const int32_t *b, size_t n) {
    const int32_t *pa = a;
    const int32_t *pb = b;
    const int32_t *end = a + n;
    int64_t acc = 0;
    while (pa < end) {
        acc += (int64_t)(*pa++) * (int64_t)(*pb++);
    }
    return acc;
}

static int64_t weighted_sum(const int32_t *arr, size_t n) {
    const int32_t *p = arr;
    const int32_t *end = arr + n;
    int64_t s = 0;
    int64_t w = 1;
    while (p < end) {
        s += (int64_t)(*p) * w;
        p++;
        w += 2;
    }
    return s;
}

int main(void) {
    int32_t xs[8];
    int32_t ys[8];
    for (size_t i = 0u; i < 8u; i++) {
        xs[i] = (int32_t)(i * 3u) - 5;
        ys[i] = (int32_t)(10u - i);
    }
    int64_t d = dot_product(xs, ys, 8u);
    int64_t w = weighted_sum(xs, 8u);
    printf("dot=%lld weighted=%lld\n", (long long)d, (long long)w);
    return 0;
}
"""
    def _chk(res):
        assert res.report.cursors_lifted >= 4
        assert res.report.requires_inferred >= 1

    _verify_unseen_c("unseen1_dot", c_src, expect_checks=_chk)
    print("[PASS] 4. Unseen 1: pointer-walk dot product & weighted sum")


# ---------------------------------------------------------------------------
# 5. Unseen 2 — RLE `*dst++ = *src++` + `goto err;` + `memcpy`/Cast Wire I/O
# ---------------------------------------------------------------------------


def test_unseen_2_rle_wire_goto() -> None:
    c_src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>

static int32_t rle_encode(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap) {
    const uint8_t *ip = src;
    const uint8_t *const src_end = src + src_len;
    uint8_t *op = dst;
    uint8_t *const dst_end = dst + dst_cap;
    int32_t rc = -1;

    if ((size_t)(dst_end - op) < 4u) {
        rc = -2;
        goto err;
    }
    uint32_t hdr = (uint32_t)src_len;
    memcpy(op, &hdr, 4u);
    op += 4;

    while (ip < src_end) {
        uint8_t val = *ip++;
        uint8_t run = 1u;
        while (ip < src_end && *ip == val && run < 255u) {
            ip++;
            run++;
        }
        if ((size_t)(dst_end - op) < 2u) {
            rc = -3;
            goto err;
        }
        *op++ = run;
        *op++ = val;
    }
    return (int32_t)(op - dst);

err:
    if (dst_cap > 0u) {
        dst[0] = 0u;
    }
    return rc;
}

static int32_t rle_decode(const uint8_t *src, size_t src_len, uint8_t *dst, size_t dst_cap) {
    if (src_len < 4u) {
        return -1;
    }
    uint32_t expected_len = 0u;
    memcpy(&expected_len, src, 4u);
    uint32_t peek_cast = *(const uint32_t *)(src + 0u);
    if (peek_cast != expected_len) {
        return -9;
    }
    const uint8_t *ip = src + 4;
    const uint8_t *const src_end = src + src_len;
    uint8_t *op = dst;
    uint8_t *const dst_end = dst + dst_cap;

    while (ip < src_end) {
        if ((size_t)(src_end - ip) < 2u) {
            goto err;
        }
        uint8_t run = *ip++;
        uint8_t val = *ip++;
        if ((size_t)(dst_end - op) < (size_t)run) {
            goto err;
        }
        while (run > 0u) {
            *op++ = val;
            run--;
        }
    }
    if ((size_t)(op - dst) != (size_t)expected_len) {
        goto err;
    }
    return (int32_t)(op - dst);

err:
    return -4;
}

int main(void) {
    static const uint8_t raw_in[12] = {
        'A', 'A', 'A', 'A', 'B', 'C', 'C', 'C', 'D', 'D', 'E', 'E'
    };
    uint8_t enc[32];
    uint8_t dec[32];
    int32_t elen = rle_encode(raw_in, 12u, enc, 32u);
    int32_t dlen = rle_decode(enc, (size_t)elen, dec, 32u);
    int32_t ovf = rle_encode(raw_in, 12u, enc, 5u);
    uint32_t eq = 1u;
    for (size_t i = 0u; i < 12u; i++) {
        if (raw_in[i] != dec[i]) {
            eq = 0u;
        }
    }
    printf("rle_elen=%d dlen=%d eq=%u ovf=%d\n", elen, dlen, eq, ovf);
    return 0;
}
"""
    def _chk(res):
        assert res.report.wire_ops_lifted >= 3
        assert res.report.gotos_structured >= 2
        assert res.report.cursors_lifted >= 6

    _verify_unseen_c("unseen2_rle_wire", c_src, expect_checks=_chk)
    print("[PASS] 5. Unseen 2: RLE `*dst++ = *src++` + `goto err;` + `memcpy`/cast wire I/O")


# ---------------------------------------------------------------------------
# 6. Unseen 3 — Singly-Linked List `malloc`/`calloc`/`free` -> `NodeId` Pool
# ---------------------------------------------------------------------------


def test_unseen_3_singly_linked_list_pool() -> None:
    c_src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct ListNode {
    int64_t val;
    struct ListNode *next;
} ListNode;

static ListNode *list_push(ListNode *head, int64_t val) {
    ListNode *n = (ListNode *)calloc(1u, sizeof(ListNode));
    if (n == NULL) {
        return head;
    }
    n->val = val;
    n->next = head;
    return n;
}

static int64_t list_sum_rec(const ListNode *head) {
    if (head == NULL) {
        return 0;
    }
    return head->val + list_sum_rec(head->next);
}

static size_t list_len(const ListNode *head) {
    size_t n = 0u;
    const ListNode *cur = head;
    while (cur != NULL) {
        n++;
        cur = cur->next;
    }
    return n;
}

static void list_free(ListNode *head) {
    if (head == NULL) {
        return;
    }
    list_free(head->next);
    free(head);
}

int main(void) {
    ListNode *head = NULL;
    for (int64_t i = 1; i <= 50; i++) {
        head = list_push(head, i * i);
    }
    size_t len = list_len(head);
    int64_t sum = list_sum_rec(head);
    list_free(head);
    printf("list_len=%zu list_sum=%lld\n", len, (long long)sum);
    return 0;
}
"""
    def _chk(res):
        assert res.report.pools_synthesized == 1
        assert res.report.malloc_eliminated >= 1
        assert "ListNodePool" in res.zc_source

    _verify_unseen_c("unseen3_linked_list", c_src, expect_checks=_chk)
    print("[PASS] 6. Unseen 3: singly-linked list `calloc`/`free` -> `NodeId` poolization + `next` keyword sanitize")


# ---------------------------------------------------------------------------
# 7. Unseen 4 — Custom Tagged `union` + `void *ctx` Callback Defunctionalization
# ---------------------------------------------------------------------------


def test_unseen_4_tagged_union_and_callbacks() -> None:
    c_src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

typedef enum {
    SH_CIRCLE = 0,
    SH_RECT = 1,
    SH_TRI = 2
} ShapeKind;

typedef struct {
    ShapeKind kind;
    union {
        int64_t radius;
        struct {
            int64_t w;
            int64_t h;
        } rect;
        struct {
            int64_t base;
            int64_t height;
        } tri;
    } u;
} Shape;

typedef int64_t (*TransformFn)(int64_t, void *);

typedef struct {
    int64_t factor;
} ScaleCtx;

typedef struct {
    int64_t bias;
    int64_t total;
} BiasAccumCtx;

static int64_t shape_area2(const Shape *s) {
    switch (s->kind) {
        case SH_CIRCLE:
            return 6 * s->u.radius * s->u.radius;
        case SH_RECT:
            return 2 * s->u.rect.w * s->u.rect.h;
        case SH_TRI:
            return s->u.tri.base * s->u.tri.height;
        default:
            return -1;
    }
}

static int64_t tf_scale(int64_t x, void *ctx) {
    const ScaleCtx *sc = (const ScaleCtx *)ctx;
    return x * sc->factor;
}

static int64_t tf_bias_accum(int64_t x, void *ctx) {
    BiasAccumCtx *bc = (BiasAccumCtx *)ctx;
    int64_t y = x + bc->bias;
    bc->total += y;
    return y;
}

static int64_t map_sum(const int64_t *arr, size_t n, TransformFn fn, void *ctx) {
    int64_t s = 0;
    for (size_t i = 0u; i < n; i++) {
        s += fn(arr[i], ctx);
    }
    return s;
}

int main(void) {
    Shape shapes[4];
    shapes[0].kind = SH_CIRCLE;
    shapes[0].u.radius = 5;
    shapes[1].kind = SH_RECT;
    shapes[1].u.rect.w = 4;
    shapes[1].u.rect.h = 9;
    shapes[2].kind = SH_TRI;
    shapes[2].u.tri.base = 7;
    shapes[2].u.tri.height = 6;
    shapes[3].kind = (ShapeKind)42;
    shapes[3].u.radius = 0;

    int64_t areas[4];
    for (size_t i = 0u; i < 4u; i++) {
        areas[i] = shape_area2(&shapes[i]);
    }

    ScaleCtx sc;
    sc.factor = 3;
    int64_t s1 = map_sum(areas, 4u, tf_scale, &sc);

    BiasAccumCtx bc;
    bc.bias = 10;
    bc.total = 0;
    int64_t s2 = map_sum(areas, 4u, tf_bias_accum, &bc);

    printf("areas=%lld,%lld,%lld,%lld s1=%lld s2=%lld tot=%lld\n",
           (long long)areas[0], (long long)areas[1], (long long)areas[2], (long long)areas[3],
           (long long)s1, (long long)s2, (long long)bc.total);
    return 0;
}
"""
    def _chk(res):
        assert res.report.unions_lifted == 1
        assert res.report.callbacks_defunctionalized == 2
        assert "enum Shape {" in res.zc_source

    _verify_unseen_c("unseen4_shape_cb", c_src, expect_checks=_chk)
    print("[PASS] 7. Unseen 4: custom tagged union `Shape` -> ZC `enum` + `void *ctx` defunctionalization")


# ---------------------------------------------------------------------------
# 8. Unseen 5 — File-`static` Mutable State + Local `calloc`/`free` -> Stack Array
# ---------------------------------------------------------------------------


def test_unseen_5_static_globals_and_local_calloc() -> None:
    c_src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t g_acc = 100;
static uint32_t g_calls = 0u;

static void record_sample(int64_t v) {
    g_acc += v;
    g_calls++;
}

static int64_t run_scratch_pipeline(int32_t seed) {
    int32_t *scratch = (int32_t *)calloc(32u, sizeof(int32_t));
    if (scratch == NULL) {
        return -1;
    }
    for (size_t i = 0u; i < 32u; i++) {
        scratch[i] = seed + (int32_t)(i * 3u);
    }
    int64_t total = 0;
    for (size_t i = 0u; i < 32u; i++) {
        record_sample((int64_t)scratch[i]);
        total += (int64_t)scratch[i];
    }
    free(scratch);
    return total;
}

int main(void) {
    int64_t t1 = run_scratch_pipeline(7);
    int64_t t2 = run_scratch_pipeline(-3);
    printf("t1=%lld t2=%lld acc=%lld calls=%u\n", (long long)t1, (long long)t2, (long long)g_acc, g_calls);
    return 0;
}
"""
    def _chk(res):
        assert res.report.globals_lifted == 2
        assert res.report.malloc_eliminated >= 2

    _verify_unseen_c("unseen5_static_calloc", c_src, expect_checks=_chk)
    print("[PASS] 8. Unseen 5: `static` mutable globals -> `&T` + local `calloc`/`free` -> stack array")


# ---------------------------------------------------------------------------
# 9. Unseen 6 — `do-while` + `switch` Fallthrough + Exact Unsigned Wraparound + `printf`
# ---------------------------------------------------------------------------


def test_unseen_6_control_flow_wraparound_printf() -> None:
    c_src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

static int32_t classify_switch(int32_t x) {
    int32_t out = 0;
    switch (x) {
        case 0:
        case 1:
            out = 10;
            break;
        case 2:
            out += 20;
            /* intentional fallthrough */
        case 3:
            out += 30;
            break;
        default:
            out = -1;
            break;
    }
    return out;
}

static uint32_t sum_odd_do_while(uint32_t limit) {
    uint32_t i = 0u;
    uint32_t acc = 0u;
    do {
        i++;
        if ((i & 1u) == 0u) {
            continue;
        }
        acc += i;
    } while (i < limit);
    return acc;
}

int main(void) {
    uint32_t wrap_add = 0xFFFFFFFFu + 5u;
    uint32_t wrap_sub = 0u - 1u;
    uint32_t wrap_mul = 0x80000001u * 3u;
    uint64_t wrap_64 = 0xFFFFFFFFFFFFFFFFULL + 17ULL;
    uint32_t odd_sum = sum_odd_do_while(10u);
    printf("sw=%d,%d,%d,%d,%d odd=%u\n",
           classify_switch(0), classify_switch(1), classify_switch(2),
           classify_switch(3), classify_switch(9), odd_sum);
    printf("wrap=0x%08x,0x%08X,0x%08x,0x%016llx,100%%,ok=%s\n",
           wrap_add, wrap_sub, wrap_mul, (unsigned long long)wrap_64, "yes");
    return 0;
}
"""
    _verify_unseen_c("unseen6_cf_wrap", c_src)
    print("[PASS] 9. Unseen 6: `do-while` + `switch` fallthrough + exact unsigned wraparound + `printf`")


# ---------------------------------------------------------------------------
# 10. CLI `zc lift` (`-o`, `--report`, `--verify`, stdout, `--preprocess`, error)
# ---------------------------------------------------------------------------


def test_cli_zc_lift_and_negative_control() -> None:
    sample_c = CORPUS_DIR.joinpath("02_chacha20_wire.c")
    with tempfile.TemporaryDirectory(prefix="zc_lift_cli_") as td:
        out_zc = Path(td).joinpath("chacha.zc")
        # 1. `-o` + `--report` + `--verify`
        r1 = subprocess.run(
            _zc_cmd() + ["lift", str(sample_c), "-o", str(out_zc), "--report", "--verify"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert r1.returncode == 0, f"zc lift -o --report --verify failed: {r1.stderr}"
        assert out_zc.is_file()
        assert "safe_pct" in r1.stdout
        assert "raw_count                 : 0" in r1.stdout
        assert "zc lift --verify: PASS" in r1.stdout

        # 2. stdout mode (without `-o`)
        r2 = subprocess.run(
            _zc_cmd() + ["lift", str(sample_c)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert r2.returncode == 0
        assert r2.stdout == out_zc.read_text(encoding="utf-8")

        # 3. `--help` mentions `zc lift`
        r3 = subprocess.run(
            _zc_cmd() + ["--help"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert r3.returncode == 0
        assert "zc lift" in r3.stdout

        # 4. Negative control: unliftable external C call fails cleanly without `--allow-raw`
        bad_c = Path(td).joinpath("unliftable.c")
        bad_c.write_text("extern int unknown_syscall_xyz(int a);\nint main(void) { return unknown_syscall_xyz(1); }\n", encoding="utf-8")
        r4 = subprocess.run(
            _zc_cmd() + ["lift", str(bad_c)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert r4.returncode != 0, "expected clean failure on unliftable external C function"
        assert "error[E0001]" in r4.stderr

    # 5. Direct Python API raises CLiftError on unliftable external call
    try:
        lift_c_source("extern int unknown_xyz(int a); int main(void) { return unknown_xyz(1); }")
        raise AssertionError("expected CLiftError on unknown external call")
    except CLiftError:
        pass

    print("[PASS] 10. CLI `zc lift` (`-o`, `--report`, `--verify`, stdout, `--help`, negative control)")


def main() -> int:
    test_zero_float_ast_audit()
    test_lazy_import_preservation()
    test_all_5_corpus_libraries()
    test_unseen_1_pointer_walk_dot_product()
    test_unseen_2_rle_wire_goto()
    test_unseen_3_singly_linked_list_pool()
    test_unseen_4_tagged_union_and_callbacks()
    test_unseen_5_static_globals_and_local_calloc()
    test_unseen_6_control_flow_wraparound_printf()
    test_cli_zc_lift_and_negative_control()
    print("\n[ALL PASS] test_c_lift.py (10/10 suites)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
