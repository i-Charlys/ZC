#!/usr/bin/env python3
"""E2E test for `zclang/capsule_border.py` v2 -> Lean 4 Validator -> Dual-Map RW/RX + Dyn/Loops."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import time
from pathlib import Path

ZC_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ZC_ROOT))

from zclang.capsule_border import pack_capsule_from_python_expr, pack_capsule_from_python_fn

C_HARNESS = r"""
#include "zc_capsule.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    assert(argc == 4);
    const char *path = argv[1];
    int64_t x = strtoll(argv[2], NULL, 10);
    int64_t y = strtoll(argv[3], NULL, 10);
    FILE *f = fopen(path, "rb");
    assert(f != NULL);
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    assert(buf != NULL);
    assert(fread(buf, 1u, (size_t)sz, f) == (size_t)sz);
    fclose(f);

    uint32_t caps = ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_FIBER |
                    ZCVID_CAP_PERM_POW_ASSOC | ZCVID_CAP_PERM_DUALMAP_RX |
                    ZCVID_CAP_PERM_DYN_OBJ | ZCVID_CAP_PERM_LOOP;

    ZcDynArena arena;
    assert(zc_dyn_arena_init(&arena));
    (void)zc_dyn_arena_new_shape(&arena, 10.0, 20.0, 30.0); /* slot 0 */

    int64_t iv = 0;
    int rc_s = zc_capsule_eval_scalar(buf, (size_t)sz, caps, x, y, &iv);
    if (rc_s == 0) {
        ZcDualCodeArena dual;
        if (zc_dual_arena_init(&dual, zc_sov_page_size())) {
            ZcCapsuleNativeFn fn = NULL;
            if (zc_capsule_compile_native(buf, (size_t)sz, caps, &dual, &fn) == 0) {
                assert(fn(x, y) == iv);
            }
            zc_dual_arena_free(&dual);
        }
        printf("INT:%lld\n", (long long)iv);
    } else {
        ZcDynVal out;
        int rc = zc_capsule_eval_dyn(buf, (size_t)sz, caps, &arena, x, y, &out);
        assert(rc == 0);
        if (zc_dyn_is_int(out)) {
            printf("INT:%lld\n", (long long)zc_dyn_as_i64(out));
        } else if (zc_dyn_tid(out) == ZC_DYN_TID_STR) {
            const char *sp = NULL;
            size_t slen = 0u;
            assert(zc_dyn_arena_get_str(&arena, out, &sp, &slen));
            printf("STR:%zu:%c%c\n", slen, slen > 0u ? sp[0] : '?', slen > 0u ? sp[slen - 1u] : '?');
        } else {
            fprintf(stderr, "unexpected tid=%u\n", zc_dyn_tid(out));
            zc_dyn_arena_free(&arena);
            free(buf);
            return 2;
        }
    }

    zc_dyn_arena_free(&arena);
    free(buf);
    return 0;
}
"""


def main() -> int:
    # 1. Border rejects forbidden dynamic AST constructs
    for bad_expr in ("__import__('os').system('id')", "eval('1+1')", "foo + 1"):
        try:
            pack_capsule_from_python_expr(bad_expr)
            raise AssertionError(f"border failed to reject {bad_expr!r}")
        except ValueError:
            pass
    for bad_fn in ("def f(n):\n    while n > 0:\n        n -= 1\n    return n\n",):
        try:
            pack_capsule_from_python_fn(bad_fn)
            raise AssertionError("border failed to reject unbounded while")
        except ValueError:
            pass
    print("[PASS] 1. capsule_border v2 rejects __import__, eval, free symbols, and unbounded while")

    with tempfile.TemporaryDirectory() as td:
        c_src = Path(td) / "harness.c"
        exe = Path(td) / "harness"
        c_src.write_text(C_HARNESS, encoding="utf-8")
        comp = subprocess.run(
            [
                "gcc",
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                f"-I{ZC_ROOT / 'csrc'}",
                str(c_src),
                "-o",
                str(exe),
            ],
            capture_output=True,
            text=True,
        )
        assert comp.returncode == 0, comp.stderr

        # 2. Pure expressions
        expr_cases = [
            ("(3 * x + 7) * (x - 2) + y * 5", 0, 123, 7),
            ("x ** 1000000", 1000000007, 7, 0),
            ("(x + y) ** 3 - y * x", 0, 19, 7),
        ]
        for expr, mod_p, xv, yv in expr_cases:
            blob = pack_capsule_from_python_expr(expr, mod_prime=mod_p)
            cap_file = Path(td) / "expr.zcc"
            cap_file.write_bytes(blob)
            t0 = time.perf_counter()
            expected = eval(expr, {"__builtins__": {}}, {"x": xv, "y": yv})
            py_ms = (time.perf_counter() - t0) * 1000.0
            if mod_p > 0:
                expected %= mod_p
            run = subprocess.run([str(exe), str(cap_file), str(xv), str(yv)], capture_output=True, text=True)
            assert run.returncode == 0, run.stderr
            assert run.stdout.strip() == f"INT:{expected}", (expr, run.stdout.strip(), expected)
            print(f"[PASS] 2. Expr {expr!r} mod={mod_p} => {expected} (py={py_ms:.3f} ms, {len(blob)} B)")

        # 3. Complete Python functions (affine O(log N), Faulhaber O(1), loop sum O(1), str*n, Shape SoA)
        fn_cases = [
            (
                "affine_1e9",
                "def affine(n, init):\n    acc = init\n    for _ in range(n):\n        acc = 3 * acc + 5\n    return acc\n",
                1000000007,
                1000000000,
                7,
                "INT:241426611",
            ),
            (
                "sum_squares_100k",
                "def sum_sq(n):\n    acc = 0\n    for i in range(n):\n        acc = acc + i * i\n    return acc\n",
                0,
                100000,
                0,
                "INT:333328333350000",
            ),
            (
                "loop_sum",
                "def lsum(n, step):\n    acc = 10\n    for _ in range(n):\n        acc = acc + step\n    return acc\n",
                0,
                50000,
                7,
                "INT:350010",
            ),
            (
                "str_repeat_1024",
                'def rep(n):\n    return "zc" * n\n',
                0,
                1024,
                0,
                "STR:2048:zc",
            ),
            (
                "shape_soa_fields",
                "def dot_xy(obj):\n    return obj.x * 3 + obj.y * 5\n",
                0,
                0,
                0,
                "INT:130",
            ),
        ]
        for label, src, mod_p, xv, yv, expected_out in fn_cases:
            blob = pack_capsule_from_python_fn(src, mod_prime=mod_p)
            cap_file = Path(td) / f"{label}.zcc"
            cap_file.write_bytes(blob)
            run = subprocess.run([str(exe), str(cap_file), str(xv), str(yv)], capture_output=True, text=True)
            assert run.returncode == 0, (label, run.stderr)
            got = run.stdout.strip()
            assert got == expected_out, (label, got, expected_out)
            print(f"[PASS] 3. Fn {label} => {got} (capsule={len(blob)} B)")

    print("=== ALL SOVEREIGN BORDER v2 E2E TESTS PASSED ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
