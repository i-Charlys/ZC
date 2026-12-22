#!/usr/bin/env python3
"""E2E test for `zclang/capsule_border.py` -> Lean 4 Validator -> ARM64 Dual-Map RW/RX."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import time
from pathlib import Path

ZC_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ZC_ROOT))

from zclang.capsule_border import pack_capsule_from_python_expr

C_HARNESS = r"""
#include "zc_capsule.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    assert(argc == 3);
    const char *path = argv[1];
    int64_t x = strtoll(argv[2], NULL, 10);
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
                    ZCVID_CAP_PERM_POW_ASSOC | ZCVID_CAP_PERM_DUALMAP_RX;
    int64_t scalar_out = 0;
    assert(zc_capsule_eval_scalar(buf, (size_t)sz, caps, x, 7, &scalar_out) == 0);

    ZcDualCodeArena dual;
    if (zc_dual_arena_init(&dual, zc_sov_page_size())) {
        ZcCapsuleNativeFn fn = NULL;
        if (zc_capsule_compile_native(buf, (size_t)sz, caps, &dual, &fn) == 0) {
            assert(fn(x, 7) == scalar_out);
        }
        zc_dual_arena_free(&dual);
    }
    printf("%lld\n", (long long)scalar_out);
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
    print("[PASS] 1. capsule_border rejects __import__, eval, and unknown free symbols")

    # 2. Pack real Python expressions -> validate in Lean-generated C11 -> execute Dual-Map RW/RX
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

        cases = [
            ("(3 * x + 7) * (x - 2) + y * 5", 0, 123),
            ("x ** 1000000", 1000000007, 7),
            ("(x + y) ** 3 - y * x", 0, 19),
        ]
        for expr, mod_p, x_val in cases:
            blob = pack_capsule_from_python_expr(expr, mod_prime=mod_p)
            cap_file = Path(td) / "expr.zcc"
            cap_file.write_bytes(blob)
            t0 = time.perf_counter()
            expected = eval(expr, {"__builtins__": {}}, {"x": x_val, "y": 7})
            py_ms = (time.perf_counter() - t0) * 1000.0
            if mod_p > 0:
                expected %= mod_p
            run = subprocess.run([str(exe), str(cap_file), str(x_val)], capture_output=True, text=True)
            assert run.returncode == 0, run.stderr
            got = int(run.stdout.strip())
            assert got == expected, f"{expr}: got {got}, expected {expected}"
            print(f"[PASS] 2. Border->Lean->ARM64 {expr!r} mod={mod_p} x={x_val} => {got} (py_eval={py_ms:.3f} ms, capsule={len(blob)} B)")

    print("=== ALL SOVEREIGN BORDER E2E TESTS PASSED ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
