#!/usr/bin/env python3
"""Differential tests for black-magic / Linux-kernel C idioms lifted to strict ZC."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from zclang.c_lift import lift_c_source

ZC_BIN = str(Path(__file__).resolve().parent.parent / "bin" / "zc")


def _check_parity(name: str, c_src: str) -> None:
    with tempfile.TemporaryDirectory(prefix=f"zc_bm_{name}_") as td:
        td_path = Path(td)
        c_p = td_path / f"{name}.c"
        c_exe = td_path / f"{name}_c"
        c_p.write_text(c_src, encoding="utf-8")
        subprocess.run(["gcc", "-O2", str(c_p), "-o", str(c_exe)], check=True)
        c_out = subprocess.run([str(c_exe)], capture_output=True, text=True, check=True).stdout

        res = lift_c_source(c_src, filename=f"{name}.c", preprocess=True)
        assert res.report.raw_count == 0, f"{name}: raw_count={res.report.raw_count}"
        zc_p = td_path / f"{name}.zc"
        zc_exe = td_path / f"{name}_zc"
        zc_p.write_text(res.zc_source, encoding="utf-8")
        comp = subprocess.run(
            [ZC_BIN, "--strict-syntax", str(zc_p), "-o", str(zc_exe)],
            capture_output=True,
            text=True,
        )
        assert comp.returncode == 0, f"{name}: zc compile failed:\n{comp.stderr}\n{res.zc_source}"
        zc_out = subprocess.run([str(zc_exe)], capture_output=True, text=True, check=True).stdout
        assert c_out == zc_out, f"{name}: output mismatch {c_out!r} != {zc_out!r}"


def test_container_of() -> None:
    _check_parity(
        "container_of",
        """
#include <stddef.h>
#include <stdio.h>
struct Node { int val; int tag; };
int get_val(struct Node *n) {
    int *p = &n->tag;
    struct Node *back = (struct Node *)((char *)p - offsetof(struct Node, tag));
    return back->val;
}
int main(void) {
    struct Node n;
    n.val = 42;
    n.tag = 7;
    printf("v=%d\\n", get_val(&n));
    return 0;
}
""",
    )


def test_stmt_expr() -> None:
    _check_parity(
        "stmt_expr",
        """
#include <stdio.h>
int max_macro(int a, int b) {
    return ({ int _a = a; int _b = b; _a > _b ? _a : _b; });
}
int main(void) {
    printf("m=%d\\n", max_macro(3, 7));
    return 0;
}
""",
    )


def test_bitfield() -> None:
    _check_parity(
        "bitfield",
        """
#include <stdio.h>
struct Reg { unsigned int mode : 3; unsigned int en : 1; };
int read_reg(struct Reg r) { return (int)r.mode + (int)r.en; }
int main(void) {
    struct Reg r; r.mode = 5; r.en = 1;
    printf("r=%d\\n", read_reg(r));
    return 0;
}
""",
    )


def test_flex_array() -> None:
    _check_parity(
        "flex_array",
        """
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
struct Packet { int len; uint8_t data[]; };
int sum_pkt(const struct Packet *p) {
    int s = 0;
    for (int i = 0; i < p->len; i++) s += p->data[i];
    return s;
}
int main(void) {
    struct Packet *p = (struct Packet *)malloc(sizeof(struct Packet) + 4);
    p->len = 4;
    p->data[0] = 10; p->data[1] = 20; p->data[2] = 30; p->data[3] = 40;
    printf("s=%d\\n", sum_pkt(p));
    free(p);
    return 0;
}
""",
    )


def test_computed_goto() -> None:
    _check_parity(
        "computed_goto",
        """
#include <stdio.h>
int dispatch(int op) {
    void *tbl[2] = { &&L0, &&L1 };
    goto *tbl[op & 1];
L0: return 10;
L1: return 20;
}
int main(void) {
    printf("d=%d,%d\\n", dispatch(0), dispatch(1));
    return 0;
}
""",
    )


def test_cursor_ref_and_endian_union() -> None:
    _check_parity(
        "cursor_ref_endian_union",
        """
#include <stdint.h>
#include <stdio.h>
static unsigned is_le(void) {
    const union { uint32_t u; uint8_t c[4]; } one = { 1 };
    return one.c[0];
}
static uint64_t read_vlq(const uint8_t **pp) {
    uint64_t b = 0, l = 0;
    do { b = **pp; (*pp)++; l += b; } while (b == 255);
    return l;
}
int main(void) {
    const uint8_t buf[5] = { 255, 255, 42, 7, 0 };
    const uint8_t *ip = buf;
    uint64_t v = read_vlq(&ip);
    printf("le=%u v=%llu next=%u\\n", is_le(), (unsigned long long)v, (unsigned)*ip);
    return 0;
}
""",
    )


def test_global_init_andersen_callbacks() -> None:
    _check_parity(
        "global_init_andersen",
        """
#include <stdio.h>
typedef struct {
    int (*op)(int a, int b);
} Ops;
static int add_op(int a, int b) { return a + b; }
static int mul_op(int a, int b) { return a * b; }
static Ops g_add = { add_op };
static int run_ops(const Ops *ops, int x, int y) {
    return ops->op(x, y);
}
static int run_direct(int (*fn)(int, int), int x, int y) {
    Ops local = { fn };
    return run_ops(&local, x, y);
}
int main(void) {
    printf("r=%d,%d\\n", run_ops(&g_add, 3, 4), run_direct(mul_op, 3, 4));
    return 0;
}
""",
    )


def main() -> int:
    tests = [
        test_container_of,
        test_stmt_expr,
        test_bitfield,
        test_flex_array,
        test_computed_goto,
        test_cursor_ref_and_endian_union,
        test_global_init_andersen_callbacks,
    ]
    for fn in tests:
        fn()
        print(f"[PASS] {fn.__name__}")
    print(f"\\n[ALL PASS] test_c_lift_black_magic.py ({len(tests)}/{len(tests)} suites)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
