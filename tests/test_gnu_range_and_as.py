"""Unit tests for GNU C designated array range initializers and named address-space qualifiers."""

from __future__ import annotations

import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from zclang.c_lift_ast import (  # noqa: E402
    CBinOp,
    CCast,
    CIdent,
    CInitList,
    CIntLit,
    CReturn,
    CVarDecl,
)
from zclang.c_lift_parser import parse_c_source  # noqa: E402


def test_gnu_range_designator_basic() -> None:
    src = """
    static const int table[16] = {
        [0 ... 3] = 1,
        [4 ... 7] = 2,
        [8] = 3,
        [9...11] = 4,
        [0xc...0xf] = 5,
    };
    """
    unit = parse_c_source(src)
    gv = unit.get_global("table")
    assert gv is not None
    init = gv.init
    assert isinstance(init, CInitList)
    assert init.designators == (
        "[0...3]",
        "[4...7]",
        "[8]",
        "[9...11]",
        "[12...15]",
    )
    assert [item.value for item in init.items] == [1, 2, 3, 4, 5]
    assert len(init.range_designators) == 5
    assert init.range_designators[0] is not None
    lo0, hi0 = init.range_designators[0]
    assert isinstance(lo0, CIntLit) and lo0.value == 0
    assert isinstance(hi0, CIntLit) and hi0.value == 3
    assert init.range_designators[2] is None


def test_gnu_range_designator_const_and_symbolic_bounds() -> None:
    src = """
    enum { BASE = 2, END = 6 };
    static const int a[16] = {
        [BASE ... END] = 42,
        [BASE + 5 ... END * 2] = 99,
        [UNKNOWN_LO ... UNKNOWN_HI] = 7,
    };
    """
    unit = parse_c_source(src)
    gv = unit.get_global("a")
    assert gv is not None
    init = gv.init
    assert isinstance(init, CInitList)
    assert init.designators == ("[2...6]", "[7...12]", "[?...?]")
    assert [item.value for item in init.items] == [42, 99, 7]
    assert len(init.range_designators) == 3

    lo0, hi0 = init.range_designators[0]
    assert isinstance(lo0, CIdent) and lo0.name == "BASE"
    assert isinstance(hi0, CIdent) and hi0.name == "END"

    lo1, hi1 = init.range_designators[1]
    assert isinstance(lo1, CBinOp) and lo1.op == "+"
    assert isinstance(hi1, CBinOp) and hi1.op == "*"

    lo2, hi2 = init.range_designators[2]
    assert isinstance(lo2, CIdent) and lo2.name == "UNKNOWN_LO"
    assert isinstance(hi2, CIdent) and hi2.name == "UNKNOWN_HI"


def test_gnu_range_designator_fair_c_style_mixed() -> None:
    src = """
    struct bucket { int weight; };
    static const struct bucket buckets[8] = {
        [0 ... 3].weight = 10,
        [4].weight = 20,
        [5 ... 7] = { .weight = 30 },
    };
    """
    unit = parse_c_source(src)
    gv = unit.get_global("buckets")
    assert gv is not None
    init = gv.init
    assert isinstance(init, CInitList)
    assert init.designators == ("[0...3].weight", "[4].weight", "[5...7]")
    assert isinstance(init.items[2], CInitList)
    assert init.items[2].designators == (".weight",)
    assert init.items[2].range_designators == ()


def test_address_space_qualifiers_pointee_and_ptr() -> None:
    src = """
    struct node {
        void __iomem *mmio;
        struct node __rcu *next;
        const char __user *ubuf;
    };

    __seg_gs int *gs_ptr;
    __seg_fs char *fs_ptr;
    int __attribute__((address_space(256))) *as256_ptr;
    int __attribute__((__address_space__(257))) *as257_ptr;
    int __attribute__((aligned(8), address_space(0x100))) *as_hex_ptr;
    char * __seg_gs ptr_level_gs;
    int * __attribute__((address_space(256))) ptr_level_as256;
    const char __user * const __rcu *dbl_ptr;
    """
    unit = parse_c_source(src)

    st = unit.get_struct("node")
    assert st is not None
    fields = {f.name: f.type for f in st.fields}
    assert fields["mmio"].address_space == "__iomem"
    assert fields["mmio"].ptr_depth == 1
    assert fields["next"].address_space == "__rcu"
    assert fields["ubuf"].address_space == "__user"
    assert fields["ubuf"].is_const is True

    gs = unit.get_global("gs_ptr")
    assert gs is not None and gs.type.address_space == "__seg_gs"
    assert gs.type.ptr_address_space == (None,)

    fs = unit.get_global("fs_ptr")
    assert fs is not None and fs.type.address_space == "__seg_fs"

    as256 = unit.get_global("as256_ptr")
    assert as256 is not None and as256.type.address_space == "address_space(256)"

    as257 = unit.get_global("as257_ptr")
    assert as257 is not None and as257.type.address_space == "address_space(257)"

    as_hex = unit.get_global("as_hex_ptr")
    assert as_hex is not None and as_hex.type.address_space == "address_space(256)"

    pl_gs = unit.get_global("ptr_level_gs")
    assert pl_gs is not None and pl_gs.type.address_space is None
    assert pl_gs.type.ptr_address_space == ("__seg_gs",)

    pl_as = unit.get_global("ptr_level_as256")
    assert pl_as is not None and pl_as.type.address_space is None
    assert pl_as.type.ptr_address_space == ("address_space(256)",)

    dbl = unit.get_global("dbl_ptr")
    assert dbl is not None
    assert dbl.type.address_space == "__user"
    assert dbl.type.ptr_address_space == (None, "__rcu")
    inner = dbl.type.pointee()
    assert inner.address_space == "__user"
    assert inner.ptr_address_space == ("__rcu",)


def test_address_space_in_func_params_and_casts() -> None:
    src = """
    static long copy_from_user_stub(void *to, const void __user *from, unsigned long n) {
        void __iomem *io = (void __iomem *)from;
        (void)to;
        (void)io;
        return (long)n;
    }

    static __seg_gs int *get_pcpu(void) {
        return (__seg_gs int *)0;
    }
    """
    unit = parse_c_source(src)

    fn = unit.get_func("copy_from_user_stub")
    assert fn is not None
    assert fn.params[0].type.address_space is None
    assert fn.params[1].type.address_space == "__user"

    pcpu = unit.get_func("get_pcpu")
    assert pcpu is not None
    assert pcpu.ret_type.address_space == "__seg_gs"
    assert pcpu.body is not None
    ret = pcpu.body.stmts[0]
    assert isinstance(ret, CReturn)
    assert isinstance(ret.value, CCast)
    assert ret.value.target_type.address_space == "__seg_gs"


def test_register_asm_var_global_and_local() -> None:
    src = """
    register unsigned long current_stack_pointer asm("rsp");
    register unsigned long r15_global __asm__("r15");
    static unsigned long read_regs(void) {
        register unsigned long sp asm("rsp");
        register unsigned long r15 __asm__("r15") = r15_global;
        return sp + r15 + current_stack_pointer;
    }
    """
    unit = parse_c_source(src)

    g_sp = unit.get_global("current_stack_pointer")
    assert g_sp is not None
    assert g_sp.is_register is True
    assert g_sp.asm_reg == "rsp"

    g_r15 = unit.get_global("r15_global")
    assert g_r15 is not None
    assert g_r15.is_register is True
    assert g_r15.asm_reg == "r15"

    fn = unit.get_func("read_regs")
    assert fn is not None and fn.body is not None
    l_sp = fn.body.stmts[0]
    l_r15 = fn.body.stmts[1]
    assert isinstance(l_sp, CVarDecl)
    assert l_sp.is_register is True
    assert l_sp.asm_reg == "rsp"
    assert isinstance(l_r15, CVarDecl)
    assert l_r15.is_register is True
    assert l_r15.asm_reg == "r15"
    assert l_r15.init is not None


def run_all() -> None:
    test_gnu_range_designator_basic()
    test_gnu_range_designator_const_and_symbolic_bounds()
    test_gnu_range_designator_fair_c_style_mixed()
    test_address_space_qualifiers_pointee_and_ptr()
    test_address_space_in_func_params_and_casts()
    test_register_asm_var_global_and_local()
    print("OK: all 6 GNU range, address-space & register-asm tests passed")


if __name__ == "__main__":
    run_all()
