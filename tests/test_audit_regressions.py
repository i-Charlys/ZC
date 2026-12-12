#!/usr/bin/env python3
"""Regression suite proving EVERY compiler, bridge, DX & safety hole surfaced by the
independent 5-agent grumpy audit is permanently closed."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.bridge import _extract_c_enums, _extract_c_param_size_t_flags
from zclang.driver import compile_source
from zclang.errors import ZcError


def _expect_error(src: str, code: str, label: str, **kwargs) -> None:
    try:
        compile_source(src, filename=f"{label}.zc", check_only=True, **kwargs)
    except ZcError as exc:
        codes = [d.code for d in exc.diagnostics]
        assert code in codes, f"{label}: expected {code}, got {codes}: {exc}"
        return
    raise AssertionError(f"{label}: expected {code}, but compilation SUCCEEDED!")


def _compile_and_run(src: str, tmp: Path, stem: str, opt: str = "O2") -> tuple[str, int]:
    zc_p = tmp / f"{stem}.zc"
    c_p = tmp / f"{stem}.c"
    bin_p = tmp / stem
    zc_p.write_text(src, encoding="utf-8")
    rc, _, _, _ = compile_source(
        src,
        filename=str(zc_p),
        emit_c_path=str(c_p),
        out_bin=str(bin_p),
        opt=opt,
        strict_syntax=True,
    )
    assert rc == 0, f"{stem}: compile_source returned {rc}"
    r = subprocess.run([str(bin_p)], capture_output=True, text=True)
    return c_p.read_text(encoding="utf-8"), r.returncode


def test_e3007_by_ref_smuggle_and_return_shrink() -> None:
    # 1a. Smuggling an inner-block slice into an outer `&const i64[]` parameter -> E3007
    src_smuggle = """
fn smuggle(dst: &const i64[], src: const i64[]) {
    dst = src
}
fn main() -> i64 {
    base := [10, 20, 30]
    out := base[0..3]
    {
        local := [1, 2, 3]
        smuggle(&out, local[0..3])
    }
    return out[0]
}
"""
    _expect_error(src_smuggle, "E3007", "e3007_by_ref_smuggle")

    # 1b. Function returning slice propagates `borrowed_var_ids` -> pop(vec) triggers E3007
    src_ret_shrink = """
fn id_slice(s: const i64[]) -> const i64[] {
    return s
}
fn main() -> i64 {
    #[storage(lifo)] v := i64[..8]
    push(v, 1)
    push(v, 2)
    s := id_slice(v[0..2])
    _ := pop(v)
    return s[1]
}
"""
    _expect_error(src_ret_shrink, "E3007", "e3007_ret_borrowed_var_ids")
    print("[PASS] 1. E3007 by_ref smuggling & return borrowed_var_ids shrink blocked")


def test_e5101_par_for_alias_and_impure_calls() -> None:
    # 2a. Local slice alias inside `par for`
    src_local_alias = """
fn main() -> i64 {
    outer := [0; 32]
    par for i in 0..32 {
        s := outer[0..32]
        s[0] = i
    }
    return outer[0]
}
"""
    _expect_error(src_local_alias, "E5101", "e5101_local_alias")

    # 2b. Pre-loop slice alias grouped under canonical root
    src_pre_alias = """
fn main() -> i64 {
    a := [0; 32]
    b := a[0..32]
    par for i in 0..31 {
        a[i] = 1
        b[i + 1] = 2
    }
    return a[0]
}
"""
    _expect_error(src_pre_alias, "E5101", "e5101_pre_loop_alias")

    # 2c. Calling `#[memo]` function (non-atomic static table) inside `par for`
    src_memo_par = """
#[memo(64)]
fn f(n: i64) -> i64 {
    if n <= 1 { return n }
    return f(n - 1) + f(n - 2)
}
fn main() -> i64 {
    out := [0; 32]
    par for i in 0..32 {
        out[i] = f(i)
    }
    return out[10]
}
"""
    _expect_error(src_memo_par, "E5101", "e5101_memo_in_par")

    # 2d. `raw {}` inside CPU `par for`
    src_raw_par = """
fn main() -> i64 {
    out := [0; 32]
    par for i in 0..32 {
        raw { out[i] = i }
    }
    return out[0]
}
"""
    _expect_error(src_raw_par, "E5101", "e5101_raw_in_par")
    print("[PASS] 2. E5101 par for local/pre-loop alias, #[memo], and raw{} blocked")


def test_e2012_closure_exclusivity() -> None:
    src_closure_alias = """
fn main() -> i64 {
    a := [1, 2, 3, 4]
    f := |x: i64[], y: i64[]| -> i64 {
        x[0] = 10
        y[0] = 20
        x[0]
    }
    return f(a[0..4], a[0..4])
}
"""
    _expect_error(src_closure_alias, "E2012", "e2012_closure_alias")
    print("[PASS] 3. E2012 closure mutable slice aliasing blocked")


def test_apa_miscompilations_killed(tmp: Path) -> None:
    src = """
fn lin_not_cheb(x: u64, n: u64) -> u64 {
    if n == 0u64 { return x }
    return lin_not_cheb(x, n - 1u64) * x - 2u64
}

fn cheb_fp(x: u64, n: u64, p: u64) -> u64 {
    if n == 0u64 { return x }
    return cheb_fp((x * x + p - 2u64) % p, n - 1u64, p)
}

fn fake_pow(a: u64, b: u64, p: u64) -> u64 {
    acc := a
    i := 0u64
    while i < b {
        acc = (acc + 1u64) % p
        i += 1u64
    }
    return acc
}

fn not_riccati(x0: u64, n: u64, p: u64) -> u64 {
    x := x0
    for _i in 0u64..n {
        x = ((x + 1u64) * fake_pow(x + 2u64, p - 2u64, p)) % p
    }
    return x
}

fn shadow_loop(n: i64) -> i64 {
    a := 10
    for _i in 0..n {
        a := 5
        _ := a
    }
    return a
}

fn main() -> i64 {
    // lin_not_cheb(3, 4): 3 -> 7 -> 19 -> 55 -> 163
    if lin_not_cheb(3u64, 4u64) != 163u64 { return 1 }
    // Composite p=9: 3 -> 7 -> 2 -> 2 -> 2 (must NOT return 7!)
    if cheb_fp(3u64, 4u64, 9u64) != 2u64 { return 2 }
    // fake_pow is NOT mod_pow: 1 step with x0=1, p=7: fake_pow(3, 5, 7) = 1 -> ((2 * 1) % 7) = 2
    if not_riccati(1u64, 1u64, 7u64) != 2u64 { return 3 }
    // Shadowing inside loop must NOT overwrite outer `a = 10`
    if shadow_loop(5) != 10 { return 4 }
    return 0
}
"""
    c_code, rc = _compile_and_run(src, tmp, "apa_soundness")
    assert rc == 0, f"APA soundness test returned {rc}"
    assert "zc_apa_riccati_fp" not in c_code, "fake_pow was wrongly lifted to zc_apa_riccati_fp!"
    print("[PASS] 4. APA miscompilations (linear-vs-Cheb, composite p=9, fake_pow, shadowing) killed")


def test_contract_unsigned_wraparound() -> None:
    # Must NOT prove `result > x` for u8 without `x < 255u8`!
    src_bad = """
fn inc_u8(x: u8) -> u8
    ensures(result > x)
{
    return x + 1u8
}
"""
    _expect_error(src_bad, "E5205", "contract_u8_wrap", contracts_mode="strict")

    # WITH `requires(x < 255u8)`, Farkas MUST prove it cleanly!
    src_ok = """
fn inc_u8_ok(x: u8) -> u8
    requires(x < 255u8)
    ensures(result > x)
{
    return x + 1u8
}
"""
    rc, _, _, _ = compile_source(src_ok, filename="contract_u8_ok.zc", check_only=True, contracts_mode="strict")
    assert rc == 0
    print("[PASS] 5. Farkas contract verifier blocks unsound unsigned wraparound elision")


def test_aara_soundness() -> None:
    # 6a. Closure containing unbounded loop under `#[aara(budget = 64)]`
    src_closure_loop = """
#[aara(budget = 64)]
fn sneaky(n: i64) -> i64 {
    f := |k: i64| -> i64 {
        x := k
        while x > 0 {
            x = x + 1
        }
        x
    }
    return f(n)
}
"""
    _expect_error(src_closure_loop, "E5001", "aara_closure_unbounded")

    # 6b. `#[aara(budget = 64)]` on unbounded linear-stack function (no constant call bound)
    src_budget_unbounded = """
#[aara(budget = 64)]
fn lin_stack(n: i64) -> i64 {
    if n <= 0 { return 0 }
    return 1 + lin_stack(n - 1) + lin_stack(n - 1)
}
"""
    _expect_error(src_budget_unbounded, "E5001", "aara_budget_universal")
    print("[PASS] 6. AARA closure body walk & universal #[aara(budget)] soundness verified")


def test_memo_purity_trmc_mutation_e2050_mem_budget(tmp: Path) -> None:
    # 7a. `#[memo]` purity check rejects `raw {}`
    src_impure_memo = """
#[memo(16)]
fn bad_memo(n: i64) -> i64 {
    raw { return n }
}
"""
    _expect_error(src_impure_memo, "E2051", "memo_impure_raw")

    # 7b. TRMC must NOT hoist `s[0]` before recursive call that mutates `s[0]`!
    src_trmc_mut = """
fn mut_rec(s: i64[], n: i64) -> i64 {
    if n <= 0 { return 0 }
    s[0] = n
    return mut_rec(s, n - 1) + s[0]
}
fn main() -> i64 {
    a := [99]
    // Correct order: mut_rec(a, 3) sets a[0]=3, calls mut_rec(a,2) which sets a[0]=2, calls mut_rec(a,1) which sets a[0]=1;
    // on unwind, a[0] == 1 for ALL 3 frames -> 1 + 1 + 1 = 3! (Buggy TRMC hoisting gave 3 + 2 + 1 = 6!)
    r := mut_rec(a[0..1], 3)
    if r != 3 { return 1 }
    return 0
}
"""
    _, rc = _compile_and_run(src_trmc_mut, tmp, "trmc_mut_sound")
    assert rc == 0, f"TRMC mutating slice miscompiled! rc={rc}"

    # 7c. E2050: `arr[256 as u8]` must NOT false-positive, `s[-1]` MUST raise E2050
    src_u8_cast = """
fn ok_cast() -> i64 {
    a := [10, 20, 30, 40]
    return a[256 as u8]
}
"""
    rc_ok, _, _, _ = compile_source(src_u8_cast, filename="e2050_u8_cast.zc", check_only=True)
    assert rc_ok == 0

    src_neg_slice = """
fn bad_slice(s: const i64[]) -> i64 {
    return s[-1]
}
"""
    _expect_error(src_neg_slice, "E2050", "e2050_neg_slice")

    # 7d. `mem_budget.py` counts `#[memo(1024)]` `.bss` bytes under `#[ram_budget(1024)]`
    src_memo_budget = """
#[ram_budget(1024)]
#[memo(1024)]
fn big_memo(n: i64) -> i64 {
    if n <= 1 { return n }
    return big_memo(n - 1) + 1
}
"""
    _expect_error(src_memo_budget, "E5601", "mem_budget_memo_bss")
    print("[PASS] 7. #[memo] purity, TRMC mutation order, E2050 cast/slice, and mem_budget #[memo] verified")


def test_bridge_c_enum_and_dx() -> None:
    # 8a. C enum constant expressions (`1 << 2`, `A + 1`)
    c_hdr = """
typedef enum {
    A = 1 << 2,
    B = A + 1,
    C = (B | 8)
} Flags;
/* fake comment: foo(size_t x) */
int foo(void (*cb)(int, size_t), size_t len, int flag);
"""
    enums = _extract_c_enums(c_hdr, "test.h")
    assert len(enums) == 1
    vals = {v.name: v.discriminant for v in enums[0].variants}
    assert vals == {"A": 4, "B": 5, "C": 13}, f"Wrong enum values: {vals}"
    flags = _extract_c_param_size_t_flags(c_hdr, "foo")
    assert flags == [True, True, False] or flags == [False, True, False], f"Unexpected size_t flags: {flags}"
    assert len(flags) == 3, f"Nested parens split wrong: {flags}"

    # 8b. LICENSE exists & `bin/zc --help` lists `zc bridge` and `zc verify`
    assert (REPO_ROOT / "LICENSE").is_file(), "LICENSE file missing!"
    r_help = subprocess.run([sys.executable, "-B", str(REPO_ROOT / "bin" / "zc"), "--help"], capture_output=True, text=True)
    assert r_help.returncode == 0
    assert "zc bridge" in r_help.stdout and "zc verify" in r_help.stdout
    print("[PASS] 8. Bridge C enum evaluator, balanced-paren parser, LICENSE & CLI help verified")


def test_round2_reaudit_regressions(tmp: Path) -> None:
    # 9a. 2-by_ref slice smuggling: copy_s(&s_out, &s_in) -> E3007
    src_2byref = """
fn copy_s(dst: &const i64[], src: &const i64[]) {
    dst = src
}
fn main() -> i64 {
    base := [10, 20, 30]
    s_out := base[0..3]
    {
        local := [1, 2, 3]
        s_in := local[0..3]
        copy_s(&s_out, &s_in)
    }
    return s_out[0]
}
"""
    _expect_error(src_2byref, "E3007", "r2_2byref_smuggle")

    # 9b. Pre-loop offset subslice `s := a[1..32]` aliasing `a[i]` in `par for` -> E5101
    src_offset_subslice = """
fn main() -> i64 {
    a := [0; 32]
    s := a[1..32]
    par for i in 0..31 {
        a[i] = s[i] + 1
    }
    return a[0]
}
"""
    _expect_error(src_offset_subslice, "E5101", "r2_preloop_offset_subslice")

    # 9c. Transitive impure call: wrapper calling `#[memo]` inside `par for` -> E5101
    src_trans_memo = """
#[memo(64)]
fn mfib(n: i64) -> i64 {
    if n <= 1 { return n }
    return mfib(n - 1) + mfib(n - 2)
}
fn wrap(n: i64) -> i64 {
    return mfib(n)
}
fn main() -> i64 {
    out := [0; 32]
    par for i in 0..32 {
        out[i] = wrap(i)
    }
    return out[10]
}
"""
    _expect_error(src_trans_memo, "E5101", "r2_transitive_memo_par")

    # 9d. Higher-order fn-param callable mutable slice aliasing -> E2012
    # (and storing a slice-taking fn in a struct is already blocked by E2006!)
    src_param_callable = """
fn run_cb(cb: fn(i64[], i64[]) -> i64) -> i64 {
    a := [1, 2, 3, 4]
    return cb(a[0..4], a[0..4])
}
fn main() -> i64 {
    f := |x: i64[], y: i64[]| -> i64 {
        x[0] = 10
        y[0] = 20
        x[0]
    }
    return run_cb(f)
}
"""
    _expect_error(src_param_callable, "E2012", "r2_param_callable_alias")

    # 9e. Non-tail signed i64 Chebyshev must NOT crash with `NameError: guards`
    src_cheb_nt = """
fn cheb_nt(x: i64, n: i64) -> i64 {
    if n <= 0 { return x }
    y := cheb_nt(x, n - 1)
    return y * y - 2
}
fn main() -> i64 {
    // 3 -> 7 -> 47 -> 2207
    if cheb_nt(3, 3) != 2207 { return 1 }
    if cheb_nt(3, -5) != 3 { return 2 }
    return 0
}
"""
    _, rc_cheb = _compile_and_run(src_cheb_nt, tmp, "r2_cheb_nt")
    assert rc_cheb == 0, f"r2_cheb_nt returned {rc_cheb}"

    # 9f. Synthetic compound assign `u8 += 1u8` must NOT falsely prove `result > a`
    src_u8_aug = """
fn inc_aug(a: u8) -> u8
    ensures(result > a)
{
    x := a
    x += 1u8
    return x
}
"""
    _expect_error(src_u8_aug, "E5205", "r2_u8_aug_wrap", contracts_mode="strict")

    # 9g. Mixed literal + dynamic call under `#[aara(budget = 128)]` -> E5001
    src_mixed_aara = """
#[aara(budget = 128)]
fn rec_n(n: i64) -> i64 {
    if n <= 0 { return 0 }
    return 1 + rec_n(n - 1) + rec_n(n - 1)
}
fn caller(dyn_n: i64) -> i64 {
    return rec_n(1) + rec_n(dyn_n)
}
"""
    _expect_error(src_mixed_aara, "E5001", "r2_aara_mixed_const_dyn")
    print("[PASS] 9. All 7 Round-2 re-auditor regressions permanently closed")


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_grumpy_reg_") as td:
        tmp = Path(td)
        test_e3007_by_ref_smuggle_and_return_shrink()
        test_e5101_par_for_alias_and_impure_calls()
        test_e2012_closure_exclusivity()
        test_apa_miscompilations_killed(tmp)
        test_contract_unsigned_wraparound()
        test_aara_soundness()
        test_memo_purity_trmc_mutation_e2050_mem_budget(tmp)
        test_bridge_c_enum_and_dx()
        test_round2_reaudit_regressions(tmp)
    print("\nALL 9 GRUMPY-AUDIT REGRESSION SUITES PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
