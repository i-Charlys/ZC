#!/usr/bin/env python3
"""Comprehensive verification suite for ZC's Open Silicon & GNU Dialect Engine.

Tests:
  1. Lean 4.36.0 seal parity between Python `silicon_dialect.py` and C11 `zcvid_silicon_dialect_gen.h`
  2. Canonical `--strict-syntax` + `zc fmt --check` compilation of `#[silicon_op(...)]`
  3. `E5401` (bad key/effect/arch) and `E5402` (algebraic law contradiction on impure effect)
  4. `par for` Farkas integration: allows pure `#[silicon_op]`, rejects impure `#[silicon_op]` (`E5101`)
  5. `#[deterministic]` integration: rejects impure `#[silicon_op]` (`E5301`)
  6. `--require-proofs` / `--ai-proofs` integration: enforces explicit Frame Rule footprint (`E5206`)
  7. External custom `.json` dialect loading (`fut_npu_dot` + custom GNU builtin) with ZERO compiler edits
  8. Lifting GNU C + inline `asm volatile` + `typeof` + `({ ... })` + `a ?: b` + `case 0 ... 7:` + `likely`/`__builtin_ffs`/`IS_ERR`
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
ZC_BIN = str(REPO_ROOT / "bin" / "zc")
sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift_flat import FlatLifter, lift_c_flat_source
from zclang.c_lift_parser import parse_c_source
from zclang.silicon_dialect import (
    ARCH_IDS,
    EFFECT_BITS,
    LAW_BITS,
    compute_silicon_op_seal,
    load_default_dialects,
)


def run_zc(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run([sys.executable, ZC_BIN, *args], capture_output=True, text=True, timeout=60)


def test_1_lean_seal_parity() -> None:
    with tempfile.TemporaryDirectory() as td:
        hdr = REPO_ROOT / "csrc" / "zcvid_silicon_dialect_gen.h"
        assert hdr.is_file(), f"missing {hdr}"
        c_src = Path(td) / "seal_check.c"
        c_bin = Path(td) / "seal_check"
        py_seal = compute_silicon_op_seal(
            1010, ARCH_IDS["x86_64"], EFFECT_BITS["pure"],
            LAW_BITS["pure"] | LAW_BITS["assoc"] | LAW_BITS["comm"],
            1, 0, 2, 0, 0,
        )
        c_src.write_text(
            f"""
#include <stdio.h>
#include "zcvid_silicon_dialect_gen.h"
int main(void) {{
    ZcSiliconOpDesc d = {{
        ZC_SILICON_MAGIC, ZC_SILICON_VERSION, 1010u, ZC_ARCH_X86_64,
        ZC_EFF_PURE, ZC_SLAW_PURE | ZC_SLAW_ASSOC | ZC_SLAW_COMM,
        1u, 0u, 2u, 0u, 0u, 0u
    }};
    d.seal = zc_silicon_op_seal(&d);
    if (zc_silicon_op_validate(&d, ZC_EFF_PURE, 4u) != 0) return 1;
    printf("0x%08x\\n", d.seal);
    return 0;
}}
""",
            encoding="utf-8",
        )
        subprocess.run(["gcc", "-std=c11", "-O2", "-Werror", f"-I{REPO_ROOT / 'csrc'}", str(c_src), "-o", str(c_bin)], check=True)
        out = subprocess.run([str(c_bin)], capture_output=True, text=True, check=True).stdout.strip()
        assert out == f"0x{py_seal:08x}", (out, f"0x{py_seal:08x}")
    print(f"[PASS] 1. Lean 4 <-> Python seal parity exact ({out})")


def test_2_strict_compile_and_emit() -> None:
    with tempfile.TemporaryDirectory() as td:
        zc_p = Path(td) / "sili_ok.zc"
        c_p = Path(td) / "sili_ok.c"
        zc_p.write_text(
            """#[silicon_op(effects = "pure", laws = "assoc,comm", arch = "any", aara_pages = 0)]
fn hw_xor_mix(a: u32, b: u32) -> u32 {
    return a ^ b
}

#[silicon_op(effects = "mmio", arch = "x86_64", writes = "port[0..1]", aara_pages = 0)]
fn hw_port_stub(v: u8) -> u8 {
    return v
}

fn main() -> i32 {
    x: u32 := hw_xor_mix(0x1234u32, 0x00FFu32)
    y: u8 := hw_port_stub(7u8)
    if x != 0x12CBu32 || y != 7u8 { return 1 }
    return 0
}
""",
            encoding="utf-8",
        )
        r_fmt = run_zc("fmt", "--check", str(zc_p))
        assert r_fmt.returncode == 0, r_fmt.stderr + r_fmt.stdout
        r_cc = run_zc("--strict-syntax", "--emit-c", str(c_p), str(zc_p))
        assert r_cc.returncode == 0, r_cc.stderr + r_cc.stdout
        c_txt = c_p.read_text(encoding="utf-8")
        assert "[ZC @silicon_op seal=0x" in c_txt
        assert "effects=mmio" in c_txt
        assert "laws=assoc,comm" in c_txt
    print("[PASS] 2. #[silicon_op] passes fmt --check, --strict-syntax, and emits sealed C11 metadata")


def test_3_errors_e5401_e5402() -> None:
    with tempfile.TemporaryDirectory() as td:
        bad_key = Path(td) / "bad_key.zc"
        bad_key.write_text(
            """#[silicon_op(effects = "warp_drive")]
fn f(x: u32) -> u32 { return x }
fn main() -> i32 { return i32(f(1u32)) }
""",
            encoding="utf-8",
        )
        r1 = run_zc("--strict-syntax", "--emit-c", str(Path(td) / "o1.c"), str(bad_key))
        assert r1.returncode != 0 and "E5401" in (r1.stderr + r1.stdout), r1.stderr + r1.stdout

        bad_law = Path(td) / "bad_law.zc"
        bad_law.write_text(
            """#[silicon_op(effects = "mmio", laws = "comm,assoc")]
fn f(x: u32) -> u32 { return x }
fn main() -> i32 { return i32(f(1u32)) }
""",
            encoding="utf-8",
        )
        r2 = run_zc("--strict-syntax", "--emit-c", str(Path(td) / "o2.c"), str(bad_law))
        assert r2.returncode != 0 and "E5402" in (r2.stderr + r2.stdout), r2.stderr + r2.stdout
    print("[PASS] 3. E5401 (bad effect) & E5402 (law lie on MMIO) rejected statically")


def test_4_par_for_and_deterministic_and_require_proofs() -> None:
    with tempfile.TemporaryDirectory() as td:
        # 4a. Pure @silicon_op allowed in par for
        par_ok = Path(td) / "par_ok.zc"
        par_ok.write_text(
            """#[silicon_op(effects = "pure", laws = "pure,assoc,comm")]
fn hw_mix(a: u32) -> u32 {
    return a ^ 0x5Au32
}
fn run(dst: u32[]) {
    par for i in 0..dst.len {
        dst[i] = hw_mix(i as u32)
    }
}
fn main() -> i32 {
    buf: u32[8] := [0u32; 8]
    run(buf[0..8])
    if buf[1] != (1u32 ^ 0x5Au32) { return 1 }
    return 0
}
""",
            encoding="utf-8",
        )
        r_ok = run_zc("--strict-syntax", "--emit-c", str(Path(td) / "par_ok.c"), str(par_ok))
        assert r_ok.returncode == 0, r_ok.stderr + r_ok.stdout

        # 4b. Impure MMIO @silicon_op rejected in par for (E5101)
        par_bad = Path(td) / "par_bad.zc"
        par_bad.write_text(
            """#[silicon_op(effects = "mmio", writes = "port[0..1]")]
fn hw_mmio(a: u32) -> u32 { return a }
fn run(dst: u32[]) {
    par for i in 0..dst.len {
        dst[i] = hw_mmio(i as u32)
    }
}
fn main() -> i32 { return 0 }
""",
            encoding="utf-8",
        )
        r_bad = run_zc("--strict-syntax", "--emit-c", str(Path(td) / "par_bad.c"), str(par_bad))
        assert r_bad.returncode != 0 and "E5101" in (r_bad.stderr + r_bad.stdout), r_bad.stderr + r_bad.stdout

        # 4c. Impure @silicon_op rejected in #[deterministic] (E5301)
        det_bad = Path(td) / "det_bad.zc"
        det_bad.write_text(
            """#[silicon_op(effects = "mmio", writes = "port[0..1]")]
fn hw_mmio(a: u32) -> u32 { return a }
#[deterministic]
fn step(x: u32) -> u32 { return hw_mmio(x) }
fn main() -> i32 { return i32(step(1u32)) }
""",
            encoding="utf-8",
        )
        r_det = run_zc("--strict-syntax", "--emit-c", str(Path(td) / "det_bad.c"), str(det_bad))
        assert r_det.returncode != 0 and "E5301" in (r_det.stderr + r_det.stdout), r_det.stderr + r_det.stdout

        # 4d. --require-proofs enforces explicit Frame Rule footprint (E5206)
        req_bad = Path(td) / "req_bad.zc"
        req_bad.write_text(
            """#[silicon_op(effects = "mmio")]
fn hw_unbounded(a: u32) -> u32 { return a }
fn main() -> i32 { return i32(hw_unbounded(1u32)) }
""",
            encoding="utf-8",
        )
        r_req = run_zc("--strict-syntax", "--require-proofs", "--emit-c", str(Path(td) / "req_bad.c"), str(req_bad))
        assert r_req.returncode != 0 and "E5206" in (r_req.stderr + r_req.stdout), r_req.stderr + r_req.stdout
    print("[PASS] 4. par for (pure OK / mmio E5101), #[deterministic] E5301, --require-proofs E5206")


def test_5_custom_external_json_dialect() -> None:
    with tempfile.TemporaryDirectory() as td:
        custom_json = Path(td) / "future_npu.json"
        custom_json.write_text(
            json.dumps({
                "dialect": "future_npu_2030",
                "version": 1,
                "arch": "riscv64",
                "silicon_ops": [{
                    "name": "fut_npu_dot",
                    "op_id": 9001,
                    "effects": ["pure"],
                    "laws": ["pure", "assoc"],
                    "reads_bytes": 64,
                    "writes_bytes": 4,
                    "aara_pages": 0,
                    "asm_patterns": ["npu.dot.v4"],
                    "zc_hint": "npu_dot_product",
                }],
                "gnu_rewrites": [{
                    "name": "__future_builtin_rotl1",
                    "min_args": 1,
                    "max_args": 1,
                    "template": "(((u32({0})) << 1u32) | ((u32({0})) >> 31u32))",
                    "zc_type": "u32",
                    "effects": ["pure"],
                }],
            }),
            encoding="utf-8",
        )
        reg = load_default_dialects([custom_json])
        am = reg.match_asm_template("npu.dot.v4 r1, r2, r3", is_volatile=False)
        assert am.kind == "known_silicon_op" and am.op_name == "riscv64:fut_npu_dot"
        c_src = """
int test_future(unsigned int x) {
    __asm__ volatile("npu.dot.v4 r1, r2, r3");
    return (int)__future_builtin_rotl1(x);
}
int main(void) { return test_future(0x80000001u) == 3 ? 0 : 1; }
"""
        unit = parse_c_source(c_src, filename="future.c")
        lifter = FlatLifter(unit, dialect_paths=[str(custom_json)])
        zc_out = lifter.lift()
        assert "riscv64:fut_npu_dot" in zc_out
        assert "__future_builtin_rotl1" in lifter.dialect_rewrites_used
        zc_p = Path(td) / "future.zc"
        c_p = Path(td) / "future_gen.c"
        bin_p = Path(td) / "future_bin"
        zc_p.write_text(zc_out, encoding="utf-8")
        r = run_zc("--emit-c", str(c_p), str(zc_p))
        assert r.returncode == 0, r.stderr + r.stdout
        subprocess.run(["gcc", "-std=c11", "-O2", f"-I{REPO_ROOT / 'csrc'}", str(c_p), "-o", str(bin_p)], check=True)
        run_res = subprocess.run([str(bin_p)], timeout=10)
        assert run_res.returncode == 0, run_res.returncode
    print("[PASS] 5. Custom external JSON dialect (`fut_npu_dot` + `__future_builtin_rotl1`) lifted & executed (0 compiler edits)")


def test_6_gnu_c_linux_idioms_lifted_and_executed() -> None:
    c_src = """
int classify_byte(int c) {
    switch (c) {
        case '0' ... '9': return 1;
        case 'a' ... 'f': return 2;
        default: return 0;
    }
}
int linux_math(int x, int fallback) {
    int y = x ?: fallback;
    __asm__ volatile("" ::: "memory");
    __asm__ volatile("pause");
    if (likely(y > 0)) {
        return __builtin_ffs((unsigned int)y) + classify_byte('5') + classify_byte('c');
    }
    return IS_ERR(y) ? -1 : 0;
}
int main(void) {
    int r = linux_math(0, 8); /* ffs(8)=4, '5'->1, 'c'->2 => 7 */
    return (r == 7) ? 0 : r;
}
"""
    with tempfile.TemporaryDirectory() as td:
        unit = parse_c_source(c_src, filename="linux_idioms.c")
        lifter = FlatLifter(unit)
        zc_out = lifter.lift()
        assert any(h["kind"] == "compiler_barrier" for h in lifter.silicon_asm_hits), lifter.silicon_asm_hits
        assert any(h["op_name"] == "x86_64:pause" for h in lifter.silicon_asm_hits), lifter.silicon_asm_hits
        zc_p = Path(td) / "li.zc"
        c_p = Path(td) / "li.c"
        bin_p = Path(td) / "li_bin"
        zc_p.write_text(zc_out, encoding="utf-8")
        r = run_zc("--emit-c", str(c_p), str(zc_p))
        assert r.returncode == 0, r.stderr + r.stdout
        subprocess.run(["gcc", "-std=c11", "-O2", f"-I{REPO_ROOT / 'csrc'}", str(c_p), "-o", str(bin_p)], check=True)
        run_res = subprocess.run([str(bin_p)], timeout=10)
        assert run_res.returncode == 0, f"expected exit 0, got {run_res.returncode}"
    print("[PASS] 6. GNU/Linux idioms (`case lo...hi:`, `a ?: b`, `asm volatile`, `likely`, `__builtin_ffs`, `IS_ERR`) lifted & executed")


def main() -> int:
    test_1_lean_seal_parity()
    test_2_strict_compile_and_emit()
    test_3_errors_e5401_e5402()
    test_4_par_for_and_deterministic_and_require_proofs()
    test_5_custom_external_json_dialect()
    test_6_gnu_c_linux_idioms_lifted_and_executed()
    print("=== ALL 6/6 OPEN SILICON & GNU DIALECT PYTHON SUITES PASSED ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
