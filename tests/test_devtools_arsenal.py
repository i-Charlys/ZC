"""End-to-end tests for ZClang's integrated 24+ tool diagnostic, formal, fuzzing, and micro-arch arsenal (`zc devtools`)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zclang.devtools import (
    clean_asm_for_mca,
    parse_alive_tv_summary,
    parse_frama_c_alarms,
    parse_opt_yaml_missed,
    parse_stack_usage,
    probe_all_devtools,
    shifted_u32_diff_fits_i32,
)

BIN_ZC = str(ROOT / "bin" / "zc")
STRICT = os.environ.get("ZC_DEVTOOLS_STRICT") == "1"


def _run(cmd: list[str], *, check: bool = True, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    r = subprocess.run(cmd, capture_output=True, text=True, check=False, cwd=str(ROOT), timeout=timeout)
    if check and r.returncode != 0:
        raise AssertionError(
            f"command failed (rc={r.returncode}): {' '.join(cmd)}\nSTDOUT:\n{r.stdout[-1200:]}\nSTDERR:\n{r.stderr[-1200:]}"
        )
    return r


def _run_json(cmd: list[str], *, expect_ok: bool = True, timeout: int = 120) -> dict[str, Any]:
    r = _run(cmd, check=False, timeout=timeout)
    if expect_ok and r.returncode != 0:
        raise AssertionError(
            f"expected rc=0, got {r.returncode}: {' '.join(cmd)}\nSTDOUT:\n{r.stdout[-1200:]}\nSTDERR:\n{r.stderr[-1200:]}"
        )
    if not expect_ok and r.returncode == 0:
        raise AssertionError(f"expected non-zero rc, got 0: {' '.join(cmd)}\nSTDOUT:\n{r.stdout[-1200:]}")
    try:
        return dict(json.loads(r.stdout))
    except json.JSONDecodeError as exc:
        raise AssertionError(
            f"invalid JSON from {' '.join(cmd)} (rc={r.returncode}): {exc}\nSTDOUT:\n{r.stdout[-1200:]}\nSTDERR:\n{r.stderr[-1200:]}"
        ) from exc


def test_pure_parsers_and_math() -> None:
    assert shifted_u32_diff_fits_i32(4, -1) is True
    assert shifted_u32_diff_fits_i32(2, 536870912) is True
    assert shifted_u32_diff_fits_i32(2, -536870912) is True
    assert shifted_u32_diff_fits_i32(1, -1) is False
    assert shifted_u32_diff_fits_i32(1, 1) is False
    assert shifted_u32_diff_fits_i32(-1, 0) is False
    al = parse_alive_tv_summary(
        "Summary:\n  1 correct transformations\n  0 incorrect transformations\n  0 failed-to-prove transformations\n  0 Alive2 errors\n"
    )
    assert al["ok"] is True and al["correct"] == 1
    assert parse_alive_tv_summary("Summary:\n  0 correct transformations\n  1 incorrect transformations\n")["ok"] is False
    assert len(parse_frama_c_alarms("[eva:alarm] foo.c:4: Warning: signed overflow")) == 1
    assert clean_asm_for_mca(["movl %eax, %ebx", "notrack jmp *%rax"], for_uica=True).strip() == "movl %eax, %ebx"
    yp = parse_opt_yaml_missed(
        "--- !Missed\nPass: gvn\nName: LoadClobbered\nFunction: hot\nArgs:\n  - ClobberedBy: store\n--- !Missed\nPass: regalloc\nName: SpillReloadCopies\nFunction: hot\nArgs:\n  - NumSpills: '3'\n  - NumReloads: '5'\n"
    )
    assert yp["clobbered_by"]["store"] == 1 and yp["spills"][0]["NumSpills"] == 3
    with tempfile.TemporaryDirectory() as td:
        su = Path(td) / "a.su"
        su.write_text("a.c:1:1:big\t1024\tstatic\na.c:2:1:tiny\t16\tstatic\n", encoding="utf-8")
        parsed_su = parse_stack_usage(su)
        assert parsed_su[0]["bytes"] == 1024 and parsed_su[1]["bytes"] == 16
    print("PASS test_pure_parsers_and_math")


def test_status_and_doctor() -> None:
    st = _run_json([BIN_ZC, "devtools", "status", "--json"])
    assert "tools" in st and st["total_count"] >= 24
    if STRICT:
        missing = [k for k, v in st["tools"].items() if not v["found"]]
        assert not missing, f"STRICT mode missing devtools: {missing}"
        assert st["ok"] is True
    doc = _run_json([BIN_ZC, "doctor", "--json"])
    assert "devtools" in doc and doc["devtools"]["total_count"] == st["total_count"]
    print(f"PASS test_status_and_doctor ({st['found_count']}/{st['total_count']} tools)")


def _need(tools: dict[str, dict[str, Any]], *names: str) -> bool:
    missing = [n for n in names if not tools.get(n, {}).get("found")]
    if missing:
        if STRICT:
            raise AssertionError(f"STRICT mode missing required tools: {missing}")
        print(f"SKIP (missing {missing})")
        return False
    return True


def test_egraph_and_superopt(tools: dict[str, dict[str, Any]]) -> None:
    if _need(tools, "egglog"):
        eg = _run_json([BIN_ZC, "devtools", "egraph", "--expr", "mul2_add0", "--json"])
        assert eg["engine"] == "egglog" and eg["improved"] is True
        print(f"PASS test_egraph (egglog cost {eg['cost_before']} -> {eg['cost_after']})")
    if _need(tools, "z3", "cvc5", "alive-tv", "clang-20"):
        so = _run_json([BIN_ZC, "devtools", "superopt", "--spec", "clear_lowest_set_bit", "--verify-alive", "--json"])
        assert so["synthesized"] == "x & (x - 1)" and so["z3_unsat"] is True and so["cvc5_unsat"] is True
        assert so["alive_tv"]["ok"] is True
        print("PASS test_superopt (Z3-CEGIS + cvc5 + alive-tv)")


def test_alive_tv_and_smt(tools: dict[str, dict[str, Any]]) -> None:
    if _need(tools, "z3", "cvc5"):
        for rule in ("shift-diff-i32", "masked-dispatch", "prep-fastpath"):
            sm = _run_json([BIN_ZC, "devtools", "smt-prove", "--rule", rule, "--solver", "both", "--json"])
            assert sm["verdicts"] == {"z3": "unsat", "cvc5": "unsat"}
        print("PASS test_smt_prove (z3 + cvc5 on 3 v15 rules)")
    if _need(tools, "alive-tv", "clang-20"):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td)
            s_ok = wd / "ok_s.c"
            t_ok = wd / "ok_t.c"
            s_ok.write_text(
                "#include <stdint.h>\nextern void trap(void);\nint32_t f(uint32_t a, uint32_t b){ int32_t q=(int32_t)(((int64_t)a-(int64_t)b)>>4); int32_t r; if(__builtin_sub_overflow(q,1,&r)){trap();return 0;} return r; }\n",
                encoding="utf-8",
            )
            t_ok.write_text(
                "#include <stdint.h>\nextern void trap(void);\nint32_t f(uint32_t a, uint32_t b){ return (int32_t)(((int64_t)a-(int64_t)b)>>4) - 1; }\n",
                encoding="utf-8",
            )
            res_ok = _run_json([BIN_ZC, "devtools", "alive-tv", str(s_ok), str(t_ok), "--json"], expect_ok=True)
            assert res_ok["correct"] == 1
            # Negative control: >>1 - 1 CAN overflow i32 and MUST be rejected by alive-tv!
            s_bad = wd / "bad_s.c"
            t_bad = wd / "bad_t.c"
            s_bad.write_text(
                "#include <stdint.h>\nextern void trap(void);\nint32_t f(uint32_t a, uint32_t b){ int32_t q=(int32_t)(((int64_t)a-(int64_t)b)>>1); int32_t r; if(__builtin_sub_overflow(q,1,&r)){trap();return 0;} return r; }\n",
                encoding="utf-8",
            )
            t_bad.write_text(
                "#include <stdint.h>\nextern void trap(void);\nint32_t f(uint32_t a, uint32_t b){ return (int32_t)(((int64_t)a-(int64_t)b)>>1) - 1; }\n",
                encoding="utf-8",
            )
            res_bad = _run_json([BIN_ZC, "devtools", "alive-tv", str(s_bad), str(t_bad), "--json"], expect_ok=False)
            assert res_bad["incorrect"] >= 1 or res_bad["failed_to_prove"] >= 1
        print("PASS test_alive_tv (positive + negative control)")


def test_cbmc_and_frama_c(tools: dict[str, dict[str, Any]]) -> None:
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        ok_c = wd / "ok.c"
        ok_c.write_text(
            "#include <stdint.h>\nint main(void){ int32_t a[4]={1,2,3,4}; int32_t s=0; for(int i=0;i<4;++i) s+=a[i]; return s==10 ? 0 : 1; }\n",
            encoding="utf-8",
        )
        bad_c = wd / "bad.c"
        bad_c.write_text(
            "#include <stdint.h>\nint main(void){ int32_t x=2147483647; int32_t y=1; return (x+y)>0 ? 0 : 1; }\n",
            encoding="utf-8",
        )
        if _need(tools, "cbmc"):
            _run_json([BIN_ZC, "devtools", "cbmc", str(ok_c), "--json"], expect_ok=True)
            _run_json([BIN_ZC, "devtools", "cbmc", str(bad_c), "--json"], expect_ok=False)
            print("PASS test_cbmc (positive + negative control)")
        if _need(tools, "frama-c"):
            bad_fc = wd / "bad_fc.c"
            bad_fc.write_text(
                "int main(void){ int u; int r = u + 1; return r; }\n",
                encoding="utf-8",
            )
            _run_json([BIN_ZC, "devtools", "frama-c", str(ok_c), "--json"], expect_ok=True)
            res_fc_bad = _run_json([BIN_ZC, "devtools", "frama-c", str(bad_fc), "--json"], expect_ok=False)
            assert res_fc_bad["alarm_count"] >= 1
            print("PASS test_frama_c (positive 0 alarms + negative control caught)")


def test_sanitizers_and_arm64(tools: dict[str, dict[str, Any]]) -> None:
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        zc_file = wd / "opt_arm.zc"
        zc_file.write_text(
            'import "std/opt_soa"\n'
            "fn main() -> i64 {\n"
            "    ob: ?bool := Some(true)\n"
            "    if (ob ?? false) != true => return 1\n"
            "    if popcount_u64(0xF0F0F0F0u64) != 16u64 => return 2\n"
            "    p := opt_prot_i64_some(123456789i64, 1u8, 2u8, 7u32)\n"
            "    p.val = i64(u64(p.val) ^ (1u64 << 19u64))\n"
            "    (st, rv) := opt_prot_i64_read(&p)\n"
            "    if st != 1u8 || (rv ?? 0i64) != 123456789i64 => return 3\n"
            "    return 0\n"
            "}\n",
            encoding="utf-8",
        )
        if _need(tools, "clang-20"):
            _run_json([BIN_ZC, "devtools", "sanitize", str(zc_file), "--mode", "asan-ubsan", "--cc", "both", "--json"], expect_ok=True)
            _run_json([BIN_ZC, "devtools", "sanitize", str(zc_file), "--mode", "msan", "--json"], expect_ok=True)
            _run_json([BIN_ZC, "devtools", "sanitize", str(zc_file), "--mode", "tsan", "--json"], expect_ok=True)
            # Negative control: MSan catches uninitialized read!
            bad_msan = wd / "bad_msan.c"
            bad_msan.write_text(
                "#include <stdio.h>\nint main(void){ int a[4]; a[0] = 1; volatile int idx = 2; return a[idx] ? 1 : 2; }\n",
                encoding="utf-8",
            )
            _run_json([BIN_ZC, "devtools", "sanitize", str(bad_msan), "--mode", "msan", "--json"], expect_ok=False)
            print("PASS test_sanitizers (GCC/Clang ASan+UBSan, Clang MSan+neg-ctrl, TSan)")
        if _need(tools, "qemu-aarch64"):
            a64 = _run_json([BIN_ZC, "devtools", "arm64-check", str(zc_file), "--json"], expect_ok=True)
            assert a64["x86_rc"] == 0 and a64["arm64_rc"] == 0 and a64["stdout_match"] is True
            print("PASS test_arm64_check (x86-64 == qemu-aarch64 on opt_soa SECDED73 + ?bool + popcount_u64)")


def test_autopsy_mca_opt_layout_bench(tools: dict[str, dict[str, Any]]) -> None:
    with tempfile.TemporaryDirectory() as td:
        wd = Path(td)
        ref_c = wd / "ref.c"
        ref_c.write_text(
            "#include <stdio.h>\n#include <stdint.h>\n"
            "__attribute__((noinline)) uint64_t hot_sum(uint64_t n){ uint64_t s=0; for(uint64_t i=0;i<n;++i) s+=(i*3u)^7u; return s; }\n"
            "int main(void){ printf(\"%llu\\n\", (unsigned long long)hot_sum(200000u)); return 0; }\n",
            encoding="utf-8",
        )
        tgt_zc = wd / "tgt.zc"
        tgt_zc.write_text(
            "fn hot_sum(n: u64) -> u64 {\n"
            "    s: u64 := 0u64\n"
            "    for i in 0u64..n {\n"
            "        s = s +% ((i *% 3u64) ^ 7u64)\n"
            "    }\n"
            "    return s\n"
            "}\n"
            "fn main() -> i64 {\n"
            "    if hot_sum(50000u64) == 0u64 => return 1\n"
            "    return 0\n"
            "}\n",
            encoding="utf-8",
        )
        # Match stdout identically between ref_c and tgt_zc
        ref_c.write_text(
            "#include <stdint.h>\nstruct Pair { uint32_t a; uint8_t b; uint64_t c; };\n"
            "__attribute__((noinline)) uint64_t hot_sum(uint64_t n){ uint64_t s=0; for(uint64_t i=0;i<n;++i) s+=(i*3u)^7u; return s; }\n"
            "__attribute__((noinline)) uint64_t read_pair(const struct Pair *p){ return p->a + p->b + p->c; }\n"
            "int main(void){ struct Pair p={1,2,hot_sum(50000u)}; return read_pair(&p) == 0u ? 1 : 0; }\n",
            encoding="utf-8",
        )
        if _need(tools, "valgrind"):
            au = _run_json([BIN_ZC, "devtools", "autopsy", str(ref_c), str(tgt_zc), "--fn", "zc_fn_hot_sum", "--json"], expect_ok=True)
            assert au["stdout_match"] is True and au["target"]["summary"]["Ir"] > 0
            assert au["zc_line_attribution"] is True
            print(f"PASS test_autopsy (Valgrind Ir={au['target']['summary']['Ir']:,d}, #line zc={au['zc_line_attribution']})")
        if _need(tools, "llvm-mca", "uiCA"):
            b1 = wd / "b1"
            b2 = wd / "b2"
            _run(["gcc", "-std=c11", "-O3", "-march=native", "-g", str(ref_c), "-o", str(b1)])
            _run(["gcc", "-std=c11", "-O0", "-g", str(ref_c), "-o", str(b2)])
            mc = _run_json([BIN_ZC, "devtools", "mca", str(b1), "--fn", "hot_sum", "--json"], expect_ok=True)
            assert mc["llvm_mca"]["rthroughput"] > 0 and mc["uiCA"]["cycles_per_iter"] > 0
            print(f"PASS test_mca (llvm-mca RT={mc['llvm_mca']['rthroughput']}, uiCA={mc['uiCA']['cycles_per_iter']})")
            if _need(tools, "pahole", "bloaty"):
                ly = _run_json([BIN_ZC, "devtools", "layout", str(b1), "--base", str(b2), "--struct", "Pair", "--json"], expect_ok=True)
                assert "Pair" in ly["pahole_excerpt"] and ".text" in ly["bloaty_sections"]
                print("PASS test_layout (pahole + bloaty)")
            if _need(tools, "hyperfine", "perf"):
                bn = _run_json([BIN_ZC, "devtools", "bench", str(b1), str(b2), "--runs", "3", "--warmup", "1", "--json"], expect_ok=True)
                assert len(bn["hyperfine"]["results"]) == 2
                print(f"PASS test_bench (hyperfine + perf, PMU={bn['rr_pmu_supported']})")
        if _need(tools, "clang-20", "opt-viewer"):
            op = _run_json([BIN_ZC, "devtools", "opt-remarks", str(ref_c), "--fn", "hot_sum", "--json"], expect_ok=True)
            assert "clang_opt" in op and "top_stack_frames" in op
            print("PASS test_opt_remarks (Clang .opt.yaml + opt-stats + GCC -fopt-info-missed + -fstack-usage)")


def test_fuzz_reduce_and_wire(tools: dict[str, dict[str, Any]]) -> None:
    if _need(tools, "csmith", "yarpgen"):
        fd = _run_json([BIN_ZC, "devtools", "fuzz-diff", "--engine", "both", "--seeds", "2", "--json"], expect_ok=True)
        assert not fd["miscompiles"], f"Miscompiles found: {fd['miscompiles']}"
        print(f"PASS test_fuzz_diff ({fd['engines']})")
    if _need(tools, "cvise", "creduce"):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td)
            bad = wd / "big.c"
            bad.write_text(
                "int unused0(int x){return x+1;}\n"
                "int unused1(int x){return x+2;}\n"
                "int unused2(int x){return x+3;}\n"
                "int unused3(int x){return x+4;}\n"
                "int unused4(int x){return x+5;}\n"
                "int unused5(int x){return x+6;}\n"
                "int unused6(int x){return x+7;}\n"
                "int unused7(int x){return x+8;}\n"
                "int trigger_bug(int x){return x*7+13;}\n"
                "int main(void){return trigger_bug(1);}\n",
                encoding="utf-8",
            )
            chk = wd / "chk.sh"
            chk.write_text('#!/usr/bin/env bash\ngrep -q "trigger_bug" "${1:-big.c}"\n', encoding="utf-8")
            chk.chmod(0o755)
            rd = _run_json([BIN_ZC, "devtools", "reduce", str(bad), "--check-cmd", str(chk), "--engine", "cvise", "--json"], expect_ok=True)
            assert rd["reduced_lines"] <= 4 and rd["reduced_bytes"] < rd["orig_bytes"]
            assert shutil.which("creduce") is not None
            print(f"PASS test_reduce (cvise {rd['orig_lines']}L->{rd['reduced_lines']}L, creduce present)")
    if _need(tools, "clang-20", "afl++"):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td)
            h = wd / "fuzz_mmu.c"
            h.write_text(
                "#define _POSIX_C_SOURCE 200809L\n"
                "#include <stdint.h>\n#include <stddef.h>\n#include <string.h>\n"
                '#include "zc_mmu_arena.h"\n'
                "int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {\n"
                "    if (size < 8u) return 0;\n"
                "    uint8_t buf[64];\n"
                "    memset(buf, 0, sizeof(buf));\n"
                "    uint32_t off = (uint32_t)(data[0] % 56u);\n"
                "    uint64_t val = 0u;\n"
                "    memcpy(&val, data, 8u);\n"
                "    zc_mmu_st_u64(buf, off, val);\n"
                "    volatile uint64_t r = zc_mmu_ld_u64(buf, off);\n"
                "    return (r == val) ? 0 : 1;\n"
                "}\n",
                encoding="utf-8",
            )
            fw = _run_json([BIN_ZC, "devtools", "fuzz-wire", str(h), "--runs", "200", "--check-afl", "--json"], expect_ok=True)
            assert fw["afl_compile_ok"] is True
            print("PASS test_fuzz_wire (LibFuzzer 200 runs + AFL++ instrumented build)")


def test_check_compiler(tools: dict[str, dict[str, Any]]) -> None:
    if _need(tools, "ruff", "pyright", "crosshair", "hypothesis"):
        cc = _run_json(
            [
                BIN_ZC,
                "devtools",
                "check-compiler",
                str(ROOT / "zclang" / "devtools.py"),
                "--crosshair-target",
                "zclang.devtools.shifted_u32_diff_fits_i32",
                "--run-hypothesis",
                "--json",
            ],
            expect_ok=True,
        )
        assert cc["checks"]["ruff"]["ok"] is True
        assert cc["checks"]["pyright"]["ok"] is True
        assert cc["checks"]["crosshair"]["ok"] is True
        assert cc["checks"]["hypothesis"]["ok"] is True
        print("PASS test_check_compiler (ruff + pyright + crosshair + hypothesis)")


if __name__ == "__main__":
    test_pure_parsers_and_math()
    _tools = probe_all_devtools()
    test_status_and_doctor()
    test_egraph_and_superopt(_tools)
    test_alive_tv_and_smt(_tools)
    test_cbmc_and_frama_c(_tools)
    test_sanitizers_and_arm64(_tools)
    test_autopsy_mca_opt_layout_bench(_tools)
    test_fuzz_reduce_and_wire(_tools)
    test_check_compiler(_tools)
    assert not (ROOT / "platform.info").exists(), "csmith leaked platform.info into repo root!"
    print("[ALL PASS] test_devtools_arsenal.py")
