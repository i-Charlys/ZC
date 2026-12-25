#!/usr/bin/env python3
"""Regression tests for standalone examples/01..07 and README.md ingest_frame snippet."""
from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"
CSRC_DIR = ROOT / "csrc"


def test_examples_01_to_07_run_without_manual_flags() -> None:
    examples = sorted((ROOT / "examples").glob("0[1-7]_*.zc"))
    assert len(examples) == 7, f"expected 7 examples, found {len(examples)}"
    for ex in examples:
        res = subprocess.run(
            [sys.executable, "-B", str(ZC_BIN), str(ex), "--run"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert res.returncode == 0, (
            f"{ex.name} failed (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )


def test_04_parallel_chan_ubsan_and_clang() -> None:
    ex = ROOT / "examples" / "04_parallel_chan.zc"
    expected_lines = [
        "par_prod_sum: 100",
        "par_cons_sum: 310",
        "pair_sent_cnt: 3",
        "pair_acc: 6600",
        "nb_empty_ok: 1",
        "nb_val: 84",
    ]
    modes: list[list[str]] = [["--sanitize", "ubsan", "--run"]]
    if shutil.which("clang"):
        modes.append(["--cc", "clang", "--run"])
    for extra in modes:
        res = subprocess.run(
            [sys.executable, "-B", str(ZC_BIN), str(ex), *extra],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=90,
        )
        assert res.returncode == 0, (
            f"{ex.name} ({' '.join(extra)}) failed (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
        for line in expected_lines:
            assert line in res.stdout, (
                f"{ex.name} ({' '.join(extra)}) missing `{line}` in:\n{res.stdout}"
            )


def test_parallel_shared_region_backed_lifo_and_overlap_check() -> None:
    zc_src = """\
fn make_arr() -> i64[..] {
    out := i64[..4]
    for i in 0..4 {
        out.push((i + 1) * 10)
    }
    out
}

fn main() -> i64 {
    const arr := make_arr()
    let (s1, s2): (i64, i64) = parallel(
        {
            a := 0
            for i in 0..4 {
                a = a + arr[i]
            }
            a
        },
        {
            b := 0
            for i in 0..4 {
                b = b + arr[i] * 2
            }
            b
        },
        arr,
    )
    if s1 == 100 && s2 == 200 {
        return 0
    }
    return 1
}
"""
    with tempfile.TemporaryDirectory() as td:
        tdp = pathlib.Path(td)
        src = tdp / "region_shared_par.zc"
        out_c = tdp / "region_shared_par.c"
        src.write_text(zc_src, encoding="utf-8")
        res = subprocess.run(
            [sys.executable, "-B", str(ZC_BIN), str(src), "--emit-c", str(out_c), "--run"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert res.returncode == 0, (
            f"region-backed shared VarArray parallel failed (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
        c_code = out_c.read_text(encoding="utf-8")
        assert "stack_data == NULL" in c_code, "expected stack_data == NULL guard in emitted parallel C11"
        assert "zc_rt_fj_run_pair" in c_code, "expected zc_rt_fj_run_pair in emitted parallel C11"

        cc = shutil.which("gcc") or shutil.which("clang")
        assert cc is not None, "no C11 compiler found"
        c_probe = r"""
#include <assert.h>
#include <stdint.h>
#include <string.h>
#include "zclang_rt.h"

static ZcConcStatus noop_branch(
    ZcParWriteView *wv,
    const ZcParReadView *rv,
    ZcRegionStack *scratch_rs,
    void *user_ctx
) {
    (void)wv; (void)rv; (void)scratch_rs; (void)user_ctx;
    return ZC_CONC_OK;
}

int main(void) {
    uint8_t backing[4096];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, backing, sizeof(backing)) == ZC_RD_OK);
    uint32_t reg = 0u;
    assert(zc_rstack_push(&rs, 2048u, &reg) == ZC_RD_OK);

    ZcRtLifoArray arr;
    memset(&arr, 0, sizeof(arr));
    zc_rt_lifo_init(&arr, &rs, reg, 4u, (uint32_t)sizeof(int64_t));
    assert(arr.stack_data == NULL);
    for (int64_t i = 0; i < 4; ++i) {
        int64_t v = (i + 1) * 10;
        zc_rt_lifo_push_sz(&arr, &v, sizeof(v));
    }
    ZcPackedSlice sh_sl = {0};
    zc_rt_lifo_seal(&arr, &sh_sl);

    /* 1. Disjoint parent cursor + valid sealed region slice -> ZC_CONC_OK */
    ZcDpsCursor cur = {0}, out_l = {0}, out_r = {0};
    assert(zc_rstack_alloc_cursor(&rs, reg, 128u, &cur) == ZC_RD_OK);
    assert(zc_fj_parallel(NULL, &rs, &cur, 64u, true, sh_sl,
                          noop_branch, NULL, noop_branch, NULL, &out_l, &out_r) == ZC_CONC_OK);

    /* 2. Overlapping parent cursor + valid sealed region slice -> ZC_CONC_ERR_OVERLAP */
    ZcDpsCursor cur2 = {0};
    assert(zc_rstack_alloc_cursor(&rs, reg, 128u, &cur2) == ZC_RD_OK);
    ZcPackedSlice overlap_sl = {0};
    overlap_sl.region = cur2.region;
    overlap_sl.gen = cur2.gen;
    overlap_sl.start_off = cur2.start_off;
    overlap_sl.len_bytes = 32u;
    assert(zc_fj_parallel(NULL, &rs, &cur2, 64u, true, overlap_sl,
                          noop_branch, NULL, noop_branch, NULL, &out_l, &out_r) == ZC_CONC_ERR_OVERLAP);

    /* 3. Stale gen==0 slice with has_shared=true -> ZC_CONC_ERR_REGION */
    ZcPackedSlice stale_sl = {0};
    assert(zc_fj_parallel(NULL, &rs, &cur2, 64u, true, stale_sl,
                          noop_branch, NULL, noop_branch, NULL, &out_l, &out_r) == ZC_CONC_ERR_REGION);
    return 0;
}
"""
        probe_c = tdp / "fj_region_probe.c"
        probe_bin = tdp / "fj_region_probe"
        probe_c.write_text(c_probe, encoding="utf-8")
        r_cc = subprocess.run(
            [
                cc, "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                "-UNDEBUG", "-fsanitize=undefined", "-fno-sanitize-recover=all",
                f"-I{CSRC_DIR}", str(probe_c), "-pthread", "-lm", "-o", str(probe_bin),
            ],
            capture_output=True,
            text=True,
        )
        assert r_cc.returncode == 0, f"probe compile failed:\n{r_cc.stderr}"
        r_run = subprocess.run([str(probe_bin)], capture_output=True, text=True, timeout=30)
        assert r_run.returncode == 0, f"probe run failed (rc={r_run.returncode}):\n{r_run.stderr}"


def test_readme_ingest_frame_snippet_compiles_with_errdefer() -> None:
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    m = re.search(r"```zc\n(.*?fn ingest_frame.*?)```", readme, re.DOTALL)
    assert m is not None, "could not locate `ingest_frame` ```zc snippet in README.md"
    snippet = m.group(1)
    assert "errdefer" in snippet and "vvec_close(vec)" in snippet, (
        "README.md `ingest_frame` snippet must close `vec` via `errdefer { vvec_close(vec) }`"
    )
    with tempfile.TemporaryDirectory() as td:
        src = pathlib.Path(td) / "readme_snippet.zc"
        src.write_text(snippet + "\nfn main() -> i64 { 0 }\n", encoding="utf-8")
        res = subprocess.run(
            [sys.executable, "-B", str(ZC_BIN), str(src), "--check"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert res.returncode == 0, (
            f"README.md ingest_frame snippet failed `zc check` (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )


if __name__ == "__main__":
    tests = [
        test_examples_01_to_07_run_without_manual_flags,
        test_04_parallel_chan_ubsan_and_clang,
        test_parallel_shared_region_backed_lifo_and_overlap_check,
        test_readme_ingest_frame_snippet_compiles_with_errdefer,
    ]
    for t in tests:
        t()
        print(f"PASS {t.__name__}")
    print(f"ALL {len(tests)}/{len(tests)} PASSED")
