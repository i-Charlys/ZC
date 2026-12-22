"""Tests for ZC's embedded Valgrind-style shadow-memory runtime (`csrc/zc_memcheck.h` & `zc memcheck`)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = REPO_ROOT / "bin" / "zc"
CSRC_DIR = REPO_ROOT / "csrc"


def _run_zc(*args: str) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT)
    return subprocess.run(
        [sys.executable, str(ZC_BIN), *args],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class TestZcMemcheck(unittest.TestCase):
    def test_c11_shadow_runtime_all_5_bug_classes_ubsan_clean(self) -> None:
        cc = shutil.which("gcc") or shutil.which("clang")
        if not cc:
            self.skipTest("No C11 compiler found")

        c_src = r"""
#define ZC_MEMCHECK 1
#include "zc_memcheck.h"

int main(void) {
    /* 1. Uninitialized read (V-bit = 0) */
    uint8_t *a = (uint8_t *)malloc(16);
    zc_mc_check_read(a + 3, 1, "demo.zc", 10);

    /* 2. Valid write initializes V-bits, then valid read succeeds */
    zc_mc_check_write(a, 16, "demo.zc", 12);
    a[3] = 42;
    zc_mc_check_read(a + 3, 1, "demo.zc", 14);

    /* 3. Heap overflow (out-of-bounds write + redzone corruption) */
    zc_mc_check_write(a + 16, 4, "demo.zc", 17);
    a[16] = 0xAA;

    /* 4. Free + Use-after-free + Double-free */
    free(a);
    zc_mc_check_read(a, 1, "demo.zc", 21);
    free(a);

    /* 5. Intentional leak of 24 bytes */
    uint8_t *leaked = (uint8_t *)calloc(24, 1);
    (void)leaked;
    return 0;
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            src_p = Path(tmp) / "mc_test.c"
            exe_p = Path(tmp) / "mc_test"
            src_p.write_text(c_src, encoding="utf-8")

            comp = subprocess.run(
                [
                    cc,
                    "-std=c11",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=all",
                    f"-I{CSRC_DIR}",
                    str(src_p),
                    "-o",
                    str(exe_p),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(comp.returncode, 0, comp.stderr)

            env = dict(os.environ)
            env["ZC_MEMCHECK_JSON"] = "1"
            env["ZC_MEMCHECK_EXIT_ON_ERR"] = "1"
            run = subprocess.run([str(exe_p)], env=env, capture_output=True, text=True, check=False)
            self.assertEqual(run.returncode, 66, run.stderr)

            # Parse final JSON line
            json_lines = [ln for ln in run.stderr.splitlines() if ln.strip().startswith("{")]
            self.assertTrue(json_lines, run.stderr)
            summary = json.loads(json_lines[-1])["memcheck"]
            self.assertEqual(summary["uninit_read"], 1)
            self.assertEqual(summary["overflow"], 1)
            self.assertEqual(summary["redzone"], 1)
            self.assertEqual(summary["uaf"], 1)
            self.assertEqual(summary["double_free"], 1)
            self.assertEqual(summary["leaked_blocks"], 1)
            self.assertEqual(summary["leaked_bytes"], 24)

    def test_zc_memcheck_cli_clean_program_human_and_ai(self) -> None:
        zc_src = """
fn sum_to(n: i32) -> i32
    requires(n >= 0 && n <= 100)
    ensures(result >= 0)
{
    return n + 1;
}

fn main() -> i32 {
    v := sum_to(41);
    return v - 42;
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "clean_mc.zc"
            p.write_text(zc_src, encoding="utf-8")

            p_human = _run_zc("memcheck", "--require-proofs", "--strict-syntax", str(p))
            self.assertEqual(p_human.returncode, 0, p_human.stderr)
            self.assertIn("==ZC-MEMCHECK== ERROR SUMMARY: 0 error(s)", p_human.stderr)
            self.assertIn("definitely lost: 0 bytes in 0 block(s)", p_human.stderr)

            p_ai = _run_zc("memcheck", "--diag=ai", str(p))
            self.assertEqual(p_ai.returncode, 0, p_ai.stderr)
            json_lines = [ln for ln in p_ai.stderr.splitlines() if ln.strip().startswith("{")]
            self.assertTrue(json_lines, p_ai.stderr)
            summary = json.loads(json_lines[-1])["memcheck"]
            self.assertEqual(summary["errors"], 0)
            self.assertEqual(summary["leaked_blocks"], 0)


if __name__ == "__main__":
    unittest.main()
