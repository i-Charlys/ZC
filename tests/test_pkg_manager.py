"""Tests for `zc pkg` (native ZC packages + automatic C & C++ -> ZC lifting)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = REPO_ROOT / "bin" / "zc"


def _run_zc(*args: str, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT)
    return subprocess.run(
        [sys.executable, str(ZC_BIN), *args],
        cwd=str(cwd or REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class TestPkgManager(unittest.TestCase):
    def test_add_native_zc_and_c_and_cpp_packages_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            proj = tmp_path / "app"
            proj.mkdir()

            # 1. Init a ZC project
            p_init = _run_zc("init", str(proj))
            self.assertEqual(p_init.returncode, 0, p_init.stderr)

            # 2. Create a native ZC package
            native_pkg = tmp_path / "zmath_native"
            native_pkg.mkdir()
            (native_pkg / "arith.zc").write_text(
                "fn triple(x: i32) -> i32 { return x * 3; }\n",
                encoding="utf-8",
            )
            p_add_zc = _run_zc("pkg", "add", str(native_pkg), "--project", str(proj))
            self.assertEqual(p_add_zc.returncode, 0, p_add_zc.stderr)
            self.assertIn("native_zc=1", p_add_zc.stdout)

            # 3. Create a C package and auto-lift it to ZC via `zc pkg add-c`
            c_pkg = tmp_path / "c_fastmath"
            c_pkg.mkdir()
            (c_pkg / "ops.c").write_text(
                "int c_add_mul(int a, int b) { return a * 2 + b; }\n",
                encoding="utf-8",
            )
            p_add_c = _run_zc("pkg", "add-c", str(c_pkg), "--project", str(proj))
            self.assertEqual(p_add_c.returncode, 0, p_add_c.stderr)
            self.assertTrue(
                "c_lift=1" in p_add_c.stdout or "c_lift_flat=1" in p_add_c.stdout,
                p_add_c.stdout,
            )

            # 4. Create a C++ package and auto-lift it to ZC via `zc pkg add-cpp`
            cpp_pkg = tmp_path / "cpp_helper"
            cpp_pkg.mkdir()
            (cpp_pkg / "calc.cpp").write_text(
                'extern "C" int cpp_inc(int x) { return x + 7; }\n',
                encoding="utf-8",
            )
            p_add_cpp = _run_zc("pkg", "add-cpp", str(cpp_pkg), "--project", str(proj))
            self.assertEqual(p_add_cpp.returncode, 0, p_add_cpp.stderr)
            self.assertTrue(
                "c_lift=1" in p_add_cpp.stdout or "c_lift_flat=1" in p_add_cpp.stdout,
                p_add_cpp.stdout,
            )

            # 5. Verify zc.lock & `zc pkg list`
            lock = json.loads((proj / "zc.lock").read_text(encoding="utf-8"))
            self.assertEqual(set(lock["packages"].keys()), {"zmath_native", "c_fastmath", "cpp_helper"})
            p_list = _run_zc("pkg", "list", "--project", str(proj))
            self.assertEqual(p_list.returncode, 0, p_list.stderr)
            self.assertIn("c_fastmath [c]", p_list.stdout)
            self.assertIn("cpp_helper [cpp]", p_list.stdout)

            # 6. Import all 3 packages (ZC + lifted C + lifted C++) inside main.zc and run `zc run`!
            (proj / "src" / "main.zc").write_text(
                """
import "zmath_native/arith";
import "c_fastmath/ops";
import "cpp_helper/calc";

fn main() -> i32 {
    a := triple(4);
    b := c_add_mul(5, 3);
    c := cpp_inc(10);
    // 12 + 13 + 17 = 42 -> exit 0
    return (a + b + c) - 42;
}
""",
                encoding="utf-8",
            )
            p_run = _run_zc("run", cwd=proj)
            self.assertEqual(p_run.returncode, 0, f"stdout={p_run.stdout}\nstderr={p_run.stderr}")

            # 7. Remove package cleanly
            p_rm = _run_zc("pkg", "remove", "cpp_helper", "--project", str(proj))
            self.assertEqual(p_rm.returncode, 0, p_rm.stderr)
            lock_after = json.loads((proj / "zc.lock").read_text(encoding="utf-8"))
            self.assertNotIn("cpp_helper", lock_after["packages"])


if __name__ == "__main__":
    unittest.main()
