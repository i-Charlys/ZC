#!/usr/bin/env python3
"""Tests for bin/zc-kbuild-cc Kbuild drop-in wrapper."""

from __future__ import annotations

import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
WRAPPER = REPO_ROOT / "bin" / "zc-kbuild-cc"


class TestZcKbuildCc(unittest.TestCase):
    def _run_wrapper(self, args: list[str], *, cwd: Path | None = None, env_extra: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        env = os.environ.copy()
        env["REAL_CC"] = "gcc"
        env.pop("ZC_ALLOWLIST", None)
        env.pop("ZC_STRICT_CI", None)
        env.pop("ZC_KBUILD_LOG", None)
        env.pop("ZC_KBUILD_HOSTCC", None)
        if env_extra:
            env.update(env_extra)
        return subprocess.run(
            [str(WRAPPER), *args],
            cwd=str(cwd) if cwd else None,
            env=env,
            text=True,
            capture_output=True,
            timeout=30,
        )

    def test_wrapper_executable_0755(self) -> None:
        self.assertTrue(WRAPPER.is_file(), f"missing {WRAPPER}")
        mode = stat.S_IMODE(WRAPPER.stat().st_mode)
        self.assertEqual(mode, 0o755, f"expected 0755, got {oct(mode)}")

    def test_compiler_probes_passthrough(self) -> None:
        gcc_ver = subprocess.run(["gcc", "--version"], text=True, capture_output=True, check=True).stdout
        r = self._run_wrapper(["--version"], env_extra={"ZC_ALLOWLIST": "lib/hweight.c", "ZC_STRICT_CI": "1"})
        self.assertEqual(r.returncode, 0)
        self.assertEqual(r.stdout, gcc_ver)

        gcc_dump = subprocess.run(["gcc", "-dumpversion"], text=True, capture_output=True, check=True).stdout
        r2 = self._run_wrapper(["-dumpversion"], env_extra={"ZC_ALLOWLIST": "lib/hweight.c", "ZC_STRICT_CI": "1"})
        self.assertEqual(r2.returncode, 0)
        self.assertEqual(r2.stdout, gcc_dump)

        gcc_search = subprocess.run(["gcc", "-print-search-dirs"], text=True, capture_output=True, check=True).stdout
        r3 = self._run_wrapper(["-print-search-dirs"], env_extra={"ZC_ALLOWLIST": "lib/hweight.c", "ZC_STRICT_CI": "1"})
        self.assertEqual(r3.returncode, 0)
        self.assertEqual(r3.stdout, gcc_search)

    def test_stdin_devnull_asm_and_non_compile_passthrough(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            log_path = tdp / "kbuild.jsonl"
            env = {"ZC_ALLOWLIST": "lib/hweight.c", "ZC_KBUILD_LOG": str(log_path)}

            # /dev/null probe
            r = self._run_wrapper(["-E", "-dM", "-x", "c", "/dev/null"], cwd=tdp, env_extra=env)
            self.assertEqual(r.returncode, 0)
            self.assertIn("__STDC__", r.stdout)

            # stdin probe
            p = subprocess.run(
                [str(WRAPPER), "-E", "-x", "c", "-"],
                input="#define ZC_PROBE 1\nZC_PROBE\n",
                env={**os.environ, "REAL_CC": "gcc", **env},
                text=True,
                capture_output=True,
                timeout=30,
            )
            self.assertEqual(p.returncode, 0)
            self.assertIn("1", p.stdout)

            # .S assembly passthrough
            asm_file = tdp / "entry.S"
            asm_file.write_text(".text\n.globl zc_asm_noop\nzc_asm_noop:\n  ret\n", encoding="utf-8")
            obj_file = tdp / "entry.o"
            r_asm = self._run_wrapper(["-c", str(asm_file), "-o", str(obj_file)], cwd=tdp, env_extra=env)
            self.assertEqual(r_asm.returncode, 0)
            self.assertTrue(obj_file.is_file())

            # -S mode passthrough
            c_file = tdp / "simple.c"
            c_file.write_text("int f(int x) { return x + 1; }\n", encoding="utf-8")
            s_file = tdp / "simple.s"
            r_s = self._run_wrapper(["-S", str(c_file), "-o", str(s_file)], cwd=tdp, env_extra=env)
            self.assertEqual(r_s.returncode, 0)
            self.assertTrue(s_file.is_file())

            # Probes & non-allowlisted TUs must not spam telemetry log
            self.assertFalse(log_path.exists())

    def test_hostcc_forced_passthrough(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            lib = tdp / "lib"
            lib.mkdir()
            src = lib / "hweight.c"
            src.write_text("unsigned int zc_hw(unsigned int x) { return x; }\n", encoding="utf-8")
            obj = lib / "hweight.o"
            log_path = tdp / "kbuild.jsonl"
            r = self._run_wrapper(
                ["-c", "lib/hweight.c", "-o", "lib/hweight.o"],
                cwd=tdp,
                env_extra={
                    "ZC_ALLOWLIST": "lib/hweight.c",
                    "ZC_STRICT_CI": "1",
                    "ZC_KBUILD_HOSTCC": "1",
                    "ZC_KBUILD_LOG": str(log_path),
                },
            )
            self.assertEqual(r.returncode, 0)
            self.assertTrue(obj.is_file())
            self.assertFalse(log_path.exists())

    def test_dep_preservation_and_allowlist_substitution(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            inc = tdp / "include"
            lib = tdp / "lib"
            inc.mkdir()
            lib.mkdir()
            hdr = inc / "my_hw.h"
            hdr.write_text("static inline unsigned int hw_helper(unsigned int x) { return x ^ 1u; }\n", encoding="utf-8")
            src = lib / "hweight.c"
            src.write_text('#include "my_hw.h"\nunsigned int my_hweight32(unsigned int w) { return hw_helper(w); }\n', encoding="utf-8")
            obj = lib / "hweight.o"
            dep = lib / ".hweight.o.d"
            log_path = tdp / "kbuild.jsonl"

            r = self._run_wrapper(
                [
                    "-O2",
                    "-fno-omit-frame-pointer",
                    "-I",
                    "include",
                    "-Wp,-MMD,lib/.hweight.o.d",
                    "-c",
                    "lib/hweight.c",
                    "-o",
                    "lib/hweight.o",
                ],
                cwd=tdp,
                env_extra={
                    "ZC_ALLOWLIST": "lib/hweight.c",
                    "ZC_STRICT_CI": "0",
                    "ZC_KBUILD_LOG": str(log_path),
                },
            )
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertTrue(obj.is_file())
            self.assertTrue(dep.is_file())

            dep_txt = dep.read_text(encoding="utf-8")
            self.assertIn("hweight.o:", dep_txt)
            self.assertIn("lib/hweight.c", dep_txt)
            self.assertIn("include/my_hw.h", dep_txt)
            self.assertNotIn("tu.lifted.c", dep_txt)

            self.assertTrue(log_path.is_file())
            events = [json.loads(line) for line in log_path.read_text(encoding="utf-8").splitlines() if line.strip()]
            self.assertEqual(len(events), 1)
            ev = events[0]
            self.assertEqual(ev["tu"], "lib/hweight.c")
            self.assertEqual(ev["dep_file"], "lib/.hweight.o.d")
            self.assertIn(ev["status"], ("lifted", "fallback"))

            nm = subprocess.run(["nm", "--defined-only", str(obj)], text=True, capture_output=True, check=True).stdout
            self.assertIn("my_hweight32", nm)

    def test_strict_ci_and_discovery_fallback_telemetry(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            lib = tdp / "lib"
            lib.mkdir()
            src = lib / "bad.c"
            # Valid GCC C, but uses a stubbed failing python executable via a fake module dir
            # so this test deterministically exercises both strict_ci and discovery fallback
            # regardless of c_lift_native64 evolution.
            src.write_text("int zc_ok_gcc(int x) { return x + 7; }\n", encoding="utf-8")
            obj = lib / "bad.o"
            dep = lib / ".bad.o.d"
            log_path = tdp / "kbuild.jsonl"

            # Force native64 failure cleanly via a shadowing fake zclang.c_lift_native64 on PYTHONPATH
            fake_pkg = tdp / "fake_zclang"
            fake_zclang = fake_pkg / "zclang"
            fake_zclang.mkdir(parents=True)
            (fake_zclang / "__init__.py").write_text("", encoding="utf-8")
            (fake_zclang / "c_lift_native64.py").write_text(
                "import sys; sys.stderr.write('simulated lift failure\\n'); raise SystemExit(42)\n",
                encoding="utf-8",
            )

            # Use a tiny wrapper script pointing REPO_ROOT to fake_pkg so we test strict/fallback deterministically
            # without touching bin/zc-kbuild-cc or zclang/.
            fake_wrapper = tdp / "zc-kbuild-cc-test"
            content = WRAPPER.read_text(encoding="utf-8").replace(
                "REPO_ROOT = Path(__file__).resolve().parent.parent",
                f"REPO_ROOT = Path({str(fake_pkg)!r})",
            )
            fake_wrapper.write_text(content, encoding="utf-8")
            os.chmod(fake_wrapper, 0o755)

            # 1) Strict CI mode must fail closed (nonzero exit, no .o emitted)
            r_strict = subprocess.run(
                [str(fake_wrapper), "-MMD", "-MF", "lib/.bad.o.d", "-c", "lib/bad.c", "-o", "lib/bad.o"],
                cwd=str(tdp),
                env={
                    **os.environ,
                    "REAL_CC": "gcc",
                    "ZC_ALLOWLIST": "lib/bad.c",
                    "ZC_STRICT_CI": "1",
                    "ZC_KBUILD_LOG": str(log_path),
                },
                text=True,
                capture_output=True,
                timeout=30,
            )
            self.assertNotEqual(r_strict.returncode, 0)
            self.assertFalse(obj.exists())

            # 2) Discovery mode must fall back cleanly to REAL_CC and preserve .d file
            r_disc = subprocess.run(
                [str(fake_wrapper), "-MMD", "-MF", "lib/.bad.o.d", "-c", "lib/bad.c", "-o", "lib/bad.o"],
                cwd=str(tdp),
                env={
                    **os.environ,
                    "REAL_CC": "gcc",
                    "ZC_ALLOWLIST": "lib/bad.c",
                    "ZC_STRICT_CI": "0",
                    "ZC_KBUILD_LOG": str(log_path),
                },
                text=True,
                capture_output=True,
                timeout=30,
            )
            self.assertEqual(r_disc.returncode, 0, r_disc.stderr)
            self.assertTrue(obj.is_file())
            self.assertTrue(dep.is_file())
            self.assertIn("lib/bad.o: lib/bad.c", dep.read_text(encoding="utf-8"))

            events = [json.loads(line) for line in log_path.read_text(encoding="utf-8").splitlines() if line.strip()]
            self.assertEqual(len(events), 2)
            self.assertEqual(events[0]["status"], "error_strict")
            self.assertEqual(events[0]["mode"], "strict_ci")
            self.assertEqual(events[0]["reason"], "native64_lift_failed")
            self.assertEqual(events[1]["status"], "fallback")
            self.assertEqual(events[1]["mode"], "discovery")
            self.assertEqual(events[1]["reason"], "native64_lift_failed")

    def test_dep_preservation_byte_exact_on_lifted_path(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            inc = tdp / "include"
            lib = tdp / "lib"
            inc.mkdir()
            lib.mkdir()
            (inc / "my_hw.h").write_text("static inline unsigned int hw_helper(unsigned int x) { return x ^ 1u; }\n", encoding="utf-8")
            (lib / "hweight.c").write_text('#include "my_hw.h"\nunsigned int my_hweight32(unsigned int w) { return hw_helper(w); }\n', encoding="utf-8")
            dep = lib / ".hweight.o.d"
            obj = lib / "hweight.o"
            log_path = tdp / "kbuild.jsonl"

            # Reference stock GCC .d file
            subprocess.run(
                ["gcc", "-O2", "-I", "include", "-Wp,-MMD,lib/.hweight.o.d", "-c", "lib/hweight.c", "-o", "lib/hweight.o"],
                cwd=str(tdp),
                check=True,
            )
            ref_dep = dep.read_text(encoding="utf-8")
            dep.unlink()
            obj.unlink()

            # Deterministic native64 pass-through lifter stub verifying full wrapper pipeline
            fake_pkg = tdp / "fake_lifted"
            fake_zclang = fake_pkg / "zclang"
            fake_zclang.mkdir(parents=True)
            (fake_zclang / "__init__.py").write_text("", encoding="utf-8")
            (fake_zclang / "c_lift_native64.py").write_text(
                "import argparse, json, pathlib\n"
                "ap = argparse.ArgumentParser()\n"
                "ap.add_argument('input')\n"
                "ap.add_argument('-o', required=True)\n"
                "ap.add_argument('--format', default='c')\n"
                "ap.add_argument('--no-prune', action='store_true')\n"
                "ap.add_argument('--stats-json')\n"
                "a = ap.parse_args()\n"
                "src = pathlib.Path(a.input).read_text(encoding='utf-8')\n"
                "pathlib.Path(a.o).write_text(src, encoding='utf-8')\n"
                "if a.stats_json:\n"
                "    pathlib.Path(a.stats_json).write_text(json.dumps({'pruned': 12, 'kept': 2}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            fake_wrapper = tdp / "zc-kbuild-cc-lifted"
            fake_wrapper.write_text(
                WRAPPER.read_text(encoding="utf-8").replace(
                    "REPO_ROOT = Path(__file__).resolve().parent.parent",
                    f"REPO_ROOT = Path({str(fake_pkg)!r})",
                ),
                encoding="utf-8",
            )
            os.chmod(fake_wrapper, 0o755)

            r = subprocess.run(
                [
                    str(fake_wrapper),
                    "-O2",
                    "-fno-omit-frame-pointer",
                    "-I",
                    "include",
                    "-Wp,-MMD,lib/.hweight.o.d",
                    "-c",
                    "lib/hweight.c",
                    "-o",
                    "lib/hweight.o",
                ],
                cwd=str(tdp),
                env={
                    **os.environ,
                    "REAL_CC": "gcc",
                    "ZC_ALLOWLIST": "lib/hweight.c",
                    "ZC_STRICT_CI": "1",
                    "ZC_KBUILD_LOG": str(log_path),
                },
                text=True,
                capture_output=True,
                timeout=30,
            )
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertTrue(obj.is_file())
            self.assertEqual(dep.read_text(encoding="utf-8"), ref_dep)
            events = [json.loads(line) for line in log_path.read_text(encoding="utf-8").splitlines() if line.strip()]
            self.assertEqual(len(events), 1)
            self.assertEqual(events[0]["status"], "lifted")
            self.assertEqual(events[0]["stats"], {"pruned": 12, "kept": 2})

    def test_force_include_stripped_on_lifted_compile(self) -> None:
        """Kbuild's `-include compiler_types.h` must be stripped when compiling lifted output."""
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            inc = tdp / "include"
            lib = tdp / "lib"
            inc.mkdir()
            lib.mkdir()
            # Intentionally no include guard — re-including this into preprocessed output fails.
            (inc / "compiler_types.h").write_text(
                "struct ftrace_branch_data { int hit; };\n",
                encoding="utf-8",
            )
            (inc / "macros.h").write_text("#define ZC_FORCE_VAL 9\n", encoding="utf-8")
            (lib / "gcd.c").write_text(
                "unsigned int zc_gcd_probe(void) { struct ftrace_branch_data d = { ZC_FORCE_VAL }; return (unsigned int)d.hit; }\n",
                encoding="utf-8",
            )
            obj = lib / "gcd.o"
            dep = lib / ".gcd.o.d"
            log_path = tdp / "kbuild.jsonl"

            fake_pkg = tdp / "fake_lifted"
            fake_zclang = fake_pkg / "zclang"
            fake_zclang.mkdir(parents=True)
            (fake_zclang / "__init__.py").write_text("", encoding="utf-8")
            (fake_zclang / "c_lift_native64.py").write_text(
                "import argparse, pathlib\n"
                "ap = argparse.ArgumentParser()\n"
                "ap.add_argument('input')\n"
                "ap.add_argument('-o', required=True)\n"
                "ap.add_argument('--format', default='c')\n"
                "ap.add_argument('--no-prune', action='store_true')\n"
                "ap.add_argument('--stats-json')\n"
                "a = ap.parse_args()\n"
                "pathlib.Path(a.o).write_text(pathlib.Path(a.input).read_text(encoding='utf-8'), encoding='utf-8')\n",
                encoding="utf-8",
            )
            fake_wrapper = tdp / "zc-kbuild-cc-inc"
            fake_wrapper.write_text(
                WRAPPER.read_text(encoding="utf-8").replace(
                    "REPO_ROOT = Path(__file__).resolve().parent.parent",
                    f"REPO_ROOT = Path({str(fake_pkg)!r})",
                ),
                encoding="utf-8",
            )
            os.chmod(fake_wrapper, 0o755)

            r = subprocess.run(
                [
                    str(fake_wrapper),
                    "-O2",
                    "-include",
                    "include/compiler_types.h",
                    "-imacros",
                    "include/macros.h",
                    "-Wp,-MMD,lib/.gcd.o.d",
                    "-c",
                    "lib/gcd.c",
                    "-o",
                    "lib/gcd.o",
                ],
                cwd=str(tdp),
                env={
                    **os.environ,
                    "REAL_CC": "gcc",
                    "ZC_ALLOWLIST": "lib/gcd.c",
                    "ZC_STRICT_CI": "1",
                    "ZC_KBUILD_LOG": str(log_path),
                },
                text=True,
                capture_output=True,
                timeout=30,
            )
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertTrue(obj.is_file())
            dep_txt = dep.read_text(encoding="utf-8")
            self.assertIn("include/compiler_types.h", dep_txt)
            self.assertIn("include/macros.h", dep_txt)
            events = [json.loads(line) for line in log_path.read_text(encoding="utf-8").splitlines() if line.strip()]
            self.assertEqual(len(events), 1)
            self.assertEqual(events[0]["status"], "lifted")

    def test_non_allowlisted_tu_passthrough(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            src = tdp / "other.c"
            src.write_text("int other_fn(void) { return 3; }\n", encoding="utf-8")
            obj = tdp / "other.o"
            log_path = tdp / "kbuild.jsonl"
            r = self._run_wrapper(
                ["-c", "other.c", "-o", "other.o"],
                cwd=tdp,
                env_extra={
                    "ZC_ALLOWLIST": "lib/hweight.c",
                    "ZC_STRICT_CI": "1",
                    "ZC_KBUILD_LOG": str(log_path),
                },
            )
            self.assertEqual(r.returncode, 0)
            self.assertTrue(obj.is_file())
            self.assertFalse(log_path.exists())


if __name__ == "__main__":
    unittest.main()
