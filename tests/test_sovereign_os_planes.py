#!/usr/bin/env python3
"""Black-box acceptance & regression tests for ZC Sovereign OS Planes (R2 & R4).

Zero host mutation guarantee:
  - All compilation, staging, Pacman hook, Calamares chroot, and CLI tests
    execute strictly inside `tempfile.TemporaryDirectory()` sandboxes with
    isolated `HOME` / `PATH` overrides.
  - Never writes to `/etc/`, `/boot/`, `/usr/`, `~/.local/`, or host kernel.
  - Uses ONLY exact `int` / `fractions.Fraction` for numerical checks (zero `float`).
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN_ZC = REPO_ROOT / "bin" / "zc"
CSRC_DIR = REPO_ROOT / "csrc"

PLUGIN_DIR = REPO_ROOT / "tools" / "zc_clang_plugin"
ZC_CLANG_CC = PLUGIN_DIR / "zc-clang-cc"
PACMAN_HOOK_PY = PLUGIN_DIR / "zc_pacman_upgrade_hook.py"
PACMAN_HOOK_CONF = PLUGIN_DIR / "90-zc-sovereign-upgrade.hook"

GAMING_DIR = REPO_ROOT / "projects" / "zc_gaming_eac"
PLASMA_DIR = REPO_ROOT / "projects" / "zc_cachyos_plasma"
INSTALLER_DIR = REPO_ROOT / "projects" / "zc_cachyos_installer"
TURBO_DIR = REPO_ROOT / "projects" / "zc_linux_turbo"

CC_CLANG = shutil.which("clang") or shutil.which("gcc") or "cc"
CC_GCC = shutil.which("gcc") or shutil.which("clang") or "cc"


def _run(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    stdin_text: str | None = None,
    timeout: int = 180,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        env=env,
        input=stdin_text,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def _ubsan_flags(cc: str) -> list[str]:
    return [
        cc,
        "-std=c11",
        "-O1",
        "-g",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wpedantic",
        "-UNDEBUG",
        "-fsanitize=undefined",
        "-fno-sanitize-recover=all",
    ]


def _o3_flags(cc: str) -> list[str]:
    return [
        cc,
        "-std=c11",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-UNDEBUG",
    ]


class TestZcClangPluginAndPacmanHook(unittest.TestCase):
    """Verify `tools/zc_clang_plugin/` wrapper, fallback, optional plugin build, and ALPM hook."""

    def test_zc_clang_cc_multifile_posix_fallback_and_parity(self) -> None:
        if not shutil.which("clang"):
            self.skipTest("clang not installed on host")

        helper_c = """\
#include <pthread.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#include <stdint.h>

int zc_test_posix_roundtrip(int seed) {
    int pfd[2];
    if (pipe(pfd) != 0) return -1;
    uint32_t v = (uint32_t)(seed + 7);
    if (write(pfd[1], &v, sizeof(v)) != (ssize_t)sizeof(v)) {
        close(pfd[0]); close(pfd[1]); return -2;
    }
    uint32_t out = 0;
    if (read(pfd[0], &out, sizeof(out)) != (ssize_t)sizeof(out)) {
        close(pfd[0]); close(pfd[1]); return -3;
    }
    close(pfd[0]);
    close(pfd[1]);

    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return -4;
    uint32_t sv_in = out + 5u;
    uint32_t sv_out = 0u;
    if (send(sv[0], &sv_in, sizeof(sv_in), 0) != (ssize_t)sizeof(sv_in) ||
        recv(sv[1], &sv_out, sizeof(sv_out), 0) != (ssize_t)sizeof(sv_out)) {
        close(sv[0]); close(sv[1]); return -5;
    }
    close(sv[0]);
    close(sv[1]);

    pthread_mutex_t mtx;
    if (pthread_mutex_init(&mtx, NULL) != 0) return -6;
    if (pthread_mutex_lock(&mtx) != 0) return -7;
    sv_out += 3u;
    pthread_mutex_unlock(&mtx);
    pthread_mutex_destroy(&mtx);

    pid_t pid = fork();
    if (pid < 0) return -8;
    if (pid == 0) {
        _exit((int)(sv_out & 0x7Fu));
    }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid || !WIFEXITED(status)) return -9;
    return WEXITSTATUS(status);
}
"""
        main_c = """\
#include <stdio.h>

int zc_test_posix_roundtrip(int seed);

int main(void) {
    int r = zc_test_posix_roundtrip(10);
    printf("POSIX_RT=%d\\n", r);
    return (r == 25) ? 0 : 1;
}
"""
        with tempfile.TemporaryDirectory(prefix="zc_clang_cc_test_") as td:
            tmp = Path(td)
            src_helper = tmp / "posix_helper.c"
            src_main = tmp / "main.c"
            src_helper.write_text(helper_c, encoding="utf-8")
            src_main.write_text(main_c, encoding="utf-8")

            # Reference direct clang build
            ref_obj_h = tmp / "ref_helper.o"
            ref_obj_m = tmp / "ref_main.o"
            ref_bin = tmp / "ref_app"
            _run(["clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(src_helper), "-o", str(ref_obj_h)])
            _run(["clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(src_main), "-o", str(ref_obj_m)])
            _run(["clang", "-pthread", str(ref_obj_h), str(ref_obj_m), "-o", str(ref_bin)])
            ref_run = _run([str(ref_bin)])
            self.assertEqual(ref_run.stdout.strip(), "POSIX_RT=25")

            # 1. Forced fallback test (`ZC_FORCE_FALLBACK_TEST=1`)
            fb_log = tmp / "fb_cc.jsonl"
            env_fb = os.environ.copy()
            env_fb["ZC_FORCE_FALLBACK_TEST"] = "1"
            env_fb["ZC_CLANG_CC_LOG"] = str(fb_log)
            env_fb["REAL_CLANG"] = "clang"

            fb_obj_h = tmp / "fb_helper.o"
            fb_obj_m = tmp / "fb_main.o"
            fb_bin = tmp / "fb_app"
            _run([sys.executable, str(ZC_CLANG_CC), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(src_helper), "-o", str(fb_obj_h)], env=env_fb)
            _run([sys.executable, str(ZC_CLANG_CC), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-c", str(src_main), "-o", str(fb_obj_m)], env=env_fb)
            # Object output parity under fallback
            self.assertEqual(fb_obj_h.read_bytes(), ref_obj_h.read_bytes())
            self.assertEqual(fb_obj_m.read_bytes(), ref_obj_m.read_bytes())

            _run([sys.executable, str(ZC_CLANG_CC), "-pthread", str(fb_obj_h), str(fb_obj_m), "-o", str(fb_bin)], env=env_fb)
            fb_run = _run([str(fb_bin)])
            self.assertEqual(fb_run.stdout.strip(), "POSIX_RT=25")

            records = [json.loads(ln) for ln in fb_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(records), 2)
            for rec in records:
                self.assertEqual(rec["status"], "fallback_extern_c")
                self.assertEqual(rec["reason"], "forced_fallback_test")

            # 2. Normal mode (with or without built .so) + multi-source passthrough
            norm_log = tmp / "norm_cc.jsonl"
            env_norm = os.environ.copy()
            env_norm.pop("ZC_FORCE_FALLBACK_TEST", None)
            env_norm["ZC_CLANG_CC_LOG"] = str(norm_log)
            env_norm["REAL_CLANG"] = "clang"
            norm_obj_h = tmp / "norm_helper.o"
            norm_obj_m = tmp / "norm_main.o"
            norm_bin = tmp / "norm_app"
            _run([sys.executable, str(ZC_CLANG_CC), "-std=c11", "-O2", "-c", str(src_helper), "-o", str(norm_obj_h)], env=env_norm)
            _run([sys.executable, str(ZC_CLANG_CC), "-std=c11", "-O2", "-c", str(src_main), "-o", str(norm_obj_m)], env=env_norm)
            _run([sys.executable, str(ZC_CLANG_CC), "-pthread", str(norm_obj_h), str(norm_obj_m), "-o", str(norm_bin)], env=env_norm)
            self.assertEqual(_run([str(norm_bin)]).stdout.strip(), "POSIX_RT=25")

            norm_records = [json.loads(ln) for ln in norm_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(norm_records), 2)
            for rec in norm_records:
                self.assertIn(rec["status"], ("fallback_extern_c", "analyzed_native", "rewritten_zc"))

            # Multi-source single-command passthrough
            multi_bin = tmp / "multi_app"
            _run([sys.executable, str(ZC_CLANG_CC), "-std=c11", "-O2", "-pthread", str(src_helper), str(src_main), "-o", str(multi_bin)], env=env_norm)
            self.assertEqual(_run([str(multi_bin)]).stdout.strip(), "POSIX_RT=25")

            # 3. Verify `/usr/local/include/zc_csrc` fallback path support when wrapper runs outside repo
            wrapper_txt = ZC_CLANG_CC.read_text(encoding="utf-8")
            self.assertIn("/usr/local/include/zc_csrc", wrapper_txt)
            standalone_dir = tmp / "standalone_bin"
            standalone_dir.mkdir()
            standalone_cc = standalone_dir / "zc-clang-cc"
            shutil.copy2(ZC_CLANG_CC, standalone_cc)
            standalone_obj = tmp / "standalone.o"
            _run([sys.executable, str(standalone_cc), "-std=c11", "-O2", "-c", str(src_main), "-o", str(standalone_obj)], env=env_norm)
            self.assertTrue(standalone_obj.is_file())

    def test_clang_plugin_so_build_when_llvm_dev_present(self) -> None:
        llvm_cfg = next((shutil.which(n) for n in ("llvm-config-20", "llvm-config-19", "llvm-config-18", "llvm-config") if shutil.which(n)), None)
        has_clang_hdr = False
        if llvm_cfg is not None:
            inc = subprocess.run([llvm_cfg, "--includedir"], text=True, capture_output=True)
            if inc.returncode == 0:
                cand = Path(inc.stdout.strip()) / "clang" / "Frontend" / "FrontendPluginRegistry.h"
                has_clang_hdr = cand.is_file()
        if not has_clang_hdr:
            has_clang_hdr = Path("/usr/include/clang/Frontend/FrontendPluginRegistry.h").is_file()

        if llvm_cfg is None or not has_clang_hdr:
            print("[zc_clang_plugin] SKIPPED_BUILD_NO_LLVM_DEV (llvm-config / FrontendPluginRegistry.h absent)", flush=True)
            self.assertTrue((PLUGIN_DIR / "zc_clang_plugin.cpp").is_file())
            self.assertTrue((PLUGIN_DIR / "Makefile").is_file())
            return

        with tempfile.TemporaryDirectory(prefix="zc_plugin_build_") as td:
            work = Path(td) / "plugin"
            shutil.copytree(PLUGIN_DIR, work)
            _run(["make", f"LLVM_CONFIG={llvm_cfg}"], cwd=work)
            self.assertTrue((work / "zc_clang_plugin.so").is_file())
            self.assertTrue((work / "zc_clang_plugin.version").is_file())

    def test_pacman_upgrade_hook_eac_protection_and_sandbox(self) -> None:
        hook_text = PACMAN_HOOK_CONF.read_text(encoding="utf-8")
        self.assertIn("When = PostTransaction", hook_text)
        self.assertIn("NeedsTargets", hook_text)
        self.assertIn("Target = linux-cachyos*", hook_text)
        self.assertIn("Target = clang", hook_text)
        self.assertIn("Exec = /usr/local/bin/zc-pacman-upgrade-hook", hook_text)
        hook_targets = [
            ln.split("=", 1)[1].strip()
            for ln in hook_text.splitlines()
            if ln.strip().startswith("Target =")
        ]
        self.assertIn("linux*", hook_targets)
        self.assertIn("linux-cachyos*", hook_targets)
        self.assertIn("!linux-cachyos-eac", hook_targets)
        self.assertIn("!linux-cachyos-eac*", hook_targets)
        last_incl = max(hook_targets.index("linux*"), hook_targets.index("linux-cachyos*"))
        self.assertGreater(hook_targets.index("!linux-cachyos-eac"), last_incl)
        self.assertGreater(hook_targets.index("!linux-cachyos-eac*"), last_incl)

        with tempfile.TemporaryDirectory(prefix="zc_pacman_hook_") as td:
            tmp = Path(td)
            ok_c = tmp / "ok_unit.c"
            ok_c.write_text("int zc_hook_ok(int x) { return x + 42; }\n", encoding="utf-8")
            eac_c = tmp / "eac_dummy.c"
            eac_c.write_text("int eac_stub(void) { return 0; }\n", encoding="utf-8")

            ok_bin = tmp / "ok_bin"
            _run([CC_CLANG, "-std=c11", "-O2", "-x", "c", "-", "-o", str(ok_bin)], stdin_text="int main(void){return 0;}\n")
            eac_bin = tmp / "eac_bin"
            shutil.copy2(ok_bin, eac_bin)

            manifest = {
                "targets": [
                    {"package": "linux-cachyos-eac", "source": str(eac_c), "cflags": ["-O2"]},
                    {"package": "easyanticheat", "source": str(eac_c), "cflags": ["-O2"]},
                    {"package": "proton", "source": str(eac_c), "cflags": ["-O2"]},
                    {"package": "my-userland-app", "source": str(ok_c), "cflags": ["-O2"]},
                ],
                "binary_targets": [
                    {"package": "wine", "path": str(eac_bin)},
                    {"package": "vkd3d", "path": str(eac_bin)},
                    {"package": "my-userland-app", "path": str(ok_bin)},
                ],
            }
            manifest_path = tmp / "targets.json"
            manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
            report_path = tmp / "report" / "zc-sovereign-upgrade.json"
            out_dir = tmp / "out"
            fake_plugin_dir = tmp / "empty_plugin_dir"
            fake_plugin_dir.mkdir()

            proc = _run(
                [
                    sys.executable,
                    str(PACMAN_HOOK_PY),
                    "--manifest", str(manifest_path),
                    "--report", str(report_path),
                    "--wrapper", str(ZC_CLANG_CC),
                    "--out-dir", str(out_dir),
                    "--plugin-dir", str(fake_plugin_dir),
                ],
                stdin_text="linux-cachyos-eac\neasyanticheat\nproton\nclang\n",
            )
            summary = json.loads(proc.stdout.strip())
            self.assertEqual(summary["hook"], "ok")
            self.assertEqual(summary["packages"], 4)
            self.assertEqual(summary["targets"], 4)
            self.assertEqual(summary["binary_targets"], 3)
            self.assertRegex(summary["report_sha256"], r"^[0-9a-f]{64}$")

            rep = json.loads(report_path.read_text(encoding="utf-8"))
            self.assertEqual(rep["dual_boot_fallback_policy"], "keep_stock_cachyos_entry")
            self.assertEqual(rep["eac_protected_skipped"], 5)

            # Verify canonical report_sha256
            rep_sha = rep.pop("report_sha256")
            canon = json.dumps(rep, sort_keys=True, separators=(",", ":")).encode("utf-8")
            self.assertEqual(rep_sha, hashlib.sha256(canon).hexdigest())

            by_pkg = {r["package"]: r for r in rep["results"]}
            self.assertEqual(by_pkg["linux-cachyos-eac"]["status"], "skipped_eac_protected")
            self.assertEqual(by_pkg["easyanticheat"]["status"], "skipped_eac_protected")
            self.assertEqual(by_pkg["proton"]["status"], "skipped_eac_protected")
            self.assertEqual(by_pkg["my-userland-app"]["status"], "ok")
            self.assertTrue(by_pkg["my-userland-app"]["obj_exists"])

            bin_by_pkg = {b["package"]: b for b in rep["binary_audits"]}
            self.assertEqual(bin_by_pkg["wine"]["status"], "skipped_eac_protected")
            self.assertEqual(bin_by_pkg["vkd3d"]["status"], "skipped_eac_protected")
            self.assertEqual(bin_by_pkg["my-userland-app"]["status"], "audited")


class TestZcGamingEac(unittest.TestCase):
    """Verify `projects/zc_gaming_eac/` C11 loop (-O3 + UBSan) and `zc-gaming` CLI in sandbox."""

    def test_gaming_loop_o3_and_ubsan_plus_cli(self) -> None:
        src = GAMING_DIR / "zc_gaming_loop.c"
        cli = GAMING_DIR / "zc-gaming"

        with tempfile.TemporaryDirectory(prefix="zc_gaming_test_") as td:
            tmp = Path(td)
            bin_o3 = tmp / "zc_gaming_loop"
            bin_ub = tmp / "zc_gaming_loop_ubsan"

            _run([*_o3_flags(CC_CLANG), str(src), "-o", str(bin_o3)])
            _run([*_ubsan_flags(CC_CLANG), str(src), "-o", str(bin_ub)])

            r_o3 = _run([str(bin_o3), "--selftest", "--frames", "64"])
            self.assertIn("VERIFIED", r_o3.stdout)
            self.assertIn("frames=64", r_o3.stdout)

            r_ub = _run([str(bin_ub), "--selftest", "--frames", "64"])
            self.assertIn("VERIFIED", r_ub.stdout)

            # Sandbox PATH + HOME so `zc-gaming` resolves temp `zc_gaming_loop` without touching repo or ~/.local
            env = os.environ.copy()
            env["PATH"] = f"{tmp}{os.pathsep}{env.get('PATH', '')}"
            env["HOME"] = str(tmp / "home")
            Path(env["HOME"]).mkdir(parents=True, exist_ok=True)

            doc = json.loads(_run([sys.executable, str(cli), "doctor", "--json"], env=env).stdout)
            self.assertIn("eac_checks", doc)
            self.assertEqual(len(doc["eac_checks"]), 9)
            self.assertEqual(doc["zc_stack"]["zc_gaming_loop"]["status"], "PASS")
            self.assertEqual(Path(doc["zc_stack"]["zc_gaming_loop"]["detail"]).resolve(), bin_o3.resolve())

            le = json.loads(_run([sys.executable, str(cli), "launch-env", "--json"], env=env).stdout)
            self.assertEqual(le["env"]["PROTON_USE_NTSYNC"], "1")
            self.assertNotIn("LD_PRELOAD", le["launch_command"])

            ap = json.loads(_run([sys.executable, str(cli), "apply", "--dry-run", "--json"], env=env).stdout)
            self.assertTrue(ap["dry_run"])
            self.assertFalse((Path(env["HOME"]) / ".cache" / "zc-shaders").exists())

            bench = json.loads(
                _run([sys.executable, str(cli), "bench", "--frames", "64", "--json"], env=env).stdout,
                parse_float=Fraction,
            )
            self.assertTrue(bench["ok"])
            self.assertTrue(bench["ebpf_valid"])
            self.assertEqual(bench["frames"], 64)
            self.assertEqual(bench["evac_signals"], 64)
            self.assertEqual(bench["reproj_frames"], 64)
            self.assertGreater(bench["ebpf_insn_count"], 0)
            self.assertLess(Fraction(bench["zc_p99_us"], bench["baseline_p99_us"]), Fraction(1))


class TestZcCachyosPlasma(unittest.TestCase):
    """Verify `projects/zc_cachyos_plasma/` ZC syntax/fmt and C11 tests (-O3 + UBSan)."""

    def test_plasma_zc_and_c11_o3_and_ubsan(self) -> None:
        sup_zc = PLASMA_DIR / "zc_plasma_supervisor.zc"
        sup_test_c = PLASMA_DIR / "zc_plasma_supervisor_test.c"
        dp_bench_c = PLASMA_DIR / "zc_posix_dataplane_bench.c"

        _run([sys.executable, str(BIN_ZC), "fmt", "--check", str(sup_zc)])

        with tempfile.TemporaryDirectory(prefix="zc_plasma_test_") as td:
            tmp = Path(td)
            gen_c = tmp / "zc_plasma_supervisor_gen.c"
            _run([
                sys.executable,
                str(BIN_ZC),
                "--strict-syntax",
                "--emit-lib",
                "--emit-c",
                str(gen_c),
                str(sup_zc),
            ])
            self.assertTrue(gen_c.is_file())

            sup_o3 = tmp / "zc_plasma_supervisor_test_o3"
            sup_ub = tmp / "zc_plasma_supervisor_test_ub"
            _run([
                *_o3_flags(CC_GCC),
                f"-I{CSRC_DIR}",
                f'-DZC_PLASMA_GEN_HEADER="{gen_c}"',
                str(sup_test_c),
                "-o",
                str(sup_o3),
            ])
            _run([str(sup_o3)])

            _run([
                *_ubsan_flags(CC_CLANG),
                f"-I{CSRC_DIR}",
                f'-DZC_PLASMA_GEN_HEADER="{gen_c}"',
                str(sup_test_c),
                "-o",
                str(sup_ub),
            ])
            _run([str(sup_ub)])

            dp_o3 = tmp / "zc_posix_dataplane_bench_o3"
            dp_ub = tmp / "zc_posix_dataplane_bench_ub"
            _run([*_o3_flags(CC_GCC), f"-I{CSRC_DIR}", str(dp_bench_c), "-o", str(dp_o3)])
            dp_o3_res = _run([str(dp_o3)])
            self.assertIn("[ZC_POSIX_DATAPLANE_PASS]", dp_o3_res.stdout)

            _run([*_ubsan_flags(CC_CLANG), f"-I{CSRC_DIR}", str(dp_bench_c), "-o", str(dp_ub)])
            dp_ub_res = _run([str(dp_ub)])
            self.assertIn("[ZC_POSIX_DATAPLANE_PASS]", dp_ub_res.stdout)


class TestZcCachyosInstallerSandbox(unittest.TestCase):
    """Verify `projects/zc_cachyos_installer/` Calamares patching, staging & chroot in sandbox."""

    def test_calamares_patcher_stage_and_chroot_sandbox(self) -> None:
        patch_py = INSTALLER_DIR / "patch_calamares_settings.py"
        stage_sh = INSTALLER_DIR / "patch_live_calamares.sh"

        with tempfile.TemporaryDirectory(prefix="zc_calamares_sandbox_") as td:
            root = Path(td)

            # 1. Test patch_calamares_settings.py idempotency & backup
            settings_conf = root / "settings.conf"
            settings_conf.write_text(
                "modules-search: [ local ]\n"
                "instances:\n"
                "  - id: cleanup_calamares\n"
                "    module: shellprocess\n"
                "    config: shellprocess_cleanup_calamares.conf\n"
                "sequence:\n"
                "  - exec:\n"
                "    - pacstrap\n"
                "    - shellprocess@cleanup_calamares\n"
                "    - umount\n",
                encoding="utf-8",
            )
            _run([sys.executable, str(patch_py), str(settings_conf)])
            patched = settings_conf.read_text(encoding="utf-8")
            self.assertIn("id: zc_sovereign", patched)
            self.assertIn("- shellprocess@zc_sovereign", patched)
            self.assertLess(patched.index("- shellprocess@zc_sovereign"), patched.index("- shellprocess@cleanup_calamares"))
            self.assertTrue((root / "settings.conf.cachyos.bak").is_file())

            # Second pass must be idempotent
            r_idem = _run([sys.executable, str(patch_py), str(settings_conf)])
            self.assertIn("Already patched", r_idem.stdout)
            self.assertEqual(settings_conf.read_text(encoding="utf-8"), patched)

            # 2. Test patch_live_calamares.sh --stage-only --dest <tmp>
            stage_root = root / "staged_rootfs"
            _run(["bash", str(stage_sh), "--stage-only", "--dest", str(stage_root)])
            staged_installer = stage_root / "usr" / "share" / "zc-sovereign-installer"
            self.assertTrue((staged_installer / "zc_post_install_chroot.sh").is_file())
            self.assertTrue((staged_installer / "projects" / "zc_gaming_eac" / "zc-gaming").is_file())
            self.assertTrue((staged_installer / "tools" / "zc_clang_plugin" / "zc-clang-cc").is_file())
            self.assertTrue((staged_installer / "csrc" / "zc_frame_sync_v1.h").is_file())
            self.assertTrue((stage_root / "etc" / "calamares" / "modules" / "shellprocess_zc_sovereign.conf").is_file())

            # 3. Test zc_post_install_chroot.sh --root <tmp>
            _run(["bash", str(staged_installer / "zc_post_install_chroot.sh"), "--root", str(stage_root)])
            receipt_path = stage_root / "var" / "log" / "zc-sovereign-install.json"
            self.assertTrue(receipt_path.is_file())
            receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
            self.assertEqual(receipt["eac_v2_policy"], "keep_signed_kernel_untouched")
            self.assertEqual(receipt["zc_gaming_loop"], "ok")

            loop_bin = stage_root / "usr" / "local" / "bin" / "zc_gaming_loop"
            self.assertTrue(loop_bin.is_file())
            _run([str(loop_bin), "--selftest", "--frames", "64"])

            targets_cfg = json.loads((stage_root / "etc" / "zc-sovereign" / "targets.json").read_text(encoding="utf-8"))
            self.assertIn("linux-cachyos-eac", targets_cfg["excluded_packages"])
            self.assertIn("easyanticheat", targets_cfg["excluded_packages"])
            self.assertTrue((stage_root / "usr" / "local" / "include" / "zc_csrc" / "zc_posix_fastpipe.h").is_file())
            self.assertTrue((stage_root / "etc" / "pacman.d" / "hooks" / "90-zc-sovereign-upgrade.hook").is_file())


class TestZcLinuxTurbo(unittest.TestCase):
    """Verify `projects/zc_linux_turbo/` `.zc` strict-syntax/fmt and dual-baseline benchmarks."""

    def test_turbo_modules_and_build_and_bench(self) -> None:
        zc_files = [
            "zc_sched_o1.zc",
            "zc_slab_lockfree.zc",
            "zc_crc32_turbo.zc",
            "zc_capsule_filter.zc",
            "zc_ipc_swarm.zc",
            "zc_turbo_kernel.zc",
        ]
        for fname in zc_files:
            p = TURBO_DIR / fname
            _run([sys.executable, str(BIN_ZC), "fmt", "--check", str(p)])
            cmd = [sys.executable, str(BIN_ZC), "--strict-syntax"]
            if fname != "zc_turbo_kernel.zc":
                cmd.append("--emit-lib")
            with tempfile.TemporaryDirectory(prefix="zc_turbo_emit_") as td:
                out_c = Path(td) / f"{p.stem}.c"
                _run([*cmd, "--emit-c", str(out_c), str(p)])
                self.assertTrue(out_c.is_file())

        # Run build_and_bench.py inside a TemporaryDirectory() so tracked files stay untouched
        with tempfile.TemporaryDirectory(prefix="zc_turbo_bench_") as td:
            bench_tmp = Path(td)
            build_dir = bench_tmp / "build"
            res_path = bench_tmp / "bench_host_results.json"
            _run(
                [
                    sys.executable,
                    "-B",
                    str(TURBO_DIR / "build_and_bench.py"),
                    "--build-dir",
                    str(build_dir),
                    "--out-json",
                    str(res_path),
                ],
                cwd=REPO_ROOT,
                timeout=300,
            )
            report = json.loads(res_path.read_text(encoding="utf-8"), parse_float=Fraction)

        labels = {row["label"]: row for row in report["results"]}
        for expected in (
            "stock_o2",
            "cachyos_o3_native_lto",
            "cachyos_o3_algo_parity",
            "zc_turbo_o3",
            "zc_turbo_o3_native_lto",
        ):
            self.assertIn(expected, labels)

        self.assertEqual(report["parity_checks"]["crc_123456789"], "0xcbf43926")
        self.assertEqual(report["parity_checks"]["crc_zcos2"], "0xd1d9302b")
        self.assertEqual(report["verification"]["freestanding"], "PASS")
        self.assertEqual(report["verification"]["selftest_ubsan_pedantic"], "PASS")
        self.assertEqual(report["verification"]["bench_ubsan_pedantic"], "PASS")

        # Exact Fraction checks on speedups (> 0, finite positive timings)
        for metric, sp in report["speedups"].items():
            self.assertGreater(Fraction(sp["zc_lto_vs_stock_o2"]), Fraction(0), msg=metric)
            self.assertGreater(Fraction(sp["zc_lto_vs_cachyos_algo_parity"]), Fraction(0), msg=metric)


if __name__ == "__main__":
    unittest.main(verbosity=2)
