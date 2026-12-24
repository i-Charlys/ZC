#!/usr/bin/env python3
"""Google Colab Plain-CPU Builder: Desktop-Capable Hybrid CachyOS 6.12/cachy + ZC Initramfs.

Runs strictly on a PLAIN CPU Colab VM (NO GPU, NO TPU), ALWAYS stops the session
in `finally:`, and downloads the bootable package into the GITIGNORED folder:
  projects/zc_cachyos_plasma/dist/
    - bzImage                    (CachyOS 6.12/cachy -O3 + ZC native64 lib/*.o)
    - initramfs_zc_shell.cpio.gz (BusyBox static + ZC zc_plasma_supervisor_test)
    - kernel_build_report.json
    - qemu_boot.log
    - receipt.json / receipt.md
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

COLAB_BIN = "/home/kylian/.local/bin/colab"
SESSION = "zc_cachyos_desktop"
PROJ_DIR = Path(__file__).resolve().parent
ZC_ROOT = PROJ_DIR.parent.parent
DIST_DIR = PROJ_DIR / "dist"

ALLOWLIST = (
    "lib/math/gcd.c,lib/bsearch.c,lib/sort.c,lib/rbtree.c,"
    "lib/string.c,lib/hexdump.c,lib/crc32.c,lib/kfifo.c,lib/hweight.c"
)

REMOTE_SCRIPT = r"""
import json, os, re, shutil, subprocess, sys, tarfile, time
from pathlib import Path

ALLOWLIST = "lib/math/gcd.c,lib/bsearch.c,lib/sort.c,lib/rbtree.c,lib/string.c,lib/hexdump.c,lib/crc32.c,lib/kfifo.c,lib/hweight.c"
t_job_start = time.time()

def sh(cmd, cwd=None, check=True, timeout=1800, env=None):
    print("+", cmd, flush=True)
    r = subprocess.run(cmd, shell=True, cwd=cwd, text=True, capture_output=True, timeout=timeout, env=env)
    if check and r.returncode != 0:
        print("STDOUT:", (r.stdout or "")[-2500:], flush=True)
        print("STDERR:", (r.stderr or "")[-2500:], flush=True)
        raise RuntimeError(f"cmd failed ({r.returncode}): {cmd}")
    return r

# 1. Extract uploaded ZC bundle
work = Path("/tmp/zc_desktop_work")
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
with tarfile.open("/tmp/zc_desktop_bundle.tar.gz", "r:gz") as tf:
    if hasattr(tarfile, "data_filter"):
        tf.extractall(work, filter="data")
    else:
        tf.extractall(work)
os.chmod(work / "bin" / "zc", 0o755)
os.chmod(work / "bin" / "zc-kbuild-cc", 0o755)
sys.path.insert(0, str(work))

# 2. Ensure build deps + busybox-static + cpio + qemu
sh(
    "which bc bison flex cpio qemu-system-x86_64 gcc make curl xz busybox >/dev/null 2>&1 "
    "&& test -x /bin/busybox "
    "|| (apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "
    "bc bison flex libelf-dev libssl-dev cpio busybox-static qemu-system-x86 gcc make curl xz-utils git)",
    timeout=300,
)
nproc = os.cpu_count() or 2
gcc_ver = sh("gcc --version | head -n 1").stdout.strip()
cpu_model = sh("lscpu | awk -F: '/Model name/{print $2; exit}' || grep -m1 'model name' /proc/cpuinfo").stdout.strip()
print(f"Colab CPU: {nproc} cores | {cpu_model} | {gcc_ver}", flush=True)

# 3. Fetch CachyOS/linux 6.12/cachy (overlayfs-safe tarball + git fallback)
linux_dir = Path("/tmp/linux_cachyos_desktop")
if not (linux_dir / "Makefile").is_file():
    if linux_dir.exists():
        shutil.rmtree(linux_dir)
    tarball = Path("/tmp/cachyos-6.12-cachy.tar.gz")
    t_dl = time.time()
    dl_ok = False
    try:
        sh(
            "curl -fSL --retry 3 --connect-timeout 20 --speed-limit 1024 --speed-time 30 "
            "-o /tmp/cachyos-6.12-cachy.tar.gz "
            "https://github.com/CachyOS/linux/archive/refs/heads/6.12/cachy.tar.gz",
            timeout=300,
        )
        dl_ok = tarball.is_file() and tarball.stat().st_size > 50_000_000
    except Exception as e:
        print(f"Tarball download failed ({e}), falling back to git clone...", flush=True)
    if dl_ok:
        extract_root = Path("/tmp/cachyos_extract")
        if extract_root.exists():
            shutil.rmtree(extract_root)
        extract_root.mkdir(parents=True)
        sh(f"tar -xzf {tarball} -C {extract_root} --no-same-owner --no-same-permissions --touch", check=False, timeout=300)
        cand = [p for p in extract_root.iterdir() if p.is_dir() and (p / "Makefile").is_file()]
        if not cand:
            print("GNU tar incomplete, falling back to Python tarfile...", flush=True)
            with tarfile.open(tarball, "r:gz") as tf:
                tf.extractall(extract_root, filter="data") if hasattr(tarfile, "data_filter") else tf.extractall(extract_root)
            cand = [p for p in extract_root.iterdir() if p.is_dir() and (p / "Makefile").is_file()]
        assert cand, "Failed to locate extracted CachyOS Makefile"
        cand[0].rename(linux_dir)
        tarball.unlink(missing_ok=True)
        kernel_source = "github:CachyOS/linux/6.12/cachy.tar.gz"
        print(f"Fetched & extracted CachyOS 6.12/cachy in {time.time()-t_dl:.1f}s", flush=True)
    else:
        sh(
            "GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=30 "
            "git clone --depth 1 --branch 6.12/cachy https://github.com/CachyOS/linux.git /tmp/linux_cachyos_desktop",
            timeout=360,
        )
        kernel_source = sh("git rev-parse HEAD", cwd=linux_dir).stdout.strip()
else:
    kernel_source = "cached:/tmp/linux_cachyos_desktop"

# 4. Configure lean desktop-capable x86_64 kernel from tinyconfig + explicit QEMU/desktop =y flags
sh("make tinyconfig", cwd=linux_dir)
cfg_flags = (
    "--enable CONFIG_64BIT "
    "--enable CONFIG_SMP "
    "--enable CONFIG_ACPI "
    "--enable CONFIG_PRINTK "
    "--enable CONFIG_EARLY_PRINTK "
    "--enable CONFIG_BUG "
    "--enable CONFIG_BINFMT_ELF "
    "--enable CONFIG_BINFMT_SCRIPT "
    "--enable CONFIG_BLK_DEV_INITRD "
    "--enable CONFIG_RD_GZIP "
    "--enable CONFIG_PROC_FS "
    "--enable CONFIG_SYSFS "
    "--enable CONFIG_TMPFS "
    "--enable CONFIG_DEVTMPFS "
    "--enable CONFIG_DEVTMPFS_MOUNT "
    "--enable CONFIG_TTY "
    "--enable CONFIG_VT "
    "--enable CONFIG_VT_CONSOLE "
    "--enable CONFIG_UNIX98_PTYS "
    "--enable CONFIG_SERIAL_8250 "
    "--enable CONFIG_SERIAL_8250_CONSOLE "
    "--enable CONFIG_EPOLL "
    "--enable CONFIG_FUTEX "
    "--enable CONFIG_SIGNALFD "
    "--enable CONFIG_TIMERFD "
    "--enable CONFIG_EVENTFD "
    "--enable CONFIG_SHMEM "
    "--enable CONFIG_INOTIFY_USER "
    "--enable CONFIG_CGROUPS "
    "--enable CONFIG_NAMESPACES "
    "--enable CONFIG_NET "
    "--enable CONFIG_NETDEVICES "
    "--enable CONFIG_NET_CORE "
    "--enable CONFIG_UNIX "
    "--enable CONFIG_INET "
    "--enable CONFIG_BLOCK "
    "--enable CONFIG_BLK_DEV_LOOP "
    "--enable CONFIG_SCSI "
    "--enable CONFIG_BLK_DEV_SR "
    "--enable CONFIG_ATA "
    "--enable CONFIG_EXT4_FS "
    "--enable CONFIG_MISC_FILESYSTEMS "
    "--enable CONFIG_SQUASHFS "
    "--enable CONFIG_SQUASHFS_ZSTD "
    "--enable CONFIG_SQUASHFS_XZ "
    "--enable CONFIG_SQUASHFS_LZ4 "
    "--enable CONFIG_OVERLAY_FS "
    "--enable CONFIG_ISO9660_FS "
    "--enable CONFIG_FUSE_FS "
    "--enable CONFIG_PCI "
    "--enable CONFIG_USB_SUPPORT "
    "--enable CONFIG_USB "
    "--enable CONFIG_HID "
    "--enable CONFIG_USB_HID "
    "--enable CONFIG_VIRTIO_MENU "
    "--enable CONFIG_VIRTIO "
    "--enable CONFIG_VIRTIO_PCI "
    "--enable CONFIG_VIRTIO_BLK "
    "--enable CONFIG_VIRTIO_NET "
    "--enable CONFIG_VIRTIO_CONSOLE "
    "--enable CONFIG_VIRTIO_INPUT "
    "--enable CONFIG_INPUT "
    "--enable CONFIG_INPUT_EVDEV "
    "--enable CONFIG_DRM "
    "--enable CONFIG_DRM_VIRTIO_GPU "
    "--enable CONFIG_DRM_SIMPLEDRM "
    "--enable CONFIG_DRM_FBDEV_EMULATION "
    "--enable CONFIG_FB "
    "--enable CONFIG_FRAMEBUFFER_CONSOLE "
    "--enable CONFIG_CACHY "
    "--disable CONFIG_CC_OPTIMIZE_FOR_SIZE "
    "--enable CONFIG_CC_OPTIMIZE_FOR_PERFORMANCE_O3 "
    "--disable CONFIG_WERROR "
    "--enable CONFIG_DEBUG_INFO_NONE "
    "--enable CONFIG_GENERIC_HWEIGHT "
    "--enable CONFIG_CRC32 "
    '--set-str CONFIG_LOCALVERSION "-cachyos-zc-desktop" '
)
sh(f"./scripts/config {cfg_flags}", cwd=linux_dir)
sh("make olddefconfig", cwd=linux_dir)

dot_cfg = (linux_dir / ".config").read_text(encoding="utf-8", errors="replace")
extra_kcflags = []
for sym, val in (("CONFIG_ANON_MIN_RATIO", "15"), ("CONFIG_CLEAN_LOW_RATIO", "0"), ("CONFIG_CLEAN_MIN_RATIO", "15")):
    if f"{sym}=" not in dot_cfg:
        extra_kcflags.append(f"-D{sym}={val}")
kcflags_arg = f' KCFLAGS="{" ".join(extra_kcflags)}"' if extra_kcflags else ""

# 5. Build bzImage via bin/zc-kbuild-cc drop-in wrapper (streaming progress)
kbuild_log = Path("/tmp/zc_kbuild_desktop.jsonl")
kbuild_log.unlink(missing_ok=True)
build_env = os.environ.copy()
build_env["ZC_ALLOWLIST"] = ALLOWLIST
build_env["ZC_KBUILD_LOG"] = str(kbuild_log)
build_env["ZC_STRICT_CI"] = "0"
build_env["ZC_REAL_CC"] = "gcc"
build_env["ZC_ROOT"] = str(work)

t_build = time.time()
make_cmd = f'make -j{nproc} CC="{work}/bin/zc-kbuild-cc" REAL_CC=gcc{kcflags_arg} bzImage'
print("+", make_cmd, flush=True)
proc = subprocess.Popen(
    make_cmd,
    shell=True,
    cwd=linux_dir,
    env=build_env,
    stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT,
    text=True,
    bufsize=1,
)
tail_lines = []
line_count = 0
for raw_line in proc.stdout:
    line = raw_line.rstrip("\n")
    line_count += 1
    tail_lines.append(line)
    if len(tail_lines) > 80:
        tail_lines.pop(0)
    if (
        line_count % 40 == 0
        or "  LD " in line
        or "  BZ " in line
        or "Kernel:" in line
        or "error:" in line.lower()
        or "fatal error" in line.lower()
    ):
        print(f"[make {time.time()-t_build:5.0f}s #{line_count}] {line}", flush=True)
rc = proc.wait(timeout=1800)
if rc != 0:
    print("MAKE TAIL:\n" + "\n".join(tail_lines), flush=True)
    raise RuntimeError(f"cmd failed ({rc}): {make_cmd}")
build_sec = round(time.time() - t_build, 2)
bz = linux_dir / "arch" / "x86" / "boot" / "bzImage"
assert bz.is_file(), "bzImage missing!"
bz_bytes = bz.stat().st_size
shutil.copy2(bz, "/tmp/bzImage")
print(f"Built desktop CachyOS bzImage ({bz_bytes} B) in {build_sec}s", flush=True)

# 6. Build static ZC plasma supervisor + POSIX 0-syscall Data Plane + Runara 2D + BusyBox initramfs
sup_zc = work / "projects" / "zc_cachyos_plasma" / "zc_plasma_supervisor.zc"
sup_test_c = work / "projects" / "zc_cachyos_plasma" / "zc_plasma_supervisor_test.c"
sup_gen_c = Path("/tmp/zc_plasma_supervisor_gen.c")
sup_bin = Path("/tmp/zc_plasma_supervisor_test")
posix_c = work / "projects" / "zc_cachyos_plasma" / "zc_posix_dataplane_bench.c"
posix_bin = Path("/tmp/zc_posix_dataplane_bench")
runara_c = work / "csrc" / "test_runara_2d.c"
runara_bin = Path("/tmp/zc_runara_2d_test")

sh(f"{sys.executable} {work}/bin/zc --strict-syntax --emit-lib --emit-c {sup_gen_c} {sup_zc}", cwd=work, timeout=120)
sh(
    f"gcc -std=c11 -O3 -static -UNDEBUG -Wall -Wextra -Werror -I{work}/csrc -I/tmp {sup_test_c} -o {sup_bin}",
    timeout=120,
)
sh(
    f"gcc -std=c11 -O3 -static -UNDEBUG -Wall -Wextra -Werror -I{work}/csrc {posix_c} -o {posix_bin}",
    timeout=120,
)
sh(
    f"gcc -std=c11 -O3 -static -UNDEBUG -Wall -Wextra -Werror -I{work}/csrc {runara_c} -o {runara_bin}",
    timeout=120,
)

initrd_dir = Path("/tmp/initramfs_root")
if initrd_dir.exists():
    shutil.rmtree(initrd_dir)
for d in ("bin", "sbin", "etc", "proc", "sys", "dev", "tmp", "run", "usr/bin", "usr/sbin"):
    (initrd_dir / d).mkdir(parents=True, exist_ok=True)
os.chmod(initrd_dir / "tmp", 0o1777)
shutil.copy2("/bin/busybox", initrd_dir / "bin" / "busybox")
os.chmod(initrd_dir / "bin" / "busybox", 0o755)
for src_b, name in ((sup_bin, "zc_plasma_supervisor_test"), (posix_bin, "zc_posix_dataplane_bench"), (runara_bin, "zc_runara_2d_test")):
    shutil.copy2(src_b, initrd_dir / "bin" / name)
    os.chmod(initrd_dir / "bin" / name, 0o755)

bench_helper = initrd_dir / "bin" / "zc-bench"
bench_helper.write_text(
    "#!/bin/busybox sh\n"
    "/bin/zc_plasma_supervisor_test && /bin/zc_posix_dataplane_bench && /bin/zc_runara_2d_test\n",
    encoding="utf-8",
)
os.chmod(bench_helper, 0o755)

init_script = initrd_dir / "init"
init_script.write_text(
    "#!/bin/busybox sh\n"
    "/bin/busybox --install -s /bin\n"
    "mount -t proc proc /proc\n"
    "mount -t sysfs sysfs /sys\n"
    "mount -t devtmpfs devtmpfs /dev 2>/dev/null || true\n"
    "chmod 1777 /tmp 2>/dev/null || true\n"
    "echo \"\"\n"
    "echo \"=== CachyOS 6.12/cachy Hybrid ZC Desktop Kernel ===\"\n"
    "echo \"KERNEL=$(uname -a)\"\n"
    "SUP=FAIL; PDP=FAIL; RN2D=FAIL\n"
    "/bin/zc_plasma_supervisor_test && SUP=PASS\n"
    "/bin/zc_posix_dataplane_bench && PDP=PASS\n"
    "/bin/zc_runara_2d_test && RN2D=PASS\n"
    "if [ \"$SUP\" = \"PASS\" ] && [ \"$PDP\" = \"PASS\" ] && [ \"$RN2D\" = \"PASS\" ]; then\n"
    "    echo \"[ZC_CACHYOS_DESKTOP_BOOT_OK] uname=$(uname -r) supervisor=$SUP posix_dataplane=$PDP runara_2d=$RN2D\"\n"
    "else\n"
    "    echo \"[ZC_CACHYOS_DESKTOP_BOOT_FAIL] supervisor=$SUP posix_dataplane=$PDP runara_2d=$RN2D\"\n"
    "fi\n"
    "if grep -q zc_autotest /proc/cmdline; then\n"
    "    poweroff -f\n"
    "fi\n"
    "exec /bin/sh\n",
    encoding="utf-8",
)
os.chmod(init_script, 0o755)
sh("find . -print0 | cpio --null -ov --format=newc 2>/dev/null | gzip -9 > /tmp/initramfs_zc_shell.cpio.gz", cwd=initrd_dir, timeout=120)
initrd_bytes = Path("/tmp/initramfs_zc_shell.cpio.gz").stat().st_size
print(f"Built initramfs_zc_shell.cpio.gz ({initrd_bytes} B)", flush=True)

# 7. Boot-verify in QEMU with zc_autotest
t_boot = time.time()
q_cmd = [
    "qemu-system-x86_64",
    "-kernel", "/tmp/bzImage",
    "-initrd", "/tmp/initramfs_zc_shell.cpio.gz",
    "-m", "512M",
    "-nographic",
    "-no-reboot",
    "-append", "console=ttyS0 earlyprintk=serial zc_autotest panic=-1",
]
qp = subprocess.Popen(q_cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
try:
    q_out, _ = qp.communicate(timeout=60)
    q_to = False
except subprocess.TimeoutExpired:
    qp.kill()
    q_out, _ = qp.communicate()
    q_to = True
boot_sec = round(time.time() - t_boot, 2)
q_out = q_out or ""
Path("/tmp/qemu_boot.log").write_text(q_out, encoding="utf-8")
boot_ok = ("[ZC_CACHYOS_DESKTOP_BOOT_OK]" in q_out) and (qp.returncode == 0) and (not q_to)
print(f"QEMU boot ({boot_sec}s, rc={qp.returncode}, timed_out={q_to}): boot_ok={boot_ok}", flush=True)

# 8. Summarize telemetry + generate Anneal receipt
telemetry = []
if kbuild_log.is_file():
    for ln in kbuild_log.read_text(encoding="utf-8", errors="replace").splitlines():
        ln = ln.strip()
        if ln:
            try:
                telemetry.append(json.loads(ln))
            except Exception:
                pass
summary = {
    "total_events": len(telemetry),
    "lifted": sum(1 for r in telemetry if r.get("status") == "lifted"),
    "fallback": sum(1 for r in telemetry if r.get("status") == "fallback"),
    "errors": sum(1 for r in telemetry if r.get("status") == "error"),
}
print("TELEMETRY SUMMARY:", json.dumps(summary), flush=True)
for r in telemetry:
    print(f"  TU {r.get('tu') or r.get('src')}: status={r.get('status')} reason={r.get('reason','')}", flush=True)

sh(
    f"{sys.executable} -m zclang.verify_receipt "
    f"--out /tmp/receipt.json --md-out /tmp/receipt.md "
    f"--kbuild-log {kbuild_log} --target x86_64-unknown-linux-gnu "
    f'--flags "-O3 CONFIG_CACHY=y tinyconfig+desktop"',
    cwd=work,
    timeout=60,
)

kcfg_keys = (
    "CONFIG_CACHY", "CONFIG_CC_OPTIMIZE_FOR_PERFORMANCE_O3", "CONFIG_ACPI", "CONFIG_UNIX",
    "CONFIG_NET", "CONFIG_INET", "CONFIG_DRM_VIRTIO_GPU", "CONFIG_DRM_SIMPLEDRM",
    "CONFIG_SQUASHFS", "CONFIG_SQUASHFS_ZSTD", "CONFIG_OVERLAY_FS", "CONFIG_ISO9660_FS",
    "CONFIG_CGROUPS", "CONFIG_NAMESPACES", "CONFIG_USB", "CONFIG_USB_HID",
    "CONFIG_SCSI", "CONFIG_BLK_DEV_SR", "CONFIG_ATA",
    "CONFIG_VIRTIO_BLK", "CONFIG_VIRTIO_NET", "CONFIG_VIRTIO_INPUT", "CONFIG_LOCALVERSION",
)
kcfg_report = {
    k: next((ln.strip() for ln in dot_cfg.splitlines() if ln.startswith(f"{k}=") or ln.startswith(f"# {k} is not set")), "absent")
    for k in kcfg_keys
}

report = {
    "kernel_source": kernel_source,
    "kconfig": kcfg_report,
    "tinyconfig_kcflags_workaround": extra_kcflags,
    "allowlist": ALLOWLIST.split(","),
    "colab_cpus": nproc,
    "cpu_model": cpu_model,
    "gcc_version": gcc_ver,
    "build_sec": build_sec,
    "bzimage_bytes": bz_bytes,
    "initramfs_bytes": initrd_bytes,
    "telemetry_summary": summary,
    "telemetry": telemetry,
    "qemu_boot": {
        "rc": qp.returncode,
        "boot_sec": boot_sec,
        "timed_out": q_to,
        "boot_ok": boot_ok,
    },
    "total_remote_sec": round(time.time() - t_job_start, 2),
}
Path("/tmp/kernel_build_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
print("DESKTOP_REPORT_WRITTEN_OK", flush=True)
"""


def run_cmd(cmd: list[str], *, check: bool = True, timeout: int = 1800, stream: bool = False) -> subprocess.CompletedProcess[str]:
    print("+", " ".join(cmd), flush=True)
    if stream:
        r = subprocess.run(cmd, text=True, timeout=timeout)
    else:
        r = subprocess.run(cmd, text=True, capture_output=True, timeout=timeout)
        if r.stdout:
            print(r.stdout[-8000:], flush=True)
        if r.stderr and r.returncode != 0:
            print("STDERR:", r.stderr[-3000:], flush=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"Command failed ({r.returncode}): {' '.join(cmd)}")
    return r


def parse_balance(stdout: str) -> float | None:
    m = re.search(r"Current balance:\s*([0-9]+(?:\.[0-9]+)?)\s*compute units", stdout)
    return float(m.group(1)) if m else None


def build_bundle(dst: Path) -> None:
    with tarfile.open(dst, "w:gz") as tf:
        for h in sorted((ZC_ROOT / "csrc").glob("*.h")):
            tf.add(h, arcname=f"csrc/{h.name}")
        for rel in (
            "bin/zc",
            "bin/zc-kbuild-cc",
            "python/verify_farkas_cert.py",
            "projects/zc_cachyos_plasma/zc_plasma_supervisor.zc",
            "projects/zc_cachyos_plasma/zc_plasma_supervisor_test.c",
            "projects/zc_cachyos_plasma/zc_posix_dataplane_bench.c",
            "csrc/test_runara_2d.c",
        ):
            p = ZC_ROOT / rel
            if p.is_file():
                tf.add(p, arcname=rel)
        stdlib_dir = ZC_ROOT / "stdlib"
        if stdlib_dir.is_dir():
            for p in stdlib_dir.rglob("*"):
                if p.is_file() and "__pycache__" not in p.parts:
                    tf.add(p, arcname=p.relative_to(ZC_ROOT).as_posix())
        for p in (ZC_ROOT / "zclang").rglob("*"):
            if "__pycache__" in p.parts or p.suffix == ".pyc":
                continue
            if p.is_file():
                tf.add(p, arcname=p.relative_to(ZC_ROOT).as_posix())


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run-bundle", action="store_true")
    args = ap.parse_args()

    DIST_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        bundle = Path(td) / "zc_desktop_bundle.tar.gz"
        build_bundle(bundle)
        print(f"Created bundle {bundle.stat().st_size / 1024:.1f} KiB", flush=True)
        if args.dry_run_bundle:
            return 0

        bal_before_r = run_cmd([COLAB_BIN, "usage"], check=False, timeout=30)
        bal_before = parse_balance(bal_before_r.stdout or "")
        run_cmd([COLAB_BIN, "sessions"], check=False, timeout=30)

        remote_py = Path(td) / "remote_desktop.py"
        remote_py.write_text(REMOTE_SCRIPT, encoding="utf-8")

        t_wall = time.time()
        started = False
        bal_after: float | None = None
        try:
            run_cmd([COLAB_BIN, "new", "-s", SESSION], timeout=240)
            started = True
            run_cmd([COLAB_BIN, "upload", "-s", SESSION, str(bundle), "/tmp/zc_desktop_bundle.tar.gz"], timeout=180)
            run_cmd([COLAB_BIN, "exec", "-s", SESSION, "--timeout", "1800", "-f", str(remote_py)], timeout=1920, stream=True)
            for remote_name, local_name in (
                ("/tmp/bzImage", "bzImage"),
                ("/tmp/initramfs_zc_shell.cpio.gz", "initramfs_zc_shell.cpio.gz"),
                ("/tmp/kernel_build_report.json", "kernel_build_report.json"),
                ("/tmp/qemu_boot.log", "qemu_boot.log"),
                ("/tmp/receipt.json", "receipt.json"),
                ("/tmp/receipt.md", "receipt.md"),
            ):
                run_cmd([COLAB_BIN, "download", "-s", SESSION, remote_name, str(DIST_DIR / local_name)], timeout=180)
        finally:
            if started:
                run_cmd([COLAB_BIN, "stop", "-s", SESSION], check=False, timeout=120)
            run_cmd([COLAB_BIN, "sessions"], check=False, timeout=30)
            bal_after_r = run_cmd([COLAB_BIN, "usage"], check=False, timeout=30)
            bal_after = parse_balance(bal_after_r.stdout or "")

    # Copy Windows launcher into dist/
    ps1_src = PROJ_DIR / "launch_cachyos_plasma_qemu.ps1"
    if ps1_src.is_file():
        shutil.copy2(ps1_src, DIST_DIR / "launch_cachyos_plasma_qemu.ps1")

    rep_p = DIST_DIR / "kernel_build_report.json"
    if rep_p.is_file():
        data = json.loads(rep_p.read_text(encoding="utf-8"))
        spend = round(bal_before - bal_after, 4) if (bal_before is not None and bal_after is not None) else None
        data["colab_billing"] = {
            "session_name": SESSION,
            "accelerator": "CPU_ONLY",
            "balance_before": bal_before,
            "balance_after": bal_after,
            "compute_units_spent": spend,
            "wall_time_sec": round(time.time() - t_wall, 2),
        }
        rep_p.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
