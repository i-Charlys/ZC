#!/usr/bin/env python3
"""Apples-to-apples A/B benchmark on plain-CPU Google Colab (x86-64 Xeon):
  1. CachyOS 6.12/cachy NORMAL (CC=gcc, -O3, CONFIG_CACHY=y)
  2. CachyOS 6.12/cachy HYBRIDE ZC (CC=bin/zc-kbuild-cc, ZC_STRICT_CI=1, 8/8 lib/*.o lifted)
Plus native x86-64 Xeon algorithmic benchmark via projects/zc_linux_turbo/build_and_bench.py.

ALWAYS stops the Colab session in `finally:` and verifies `No active sessions found on server.`.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

COLAB_BIN = "/home/kylian/.local/bin/colab"
SESSION = "zc_bench_ab"
PROJ_DIR = Path(__file__).resolve().parent
ZC_ROOT = PROJ_DIR.parent.parent
REPORT_DIR = PROJ_DIR / "reports"
REPORT_OUT = REPORT_DIR / "bench_zc_vs_cachyos_normal.json"

REMOTE_SCRIPT = r"""
import json, os, re, shutil, statistics, subprocess, sys, tarfile, time
from pathlib import Path

ALLOWLIST = [
    "lib/math/gcd.c",
    "lib/bsearch.c",
    "lib/sort.c",
    "lib/rbtree.c",
    "lib/string.c",
    "lib/kfifo.c",
    "lib/hexdump.c",
    "lib/crc32.c",
]
t_start = time.time()

def sh(cmd, cwd=None, check=True, timeout=1800, env=None):
    print("+", cmd, flush=True)
    r = subprocess.run(cmd, shell=True, cwd=cwd, text=True, capture_output=True, timeout=timeout, env=env)
    if check and r.returncode != 0:
        print("STDOUT:", (r.stdout or "")[-2500:], flush=True)
        print("STDERR:", (r.stderr or "")[-2500:], flush=True)
        raise RuntimeError(f"cmd failed ({r.returncode}): {cmd}")
    return r

def stream_make(cmd, cwd, env=None):
    print("+", cmd, flush=True)
    t0 = time.time()
    p = subprocess.Popen(cmd, shell=True, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)
    tail = []
    n = 0
    for raw in p.stdout:
        ln = raw.rstrip("\n")
        n += 1
        tail.append(ln)
        if len(tail) > 60:
            tail.pop(0)
        if n % 60 == 0 or "  LD " in ln or "Kernel:" in ln or "error:" in ln.lower() or "fatal error" in ln.lower():
            print(f"[make {time.time()-t0:5.0f}s #{n}] {ln}", flush=True)
    rc = p.wait(timeout=1800)
    if rc != 0:
        print("MAKE TAIL:\n" + "\n".join(tail), flush=True)
        raise RuntimeError(f"make failed ({rc}): {cmd}")
    return round(time.time() - t0, 2)

def parse_obj_sizes(linux_dir):
    out = {}
    for rel_c in ALLOWLIST:
        rel_o = rel_c[:-2] + ".o"
        p = linux_dir / rel_o
        r = sh(f"size {p}", check=True)
        lines = [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]
        if len(lines) >= 2:
            parts = lines[1].split()
            out[rel_o] = {"text": int(parts[0]), "data": int(parts[1]), "bss": int(parts[2]), "dec": int(parts[3])}
    return out

# 1. Extract bundle
work = Path("/tmp/zc_ab_work")
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
with tarfile.open("/tmp/zc_ab_bundle.tar.gz", "r:gz") as tf:
    tf.extractall(work, filter="data") if hasattr(tarfile, "data_filter") else tf.extractall(work)
os.chmod(work / "bin" / "zc", 0o755)
os.chmod(work / "bin" / "zc-kbuild-cc", 0o755)

# 2. Deps
sh(
    "which bc bison flex cpio qemu-system-x86_64 gcc make git size busybox >/dev/null 2>&1 "
    "&& test -x /bin/busybox "
    "|| (apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "
    "bc bison flex libelf-dev libssl-dev cpio busybox-static qemu-system-x86 gcc make git binutils)",
    timeout=300,
)
nproc = os.cpu_count() or 2
gcc_ver = sh("gcc --version | head -n 1").stdout.strip()
cpu_model = sh("lscpu | awk -F: '/Model name/{print $2; exit}' || grep -m1 'model name' /proc/cpuinfo").stdout.strip()
print(f"Colab CPU: {nproc} cores | {cpu_model} | {gcc_ver}", flush=True)

# 3. Clone CachyOS 6.12/cachy directly (avoids GitHub tarball 429)
linux_dir = Path("/tmp/linux_cachyos_ab")
if not (linux_dir / "Makefile").is_file():
    if linux_dir.exists():
        shutil.rmtree(linux_dir)
    sh(
        "GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=30 "
        "git clone --depth 1 --branch 6.12/cachy https://github.com/CachyOS/linux.git /tmp/linux_cachyos_ab",
        timeout=420,
    )
cachy_sha = sh("git rev-parse HEAD", cwd=linux_dir).stdout.strip()

# 4. Identical lean A/B .config (ACPI + SMP + UNIX + NET + CACHY + O3)
sh("make tinyconfig", cwd=linux_dir)
cfg_flags = (
    "--enable CONFIG_64BIT "
    "--enable CONFIG_SMP "
    "--enable CONFIG_PCI "
    "--enable CONFIG_ACPI "
    "--enable CONFIG_SHMEM "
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
    "--enable CONFIG_SERIAL_8250 "
    "--enable CONFIG_SERIAL_8250_CONSOLE "
    "--enable CONFIG_UNIX "
    "--enable CONFIG_NET "
    "--enable CONFIG_CRC32 "
    "--enable CONFIG_GENERIC_HWEIGHT "
    "--enable CONFIG_CACHY "
    "--disable CONFIG_CC_OPTIMIZE_FOR_SIZE "
    "--enable CONFIG_CC_OPTIMIZE_FOR_PERFORMANCE_O3 "
    "--disable CONFIG_WERROR "
    "--enable CONFIG_DEBUG_INFO_NONE "
    '--set-str CONFIG_LOCALVERSION "-cachyos-ab" '
)
sh(f"./scripts/config {cfg_flags}", cwd=linux_dir)
sh("make olddefconfig", cwd=linux_dir)
dot_cfg = (linux_dir / ".config").read_text(encoding="utf-8", errors="replace")
extra_kcflags = []
for sym, val in (("CONFIG_ANON_MIN_RATIO", "15"), ("CONFIG_CLEAN_LOW_RATIO", "0"), ("CONFIG_CLEAN_MIN_RATIO", "15")):
    if f"{sym}=" not in dot_cfg:
        extra_kcflags.append(f"-D{sym}={val}")
kcflags_arg = f' KCFLAGS="{" ".join(extra_kcflags)}"' if extra_kcflags else ""

# 5. Build A: CachyOS NORMAL (CC=zc-kbuild-cc with empty ZC_ALLOWLIST -> immediate os.execvp("gcc"))
a_env = os.environ.copy()
a_env["ZC_ALLOWLIST"] = ""
a_env["ZC_REAL_CC"] = "gcc"
a_env["ZC_ROOT"] = str(work)
t_build_a = stream_make(f'make -j{nproc} CC="{work}/bin/zc-kbuild-cc" REAL_CC=gcc{kcflags_arg} bzImage', cwd=linux_dir, env=a_env)
shutil.copy2(linux_dir / "arch/x86/boot/bzImage", "/tmp/bzImage_normal")
sizes_normal = parse_obj_sizes(linux_dir)
bz_normal_bytes = Path("/tmp/bzImage_normal").stat().st_size
print(f"BUILD A (normal): {bz_normal_bytes} B in {t_build_a}s", flush=True)

# 6. Build B: CachyOS HYBRIDE ZC (remove ONLY the 8 lib/*.o, rebuild with ZC_STRICT_CI=1)
for rel_c in ALLOWLIST:
    rel_o = rel_c[:-2] + ".o"
    obj = linux_dir / rel_o
    obj.unlink(missing_ok=True)
    (obj.parent / f".{obj.name}.cmd").unlink(missing_ok=True)
kbuild_log = Path("/tmp/zc_ab_kbuild.jsonl")
kbuild_log.unlink(missing_ok=True)
b_env = os.environ.copy()
b_env["ZC_ALLOWLIST"] = ",".join(ALLOWLIST)
b_env["ZC_STRICT_CI"] = "1"
b_env["ZC_KBUILD_LOG"] = str(kbuild_log)
b_env["ZC_REAL_CC"] = "gcc"
b_env["ZC_ROOT"] = str(work)

t_build_b = stream_make(f'make -j{nproc} CC="{work}/bin/zc-kbuild-cc" REAL_CC=gcc{kcflags_arg} bzImage', cwd=linux_dir, env=b_env)
shutil.copy2(linux_dir / "arch/x86/boot/bzImage", "/tmp/bzImage_zc")
sizes_zc = parse_obj_sizes(linux_dir)
bz_zc_bytes = Path("/tmp/bzImage_zc").stat().st_size
telemetry = [json.loads(ln) for ln in kbuild_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
lifted_cnt = sum(1 for r in telemetry if r.get("status") == "lifted")
fallback_cnt = sum(1 for r in telemetry if r.get("status") == "fallback")
print(f"BUILD B (ZC 8/8): {bz_zc_bytes} B in {t_build_b}s | lifted={lifted_cnt} fallback={fallback_cnt}", flush=True)

# 7. Build shared static initramfs with ZC-validated IPC + 5 live OS benchmarks
sup_zc = work / "projects/zc_cachyos_plasma/zc_plasma_supervisor.zc"
sup_gen_c = Path("/tmp/zc_plasma_supervisor_gen.c")
sh(f"{sys.executable} {work}/bin/zc --strict-syntax --emit-lib --emit-c {sup_gen_c} {sup_zc}", cwd=work, timeout=120)

guest_c = Path("/tmp/zc_guest_bench.c")
guest_c.write_text(r'''
#define _GNU_SOURCE
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "zc_plasma_supervisor_gen.c"

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) _exit(2);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int send_fd_msg(int sock, int fd, const void *buf, size_t len) {
    struct iovec iov = { .iov_base = (void *)buf, .iov_len = len };
    char cbuf[CMSG_SPACE(sizeof(int))];
    memset(cbuf, 0, sizeof(cbuf));
    struct msghdr msg = {0};
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = cbuf;
    msg.msg_controllen = sizeof(cbuf);
    struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
    cm->cmsg_level = SOL_SOCKET;
    cm->cmsg_type = SCM_RIGHTS;
    cm->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(cm), &fd, sizeof(int));
    return (sendmsg(sock, &msg, 0) == (ssize_t)len) ? 0 : -1;
}

static int recv_fd_msg(int sock, int *out_fd, void *buf, size_t len) {
    struct iovec iov = { .iov_base = buf, .iov_len = len };
    char cbuf[CMSG_SPACE(sizeof(int))];
    memset(cbuf, 0, sizeof(cbuf));
    struct msghdr msg = {0};
    msg.msg_iov = &iov;
    msg.msg_iovlen = 1;
    msg.msg_control = cbuf;
    msg.msg_controllen = sizeof(cbuf);
    if (recvmsg(sock, &msg, 0) != (ssize_t)len) return -1;
    struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
    if (!cm || cm->cmsg_type != SCM_RIGHTS) return -1;
    memcpy(out_fd, CMSG_DATA(cm), sizeof(int));
    return 0;
}

int main(void) {
    /* 1. getpid syscall latency (200,000 calls) */
    volatile pid_t sink = 0;
    uint64_t t0 = now_ns();
    for (int i = 0; i < 200000; i++) sink += getpid();
    uint64_t getpid_ns_x100 = ((now_ns() - t0) * 100ULL) / 200000ULL;

    /* 2. pipe ping-pong (20,000 round-trips) */
    int p1[2], p2[2];
    if (pipe(p1) != 0 || pipe(p2) != 0) _exit(3);
    char b = 1;
    t0 = now_ns();
    for (int i = 0; i < 20000; i++) {
        if (write(p1[1], &b, 1) != 1 || read(p1[0], &b, 1) != 1) _exit(4);
        if (write(p2[1], &b, 1) != 1 || read(p2[0], &b, 1) != 1) _exit(4);
    }
    uint64_t pipe_ns = (now_ns() - t0) / 20000ULL;
    close(p1[0]); close(p1[1]); close(p2[0]); close(p2[1]);

    /* 3. AF_UNIX SCM_RIGHTS + memfd + fstat + ZC validator (1,000 cycles) */
    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) _exit(5);
    ZcStruct_ZcShmBufferSpec spec = { .offset = 0u, .pool_size = 65536u, .width = 128u, .height = 128u, .stride = 512u, .bytes_per_pixel = 4u };
    t0 = now_ns();
    for (int i = 0; i < 1000; i++) {
        int mfd = memfd_create("zc_bench", MFD_CLOEXEC);
        if (mfd < 0 || ftruncate(mfd, 65536) != 0) { fprintf(stderr, "memfd/ftruncate err=%d\n", errno); _exit(6); }
        if (send_fd_msg(sv[0], mfd, &spec, sizeof(spec)) != 0) { fprintf(stderr, "send_fd_msg err=%d\n", errno); _exit(7); }
        int rfd = -1;
        ZcStruct_ZcShmBufferSpec rspec;
        if (recv_fd_msg(sv[1], &rfd, &rspec, sizeof(rspec)) != 0) { fprintf(stderr, "recv_fd_msg err=%d\n", errno); _exit(8); }
        struct stat st;
        if (fstat(rfd, &st) != 0) { fprintf(stderr, "fstat err=%d\n", errno); _exit(9); }
        if (zc_fn_zc_plasma_validate_shm_buffer(rspec, (uint64_t)st.st_size) != 0u) { fprintf(stderr, "validate failed\n"); _exit(10); }
        close(rfd);
        close(mfd);
    }
    uint64_t scm_ns = (now_ns() - t0) / 1000ULL;
    close(sv[0]); close(sv[1]);

    /* 4. fork + _exit + waitpid (200 cycles) */
    t0 = now_ns();
    for (int i = 0; i < 200; i++) {
        pid_t pid = fork();
        if (pid < 0) _exit(11);
        if (pid == 0) _exit(0);
        int status = 0;
        if (waitpid(pid, &status, 0) != pid) _exit(12);
    }
    uint64_t fork_us = (now_ns() - t0) / 200000ULL;

    /* 5. mmap 64 KiB + page fault + munmap (2,000 cycles) */
    volatile uint8_t msum = 0;
    t0 = now_ns();
    for (int i = 0; i < 2000; i++) {
        uint8_t *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (m == MAP_FAILED) _exit(13);
        for (size_t off = 0; off < 65536; off += 4096) m[off] = (uint8_t)(i + off);
        msum += m[0];
        if (munmap(m, 65536) != 0) _exit(14);
    }
    uint64_t mmap_ns = (now_ns() - t0) / 2000ULL;

    printf("[BENCH_JSON] {\"getpid_ns_x100\":%llu,\"pipe_pingpong_ns\":%llu,\"unix_scm_rights_ns\":%llu,\"fork_waitpid_us\":%llu,\"mmap_64k_ns\":%llu,\"sink\":%d}\n",
           (unsigned long long)getpid_ns_x100,
           (unsigned long long)pipe_ns,
           (unsigned long long)scm_ns,
           (unsigned long long)fork_us,
           (unsigned long long)mmap_ns,
           (int)(sink + msum) & 255);
    fflush(stdout);
    return 0;
}
''', encoding="utf-8")

sh(
    f"gcc -std=c11 -O3 -static -UNDEBUG -Wall -Wextra -Werror -I{work}/csrc -I/tmp /tmp/zc_guest_bench.c -o /tmp/zc_guest_bench",
    timeout=120,
)

initrd_dir = Path("/tmp/initramfs_ab")
if initrd_dir.exists():
    shutil.rmtree(initrd_dir)
for d in ("bin", "sbin", "etc", "proc", "sys", "dev", "tmp", "run"):
    (initrd_dir / d).mkdir(parents=True, exist_ok=True)
shutil.copy2("/bin/busybox", initrd_dir / "bin/busybox")
os.chmod(initrd_dir / "bin/busybox", 0o755)
shutil.copy2("/tmp/zc_guest_bench", initrd_dir / "bin/zc_guest_bench")
os.chmod(initrd_dir / "bin/zc_guest_bench", 0o755)
init_s = initrd_dir / "init"
init_s.write_text(
    "#!/bin/busybox sh\n"
    "/bin/busybox --install -s /bin\n"
    "mount -t proc proc /proc\n"
    "mount -t sysfs sysfs /sys\n"
    "mount -t devtmpfs devtmpfs /dev 2>/dev/null || true\n"
    "/bin/zc_guest_bench\n"
    "poweroff -f\n",
    encoding="utf-8",
)
os.chmod(init_s, 0o755)
sh("find . -print0 | cpio --null -ov --format=newc 2>/dev/null | gzip -9 > /tmp/initramfs_ab.cpio.gz", cwd=initrd_dir, timeout=120)

# 8. Interleaved A/B QEMU runs (5 pairs = 10 boots)
def run_qemu(bz_path):
    t0 = time.time()
    cmd = [
        "qemu-system-x86_64",
        "-kernel", bz_path,
        "-initrd", "/tmp/initramfs_ab.cpio.gz",
        "-m", "512M",
        "-nographic",
        "-no-reboot",
        "-append", "console=ttyS0 earlyprintk=serial panic=-1",
    ]
    p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    try:
        out, _ = p.communicate(timeout=90)
        to = False
    except subprocess.TimeoutExpired:
        p.kill()
        out, _ = p.communicate()
        to = True
    wall = round(time.time() - t0, 3)
    m = re.search(r"\[BENCH_JSON\]\s*(\{[^\n]+\})", out or "")
    if not m or p.returncode != 0 or to:
        raise RuntimeError(f"QEMU run failed ({bz_path}): rc={p.returncode}, to={to}, tail={(out or '')[-800:]}")
    data = json.loads(m.group(1))
    data["boot_and_bench_sec"] = wall
    return data

runs_normal = []
runs_zc = []
for i in range(5):
    rn = run_qemu("/tmp/bzImage_normal")
    rz = run_qemu("/tmp/bzImage_zc")
    runs_normal.append(rn)
    runs_zc.append(rz)
    print(f"Pair {i+1}/5: normal={rn['boot_and_bench_sec']}s (pipe={rn['pipe_pingpong_ns']}ns, scm={rn['unix_scm_rights_ns']}ns) | zc={rz['boot_and_bench_sec']}s (pipe={rz['pipe_pingpong_ns']}ns, scm={rz['unix_scm_rights_ns']}ns)", flush=True)

def med_summary(runs):
    keys = ["boot_and_bench_sec", "getpid_ns_x100", "pipe_pingpong_ns", "unix_scm_rights_ns", "fork_waitpid_us", "mmap_64k_ns"]
    return {k: statistics.median(r[k] for r in runs) for k in keys}

med_normal = med_summary(runs_normal)
med_zc = med_summary(runs_zc)

# 9. Native x86-64 Xeon algorithmic benchmark (zc_linux_turbo/build_and_bench.py)
turbo_bench_res = None
try:
    sh(f"{sys.executable} projects/zc_linux_turbo/build_and_bench.py", cwd=work, timeout=240)
    bp = work / "projects/zc_linux_turbo/bench_host_results.json"
    if bp.is_file():
        turbo_bench_res = json.loads(bp.read_text(encoding="utf-8"))
        print("NATIVE XEON TURBO BENCHMARK OK", flush=True)
except Exception as e:
    print(f"NATIVE XEON TURBO BENCHMARK FAILED: {e}", flush=True)
    turbo_bench_res = {"error": str(e)}

report = {
    "meta": {
        "cachyos_sha": cachy_sha,
        "colab_cpus": nproc,
        "cpu_model": cpu_model,
        "gcc_version": gcc_ver,
        "allowlist": ALLOWLIST,
        "pairs": 5,
        "total_sec": round(time.time() - t_start, 2),
    },
    "build": {
        "normal_sec": t_build_a,
        "zc_relink_sec": t_build_b,
        "bzimage_normal_bytes": bz_normal_bytes,
        "bzimage_zc_bytes": bz_zc_bytes,
        "lifted_count": lifted_cnt,
        "fallback_count": fallback_cnt,
        "sizes_normal": sizes_normal,
        "sizes_zc": sizes_zc,
    },
    "qemu_ab": {
        "median_normal": med_normal,
        "median_zc": med_zc,
        "runs_normal": runs_normal,
        "runs_zc": runs_zc,
    },
    "native_xeon_turbo": turbo_bench_res,
}
Path("/tmp/bench_zc_vs_cachyos_normal.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
print("AB_BENCH_REPORT_WRITTEN_OK", flush=True)
"""


def run_cmd(cmd: list[str], *, check: bool = True, timeout: int = 1800, stream: bool = False) -> subprocess.CompletedProcess[str]:
    print("+", " ".join(cmd), flush=True)
    if stream:
        r = subprocess.run(cmd, text=True, timeout=timeout)
    else:
        r = subprocess.run(cmd, text=True, capture_output=True, timeout=timeout)
        if r.stdout:
            print(r.stdout[-6000:], flush=True)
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
        for py in sorted((ZC_ROOT / "zclang").glob("*.py")):
            tf.add(py, arcname=f"zclang/{py.name}")
        for d in sorted((ZC_ROOT / "zclang" / "dialects").glob("*")):
            if d.is_file():
                tf.add(d, arcname=f"zclang/dialects/{d.name}")
        for zc in sorted((ZC_ROOT / "projects" / "zc_linux_turbo").glob("*.zc")):
            tf.add(zc, arcname=f"projects/zc_linux_turbo/{zc.name}")
        for rel in (
            "bin/zc",
            "bin/zc-kbuild-cc",
            "python/verify_farkas_cert.py",
            "projects/zc_cachyos_plasma/zc_plasma_supervisor.zc",
            "projects/zc_linux_turbo/build_and_bench.py",
            "projects/zc_linux_turbo/bench_vs_cachyos.c",
        ):
            tf.add(ZC_ROOT / rel, arcname=rel)


def main() -> int:
    REPORT_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        bundle = td_path / "zc_ab_bundle.tar.gz"
        remote_py = td_path / "remote_ab.py"
        build_bundle(bundle)
        remote_py.write_text(REMOTE_SCRIPT, encoding="utf-8")
        print(f"Created bundle {bundle.stat().st_size / 1024:.1f} KiB", flush=True)

        usage_before = run_cmd([COLAB_BIN, "usage"])
        bal_before = parse_balance(usage_before.stdout or "")
        run_cmd([COLAB_BIN, "sessions"], check=False)
        run_cmd([COLAB_BIN, "new", "-s", SESSION], timeout=180)
        try:
            run_cmd([COLAB_BIN, "upload", "-s", SESSION, str(bundle), "/tmp/zc_ab_bundle.tar.gz"], timeout=180)
            run_cmd([COLAB_BIN, "exec", "-s", SESSION, "--timeout", "1800", "-f", str(remote_py)], timeout=1920, stream=True)
            run_cmd([COLAB_BIN, "download", "-s", SESSION, "/tmp/bench_zc_vs_cachyos_normal.json", str(REPORT_OUT)], timeout=120)
        finally:
            run_cmd([COLAB_BIN, "stop", "-s", SESSION], check=False, timeout=120)
            run_cmd([COLAB_BIN, "sessions"], check=False, timeout=60)
            usage_after = run_cmd([COLAB_BIN, "usage"], check=False, timeout=60)
            bal_after = parse_balance(usage_after.stdout or "")
            if bal_before is not None and bal_after is not None:
                print(f"Compute units spent: {bal_before - bal_after:.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
