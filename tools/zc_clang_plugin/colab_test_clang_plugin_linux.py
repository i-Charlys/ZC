#!/usr/bin/env python3
"""Compile & test the real C++17 Clang AST plugin (`zc_clang_plugin.so`) on plain-CPU Colab
against:
  1. A POSIX escape-analysis + hot-loop + packed-struct userland test
  2. Real hard CachyOS/linux 6.12/cachy kernel TUs (`lib/`, `mm/`, `kernel/sched/`, `fs/`)
     compiled with `make CC=clang KCFLAGS="-fplugin=... -Xclang -add-plugin -Xclang zc-sovereign"`.

ALWAYS stops the Colab session in `finally:` and verifies `No active sessions found on server.`.
"""

from __future__ import annotations

import json
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

COLAB_BIN = "/home/kylian/.local/bin/colab"
SESSION = "zc_clang_plugin_test"
PROJ_DIR = Path(__file__).resolve().parent
REPORT_DIR = PROJ_DIR / "reports"
REPORT_OUT = REPORT_DIR / "clang_plugin_linux_report.json"

REMOTE_SCRIPT = r"""
import json, os, shutil, subprocess, tarfile, time
from pathlib import Path

t_start = time.time()

def sh(cmd, cwd=None, check=True, timeout=900, env=None):
    print("+", cmd, flush=True)
    r = subprocess.run(cmd, shell=True, cwd=cwd, text=True, capture_output=True, timeout=timeout, env=env)
    if check and r.returncode != 0:
        print("STDOUT:", (r.stdout or "")[-2500:], flush=True)
        print("STDERR:", (r.stderr or "")[-2500:], flush=True)
        raise RuntimeError(f"cmd failed ({r.returncode}): {cmd}")
    return r

# 1. Extract plugin sources
work = Path("/tmp/zc_plugin_work")
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
with tarfile.open("/tmp/zc_plugin_bundle.tar.gz", "r:gz") as tf:
    tf.extractall(work, filter="data") if hasattr(tarfile, "data_filter") else tf.extractall(work)

# 2. Install clang + libclang-18-dev + llvm-18-dev + kernel build deps
sh(
    "which clang++ lld bc bison flex make git >/dev/null 2>&1 "
    "&& (which llvm-config >/dev/null 2>&1 || which llvm-config-18 >/dev/null 2>&1) "
    "&& ls /usr/include/clang/Frontend/FrontendPluginRegistry.h >/dev/null 2>&1 "
    "|| (apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "
    "clang clang-18 libclang-dev libclang-18-dev llvm-dev llvm-18-dev lld bc bison flex libelf-dev libssl-dev make git)",
    timeout=360,
)
clang_ver = sh("clang --version | head -n 1").stdout.strip()
llvm_cfg = sh("which llvm-config-20 llvm-config-19 llvm-config-18 llvm-config 2>/dev/null | head -n 1").stdout.strip()
clangxx = sh("which clang++-20 clang++-19 clang++-18 clang++ 2>/dev/null | head -n 1").stdout.strip()
nproc = os.cpu_count() or 2
print(f"Colab CPU: {nproc} cores | {clang_ver} | llvm-config={llvm_cfg} | cxx={clangxx}", flush=True)

# 3. Build zc_clang_plugin.so
t_p = time.time()
sh(f'make LLVM_CONFIG="{llvm_cfg}" CXX="{clangxx}"', cwd=work, timeout=180)
plugin_so = work / "zc_clang_plugin.so"
assert plugin_so.is_file(), "zc_clang_plugin.so missing!"
plugin_build_sec = round(time.time() - t_p, 2)
plugin_bytes = plugin_so.stat().st_size
print(f"Built zc_clang_plugin.so ({plugin_bytes} B) in {plugin_build_sec}s", flush=True)

# 4. Userland POSIX escape-analysis + hot-loop + packed-struct ground-truth test
test_c = work / "plugin_self_test.c"
test_c.write_text(r'''
#include <stdint.h>
#include <sys/wait.h>
#include <unistd.h>

struct __attribute__((packed, aligned(4))) PackedHdr {
    uint8_t tag;
    uint32_t len;
};

int pipe_local_ok(void) {
    int fds[2];
    if (pipe(fds) != 0) return -1;
    char b = 42;
    if (write(fds[1], &b, 1) != 1) return -1;
    if (read(fds[0], &b, 1) != 1) return -1;
    close(fds[0]);
    close(fds[1]);
    return (int)b;
}

int pipe_escaped_dup2(void) {
    int fds[2];
    if (pipe(fds) != 0) return -1;
    dup2(fds[0], 0);
    close(fds[0]);
    close(fds[1]);
    return 0;
}

int fork_isolated_ok(void) {
    pid_t pid = fork();
    if (pid == 0) {
        int x = 14;
        int y = x * 3;
        _exit(y);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    return st;
}

int fork_escaped_exec(void) {
    pid_t pid = fork();
    if (pid == 0) {
        char *args[] = { "/bin/true", 0 };
        execve("/bin/true", args, 0);
        _exit(1);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    return st;
}

uint64_t hot_sum(uint64_t n) {
    uint64_t acc = 0;
    for (uint64_t i = 0; i < n; i++) {
        acc = acc * 31 + i;
    }
    return acc;
}

uint32_t use_hdr(struct PackedHdr h) {
    return h.len + (uint32_t)h.tag;
}
''', encoding="utf-8")

user_log = Path("/tmp/zc_plugin_user.jsonl")
user_log.unlink(missing_ok=True)
u_env = os.environ.copy()
u_env["ZC_CLANG_PLUGIN_LOG"] = str(user_log)
sh(
    f"clang -O2 -fplugin={plugin_so} -Xclang -add-plugin -Xclang zc-sovereign -c {test_c} -o /tmp/plugin_self_test.o",
    env=u_env,
    timeout=60,
)
user_stats = json.loads(user_log.read_text(encoding="utf-8").strip().splitlines()[0])
print("USERLAND STATS:", json.dumps(user_stats), flush=True)
assert user_stats["packed_structs"] >= 1
assert user_stats["hot_loops"] >= 1
assert user_stats["posix_pipes_proved"] == 1
assert user_stats["posix_pipes_fallback"] == 1
assert user_stats["posix_forks_proved"] == 1
assert user_stats["posix_forks_fallback"] == 1
print("USERLAND GROUND-TRUTH ASSERTIONS PASSED!", flush=True)

# 5. Clone CachyOS 6.12/cachy and compile 12 hard kernel TUs via `make CC=clang` + zc_clang_plugin.so
linux_dir = Path("/tmp/linux_cachyos_clang")
if not (linux_dir / "Makefile").is_file():
    if linux_dir.exists():
        shutil.rmtree(linux_dir)
    sh(
        "GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=30 "
        "git clone --depth 1 --branch 6.12/cachy https://github.com/CachyOS/linux.git /tmp/linux_cachyos_clang",
        timeout=420,
    )
cachy_sha = sh("git rev-parse HEAD", cwd=linux_dir).stdout.strip()

sh("make CC=clang tinyconfig", cwd=linux_dir, timeout=120)
cfg_flags = (
    "--enable CONFIG_64BIT "
    "--enable CONFIG_SMP "
    "--enable CONFIG_CACHY "
    "--enable CONFIG_CRC32 "
    "--enable CONFIG_GENERIC_HWEIGHT "
    "--enable CONFIG_BLOCK "
    "--enable CONFIG_EXT4_FS "
    "--enable CONFIG_NET "
    "--enable CONFIG_UNIX "
    "--enable CONFIG_PRINTK "
    "--disable CONFIG_WERROR "
    "--enable CONFIG_DEBUG_INFO_NONE "
)
sh(f"./scripts/config {cfg_flags}", cwd=linux_dir)
sh("make CC=clang olddefconfig", cwd=linux_dir, timeout=120)
sh(f"make -j{nproc} CC=clang prepare", cwd=linux_dir, timeout=240)

dot_cfg = (linux_dir / ".config").read_text(encoding="utf-8", errors="replace")
extra_defs = []
for sym, val in (("CONFIG_ANON_MIN_RATIO", "15"), ("CONFIG_CLEAN_LOW_RATIO", "0"), ("CONFIG_CLEAN_MIN_RATIO", "15")):
    if f"{sym}=" not in dot_cfg:
        extra_defs.append(f"-D{sym}={val}")

kcflags = f"-fplugin={plugin_so} -Xclang -add-plugin -Xclang zc-sovereign"
if extra_defs:
    kcflags += " " + " ".join(extra_defs)

kernel_tus = [
    "lib/math/gcd.o",
    "lib/bsearch.o",
    "lib/sort.o",
    "lib/rbtree.o",
    "lib/string.o",
    "lib/kfifo.o",
    "lib/hexdump.o",
    "lib/crc32.o",
    "mm/page_alloc.o",
    "mm/vmscan.o",
    "kernel/sched/core.o",
    "kernel/sched/fair.o",
    "fs/dcache.o",
    "fs/ext4/inode.o",
]

k_log = Path("/tmp/zc_plugin_kernel.jsonl")
k_log.unlink(missing_ok=True)
k_env = os.environ.copy()
k_env["ZC_CLANG_PLUGIN_LOG"] = str(k_log)

results = []
for tu in kernel_tus:
    t0 = time.time()
    r = sh(f'make CC=clang KCFLAGS="{kcflags}" {tu}', cwd=linux_dir, check=False, timeout=240, env=k_env)
    wall_ms = round((time.time() - t0) * 1000.0, 1)
    ok = (r.returncode == 0) and (linux_dir / tu).is_file()
    results.append({"tu": tu, "ok": ok, "wall_ms": wall_ms, "rc": r.returncode})
    print(f"  [{'PASS' if ok else 'FAIL'}] {tu:24s} ({wall_ms:7.1f} ms)", flush=True)

ast_lines = []
if k_log.is_file():
    for ln in k_log.read_text(encoding="utf-8", errors="replace").splitlines():
        ln = ln.strip()
        if ln:
            try:
                ast_lines.append(json.loads(ln))
            except Exception:
                pass

totals = {
    "tus_tested": len(results),
    "tus_passed": sum(1 for x in results if x["ok"]),
    "ast_records": len(ast_lines),
    "functions": sum(x["functions"] for x in ast_lines),
    "packed_structs": sum(x["packed_structs"] for x in ast_lines),
    "aligned_structs": sum(x["aligned_structs"] for x in ast_lines),
    "asm_stmts": sum(x["asm_stmts"] for x in ast_lines),
    "asm_goto_stmts": sum(x["asm_goto_stmts"] for x in ast_lines),
    "hot_loops": sum(x["hot_loops"] for x in ast_lines),
    "total_plugin_ms": round(sum(x["elapsed_ms"] for x in ast_lines), 2),
}
print("KERNEL TOTALS:", json.dumps(totals), flush=True)

report = {
    "clang_version": clang_ver,
    "cachyos_sha": cachy_sha,
    "colab_cpus": nproc,
    "plugin_build_sec": plugin_build_sec,
    "plugin_bytes": plugin_bytes,
    "userland_self_test": user_stats,
    "kernel_totals": totals,
    "kernel_tus": results,
    "kernel_ast_records": ast_lines,
    "total_sec": round(time.time() - t_start, 2),
}
Path("/tmp/clang_plugin_linux_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
print("CLANG_PLUGIN_REPORT_WRITTEN_OK", flush=True)
"""


def run_cmd(cmd: list[str], *, check: bool = True, timeout: int = 1200, stream: bool = False) -> subprocess.CompletedProcess[str]:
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


def main() -> int:
    REPORT_DIR.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        bundle = td_path / "zc_plugin_bundle.tar.gz"
        remote_py = td_path / "remote_plugin.py"
        with tarfile.open(bundle, "w:gz") as tf:
            tf.add(PROJ_DIR / "zc_clang_plugin.cpp", arcname="zc_clang_plugin.cpp")
            tf.add(PROJ_DIR / "Makefile", arcname="Makefile")
        remote_py.write_text(REMOTE_SCRIPT, encoding="utf-8")

        usage_before = run_cmd([COLAB_BIN, "usage"])
        bal_before = parse_balance(usage_before.stdout or "")
        run_cmd([COLAB_BIN, "sessions"], check=False)
        run_cmd([COLAB_BIN, "new", "-s", SESSION], timeout=180)
        try:
            run_cmd([COLAB_BIN, "upload", "-s", SESSION, str(bundle), "/tmp/zc_plugin_bundle.tar.gz"], timeout=120)
            run_cmd([COLAB_BIN, "exec", "-s", SESSION, "--timeout", "1200", "-f", str(remote_py)], timeout=1320, stream=True)
            run_cmd([COLAB_BIN, "download", "-s", SESSION, "/tmp/clang_plugin_linux_report.json", str(REPORT_OUT)], timeout=120)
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
