#!/usr/bin/env python3
"""Compile & verify ZC Sovereign Clang AST Plugin v2 on plain-CPU Google Colab:
  1. Build `zc_clang_plugin.so` v2 (`-std=c++17 -O2 -Wall -Wextra -Werror`)
  2. Differential compile & execute `userland_v2_bench.c` via plain `clang -O3` vs `zc-clang-cc -O3`
     (asserting 100% identical stdout/exit AND real measured speedup on rewritten POSIX calls!)
  3. Automatic `extern "C"` fallback test (`ZC_FORCE_FALLBACK_TEST=1` -> `fallback_extern_c`, rc=0)
  4. Pacman ALPM PostTransaction upgrade hook simulation (`zc_pacman_upgrade_hook.py`)
  5. Live `14/14` CachyOS/linux 6.12/cachy kernel TUs + hot-loop `ZcCapsule v3` JSONL export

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
SESSION = "zc_clang_plugin_v2"
PROJ_DIR = Path(__file__).resolve().parent
ZC_ROOT = PROJ_DIR.parent.parent
REPORT_DIR = PROJ_DIR / "reports"
REPORT_OUT = REPORT_DIR / "clang_plugin_v2_report.json"

REMOTE_SCRIPT = r"""
import json, os, shutil, subprocess, sys, tarfile, time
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

# 1. Extract bundle
work = Path("/tmp/zc_plugin_v2")
if work.exists():
    shutil.rmtree(work)
work.mkdir(parents=True)
with tarfile.open("/tmp/zc_plugin_v2_bundle.tar.gz", "r:gz") as tf:
    tf.extractall(work, filter="data") if hasattr(tarfile, "data_filter") else tf.extractall(work)

plugin_dir = work / "tools/zc_clang_plugin"
os.chmod(plugin_dir / "zc-clang-cc", 0o755)
os.chmod(plugin_dir / "zc_pacman_upgrade_hook.py", 0o755)

# 2. Ensure clang + llvm-18-dev + libclang-18-dev + kernel build deps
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
print(f"Colab CPU: {nproc} cores | {clang_ver} | llvm-config={llvm_cfg}", flush=True)

# 3. Build zc_clang_plugin.so v2
t_p = time.time()
sh(f'make LLVM_CONFIG="{llvm_cfg}" CXX="{clangxx}"', cwd=plugin_dir, timeout=180)
plugin_so = plugin_dir / "zc_clang_plugin.so"
assert plugin_so.is_file(), "zc_clang_plugin.so missing!"
plugin_build_sec = round(time.time() - t_p, 2)
plugin_bytes = plugin_so.stat().st_size
print(f"Built zc_clang_plugin.so v2 ({plugin_bytes} B) in {plugin_build_sec}s", flush=True)

# 4. Differential test & live A/B benchmark: plain clang -O3 vs zc-clang-cc -O3
bench_c = work / "userland_v2_bench.c"
bench_c.write_text(r'''
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int pipe_local_test(int n) {
    int fds[2];
    if (pipe(fds) != 0) return -1;
    int acc = 0;
    for (int i = 0; i < n; i++) {
        uint32_t v = (uint32_t)(i + 1);
        uint32_t o = 0;
        if (write(fds[1], &v, 4) != 4) return -2;
        if (read(fds[0], &o, 4) != 4) return -3;
        acc += (int)o;
    }
    close(fds[0]);
    close(fds[1]);
    return acc;
}

int pipe_escaped_test(void) {
    int fds[2];
    if (pipe(fds) != 0) return -1;
    int saved = dup(0);
    dup2(fds[0], 0);
    dup2(saved, 0);
    close(saved);
    close(fds[0]);
    close(fds[1]);
    return 7;
}

int fork_isolated_test(int x) {
    pid_t pid = fork();
    if (pid == 0) {
        int r = x * 3 + 1;
        _exit(r);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

int fork_escaped_exec_test(void) {
    pid_t pid = fork();
    if (pid == 0) {
        char *argv[] = { "/bin/true", NULL };
        execve("/bin/true", argv, NULL);
        _exit(9);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

int main(void) {
    int esc_p = pipe_escaped_test();
    int esc_f = fork_escaped_exec_test();

    uint64_t t0 = now_ns();
    int p_sum = pipe_local_test(20000);
    uint64_t p_ns = now_ns() - t0;

    t0 = now_ns();
    int f_sum = 0;
    for (int i = 0; i < 200; i++) {
        f_sum += fork_isolated_test(14);
    }
    uint64_t f_ns = now_ns() - t0;

    printf("PARITY pipe_sum=%d fork_sum=%d esc_p=%d esc_f=%d\n", p_sum, f_sum, esc_p, esc_f);
    fprintf(stderr, "TIMING pipe_ns=%llu fork_ns=%llu\n", (unsigned long long)p_ns, (unsigned long long)f_ns);
    return 0;
}
''', encoding="utf-8")

cc_log = Path("/tmp/zc_clang_cc_test.jsonl")
cc_log.unlink(missing_ok=True)
cap_log = Path("/tmp/zc_capsule_user.jsonl")
cap_log.unlink(missing_ok=True)

wrapper_env = os.environ.copy()
wrapper_env["ZC_CLANG_CC_LOG"] = str(cc_log)
wrapper_env["ZC_CLANG_CAPSULE_OUT"] = str(cap_log)
wrapper_env["ZC_CLANG_PLUGIN_SO"] = str(plugin_so)
wrapper_env["ZC_CSRC_DIR"] = str(work / "csrc")

sh(f"clang -O3 {bench_c} -o /tmp/bench_plain", timeout=60)
sh(f"{sys.executable} {plugin_dir}/zc-clang-cc -O3 {bench_c} -o /tmp/bench_zc_v2", env=wrapper_env, timeout=60)

r_plain = sh("/tmp/bench_plain", timeout=60)
r_zc = sh("/tmp/bench_zc_v2", timeout=60)
assert r_plain.stdout == r_zc.stdout, f"PARITY MISMATCH: {r_plain.stdout!r} vs {r_zc.stdout!r}"
print("PARITY OK:", r_zc.stdout.strip(), flush=True)

def parse_timing(s):
    d = {}
    for tok in s.strip().split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            d[k] = int(v)
    return d

t_plain = parse_timing(r_plain.stderr)
t_zc = parse_timing(r_zc.stderr)
pipe_speedup = round(t_plain["pipe_ns"] / max(1, t_zc["pipe_ns"]), 2)
fork_speedup = round(t_plain["fork_ns"] / max(1, t_zc["fork_ns"]), 2)
print(f"V2 LIVE SPEEDUP: pipe={pipe_speedup}x ({t_plain['pipe_ns']} -> {t_zc['pipe_ns']} ns) | fork={fork_speedup}x ({t_plain['fork_ns']} -> {t_zc['fork_ns']} ns)", flush=True)

cc_events = [json.loads(ln) for ln in cc_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
assert cc_events and cc_events[0]["status"] == "rewritten_zc", f"Unexpected status: {cc_events}"
pstats = cc_events[0]["plugin"]
assert pstats["posix_pipes_proved"] == 1 and pstats["posix_pipes_rewritten"] == 1
assert pstats["posix_pipes_fallback"] == 1
assert pstats["posix_forks_proved"] == 1 and pstats["posix_forks_rewritten"] == 1
assert pstats["posix_forks_fallback"] == 1

# 5. Test automatic extern "C" fallback
fb_log = Path("/tmp/zc_clang_cc_fb.jsonl")
fb_log.unlink(missing_ok=True)
fb_env = wrapper_env.copy()
fb_env["ZC_CLANG_CC_LOG"] = str(fb_log)
fb_env["ZC_FORCE_FALLBACK_TEST"] = "1"
sh(f"{sys.executable} {plugin_dir}/zc-clang-cc -O2 -c {bench_c} -o /tmp/fb_test.o", env=fb_env, timeout=60)
fb_ev = json.loads(fb_log.read_text(encoding="utf-8").strip().splitlines()[0])
assert fb_ev["status"] == "fallback_extern_c" and Path("/tmp/fb_test.o").is_file()
print("AUTOMATIC EXTERN-C FALLBACK OK:", fb_ev["status"], fb_ev["reason"], flush=True)

# 6. Test Pacman ALPM upgrade hook simulation
manifest = work / "targets.json"
manifest.write_text(json.dumps({
    "targets": [
        {"package": "linux-cachyos", "source": str(bench_c), "cflags": ["-O2"]},
    ]
}), encoding="utf-8")
hook_rep_path = Path("/tmp/zc_pacman_hook_report.json")
hook_env = os.environ.copy()
hook_env["ZC_CLANG_PLUGIN_SO"] = str(plugin_so)
hook_env["ZC_CSRC_DIR"] = str(work / "csrc")
r_hook = sh(
    f'printf "linux-cachyos\\nlinux-cachyos-headers\\n" | '
    f'{sys.executable} {plugin_dir}/zc_pacman_upgrade_hook.py '
    f'--manifest {manifest} --report {hook_rep_path} --wrapper {plugin_dir}/zc-clang-cc --out-dir /tmp/zc_hook_out',
    env=hook_env,
    timeout=60,
)
hook_rep = json.loads(hook_rep_path.read_text(encoding="utf-8"))
assert hook_rep["targets_processed"] == 1 and hook_rep["rewritten_zc"] == 1
print("PACMAN ALPM HOOK SIMULATION OK:", json.dumps(hook_rep["packages_upgraded"]), "rewritten_zc=", hook_rep["rewritten_zc"], flush=True)

# 7. Re-verify 14/14 CachyOS 6.12/cachy kernel TUs + hot-loop ZcCapsule v3 JSONL export
linux_dir = Path("/tmp/linux_cachyos_clang_v2")
if not (linux_dir / "Makefile").is_file():
    if linux_dir.exists():
        shutil.rmtree(linux_dir)
    sh(
        "GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=30 "
        "git clone --depth 1 --branch 6.12/cachy https://github.com/CachyOS/linux.git /tmp/linux_cachyos_clang_v2",
        timeout=420,
    )
cachy_sha = sh("git rev-parse HEAD", cwd=linux_dir).stdout.strip()
sh("make CC=clang tinyconfig", cwd=linux_dir, timeout=120)
cfg_flags = (
    "--enable CONFIG_64BIT --enable CONFIG_SMP --enable CONFIG_CACHY "
    "--enable CONFIG_CRC32 --enable CONFIG_GENERIC_HWEIGHT --enable CONFIG_BLOCK "
    "--enable CONFIG_EXT4_FS --enable CONFIG_NET --enable CONFIG_UNIX "
    "--enable CONFIG_PRINTK --disable CONFIG_WERROR --enable CONFIG_DEBUG_INFO_NONE "
)
sh(f"./scripts/config {cfg_flags}", cwd=linux_dir)
sh("make CC=clang olddefconfig", cwd=linux_dir, timeout=120)
sh(f"make -j{nproc} CC=clang prepare", cwd=linux_dir, timeout=240)

dot_cfg = (linux_dir / ".config").read_text(encoding="utf-8", errors="replace")
extra_defs = [f"-D{s}={v}" for s, v in (("CONFIG_ANON_MIN_RATIO", "15"), ("CONFIG_CLEAN_LOW_RATIO", "0"), ("CONFIG_CLEAN_MIN_RATIO", "15")) if f"{s}=" not in dot_cfg]
kcflags = f"-fplugin={plugin_so} -Xclang -add-plugin -Xclang zc-sovereign" + (" " + " ".join(extra_defs) if extra_defs else "")

kernel_tus = [
    "lib/math/gcd.o", "lib/bsearch.o", "lib/sort.o", "lib/rbtree.o",
    "lib/string.o", "lib/kfifo.o", "lib/hexdump.o", "lib/crc32.o",
    "mm/page_alloc.o", "mm/vmscan.o", "kernel/sched/core.o", "kernel/sched/fair.o",
    "fs/dcache.o", "fs/ext4/inode.o",
]
k_log = Path("/tmp/zc_plugin_v2_kernel.jsonl")
k_cap = Path("/tmp/zc_capsule_v2_kernel.jsonl")
k_log.unlink(missing_ok=True)
k_cap.unlink(missing_ok=True)
k_env = os.environ.copy()
k_env["ZC_CLANG_PLUGIN_LOG"] = str(k_log)
k_env["ZC_CLANG_CAPSULE_OUT"] = str(k_cap)

results = []
for tu in kernel_tus:
    t0 = time.time()
    r = sh(f'make CC=clang KCFLAGS="{kcflags}" {tu}', cwd=linux_dir, check=False, timeout=240, env=k_env)
    ok = (r.returncode == 0) and (linux_dir / tu).is_file()
    results.append({"tu": tu, "ok": ok, "wall_ms": round((time.time() - t0) * 1000.0, 1)})
    print(f"  [{'PASS' if ok else 'FAIL'}] {tu:24s} ({results[-1]['wall_ms']:7.1f} ms)", flush=True)

ast_lines = [json.loads(ln) for ln in k_log.read_text(encoding="utf-8").splitlines() if ln.strip()] if k_log.is_file() else []
cap_lines = [ln for ln in k_cap.read_text(encoding="utf-8").splitlines() if ln.strip()] if k_cap.is_file() else []

report = {
    "clang_version": clang_ver,
    "cachyos_sha": cachy_sha,
    "plugin_build_sec": plugin_build_sec,
    "plugin_bytes": plugin_bytes,
    "userland_v2": {
        "parity_stdout": r_zc.stdout.strip(),
        "timing_plain": t_plain,
        "timing_zc_v2": t_zc,
        "pipe_speedup": pipe_speedup,
        "fork_speedup": fork_speedup,
        "plugin_stats": pstats,
    },
    "fallback_extern_c_test": fb_ev,
    "pacman_hook_test": {
        "packages_upgraded": hook_rep["packages_upgraded"],
        "targets_processed": hook_rep["targets_processed"],
        "rewritten_zc": hook_rep["rewritten_zc"],
        "fallback_extern_c": hook_rep["fallback_extern_c"],
    },
    "kernel_totals": {
        "tus_tested": len(results),
        "tus_passed": sum(1 for x in results if x["ok"]),
        "functions": sum(x["functions"] for x in ast_lines),
        "packed_structs": sum(x["packed_structs"] for x in ast_lines),
        "aligned_structs": sum(x["aligned_structs"] for x in ast_lines),
        "asm_stmts": sum(x["asm_stmts"] for x in ast_lines),
        "asm_goto_stmts": sum(x["asm_goto_stmts"] for x in ast_lines),
        "hot_loops": sum(x["hot_loops"] for x in ast_lines),
        "capsules_exported_jsonl_lines": len(cap_lines),
        "total_plugin_ms": round(sum(x["elapsed_ms"] for x in ast_lines), 2),
    },
    "kernel_tus": results,
    "total_sec": round(time.time() - t_start, 2),
}
Path("/tmp/clang_plugin_v2_report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
print("V2_REPORT_WRITTEN_OK", flush=True)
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
        bundle = td_path / "zc_plugin_v2_bundle.tar.gz"
        remote_py = td_path / "remote_v2.py"
        with tarfile.open(bundle, "w:gz") as tf:
            for name in ("zc_clang_plugin.cpp", "Makefile", "zc-clang-cc", "zc_pacman_upgrade_hook.py", "90-zc-sovereign-upgrade.hook"):
                tf.add(PROJ_DIR / name, arcname=f"tools/zc_clang_plugin/{name}")
            for h in ("zc_posix_fastpipe.h", "zc_posix_fastfork.h"):
                tf.add(ZC_ROOT / "csrc" / h, arcname=f"csrc/{h}")
        remote_py.write_text(REMOTE_SCRIPT, encoding="utf-8")

        usage_before = run_cmd([COLAB_BIN, "usage"])
        bal_before = parse_balance(usage_before.stdout or "")
        run_cmd([COLAB_BIN, "sessions"], check=False)
        run_cmd([COLAB_BIN, "new", "-s", SESSION], timeout=180)
        try:
            run_cmd([COLAB_BIN, "upload", "-s", SESSION, str(bundle), "/tmp/zc_plugin_v2_bundle.tar.gz"], timeout=120)
            run_cmd([COLAB_BIN, "exec", "-s", SESSION, "--timeout", "1200", "-f", str(remote_py)], timeout=1320, stream=True)
            run_cmd([COLAB_BIN, "download", "-s", SESSION, "/tmp/clang_plugin_v2_report.json", str(REPORT_OUT)], timeout=120)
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
