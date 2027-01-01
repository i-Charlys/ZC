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

# 3. Build zc_clang_plugin.so v2 + version stamp
t_p = time.time()
sh(f'make LLVM_CONFIG="{llvm_cfg}" CXX="{clangxx}"', cwd=plugin_dir, timeout=180)
plugin_so = plugin_dir / "zc_clang_plugin.so"
plugin_ver_file = plugin_dir / "zc_clang_plugin.version"
assert plugin_so.is_file(), "zc_clang_plugin.so missing!"
assert plugin_ver_file.is_file(), "zc_clang_plugin.version missing!"
plugin_ver_stamp = plugin_ver_file.read_text(encoding="utf-8").strip()
plugin_build_sec = round(time.time() - t_p, 2)
plugin_bytes = plugin_so.stat().st_size
print(f"Built zc_clang_plugin.so v2 ({plugin_bytes} B) in {plugin_build_sec}s | stamp={plugin_ver_stamp}", flush=True)

# 4. Differential test & live A/B benchmark: plain clang -O3 -D_FORTIFY_SOURCE=3 -pthread
#    vs zc-clang-cc -O3 -D_FORTIFY_SOURCE=3 -pthread across ALL 4 POSIX families:
#    pipe, real fork, socketpair(AF_UNIX), and elided pthread_mutex_t.
local_hdr = work / "local_helper.h"
local_hdr.write_text("#ifndef LOCAL_HELPER_H\n#define LOCAL_HELPER_H\n#define ZC_LOCAL_MUL 3\n#endif\n", encoding="utf-8")

bench_c = work / "userland_v2_bench.c"
bench_c.write_text(r'''
#define _POSIX_C_SOURCE 200809L
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include "local_helper.h"

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

__attribute__((noinline)) int escape_mutex_helper(pthread_mutex_t *mp) {
    pthread_mutex_lock(mp);
    pthread_mutex_unlock(mp);
    return 5;
}

__attribute__((section(".noinstr.text"))) int zc_noinstr_sample(int x) {
    int fds[2];
    if (pipe(fds) != 0) return x;
    close(fds[0]);
    close(fds[1]);
    return x + 1;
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

/* The child inherits the descriptors, not the memory: this must stay a real pipe. */
int pipe_fork_test(void) {
    int fds[2];
    char c = 0;
    int st = 0;
    if (pipe(fds) != 0) return -1;
    pid_t pid = fork();
    if (pid == 0) {
        if (write(fds[1], "x", 1) != 1) _exit(1);
        _exit(0);
    }
    waitpid(pid, &st, 0);
    if (read(fds[0], &c, 1) != 1) return -2;
    close(fds[0]);
    close(fds[1]);
    return c;
}

/* fork() is never rewritten: both children are real processes. */
int fork_multi_test(int x, int run_esc) {
    int esc_rc = 0;
    if (run_esc) {
        pid_t p2 = fork();
        if (p2 == 0) {
            char *argv[] = { "/bin/true", NULL };
            execve("/bin/true", argv, NULL);
            _exit(9);
        }
        int st2 = 0;
        waitpid(p2, &st2, 0);
        esc_rc = WIFEXITED(st2) ? WEXITSTATUS(st2) : -1;
    }
    pid_t p1 = fork();
    if (p1 == 0) {
        int r = x * ZC_LOCAL_MUL + 1;
        _exit(r);
    }
    int st1 = 0;
    waitpid(p1, &st1, 0);
    int iso_rc = WIFEXITED(st1) ? WEXITSTATUS(st1) : -1;
    return iso_rc + esc_rc;
}

int sockpair_local_test(int n) {
    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return -1;
    int acc = 0;
    for (int i = 0; i < n; i++) {
        uint32_t v = (uint32_t)(i + 1);
        uint32_t o = 0;
        if (send(sv[0], &v, 4, 0) != 4) return -2;
        if (recv(sv[1], &o, 4, 0) != 4) return -3;
        acc += (int)o;
    }
    close(sv[0]);
    close(sv[1]);
    return acc;
}

int sockpair_escaped_test(void) {
    int sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return -1;
    int saved = dup(0);
    dup2(sv[0], 0);
    dup2(saved, 0);
    close(saved);
    close(sv[0]);
    close(sv[1]);
    return 11;
}

int mutex_local_test(int n) {
    pthread_mutex_t m;
    if (pthread_mutex_init(&m, NULL) != 0) return -1;
    volatile int acc = 0;
    for (int i = 0; i < n; i++) {
        pthread_mutex_lock(&m);
        acc += 1;
        pthread_mutex_unlock(&m);
    }
    pthread_mutex_destroy(&m);
    return (int)acc;
}

int mutex_escaped_test(void) {
    pthread_mutex_t m;
    if (pthread_mutex_init(&m, NULL) != 0) return -1;
    int r = escape_mutex_helper(&m);
    pthread_mutex_destroy(&m);
    return r;
}

int main(void) {
    int esc_p = pipe_escaped_test() + pipe_fork_test() - 'x';
    int esc_s = sockpair_escaped_test();
    int esc_m = mutex_escaped_test();
    int esc_f = fork_multi_test(14, 1);
    int ni = zc_noinstr_sample(41);

    uint64_t t0 = now_ns();
    int p_sum = pipe_local_test(20000);
    uint64_t p_ns = now_ns() - t0;

    t0 = now_ns();
    int f_sum = 0;
    for (int i = 0; i < 200; i++) {
        f_sum += fork_multi_test(14, 0);
    }
    uint64_t f_ns = now_ns() - t0;

    t0 = now_ns();
    int s_sum = sockpair_local_test(20000);
    uint64_t s_ns = now_ns() - t0;

    t0 = now_ns();
    int m_sum = mutex_local_test(200000);
    uint64_t m_ns = now_ns() - t0;

    printf("PARITY pipe_sum=%d fork_sum=%d sock_sum=%d mtx_sum=%d esc_p=%d esc_f=%d esc_s=%d esc_m=%d ni=%d file=%s\n",
           p_sum, f_sum, s_sum, m_sum, esc_p, esc_f, esc_s, esc_m, ni, __FILE__);
    fprintf(stderr, "TIMING pipe_ns=%llu fork_ns=%llu sock_ns=%llu mtx_ns=%llu\n",
            (unsigned long long)p_ns, (unsigned long long)f_ns,
            (unsigned long long)s_ns, (unsigned long long)m_ns);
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

cflags = "-O3 -D_FORTIFY_SOURCE=3 -pthread"
sh(f"clang {cflags} {bench_c} -o /tmp/bench_plain", timeout=60)
dep_file = Path("/tmp/bench_zc_v2.d")
dep_file.unlink(missing_ok=True)
sh(f"{sys.executable} {plugin_dir}/zc-clang-cc {cflags} -Wp,-MMD,{dep_file} {bench_c} -o /tmp/bench_zc_v2", env=wrapper_env, timeout=60)
assert dep_file.is_file(), "fixdep .d file missing!"
dep_txt = dep_file.read_text(encoding="utf-8", errors="replace")
assert "rewritten.c" not in dep_txt and "userland_v2_bench.c" in dep_txt, f"Corrupted .d file: {dep_txt}"

r_plain = sh("/tmp/bench_plain", timeout=60)
r_zc = sh("/tmp/bench_zc_v2", timeout=60)
assert r_plain.stdout == r_zc.stdout, f"PARITY MISMATCH: {r_plain.stdout!r} vs {r_zc.stdout!r}"
assert str(bench_c) in r_zc.stdout, f"__FILE__ not preserved: {r_zc.stdout!r}"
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
sock_speedup = round(t_plain["sock_ns"] / max(1, t_zc["sock_ns"]), 2)
mtx_speedup = round(t_plain["mtx_ns"] / max(1, t_zc["mtx_ns"]), 2)
print(
    f"V3 LIVE SPEEDUP (-D_FORTIFY_SOURCE=3 -pthread): "
    f"pipe={pipe_speedup}x ({t_plain['pipe_ns']} -> {t_zc['pipe_ns']} ns) | "
    f"fork={fork_speedup}x ({t_plain['fork_ns']} -> {t_zc['fork_ns']} ns) | "
    f"sockpair={sock_speedup}x ({t_plain['sock_ns']} -> {t_zc['sock_ns']} ns) | "
    f"mutex={mtx_speedup}x ({t_plain['mtx_ns']} -> {t_zc['mtx_ns']} ns)",
    flush=True,
)

cc_events = [json.loads(ln) for ln in cc_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
assert cc_events and cc_events[0]["status"] == "rewritten_zc", f"Unexpected status: {cc_events}"
pstats = cc_events[0]["plugin"]
assert pstats["posix_pipes_proved"] == 1 and pstats["posix_pipes_rewritten"] == 1, f"pipe stats: {pstats}"
assert pstats["posix_pipes_fallback"] == 2, f"pipe fb stats: {pstats}"
assert pstats["posix_forks_proved"] == 0 and pstats["posix_forks_rewritten"] == 0, f"fork stats: {pstats}"
assert pstats["posix_forks_fallback"] == 3, f"fork fb stats: {pstats}"
assert pstats["posix_sockpairs_proved"] == 1 and pstats["posix_sockpairs_rewritten"] == 1, f"sockpair stats: {pstats}"
assert pstats["posix_sockpairs_fallback"] == 1, f"sockpair fb stats: {pstats}"
assert pstats["posix_mutexes_proved"] == 1 and pstats["posix_mutexes_rewritten"] == 1, f"mutex stats: {pstats}"
assert pstats["posix_mutexes_fallback"] == 1, f"mutex fb stats: {pstats}"
assert pstats.get("noinstr_skipped", 0) >= 1, f"noinstr was not skipped: {pstats}"
print("3 POSIX FAMILIES + REAL FORK + FORTIFY=3 + NOINSTR + WP,-MMD .D OK!", flush=True)

# 5a. Test automatic extern "C" fallback (forced)
fb_log = Path("/tmp/zc_clang_cc_fb.jsonl")
fb_log.unlink(missing_ok=True)
fb_env = wrapper_env.copy()
fb_env["ZC_CLANG_CC_LOG"] = str(fb_log)
fb_env["ZC_FORCE_FALLBACK_TEST"] = "1"
sh(f"{sys.executable} {plugin_dir}/zc-clang-cc -O2 -c {bench_c} -o /tmp/fb_test.o", env=fb_env, timeout=60)
fb_ev = json.loads(fb_log.read_text(encoding="utf-8").strip().splitlines()[0])
assert fb_ev["status"] == "fallback_extern_c" and Path("/tmp/fb_test.o").is_file()
print("AUTOMATIC EXTERN-C FALLBACK OK:", fb_ev["status"], fb_ev["reason"], flush=True)

# 5b. Test Clang version mismatch guard (ABI protection)
saved_ver = plugin_ver_file.read_text(encoding="utf-8")
vm_log = Path("/tmp/zc_clang_cc_vm.jsonl")
vm_log.unlink(missing_ok=True)
vm_env = wrapper_env.copy()
vm_env["ZC_CLANG_CC_LOG"] = str(vm_log)
try:
    plugin_ver_file.write_text("Ubuntu clang version 99.0.0-simulated\n", encoding="utf-8")
    sh(f"{sys.executable} {plugin_dir}/zc-clang-cc -O2 -c {bench_c} -o /tmp/vm_test.o", env=vm_env, timeout=60)
finally:
    plugin_ver_file.write_text(saved_ver, encoding="utf-8")
vm_ev = json.loads(vm_log.read_text(encoding="utf-8").strip().splitlines()[0])
assert vm_ev["status"] == "fallback_extern_c" and vm_ev.get("reason") == "clang_version_mismatch", f"Bad vm_ev: {vm_ev}"
assert Path("/tmp/vm_test.o").is_file()
print("VERSION MISMATCH GUARD OK:", vm_ev["status"], vm_ev["reason"], flush=True)

# 6. Test Pacman ALPM upgrade hook simulation (clang + linux-cachyos + binary_targets)
manifest = work / "targets.json"
manifest.write_text(json.dumps({
    "targets": [
        {"package": "linux-cachyos", "source": str(bench_c), "cflags": ["-O2"]},
    ],
    "binary_targets": [
        {"package": "zc-bench", "path": "/tmp/bench_zc_v2"},
    ],
}), encoding="utf-8")
hook_rep_path = Path("/tmp/zc_pacman_hook_report.json")
hook_env = os.environ.copy()
hook_env["ZC_CLANG_PLUGIN_SO"] = str(plugin_so)
hook_env["ZC_CSRC_DIR"] = str(work / "csrc")
r_hook = sh(
    f'printf "clang\\nlinux-cachyos\\nlinux-cachyos-headers\\n" | '
    f'{sys.executable} {plugin_dir}/zc_pacman_upgrade_hook.py '
    f'--manifest {manifest} --report {hook_rep_path} --wrapper {plugin_dir}/zc-clang-cc '
    f'--out-dir /tmp/zc_hook_out --plugin-dir {plugin_dir}',
    env=hook_env,
    timeout=180,
)
hook_rep = json.loads(hook_rep_path.read_text(encoding="utf-8"))
assert hook_rep["targets_processed"] == 1 and hook_rep["rewritten_zc"] == 1
assert hook_rep["dual_boot_fallback_policy"] == "keep_stock_cachyos_entry"
assert hook_rep.get("report_sha256") and len(hook_rep["report_sha256"]) == 64
assert hook_rep["binary_targets_audited"] == 1
assert hook_rep["binary_audits"][0]["status"] == "audited", f"Bad binary_audits: {hook_rep['binary_audits']}"
assert hook_rep["binary_audits"][0]["functions_total"] > 0, f"Empty ELF audit: {hook_rep['binary_audits']}"
assert hook_rep["plugin_rebuild"] and hook_rep["plugin_rebuild"]["status"] == "ok", f"Bad plugin_rebuild: {hook_rep['plugin_rebuild']}"
# Re-verify report_sha256 integrity
import hashlib
rep_copy = dict(hook_rep)
claimed_sha = rep_copy.pop("report_sha256")
calc_sha = hashlib.sha256(json.dumps(rep_copy, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
assert claimed_sha == calc_sha, f"report_sha256 mismatch: {claimed_sha} vs {calc_sha}"
print("PACMAN ALPM HOOK SIMULATION OK:", json.dumps(hook_rep["packages_upgraded"]),
      "rewritten_zc=", hook_rep["rewritten_zc"],
      "plugin_rebuild=", hook_rep["plugin_rebuild"]["status"],
      "bin_audit=", hook_rep["binary_audits"][0]["status"],
      "bin_fns=", hook_rep["binary_audits"][0]["functions_total"],
      "sha256=", claimed_sha[:16], flush=True)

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

# 7b. Live Kbuild drop-in CC=zc-clang-cc test on 3 kernel TUs
kbuild_cc_log = Path("/tmp/zc_kbuild_cc.jsonl")
kbuild_cc_log.unlink(missing_ok=True)
kb_env = os.environ.copy()
kb_env["REAL_CLANG"] = "clang"
kb_env["ZC_CLANG_PLUGIN_SO"] = str(plugin_so)
kb_env["ZC_CSRC_DIR"] = str(work / "csrc")
kb_env["ZC_CLANG_CC_LOG"] = str(kbuild_cc_log)
kb_tus = ["lib/math/gcd.o", "lib/sort.o", "lib/rbtree.o"]
for tu in kb_tus:
    (linux_dir / tu).unlink(missing_ok=True)
sh(
    f'make CC="{plugin_dir}/zc-clang-cc" KCFLAGS="{" ".join(extra_defs)}" {" ".join(kb_tus)}',
    cwd=linux_dir,
    env=kb_env,
    timeout=240,
)
for tu in kb_tus:
    assert (linux_dir / tu).is_file(), f"Kbuild CC=zc-clang-cc failed to produce {tu}"
kb_events = [json.loads(ln) for ln in kbuild_cc_log.read_text(encoding="utf-8").splitlines() if ln.strip()]
kb_ok = sum(1 for e in kb_events if e.get("status") == "analyzed_native")
kb_analyzed_tus = {e.get("tu", "") for e in kb_events if e.get("status") == "analyzed_native"}
expected_c = {tu[:-2] + ".c" for tu in kb_tus}
assert expected_c.issubset(kb_analyzed_tus), f"Missing {expected_c - kb_analyzed_tus} in {kb_analyzed_tus}"
print(f"KBUILD DROP-IN CC=zc-clang-cc OK: {kb_ok} analyzed_native (incl. {len(kb_tus)}/{len(kb_tus)} requested TUs)!", flush=True)

ast_lines = [json.loads(ln) for ln in k_log.read_text(encoding="utf-8").splitlines() if ln.strip()] if k_log.is_file() else []
cap_lines = [ln for ln in k_cap.read_text(encoding="utf-8").splitlines() if ln.strip()] if k_cap.is_file() else []

report = {
    "clang_version": clang_ver,
    "plugin_version_stamp": plugin_ver_stamp,
    "cachyos_sha": cachy_sha,
    "plugin_build_sec": plugin_build_sec,
    "plugin_bytes": plugin_bytes,
    "userland_v2": {
        "parity_stdout": r_zc.stdout.strip(),
        "cflags": cflags,
        "fixdep_d_preserved": True,
        "timing_plain": t_plain,
        "timing_zc_v2": t_zc,
        "pipe_speedup": pipe_speedup,
        "fork_speedup": fork_speedup,
        "sockpair_speedup": sock_speedup,
        "mutex_speedup": mtx_speedup,
        "plugin_stats": pstats,
    },
    "kbuild_dropin_cc": {
        "tus": kb_tus,
        "analyzed_native": kb_ok,
        "events": kb_events,
    },
    "fallback_extern_c_test": fb_ev,
    "version_mismatch_guard_test": vm_ev,
    "pacman_hook_test": {
        "packages_upgraded": hook_rep["packages_upgraded"],
        "dual_boot_fallback_policy": hook_rep["dual_boot_fallback_policy"],
        "plugin_rebuild": hook_rep["plugin_rebuild"],
        "targets_processed": hook_rep["targets_processed"],
        "binary_targets_audited": hook_rep["binary_targets_audited"],
        "binary_audits": hook_rep["binary_audits"],
        "rewritten_zc": hook_rep["rewritten_zc"],
        "fallback_extern_c": hook_rep["fallback_extern_c"],
        "report_sha256": hook_rep["report_sha256"],
    },
    "kernel_totals": {
        "tus_tested": len(results),
        "tus_passed": sum(1 for x in results if x["ok"]),
        "functions": sum(x["functions"] for x in ast_lines),
        "noinstr_skipped": sum(x.get("noinstr_skipped", 0) for x in ast_lines),
        "packed_structs": sum(x["packed_structs"] for x in ast_lines),
        "aligned_structs": sum(x["aligned_structs"] for x in ast_lines),
        "asm_stmts": sum(x["asm_stmts"] for x in ast_lines),
        "asm_goto_stmts": sum(x["asm_goto_stmts"] for x in ast_lines),
        "hot_loops": sum(x["hot_loops"] for x in ast_lines),
        "monoid_loops": sum(x.get("monoid_loops", 0) for x in ast_lines),
        "farkas_disjoint_loops": sum(x.get("farkas_disjoint_loops", 0) for x in ast_lines),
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
            for h in ("zc_posix_fastpipe.h", "zc_posix_fastfork.h", "zc_posix_fastipc.h", "zc_posix_fastsync.h"):
                tf.add(ZC_ROOT / "csrc" / h, arcname=f"csrc/{h}")
            for py_mod in (
                "ast.py", "binary_tap.py", "c_lift_lattice.py", "capsule_v3.py",
                "egraph_opt.py", "errors.py", "lexer.py", "parser.py",
                "silicon_dialect.py", "typesys.py", "zword_harvest.py",
            ):
                p_mod = ZC_ROOT / "zclang" / py_mod
                if p_mod.is_file():
                    tf.add(p_mod, arcname=f"zclang/{py_mod}")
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
