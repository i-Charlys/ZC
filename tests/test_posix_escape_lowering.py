"""Tests for POSIX non-escaping `pipe()` -> `ZcPosixFastPipe` AST lowering."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from zclang.c_lift_native64 import lift_c_native64_source
from zclang.c_lift_parser import parse_c_source
from zclang.posix_escape_lowering import (
    POSIX_SYSCALL_CATALOG,
    lower_posix_all_unit,
    lower_posix_anon_mmaps_unit,
    lower_posix_forks_unit,
    lower_posix_local_mutexes_unit,
    lower_posix_pid_cache_unit,
    lower_posix_pipes_unit,
    lower_posix_socketpairs_unit,
    lower_posix_tmpfiles_unit,
    posix_catalog_summary,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"


def _has_gcc() -> bool:
    return shutil.which("gcc") is not None


class TestPosixEscapeLowering(unittest.TestCase):
    def test_no_floats_or_true_div_in_pass_module(self) -> None:
        mod_path = REPO_ROOT / "zclang" / "posix_escape_lowering.py"
        tree = ast.parse(mod_path.read_text(encoding="utf-8"), filename=str(mod_path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                self.fail(f"float literal found in posix_escape_lowering.py line {node.lineno}")
            if isinstance(node, ast.Div):
                self.fail(f"true division `/` found in posix_escape_lowering.py line {node.lineno}")

    def test_negative_escape_fallbacks(self) -> None:
        cases = [
            (
                "dup2",
                "int f(void) { int fds[2]; if (pipe(fds) != 0) return 1; dup2(fds[0], 0); close(fds[0]); close(fds[1]); return 0; }",
                "dup2",
            ),
            (
                "execve",
                "int f(char *const a[], char *const e[]) { int fds[2]; if (pipe(fds) != 0) return 1; execve(a[0], a, e); return fds[0]; }",
                "return",
            ),
            (
                "execve_arg",
                "int f(char *const a[], char *const e[]) { int fds[2]; if (pipe(fds) != 0) return 1; execve(a[0], a, (void *)(long)fds[0]); close(fds[0]); close(fds[1]); return 0; }",
                "execve",
            ),
            (
                "epoll_ctl",
                "int f(int ep) { int fds[2]; if (pipe(fds) != 0) return 1; epoll_ctl(ep, 1, fds[0], 0); close(fds[0]); close(fds[1]); return 0; }",
                "epoll_ctl",
            ),
            (
                "sendmsg",
                "int f(int sock) { int fds[2]; if (pipe(fds) != 0) return 1; sendmsg(sock, fds, 0); close(fds[0]); close(fds[1]); return 0; }",
                "sendmsg",
            ),
            (
                "fcntl",
                "int f(void) { int fds[2]; if (pipe(fds) != 0) return 1; fcntl(fds[0], 4, 2048); close(fds[0]); close(fds[1]); return 0; }",
                "fcntl",
            ),
            (
                "fork",
                "int f(void) { int fds[2]; if (pipe(fds) != 0) return 1; int pid = fork(); close(fds[0]); close(fds[1]); return pid; }",
                "fork",
            ),
            (
                "addr_taken",
                "int f(void) { int fds[2]; if (pipe(fds) != 0) return 1; int *p = &fds[0]; (void)p; close(fds[0]); close(fds[1]); return 0; }",
                "address taken",
            ),
            (
                "unknown_helper",
                "int helper(int fd); int f(void) { int fds[2]; if (pipe(fds) != 0) return 1; helper(fds[1]); close(fds[0]); close(fds[1]); return 0; }",
                "helper",
            ),
        ]
        for label, src, expected_substr in cases:
            with self.subTest(case=label):
                unit = parse_c_source(src, filename=f"{label}.c")
                res = lower_posix_pipes_unit(unit)
                self.assertFalse(res.changed, f"{label} should NOT have been lowered")
                self.assertEqual(len(res.lowered), 0)
                self.assertEqual(len(res.kept), 1)
                self.assertIn(expected_substr, res.kept[0].reason)
                emitted = lift_c_native64_source(src, posix_zero_syscall=True, prune=False)
                self.assertIn("pipe(fds)", emitted)
                self.assertNotIn("zc_fp_buf_init", emitted)

    def test_positive_lower_emits_fastpipe_and_default_untouched(self) -> None:
        src = """
int roundtrip(void) {
    int fds[2];
    char msg[6];
    char out[6];
    if (pipe(fds) != 0) {
        return -1;
    }
    msg[0] = 'h'; msg[1] = 'e'; msg[2] = 'l'; msg[3] = 'l'; msg[4] = 'o'; msg[5] = '\\0';
    write(fds[1], msg, 6);
    close(fds[1]);
    read(fds[0], out, 6);
    close(fds[0]);
    return (int)out[0] + (int)out[4];
}
"""
        # Default (flag False) leaves pipe() untouched
        default_c = lift_c_native64_source(src, prune=False)
        self.assertIn("pipe(fds)", default_c)
        self.assertNotIn("zc_fp_buf_init", default_c)

        # Opt-in flag lowers to ZcPosixFastPipeBuf
        lowered_c = lift_c_native64_source(src, prune=False, posix_zero_syscall=True)
        self.assertIn('#include "zc_posix_fastpipe.h"', lowered_c)
        self.assertIn("struct ZcPosixFastPipeBuf __zc_fp_fds;", lowered_c)
        self.assertIn("zc_fp_buf_init((&__zc_fp_fds), 0)", lowered_c)
        self.assertIn("zc_fp_buf_write((&__zc_fp_fds), msg, 6)", lowered_c)
        self.assertIn("zc_fp_buf_read((&__zc_fp_fds), out, 6)", lowered_c)
        self.assertIn("zc_fp_buf_close_write((&__zc_fp_fds))", lowered_c)
        self.assertIn("zc_fp_buf_close_read((&__zc_fp_fds))", lowered_c)
        self.assertNotIn("pipe(fds)", lowered_c)

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_differential_gcc_posix_vs_fastpipe_stdout_and_exit(self) -> None:
        src = """
#include <stdio.h>
#include <unistd.h>

int main(void) {
    int fds[2];
    char msg[12];
    char out[12];
    long w;
    long r;
    long eof;

    if (pipe(fds) != 0) {
        return 1;
    }
    msg[0] = 'Z'; msg[1] = 'C'; msg[2] = '-'; msg[3] = 'F';
    msg[4] = 'A'; msg[5] = 'S'; msg[6] = 'T'; msg[7] = 'P';
    msg[8] = 'I'; msg[9] = 'P'; msg[10] = 'E'; msg[11] = '\\0';

    w = write(fds[1], msg, 12);
    close(fds[1]);
    r = read(fds[0], out, 12);
    eof = read(fds[0], out, 1);
    close(fds[0]);

    printf("w=%ld r=%ld eof=%ld msg=%s\\n", w, r, eof, out);
    return (int)(w + r + eof);
}
"""
        with tempfile.TemporaryDirectory(prefix="zc_posix_fp_") as td:
            tdir = Path(td)
            orig_c = tdir / "orig.c"
            lowered_c = tdir / "lowered.c"
            stats_json = tdir / "stats.json"
            orig_bin = tdir / "orig_bin"
            lowered_bin = tdir / "lowered_bin"

            orig_c.write_text(src, encoding="utf-8")

            # Run CLI with --posix-zero-syscall
            cli_res = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.c_lift_native64",
                    str(orig_c),
                    "-o",
                    str(lowered_c),
                    "--no-prune",
                    "--posix-zero-syscall",
                    "--stats-json",
                    str(stats_json),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(cli_res.returncode, 0, msg=cli_res.stderr)

            stats = json.loads(stats_json.read_text(encoding="utf-8"))
            self.assertTrue(stats["posix_zero_syscall"])
            self.assertEqual(len(stats["posix_pipes"]["lowered"]), 1)
            self.assertEqual(len(stats["posix_pipes"]["kept"]), 0)

            gcc_flags = ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", f"-I{CSRC_DIR}"]
            c1 = subprocess.run(["gcc", *gcc_flags, str(orig_c), "-o", str(orig_bin)], capture_output=True, text=True)
            self.assertEqual(c1.returncode, 0, msg=c1.stderr)
            c2 = subprocess.run(["gcc", *gcc_flags, str(lowered_c), "-o", str(lowered_bin)], capture_output=True, text=True)
            self.assertEqual(c2.returncode, 0, msg=c2.stderr)

            r1 = subprocess.run([str(orig_bin)], capture_output=True, text=True)
            r2 = subprocess.run([str(lowered_bin)], capture_output=True, text=True)
            self.assertEqual(r1.returncode, r2.returncode)
            self.assertEqual(r1.stdout, r2.stdout)
            self.assertEqual(r2.stdout.strip(), "w=12 r=12 eof=0 msg=ZC-FASTPIPE")

    def test_negative_fork_isolation_fallbacks(self) -> None:
        cases = [
            (
                "execve",
                """
int f(char *const a[], char *const e[]) {
    int status = 0;
    int pid = fork();
    if (pid == 0) {
        execve(a[0], a, e);
        _exit(127);
    }
    waitpid(pid, &status, 0);
    return status;
}
""",
                "execve",
            ),
            (
                "chdir",
                """
int f(void) {
    int status = 0;
    int pid = fork();
    if (pid == 0) {
        chdir("/tmp");
        _exit(0);
    }
    waitpid(pid, &status, 0);
    return status;
}
""",
                "chdir",
            ),
            (
                "setuid",
                """
int f(void) {
    int status = 0;
    int pid = fork();
    if (pid == 0) {
        setuid(0);
        _exit(0);
    }
    waitpid(pid, &status, 0);
    return status;
}
""",
                "setuid",
            ),
            (
                "outer_var_write",
                """
int f(void) {
    int outer = 0;
    int status = 0;
    int pid = fork();
    if (pid == 0) {
        outer = 99;
        _exit(0);
    }
    waitpid(pid, &status, 0);
    return outer + status;
}
""",
                "outer variable",
            ),
            (
                "global_write",
                """
int g_flag = 0;
int f(void) {
    int status = 0;
    int pid = fork();
    if (pid == 0) {
        g_flag = 1;
        _exit(0);
    }
    waitpid(pid, &status, 0);
    return g_flag + status;
}
""",
                "global variable",
            ),
            (
                "dup2",
                """
int f(void) {
    int status = 0;
    int pid = fork();
    if (pid == 0) {
        dup2(1, 2);
        _exit(0);
    }
    waitpid(pid, &status, 0);
    return status;
}
""",
                "dup2",
            ),
            (
                "signal",
                """
int f(void) {
    int status = 0;
    int pid = fork();
    if (pid == 0) {
        signal(15, 0);
        _exit(0);
    }
    waitpid(pid, &status, 0);
    return status;
}
""",
                "signal",
            ),
            (
                "unknown_call",
                """
int ext_helper(int x);
int f(void) {
    int status = 0;
    int pid = fork();
    if (pid == 0) {
        ext_helper(7);
        _exit(0);
    }
    waitpid(pid, &status, 0);
    return status;
}
""",
                "ext_helper",
            ),
        ]
        for label, src, expected_substr in cases:
            with self.subTest(case=label):
                unit = parse_c_source(src, filename=f"fork_{label}.c")
                res = lower_posix_forks_unit(unit)
                self.assertFalse(res.changed, f"{label} should NOT have been lowered")
                self.assertEqual(len(res.lowered), 0)
                self.assertEqual(len(res.kept), 1)
                self.assertIn(expected_substr, res.kept[0].reason)
                emitted = lift_c_native64_source(src, posix_zero_syscall=True, prune=False)
                self.assertIn("fork()", emitted)
                self.assertNotIn("zc_ff_run_isolated", emitted)

    @unittest.skipUnless(_has_gcc(), "gcc not available")
    def test_differential_gcc_posix_fork_vs_fastfork_status_and_stdout(self) -> None:
        src = """
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

int main(void) {
    int status = 0;
    int pid = fork();
    if (pid < 0) {
        return 1;
    }
    if (pid == 0) {
        int a = 6;
        int b = 7;
        _exit(a * b);
    }
    if (waitpid(pid, &status, 0) < 0) {
        return 2;
    }
    printf("exited=%d code=%d\\n", WIFEXITED(status), WEXITSTATUS(status));
    return WEXITSTATUS(status);
}
"""
        # Default (flag False) leaves fork() untouched
        default_c = lift_c_native64_source(src, prune=False)
        self.assertIn("fork()", default_c)
        self.assertNotIn("zc_ff_run_isolated", default_c)

        with tempfile.TemporaryDirectory(prefix="zc_posix_ff_") as td:
            tdir = Path(td)
            orig_c = tdir / "orig.c"
            lowered_c = tdir / "lowered.c"
            stats_json = tdir / "stats.json"
            orig_bin = tdir / "orig_bin"
            lowered_bin = tdir / "lowered_bin"

            orig_c.write_text(src, encoding="utf-8")

            cli_res = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "zclang.c_lift_native64",
                    str(orig_c),
                    "-o",
                    str(lowered_c),
                    "--no-prune",
                    "--posix-zero-syscall",
                    "--stats-json",
                    str(stats_json),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(cli_res.returncode, 0, msg=cli_res.stderr)

            lowered_text = lowered_c.read_text(encoding="utf-8")
            self.assertIn('#include "zc_posix_fastfork.h"', lowered_text)
            self.assertIn("zc_ff_run_isolated", lowered_text)
            self.assertIn("zc_ff_waitpid", lowered_text)
            self.assertNotIn("fork()", lowered_text)

            stats = json.loads(stats_json.read_text(encoding="utf-8"))
            self.assertTrue(stats["posix_zero_syscall"])
            self.assertEqual(len(stats["posix_forks"]["lowered"]), 1)
            self.assertEqual(len(stats["posix_forks"]["kept"]), 0)

            gcc_flags = ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", f"-I{CSRC_DIR}"]
            c1 = subprocess.run(["gcc", *gcc_flags, str(orig_c), "-o", str(orig_bin)], capture_output=True, text=True)
            self.assertEqual(c1.returncode, 0, msg=c1.stderr)
            c2 = subprocess.run(["gcc", *gcc_flags, str(lowered_c), "-o", str(lowered_bin)], capture_output=True, text=True)
            self.assertEqual(c2.returncode, 0, msg=c2.stderr)

            r1 = subprocess.run([str(orig_bin)], capture_output=True, text=True)
            r2 = subprocess.run([str(lowered_bin)], capture_output=True, text=True)
            self.assertEqual(r1.returncode, r2.returncode)
            self.assertEqual(r1.stdout, r2.stdout)
            self.assertEqual(r2.returncode, 42)
            self.assertEqual(r2.stdout.strip(), "exited=1 code=42")

    def test_posix_syscall_catalog_completeness_and_honesty(self) -> None:
        valid_tiers = {"ZERO_SYSCALL_PROVED", "HOIST_CONTROL_PLANE", "KERNEL_REQUIRED"}
        for name, tier in POSIX_SYSCALL_CATALOG.items():
            self.assertIn(tier, valid_tiers, f"{name} has invalid tier {tier}")

        # Spot-check honest tier classifications
        for sym in (
            "pipe", "fork", "waitpid", "_exit", "socketpair", "mmap", "munmap",
            "pthread_mutex_init", "pthread_mutex_lock", "pthread_mutex_trylock",
            "pthread_mutex_unlock", "pthread_mutex_destroy",
            "getpid", "getuid", "getgid", "mkstemp", "tmpfile",
            "pread", "pwrite", "lseek", "ftruncate",
        ):
            self.assertEqual(POSIX_SYSCALL_CATALOG.get(sym), "ZERO_SYSCALL_PROVED", sym)

        for sym in ("open", "openat", "memfd_create", "shm_open", "clock_gettime", "AF_XDP", "io_uring_setup"):
            self.assertEqual(POSIX_SYSCALL_CATALOG.get(sym), "HOIST_CONTROL_PLANE", sym)

        for sym in (
            "execve", "execvp", "dup", "dup2", "dup3", "epoll_ctl", "epoll_wait",
            "poll", "select", "fcntl", "ioctl", "sendmsg", "recvmsg",
            "connect", "bind", "listen", "accept", "chdir", "chroot",
            "setuid", "setgid", "setsid", "signal", "sigaction",
            "mprotect", "chmod", "chown", "unlink", "rename",
            "fsync", "fdatasync", "kill",
        ):
            self.assertEqual(POSIX_SYSCALL_CATALOG.get(sym), "KERNEL_REQUIRED", sym)

        summary = posix_catalog_summary()
        self.assertEqual(
            summary["ZERO_SYSCALL_PROVED"] + summary["HOIST_CONTROL_PLANE"] + summary["KERNEL_REQUIRED"],
            summary["total"],
        )
        self.assertEqual(summary["total"], len(POSIX_SYSCALL_CATALOG))

    def test_socketpair_positive_and_negative(self) -> None:
        pos_src = """
int sp_ok(void) {
    int sv[2];
    char buf[8];
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return -1;
    send(sv[0], buf, 8, 0);
    recv(sv[1], buf, 8, 0);
    close(sv[0]);
    close(sv[1]);
    return 0;
}
"""
        unit = parse_c_source(pos_src, filename="sp_ok.c")
        res = lower_posix_socketpairs_unit(unit)
        self.assertTrue(res.changed)
        self.assertEqual(len(res.lowered), 1)
        emitted = lift_c_native64_source(pos_src, prune=False, posix_zero_syscall=True)
        self.assertIn('#include "zc_posix_fastipc.h"', emitted)
        self.assertIn("ZcPosixFastSockPairBuf __zc_fsp_sv", emitted)
        self.assertIn("zc_fsp_buf_init((&__zc_fsp_sv), 0)", emitted)
        self.assertIn("zc_fsp_send((&__zc_fsp_sv), 0, buf, 8)", emitted)
        self.assertIn("zc_fsp_recv((&__zc_fsp_sv), 1, buf, 8)", emitted)
        self.assertIn("zc_fsp_close((&__zc_fsp_sv), 0)", emitted)
        self.assertIn("zc_fsp_close((&__zc_fsp_sv), 1)", emitted)

        neg_cases = [
            ("dup2", "int f(void) { int sv[2]; socketpair(AF_UNIX, SOCK_STREAM, 0, sv); dup2(sv[0], 0); return 0; }", "dup2"),
            ("sendmsg", "int f(void) { int sv[2]; socketpair(AF_UNIX, SOCK_STREAM, 0, sv); sendmsg(sv[0], 0, 0); return 0; }", "sendmsg"),
            ("fork", "int f(void) { int sv[2]; socketpair(AF_UNIX, SOCK_STREAM, 0, sv); fork(); close(sv[0]); close(sv[1]); return 0; }", "fork"),
            ("addr_taken", "int f(void) { int sv[2]; socketpair(AF_UNIX, SOCK_STREAM, 0, sv); int *p = &sv[0]; (void)p; return 0; }", "address taken"),
            ("epoll", "int f(int ep) { int sv[2]; socketpair(AF_UNIX, SOCK_STREAM, 0, sv); epoll_ctl(ep, 1, sv[0], 0); return 0; }", "epoll_ctl"),
        ]
        for label, src, expected in neg_cases:
            with self.subTest(case=label):
                u = parse_c_source(src, filename=f"sp_{label}.c")
                r = lower_posix_socketpairs_unit(u)
                self.assertFalse(r.changed)
                self.assertEqual(len(r.kept), 1)
                self.assertIn(expected, r.kept[0].reason)

    def test_anon_mmap_positive_and_negative(self) -> None:
        pos_src = """
int mmap_ok(void) {
    char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    p[0] = 42;
    munmap(p, 4096);
    return 0;
}
"""
        unit = parse_c_source(pos_src, filename="mmap_ok.c")
        res = lower_posix_anon_mmaps_unit(unit)
        self.assertTrue(res.changed)
        self.assertEqual(len(res.lowered), 1)
        emitted = lift_c_native64_source(pos_src, prune=False, posix_zero_syscall=True)
        self.assertIn('#include "zc_posix_fastipc.h"', emitted)
        self.assertIn("ZcPosixFastAnonMmap __zc_fam_p", emitted)
        self.assertIn("zc_fam_init(", emitted)
        self.assertIn("zc_fam_mmap(", emitted)
        self.assertIn("zc_fam_munmap(", emitted)

        neg_cases = [
            ("mprotect", "int f(void) { char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); mprotect(p, 4096, PROT_READ); munmap(p, 4096); return 0; }", "mprotect"),
            ("return_ptr", "void *f(void) { void *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); return p; }", "return"),
            ("fork", "int f(void) { char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); fork(); munmap(p, 4096); return 0; }", "fork"),
            ("shared", "int f(void) { char *p = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); munmap(p, 4096); return 0; }", "MAP_PRIVATE"),
        ]
        for label, src, expected in neg_cases:
            with self.subTest(case=label):
                u = parse_c_source(src, filename=f"mmap_{label}.c")
                r = lower_posix_anon_mmaps_unit(u)
                self.assertFalse(r.changed)
                self.assertEqual(len(r.kept), 1)
                self.assertIn(expected, r.kept[0].reason)

    def test_local_mutex_positive_and_negative(self) -> None:
        pos_src = """
int mtx_ok(void) {
    pthread_mutex_t m;
    int x = 0;
    pthread_mutex_init(&m, NULL);
    pthread_mutex_lock(&m);
    x = x + 1;
    pthread_mutex_unlock(&m);
    pthread_mutex_trylock(&m);
    pthread_mutex_unlock(&m);
    pthread_mutex_destroy(&m);
    return x;
}
"""
        unit = parse_c_source(pos_src, filename="mtx_ok.c")
        res = lower_posix_local_mutexes_unit(unit)
        self.assertTrue(res.changed)
        self.assertEqual(len(res.lowered), 1)
        emitted = lift_c_native64_source(pos_src, prune=False, posix_zero_syscall=True)
        self.assertIn('#include "zc_posix_fastsync.h"', emitted)
        self.assertIn("ZcPosixFastMutex __zc_fm_m", emitted)
        self.assertIn("zc_fm_init((&__zc_fm_m), true)", emitted)
        self.assertIn("zc_fm_lock((&__zc_fm_m))", emitted)
        self.assertIn("zc_fm_trylock((&__zc_fm_m))", emitted)
        self.assertIn("zc_fm_unlock((&__zc_fm_m))", emitted)
        self.assertIn("zc_fm_destroy((&__zc_fm_m))", emitted)

        neg_cases = [
            ("pthread_create", "int f(void *fn) { pthread_mutex_t m; pthread_mutex_init(&m, NULL); pthread_create(0, 0, fn, &m); pthread_mutex_destroy(&m); return 0; }", "pthread_create"),
            ("external_call", "int ext(void *p); int f(void) { pthread_mutex_t m; pthread_mutex_init(&m, NULL); ext(&m); pthread_mutex_destroy(&m); return 0; }", "ext"),
            ("return_ptr", "void *f(void) { pthread_mutex_t m; pthread_mutex_init(&m, NULL); return &m; }", "return"),
        ]
        for label, src, expected in neg_cases:
            with self.subTest(case=label):
                u = parse_c_source(src, filename=f"mtx_{label}.c")
                r = lower_posix_local_mutexes_unit(u)
                self.assertFalse(r.changed)
                self.assertEqual(len(r.kept), 1)
                self.assertIn(expected, r.kept[0].reason)

    def test_pid_cache_positive_and_negative(self) -> None:
        pos_src = """
int ids_ok(void) {
    int a = getpid();
    int b = getuid();
    int c = getgid();
    return a + b + c;
}
"""
        unit = parse_c_source(pos_src, filename="ids_ok.c")
        res = lower_posix_pid_cache_unit(unit)
        self.assertTrue(res.changed)
        self.assertEqual(len(res.lowered), 1)
        emitted = lift_c_native64_source(pos_src, prune=False, posix_zero_syscall=True)
        self.assertIn('#include "zc_posix_fastsync.h"', emitted)
        self.assertIn("ZcPosixFastIdCache __zc_fic", emitted)
        self.assertIn("zc_fic_init((&__zc_fic), getpid(), getuid(), getgid())", emitted)
        self.assertIn("zc_fic_getpid((&__zc_fic))", emitted)
        self.assertIn("zc_fic_getuid((&__zc_fic))", emitted)
        self.assertIn("zc_fic_getgid((&__zc_fic))", emitted)

        loop_src = """
int ids_loop(int n) {
    int s = 0;
    int i;
    for (i = 0; i < n; i++) {
        s = s + getpid();
    }
    return s;
}
"""
        self.assertTrue(lower_posix_pid_cache_unit(parse_c_source(loop_src, filename="ids_loop.c")).changed)

        neg_cases = [
            ("fork", "int f(void) { int a = getpid(); fork(); return a + getpid(); }", "fork"),
            ("setuid", "int f(void) { int a = getuid(); setuid(1000); return a + getuid(); }", "setuid"),
            ("execve", "int f(char *const a[]) { int x = getpid(); execve(a[0], a, 0); return x + getpid(); }", "execve"),
        ]
        for label, src, expected in neg_cases:
            with self.subTest(case=label):
                u = parse_c_source(src, filename=f"ids_{label}.c")
                r = lower_posix_pid_cache_unit(u)
                self.assertFalse(r.changed)
                self.assertEqual(len(r.kept), 1)
                self.assertIn(expected, r.kept[0].reason)

    def test_tmpfile_positive_and_negative(self) -> None:
        pos_src = """
int tmp_ok(void) {
    char tmpl[16];
    char buf[8];
    int fd = mkstemp(tmpl);
    if (fd < 0) return -1;
    write(fd, buf, 8);
    pwrite(fd, buf, 4, 2);
    lseek(fd, 0, 0);
    read(fd, buf, 8);
    pread(fd, buf, 4, 2);
    ftruncate(fd, 4);
    close(fd);
    unlink(tmpl);
    return 0;
}
"""
        unit = parse_c_source(pos_src, filename="tmp_ok.c")
        res = lower_posix_tmpfiles_unit(unit)
        self.assertTrue(res.changed)
        self.assertEqual(len(res.lowered), 1)
        emitted = lift_c_native64_source(pos_src, prune=False, posix_zero_syscall=True)
        self.assertIn('#include "zc_posix_fasttmp.h"', emitted)
        self.assertIn("ZcPosixFastTmpFileBuf __zc_ftf_fd", emitted)
        self.assertIn("zc_ftf_buf_init((&__zc_ftf_fd))", emitted)
        self.assertIn("zc_ftf_write((&__zc_ftf_fd), buf, 8)", emitted)
        self.assertIn("zc_ftf_pwrite((&__zc_ftf_fd), buf, 4, 2)", emitted)
        self.assertIn("zc_ftf_lseek((&__zc_ftf_fd), 0, 0)", emitted)
        self.assertIn("zc_ftf_read((&__zc_ftf_fd), buf, 8)", emitted)
        self.assertIn("zc_ftf_pread((&__zc_ftf_fd), buf, 4, 2)", emitted)
        self.assertIn("zc_ftf_ftruncate((&__zc_ftf_fd), 4)", emitted)
        self.assertIn("zc_ftf_close((&__zc_ftf_fd))", emitted)
        self.assertNotIn("unlink(tmpl)", emitted)

        neg_cases = [
            ("return_fd", "int f(char *t) { int fd = mkstemp(t); return fd; }", "return"),
            ("dup2", "int f(char *t) { int fd = mkstemp(t); dup2(fd, 1); close(fd); return 0; }", "dup2"),
            ("fork", "int f(char *t) { int fd = mkstemp(t); fork(); close(fd); return 0; }", "fork"),
            ("fsync", "int f(char *t) { int fd = mkstemp(t); fsync(fd); close(fd); return 0; }", "fsync"),
        ]
        for label, src, expected in neg_cases:
            with self.subTest(case=label):
                u = parse_c_source(src, filename=f"tmp_{label}.c")
                r = lower_posix_tmpfiles_unit(u)
                self.assertFalse(r.changed)
                self.assertEqual(len(r.kept), 1)
                self.assertIn(expected, r.kept[0].reason)

    def test_lower_posix_all_unit_stats_keys(self) -> None:
        src = """
int combo(void) {
    int fds[2];
    int sv[2];
    char buf[8];
    pthread_mutex_t m;
    char tmpl[16];
    int fd;
    pipe(fds);
    write(fds[1], buf, 8);
    read(fds[0], buf, 8);
    close(fds[0]);
    close(fds[1]);
    socketpair(AF_UNIX, SOCK_STREAM, 0, sv);
    send(sv[0], buf, 8, 0);
    recv(sv[1], buf, 8, 0);
    close(sv[0]);
    close(sv[1]);
    pthread_mutex_init(&m, NULL);
    pthread_mutex_lock(&m);
    pthread_mutex_unlock(&m);
    pthread_mutex_destroy(&m);
    fd = mkstemp(tmpl);
    write(fd, buf, 8);
    close(fd);
    unlink(tmpl);
    return getpid() + getuid();
}
"""
        unit = parse_c_source(src, filename="combo.c")
        res = lower_posix_all_unit(unit)
        self.assertTrue(res.changed)
        stats = res.to_stats_dict()
        for key in (
            "posix_pipes",
            "posix_forks",
            "posix_socketpairs",
            "posix_anon_mmaps",
            "posix_local_mutexes",
            "posix_pid_caches",
            "posix_tmpfiles",
            "posix_catalog_summary",
        ):
            self.assertIn(key, stats)
        self.assertEqual(len(stats["posix_pipes"]["lowered"]), 1)
        self.assertEqual(len(stats["posix_socketpairs"]["lowered"]), 1)
        self.assertEqual(len(stats["posix_local_mutexes"]["lowered"]), 1)
        self.assertEqual(len(stats["posix_pid_caches"]["lowered"]), 1)
        self.assertEqual(len(stats["posix_tmpfiles"]["lowered"]), 1)


if __name__ == "__main__":
    unittest.main()
