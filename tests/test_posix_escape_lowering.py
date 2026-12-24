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
from zclang.posix_escape_lowering import lower_posix_forks_unit, lower_posix_pipes_unit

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


if __name__ == "__main__":
    unittest.main()
