#!/usr/bin/env python3
"""`par for` after `fork`: the child has the pool's memory but none of its threads."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from zclang.driver import compile_source  # noqa: E402

PROC_H = """
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>
static inline int64_t p_fork(void) {
    fflush(NULL);
    pid_t p = fork();
    if (p < 0) _Exit(97);
    return (int64_t)p;
}
static inline void p_wait(int64_t p) {
    int st = 0;
    if (waitpid((pid_t)p, &st, 0) < 0 || !WIFEXITED(st) || WEXITSTATUS(st) != 0) _Exit(96);
}
static inline void p_exit(void) {
    fflush(NULL);
    _Exit(0);
}
"""

# Four threads whatever the machine, so that the pool exists on one core too.
PROGRAM = """
import "std/io"
cimport "proc.h"

fn fill(t: i64[], k: i64) {
    par for i in 0..t.len { t[i] = i64(i) * k }
}

fn main() -> i64 {
    t := [0i64; 200000]
    fill(t[0..200000], 3)
    child := p_fork()
    if child == 0 {
        fill(t[0..200000], 5)
        print_i64("child", t[199999])
        // and again one level down
        grandchild := p_fork()
        if grandchild == 0 {
            fill(t[0..200000], 7)
            print_i64("grandchild", t[199999])
            p_exit()
        }
        p_wait(grandchild)
        p_exit()
    }
    p_wait(child)
    fill(t[0..200000], 2)
    print_i64("parent", t[199999])
    0
}
"""


def main() -> int:
    if os.name == "nt":
        print("OK par after fork: skipped (POSIX only)")
        return 0
    if not sys.platform.startswith(("linux", "darwin")):
        print("OK par fork: skipped (POSIX only)")
        return 0
    with tempfile.TemporaryDirectory(prefix="zc_par_fork_") as d:
        td = Path(d)
        (td / "proc.h").write_text(PROC_H)
        rc, c_code, _, _ = compile_source(
            PROGRAM, filename=str(td / "p.zc"), out_bin=str(td / "p"), opt="O2",
            extra_cflags=["-DZC_PAR_FORCE_THREADS=4"])
        assert rc == 0, "compile failed"
        assert "zc_par_pool_init_once" in c_code
        p = subprocess.run([str(td / "p")], capture_output=True, text=True, timeout=30)
        assert p.returncode == 0, f"rc={p.returncode} {p.stderr!r}"
        want = "".join(f"{who}: {199999 * k}\n" for who, k in (("child", 5), ("grandchild", 7), ("parent", 2)))
        assert p.stdout.replace("=", ":").split() == want.split(), p.stdout
    print("OK par fork: the child and grandchild run `par for` on their own threads")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
