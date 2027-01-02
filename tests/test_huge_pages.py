#!/usr/bin/env python3
"""A large static array asks for 2 MB pages before it is first touched: reads at random
places in it then run about twice as fast on Linux. Small arrays are left alone."""

from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name
CSRC = Path(__file__).resolve().parent.parent / "csrc"

# "hg" in VmFlags is the request itself, whether or not the kernel had a huge page to give
REGION = r"""#include "zc_vmem.h"
#include <stdio.h>
static int asked(const void *p) {
    FILE *f = fopen("/proc/self/smaps", "r");
    char line[512];
    unsigned long lo, hi;
    int in = 0;
    while (f && fgets(line, sizeof line, f)) {
        if (sscanf(line, "%lx-%lx ", &lo, &hi) == 2) in = (uintptr_t)p >= lo && (uintptr_t)p < hi;
        else if (in && strncmp(line, "VmFlags:", 8) == 0) { fclose(f); return strstr(line, " hg") != NULL; }
    }
    return -1;
}
/* 2 MB with 4 KB pages, 32 MB with 16 KB pages */
static size_t huge_page(void) {
    FILE *f = fopen("/sys/kernel/mm/transparent_hugepage/hpage_pmd_size", "r");
    unsigned long n = 0;
    if (f) { if (fscanf(f, "%lu", &n) != 1) n = 0; fclose(f); }
    return n;
}
int main(void) {
    size_t huge = huge_page();
    if (huge == 0) return 10;
    ZcVmemRegion r;
    if (zc_vmem_reserve(&r, 64 * huge, 0) || zc_vmem_ensure_committed(&r, 32 * huge)) return 1;
    if (asked(r.base) != 0) return 2; /* committed, maybe never written */
    zc_vmem_hint_filled(&r);
    if (asked(r.base) != 1) return 3;
    ZcVmemVec v;
    size_t small = 8 * huge / 8, large = 24 * huge / 8; /* either side of 16 huge pages */
    if (zc_vvec_init(&v, 64 * huge, 0)) return 4;
    for (size_t i = 0; i < large; i++) {
        if (zc_vvec_push_u64(&v, i)) return 5;
        if (i == small && asked(v.region.base) != 0) return 6;
    }
    if (asked(v.region.base) != 1) return 7;
    if (v.region.committed_bytes - v.len_bytes > huge) return 8; /* one huge page at most */
    for (size_t i = 0; i < large; i += 4096)
        if (zc_vvec_at_u64(&v, i) != i) return 9;
    return 0;
}
"""

PROGRAM = """import "std/io"

fn main() -> i64 {{
    a: i64[{n}] := [0; {n}]
    for i in 0..{n} {{
        a[i] = i
    }}
    s := 0
    for i in 0..{n} {{
        s = s +% a[i]
    }}
    print_i64(c"sum", s)
    0
}}
"""


def zc(d: Path, *args: str) -> None:
    got = subprocess.run(
        [sys.executable, "-B", str(ZC), str(d / "p.zc"), *args], capture_output=True, text=True, timeout=300
    )
    assert got.returncode == 0, got.stderr


def test_only_large_arrays_ask() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_huge_") as td:
        d = Path(td)
        for n, asks in ((1 << 12, False), (1 << 22, True)):  # 32 KiB, 32 MiB
            (d / "p.zc").write_text(PROGRAM.format(n=n), encoding="utf-8")
            zc(d, "--emit-c", str(d / "p.c"))
            c = (d / "p.c").read_text(encoding="utf-8")
            assert ("zc_rt_huge_pages(zv_a" in c) is asks, n
            if asks:
                assert c.index("zc_rt_huge_pages(zv_a") < c.index("memset(zv_a"), "before the first touch"


def test_an_uninit_array_keeps_small_pages() -> None:
    # it may be written here and there, and a huge page would hold 2 MB per write
    with tempfile.TemporaryDirectory(prefix="zc_huge_") as td:
        d = Path(td)
        src = "fn main() -> i64 {\n    a: i64[4194304] := uninit\n    a[12345] = 0\n    a[12345]\n}\n"
        (d / "p.zc").write_text(src, encoding="utf-8")
        zc(d, "--emit-c", str(d / "p.c"))
        assert "zc_rt_huge_pages(zv_a" not in (d / "p.c").read_text(encoding="utf-8")


def test_a_region_asks_only_for_what_is_written() -> None:
    cc = shutil.which("cc")
    if not sys.platform.startswith("linux") or cc is None or not Path("/sys/kernel/mm/transparent_hugepage").exists():
        return
    with tempfile.TemporaryDirectory(prefix="zc_huge_") as td:
        d = Path(td)
        (d / "r.c").write_text(REGION, encoding="utf-8")
        subprocess.run([cc, "-std=c11", "-O2", "-I", str(CSRC), str(d / "r.c"), "-o", str(d / "r")], check=True)
        got = subprocess.run([str(d / "r")], timeout=120)
        assert got.returncode == 0, got.returncode


def test_large_array_runs() -> None:
    n = 1 << 22
    with tempfile.TemporaryDirectory(prefix="zc_huge_") as td:
        d = Path(td)
        (d / "p.zc").write_text(PROGRAM.format(n=n), encoding="utf-8")
        for extra in ([], ["--cflag=-DZC_NO_HUGE_PAGES"]):
            zc(d, "-o", str(d / EXE), *extra)
            got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=120)
            assert got.returncode == 0 and str(n * (n - 1) // 2) in got.stdout, (extra, got.stdout, got.stderr)


if __name__ == "__main__":
    test_only_large_arrays_ask()
    test_an_uninit_array_keeps_small_pages()
    test_a_region_asks_only_for_what_is_written()
    test_large_array_runs()
    print("test_huge_pages: OK")
