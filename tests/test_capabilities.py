#!/usr/bin/env python3
"""`#[caps(...)]` limits the host services a function reaches; `#[deterministic]` too."""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

HEAD = """
import "std/fs"
import "std/io"
import "std/time"

extern "C" {
    fn my_c_thing() -> u64
    fn sqrt(x: f64) -> f64
}
struct Hook { run: fn(i64) -> i64 }

fn double(x: i64) -> i64 { x * 2 }
fn chatty(x: i64) -> i64 { print_i64("x", x); x }
fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) }
fn late() -> bool { now_ns() > 0u64 }
fn pick(x: i64) -> i64 requires(late()) { x }
"""
MAIN = "fn main() -> i32 { return 0 }\n"

ACCEPTED = """
#[caps()]
fn pure(x: i64) -> i64 { apply(double, x) + i64(sqrt(4.0)) }
#[caps(stdout)]
fn out(x: i64) -> i64 { apply(chatty, x) }
#[caps(fs)]
fn files(path: const u8[]) -> bool { fs_file_exists(path) }
#[caps(ffi)]
fn foreign() -> u64 { my_c_thing() }
#[deterministic]
fn replayable(x: i64) -> i64 { apply(chatty, x) }
"""

# function -> (code, text the message must contain)
REJECTED = {
    "#[caps()]\nfn f(x: i64) -> i64 { apply(chatty, x) }": ("E5302", "`stdout` capability"),
    "#[caps()]\nfn f(path: const u8[]) -> bool { fs_file_exists(path) }": ("E5302", "`fs_file_exists` -> `mmap_open_ro`"),
    "#[caps(stdout)]\nfn f() -> u64 { now_ns() }": ("E5302", "`time` capability"),
    "#[caps()]\nfn f() -> i64 { pick(1) }": ("E5302", "`pick` -> `late`"),
    "#[caps()]\nfn f() -> u64 { g := |y: u64| y +% now_ns()\n return g(1u64) }": ("E5302", "`time` capability"),
    "#[caps(fs, net)]\nfn f() -> u64 { my_c_thing() }": ("E5302", "`ffi` capability"),
    "#[caps()]\nfn f(g: fn(i64) -> i64) -> i64 { g(1) }": ("E5302", "cannot take a function value"),
    "#[caps()]\nfn f(h: Hook) -> i64 { h.run(1) }": ("E5302", "cannot take a function value"),
    "#[caps(disk)]\nfn f() -> i64 { 0 }": ("E5302", "unknown capability `disk`"),
    "#[cap()]\nfn f() -> i64 { 0 }": ("E5302", "did you mean `#[caps]`"),
    "#[determinstic]\nfn f() -> i64 { 0 }": ("E5302", "did you mean `#[deterministic]`"),
    # These three were accepted before: a direct C call, a `defer`, an index expression.
    "#[deterministic]\nfn f() -> u64 { my_c_thing() }": ("E5301", "my_c_thing"),
    "#[deterministic]\nfn f() -> u64 { i := 0u64\n defer { i = now_ns() }\n return i }": ("E5301", "now_ns"),
    "#[deterministic]\nfn f(a: &u8[4]) -> u8 { a[usize(now_ns() % 4u64)] }": ("E5301", "now_ns"),
}


def check(work: pathlib.Path, body: str) -> subprocess.CompletedProcess[str]:
    src = work / "t.zc"
    src.write_text(HEAD + body + "\n" + MAIN, encoding="utf-8")
    return subprocess.run(
        [sys.executable, str(ROOT / "bin" / "zc"), str(src), "--check-only"], capture_output=True, text=True
    )


def check_manifest_grants(work: pathlib.Path) -> None:
    """`[caps]` in zc.toml limits a library without touching its source."""
    def zc(*args: str) -> tuple[int, str]:
        res = subprocess.run(
            [sys.executable, str(ROOT / "bin" / "zc"), *args], cwd=str(work), capture_output=True, text=True
        )
        return res.returncode, res.stdout + res.stderr

    assert zc("init")[0] == 0
    tool = work / "vendor" / "tool"
    tool.mkdir(parents=True)
    (tool / "tool.zc").write_text(
        'import "std/time"\npub fn stamp(x: u64) -> u64 { x +% now_ns() }\n'
        "pub fn each(f: fn(u64) -> u64) -> u64 { f(1u64) }\n",
        encoding="utf-8",
    )
    (work / "src" / "main.zc").write_text(
        'import "../vendor/tool/tool.zc"\nfn main() -> i32 { return i32(stamp(1u64) % 2u64) }\n'
        "fn test_stamp() { assert(stamp(0u64) > 0u64) }\n",
        encoding="utf-8",
    )
    base = (work / "zc.toml").read_text(encoding="utf-8")

    def with_caps(table: str, command: str = "build") -> tuple[int, str]:
        (work / "zc.toml").write_text(base + "\n[caps]\n" + table + "\n", encoding="utf-8")
        return zc(command)

    rc, out = with_caps('"vendor/tool" = ["time"]')  # a callback parameter is fine for a library
    assert rc == 0, out
    # The same sources, now refused: the earlier build must not be reused.
    for command in ("build", "test"):
        rc, out = with_caps('"vendor/tool" = []', command)
        assert rc != 0 and "does not grant to `vendor/tool`" in out, out
    rc, out = with_caps('"." = []\n"vendor/tool" = ["time"]')  # the program cannot reach it through the library
    assert rc != 0 and "does not grant to `.` (reached from `main`)" in out, out
    rc, out = with_caps('"vendor/tools" = []')
    assert rc != 0 and "names no file or directory" in out, out
    rc, out = with_caps('"vendor/tool" = ["clock"]')
    assert rc != 0 and "must be a list among" in out, out

    # Adding C code is `ffi`.
    (tool / "extra.c").write_text("int zc_extra(void) { return 0; }\n", encoding="utf-8")
    src = (tool / "tool.zc").read_text(encoding="utf-8")
    (tool / "tool.zc").write_text('csource "extra.c"\n' + src, encoding="utf-8")
    rc, out = with_caps('"vendor/tool" = ["time"]')
    assert rc != 0 and "E5302" in out and "csource" in out, out
    rc, out = with_caps('"vendor/tool" = ["time", "ffi"]')
    assert rc == 0, out


def check_kernel_sandbox(work: pathlib.Path) -> None:
    """`#[sandbox]`: C code the compiler cannot check gets EPERM from the kernel."""
    (work / "probe.c").write_text(
        "#define _DEFAULT_SOURCE\n#include <errno.h>\n#include <fcntl.h>\n#include <stdint.h>\n#include <sys/socket.h>\n#include <sys/syscall.h>\n#include <unistd.h>\n"
        "int32_t probe_net(void) { int fd = socket(AF_INET, SOCK_STREAM, 0); return fd >= 0 ? 0 : errno; }\n"
        "int32_t probe_fs(void) { int fd = open(\"/dev/null\", O_RDONLY); return fd >= 0 ? 0 : errno; }\n"
        "int32_t probe_ring(void) { return syscall(SYS_io_uring_enter, -1, 0, 0, 0, 0, 0) >= 0 ? 0 : errno; }\n",
        encoding="utf-8",
    )
    # exit code: bit 0 = socket refused with EPERM, bit 1 = open, bit 2 = using an
    # io_uring ring that was set up before (a sandbox never allows that).
    for attrs, want in (
        ("#[caps(ffi)]", 0),
        ("#[sandbox]\n#[caps(ffi)]", 7),
        ("#[sandbox]\n#[caps(ffi, net)]", 6),
        ("#[sandbox]\n#[caps(ffi, fs)]", 5),
    ):
        (work / "s.zc").write_text(
            'extern "C" {\n    fn probe_net() -> i32\n    fn probe_fs() -> i32\n    fn probe_ring() -> i32\n}\ncsource "probe.c"\n'
            f"{attrs}\nfn main() -> i32 {{\n    code: i32 := 0\n    if probe_net() == 1 {{ code += 1 }}\n"
            "    if probe_fs() == 1 { code += 2 }\n    if probe_ring() == 1 { code += 4 }\n    code\n}\n",
            encoding="utf-8",
        )
        res = subprocess.run(
            [sys.executable, str(ROOT / "bin" / "zc"), str(work / "s.zc"), "--run"],
            capture_output=True, text=True, cwd=work,
        )
        assert res.returncode == want, f"{attrs}: exit {res.returncode}, wanted {want}\n{res.stdout}{res.stderr}"
    (work / "s.zc").write_text("#[sandbox]\nfn main() -> i32 { 0 }\n", encoding="utf-8")
    res = subprocess.run(
        [sys.executable, str(ROOT / "bin" / "zc"), "--check-only", str(work / "s.zc")], capture_output=True, text=True
    )
    assert res.returncode != 0 and "E5302" in res.stderr, res.stderr


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_proj_") as proj:
        check_manifest_grants(pathlib.Path(proj))
    with tempfile.TemporaryDirectory(prefix="zc_caps_") as tmp:
        work = pathlib.Path(tmp)
        ok = check(work, ACCEPTED)
        assert ok.returncode == 0, ok.stdout + ok.stderr
        for body, (code, wanted) in REJECTED.items():
            res = check(work, body)
            text = res.stdout + res.stderr
            assert res.returncode != 0 and f"error[{code}]" in text and wanted in text, f"{body}\n{text}"
            # The error points into the restricted program, not into the standard library.
            where = re.search(r"^(\S+?\.zc):\d+:\d+: error", text, re.M)
            assert where is not None and where.group(1).endswith("t.zc"), text
    sandboxed = ""
    if sys.platform == "linux":
        with tempfile.TemporaryDirectory(prefix="zc_sandbox_") as box:
            check_kernel_sandbox(pathlib.Path(box))
        sandboxed = ", kernel sandbox"
    print(f"OK capabilities: {len(REJECTED)} rejections, zc.toml grants{sandboxed}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
