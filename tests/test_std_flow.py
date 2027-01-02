"""std/flow: a file or a folder read with requests in flight gives what one read() pass
gives, and a file that fails, shrinks or changes under it is an error, never data."""
from __future__ import annotations

import os
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]

PROGRAM = r"""import "std/bytes"
import "std/flow"
import "std/fs"
import "std/io"
import "std/span"

// Bytes, newlines and a sum that depends on the order, over what flow hands out.
fn sweep(path: cstr, room: u64, out: u64[], victim: const u8[], spoil: const u8[]) -> u32 ! i32 {
    mem := span_new(room)?
    assert(span_widen(mem, room), "buffer")
    buf := span_bytes(mem)
    f := OPEN(path)?
    err := 0i32
    for turn in 0..1000000 {
        match flow_read(f, buf) {
            Ok(n) => {
                if n == 0i64 => stop
                assert(turn > 0 or len(victim) == 0 or fs_write_file(victim, spoil)? >= 0i64, "spoil")
                for i in 0..n {
                    out[0] += 1u64
                    if buf[i] == '\n' => out[1] += 1u64
                    out[2] = out[2] *% 1099511628211u64 +% u64(buf[i])
                    out[3] += u64(buf[i])
                }
                at := 0
                while at < n {
                    found := bytes_search(buf[at..n], b"aiguille")
                    if found < 0 => stop
                    out[4] += 1u64
                    at += found + 8
                }
            },
            Err(e) => {
                err = e
                stop
            },
        }
    }
    flow_close(f)
    span_close(mem)
    if err != 0i32 => return Err(err)
    Ok(0u32)
}

#[caps(fs, ffi, stdout, env)]
fn main() -> i32 {
    out := [0u64; 5]
    code := match sweep(PATH, ROOM, out, VICTIM, SPOIL) {
        Ok(_) => 0i32,
        Err(e) => e,
    }
    print_i64(c"bytes", i64(out[0]))
    print_i64(c"lines", i64(out[1]))
    print_i64(c"hash", i64(out[2] >> 1u64))
    print_i64(c"code", i64(code))
    print_i64(c"added", i64(out[3]))
    print_i64(c"words", i64(out[4]))
    0
}
"""


# A disk where every read takes 20 ms, slower than the program, so that more requests pay; says the most
# there were.
SLOW = r"""#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
static atomic_int now, most, direct;
static void report(void) { fprintf(stderr, "%d %d\n", atomic_load(&direct), atomic_load(&most)); }
__attribute__((constructor)) static void start(void) { atexit(report); }
int openat(int dir, const char *path, int flags, ...) {
    int (*real)(int, const char *, int, ...) = (int (*)(int, const char *, int, ...))dlsym(RTLD_NEXT, "openat");
    if (flags & O_DIRECT) atomic_fetch_add(&direct, 1);
    return real(dir, path, flags);
}
/* what a fortified build calls when the flags are not a constant */
int __openat_2(int dir, const char *path, int flags) {
    int (*real)(int, const char *, int) = (int (*)(int, const char *, int))dlsym(RTLD_NEXT, "__openat_2");
    if (flags & O_DIRECT) atomic_fetch_add(&direct, 1);
    return real(dir, path, flags);
}
ssize_t pread(int fd, void *buf, size_t n, off_t off) {
    ssize_t (*real)(int, void *, size_t, off_t) = (ssize_t(*)(int, void *, size_t, off_t))dlsym(RTLD_NEXT, "pread");
    int k = atomic_fetch_add(&now, 1) + 1, m = atomic_load(&most);
    while (k > m && !atomic_compare_exchange_weak(&most, &m, k)) {}
    usleep(20000);
    ssize_t r = real(fd, buf, n, off);
    atomic_fetch_sub(&now, 1);
    return r;
}
"""


# a loop that only adds up: the compiler moves it into the readers
SUM = r"""import "std/flow"
import "std/io"
import "std/span"

fn run() -> u32 ! i32 {
    mem := span_new(ROOM)?
    assert(span_widen(mem, ROOM), "buffer")
    buf := span_bytes(mem)
    f := flow_open(PATH)?
    total := 0u64
    lines := 0u64
    for _k in 0..1000000 {
        n := flow_read(f, buf)?
        if n == 0i64 => stop
        for i in 0..n {
            total += u64(buf[i])
            if buf[i] == '\n' => lines += 1u64
        }
    }
    flow_close(f)
    span_close(mem)
    print_i64(c"added", i64(total))
    print_i64(c"lines", i64(lines))
    Ok(0u32)
}

#[caps(fs, ffi, stdout)]
fn main() -> i32 {
    switch run() {
        Ok(_) => 0i32,
        Err(e) => e,
    }
}
"""


def drop(folder: pathlib.Path) -> None:
    os.sync()
    for f in folder.iterdir():
        fd = os.open(f, os.O_RDONLY)
        os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
        os.close(fd)


def expected(data: bytes) -> tuple[int, int, int]:
    h = 0
    for c in data:
        h = (h * 1099511628211 + c) % (1 << 64)
    return len(data), data.count(b"\n"), h >> 1


def build(d: pathlib.Path, path: str, room: int, victim: str = "", spoil: str = "",
          opening: str = "flow_open") -> list[str]:
    source = (PROGRAM.replace("OPEN", opening).replace("PATH", f'"{path}"').replace("ROOM", f"{room}u64")
              .replace("VICTIM", f'"{victim}"').replace("SPOIL", f'"{spoil}"'))
    (d / "t.zc").write_text(source)
    built = subprocess.run(ZC_BIN + ["t.zc", "-o", "t"], capture_output=True, text=True, cwd=str(d))
    assert built.returncode == 0, built.stdout + built.stderr
    ran = subprocess.run([str(d / "t")], capture_output=True, text=True, cwd=str(d), timeout=120)
    assert ran.returncode == 0, (ran.returncode, ran.stdout, ran.stderr)
    return [line.split()[-1] for line in ran.stdout.splitlines()]


def test_std_flow() -> None:
    if not sys.platform.startswith("linux"):
        return
    rng = random.Random(1)
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)

        def lines(size: int) -> bytes:
            out, total = [], 0
            while total < size:
                line = b"x" * rng.choice([0, 1, 7, 80, 80, 3000]) + b"%d\n" % total
                out.append(line)
                total += len(line)
            return b"".join(out)

        # one file: several slots, a last line without a newline, buffers of two sizes
        data = lines(7_000_000) + b"no newline"
        (d / "one").write_bytes(data)
        for room in (65536, 3 << 20):
            got = build(d, "one", room)
            assert tuple(map(int, got[:3])) == expected(data) and got[3] == "0", (room, got)

        # a word laid across every place a buffer could end: lines are never cut, so all are found
        text = bytearray(b"abcdefghij klmnopqrstuvwxyz aiguill aiguill\n" * 200_000)
        edges = [65536, 1 << 20, 2 << 20, 3 << 20, 4 << 20]
        for edge in edges:
            text[edge - 4:edge + 4] = b"aiguille"
        (d / "cut").write_bytes(text)
        for room in (65536, 3 << 20):
            got = build(d, "cut", room)
            assert (got[3], int(got[5])) == ("0", len(edges)), (room, got)

        # a folder: name order, small and large files, a newline added where one is missing
        (d / "many").mkdir()
        (d / "many" / ".hidden").write_bytes(b"not read\n")
        (d / "many" / "sub").mkdir()
        want = []
        for i in range(700):
            part = lines(rng.choice([1, 100, 4000, 30000]))
            if i == 350:
                part = lines(5_000_000)
            if i % 97 == 0:
                part = b""
            if i % 11 == 0:
                part += b"tail"
            (d / "many" / f"f{i:04d}").write_bytes(part)
            want.append(part if not part or part.endswith(b"\n") else part + b"\n")
        got = build(d, "many", 1 << 20)
        assert tuple(map(int, got[:3])) == expected(b"".join(want)) and got[3] == "0", got

        # by inode number: maybe another order, the same files, the same lines
        got = build(d, "many", 1 << 20, opening="flow_open_any")
        joined = b"".join(want)
        assert (int(got[0]), int(got[1]), got[3], int(got[4])) == (len(joined), joined.count(b"\n"), "0", sum(joined)), got

        # changed and shortened while being read: an error. The files are larger than the
        # 128 MiB read ahead, so their end has not been read when they are spoilt.
        big = b"y" * 999 + b"\n"
        (d / "big").write_bytes(big * 200_000)
        got = build(d, "big", 65536, "big", "new")
        assert got[3] in {"-116", "-61"}, got
        (d / "more").mkdir()
        for i in range(200):
            (d / "more" / f"f{i:03d}").write_bytes(big * 1000)
        # same size, other bytes: only the file's times can tell
        (d / "more" / "f199").write_bytes(b"a\n")
        got = build(d, "more", 65536, "more/f199", "b\\n")
        assert got[3] == "-116", got

        # a folder on a disk where more requests pay: more than the 32 it begins with
        (d / "wide").mkdir()
        part = (b"w" * 99 + b"\n") * 3000  # a piece of its own
        for i in range(700):
            (d / "wide" / f"f{i:03d}").write_bytes(part)
        (d / "slow.c").write_text(SLOW)
        subprocess.run(["cc", "-shared", "-fPIC", "slow.c", "-o", "slow.so", "-ldl"], cwd=str(d), check=True)
        got = build(d, "wide", 1 << 20)
        assert int(got[0]) == 700 * len(part) and got[3] == "0", got
        ran = subprocess.run([str(d / "t")], capture_output=True, text=True, cwd=str(d), timeout=120,
                             env={**os.environ, "LD_PRELOAD": str(d / "slow.so")})
        assert ran.returncode == 0 and int(ran.stderr.split()[-1]) > 32, (ran.returncode, ran.stderr)

        # a folder that is not in memory is read around it: same bytes, whatever the sizes
        (d / "cold").mkdir()
        want = []
        for i in range(400):
            size = rng.choice([0, 1, 4095, 4096, 4097, 100_000, 300_000])
            part = lines(max(size, 1)) if i % 5 == 0 else lines(size)[:size] if size else b""
            (d / "cold" / f"f{i:03d}").write_bytes(part)
            want.append(part if not part or part.endswith(b"\n") else part + b"\n")
        got = build(d, "cold", 1 << 20)
        drop(d / "cold")
        ran = subprocess.run([str(d / "t")], capture_output=True, text=True, cwd=str(d), timeout=120,
                             env={**os.environ, "LD_PRELOAD": str(d / "slow.so")})
        again = [line.split()[-1] for line in ran.stdout.splitlines()]
        assert tuple(map(int, got[:3])) == expected(b"".join(want)) and again == got, (got, again)
        try:  # some file systems refuse O_DIRECT, tmpfs among them
            os.close(os.open(d / "cold" / "f000", os.O_RDONLY | os.O_DIRECT))
            assert int(ran.stderr.split()[-2]) > 100, ran.stderr
        except OSError:
            pass

        # the same folder summed in the readers, which take the files of a group one by one
        (d / "s.zc").write_text(SUM.replace("PATH", 'c"cold"').replace("ROOM", "1048576u64"))
        built = subprocess.run(ZC_BIN + ["s.zc", "-o", "s"], capture_output=True, text=True, cwd=str(d))
        assert built.returncode == 0 and "W5002" not in built.stdout + built.stderr, built.stdout + built.stderr
        joined = b"".join(want)
        for _ in range(2):
            drop(d / "cold")
            ran = subprocess.run([str(d / "s")], capture_output=True, text=True, cwd=str(d), timeout=120)
            got = [int(line.split()[-1]) for line in ran.stdout.splitlines()]
            assert (ran.returncode, got) == (0, [sum(joined), joined.count(b"\n")]), (ran.returncode, got, ran.stderr)
        (d / "cold" / "f007").write_bytes(b"z" * 2_000_000 + b"\n")  # longer than the buffer
        (d / "cold" / "f008").write_bytes(b"z" * 100_000 + b"\n")
        (d / "s.zc").write_text(SUM.replace("PATH", 'c"cold"').replace("ROOM", "65536u64"))
        subprocess.run(ZC_BIN + ["s.zc", "-o", "s"], check=True, capture_output=True, cwd=str(d))
        drop(d / "cold")
        ran = subprocess.run([str(d / "s")], capture_output=True, text=True, cwd=str(d), timeout=120)
        assert ran.returncode % 256 == -90 % 256, (ran.returncode, ran.stdout)

        # a line longer than the buffer, and a path that is not there
        (d / "long").write_bytes(b"z" * 100_000 + b"\n")
        assert build(d, "long", 65536)[3] == "-90"
        assert build(d, "absent", 65536)[3] == "-2"


if __name__ == "__main__":
    test_std_flow()
    print("PASS test_std_flow")
