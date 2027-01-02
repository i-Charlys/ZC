#!/usr/bin/env python3
"""known.py DIR: what the file system holding DIR already knows about files, and can
be used without reading them and without being root. Linux. Writes only in a folder
of its own under DIR (about 600 MiB), removed at the end."""
import array, errno, fcntl, os, shutil, struct, sys, tempfile, time

FIEMAP, FICLONE, FICLONERANGE = 0xC020660B, 0x40049409, 0x4020940D
TREE_SEARCH, ENCODED_READ = 0xD0009411, 0x80809440
# extent flags that make two equal addresses prove nothing (or that are not addresses)
OPAQUE = 0x2 | 0x4 | 0x8 | 0x80 | 0x100 | 0x200 | 0x400 | 0x800  # unknown, delalloc, encoded, encrypted, not aligned, inline, tail, unwritten


def extents(fd):
    """[(logical, physical, length, flags)] as the file system tells them, after a sync."""
    out, start = [], 0
    while True:
        buf = bytearray(struct.pack("=QQLLLL", start, 2**64 - 1 - start, 1, 0, 256, 0) + bytes(56 * 256))
        fcntl.ioctl(fd, FIEMAP, buf)
        mapped = struct.unpack_from("=L", buf, 20)[0]
        if not mapped:
            return out
        for i in range(mapped):
            logical, physical, length, _, _, flags = struct.unpack_from("=QQQQQL", buf, 32 + 56 * i)
            out.append((logical, physical, length, flags))
        if out[-1][3] & 1:  # last
            return out
        start = out[-1][0] + out[-1][2]


def drop(path):
    fd = os.open(path, os.O_RDONLY)
    os.fsync(fd)
    os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
    os.close(fd)


def count_all(path, needle):
    found, carry = 0, b""
    with open(path, "rb", buffering=0) as f:
        while block := f.read(8 << 20):
            block = carry + block
            found += block.count(needle)
            carry = block[len(block) - len(needle) + 1:]
    return found


def count_data(path, needle):
    """Holes read as zeros: a needle without a zero byte lies wholly inside one data region."""
    assert 0 not in needle
    found = read = 0
    fd = os.open(path, os.O_RDONLY)
    size, at = os.fstat(fd).st_size, 0
    while at < size:
        try:
            start = os.lseek(fd, at, os.SEEK_DATA)
        except OSError as e:
            if e.errno != errno.ENXIO:  # ENXIO: only a hole is left
                raise
            break
        at = os.lseek(fd, start, os.SEEK_HOLE)
        carry, pos = b"", start
        while pos < at:
            block = os.pread(fd, min(8 << 20, at - pos), pos)
            assert block, "file shortened while reading"
            pos += len(block)
            read += len(block)
            block = carry + block
            found += block.count(needle)
            carry = block[len(block) - len(needle) + 1:]
    os.close(fd)
    return found, read


def timed(path, fn, *a):
    ts = []
    for _ in range(5):
        drop(path)
        t = time.perf_counter()
        r = fn(path, *a)
        ts.append(time.perf_counter() - t)
    return sorted(ts)[2] * 1000, r


def holes(d):
    path, needle = f"{d}/sparse", b"needle"
    line = b"x" * 58 + needle
    with open(path, "wb") as f:
        f.truncate(512 << 20)
        for i in range(32):  # 32 MiB of data, spread out
            f.seek(i * (16 << 20) + 12288)
            f.write(line * ((1 << 20) // len(line)))
    full, want = timed(path, count_all, needle)
    fast, (got, read) = timed(path, count_data, needle)
    assert got == want, (got, want)
    print(f"holes: 512 MiB, same count ({got}). Reading all {full:.0f} ms; data regions only "
          f"{fast:.0f} ms, {read >> 20} MiB read")


def same_extents(a, b):
    """True only when the two maps prove the two files hold the same bytes."""
    def seen(f):
        s = os.fstat(f.fileno())
        return s.st_dev, s.st_size, s.st_mtime_ns, s.st_ctime_ns

    with open(a, "rb") as x, open(b, "rb") as y:
        before = seen(x), seen(y)
        if before[0][:2] != before[1][:2]:  # same file system (or subvolume) and size
            return False
        p, q = extents(x.fileno()), extents(y.fileno())
        if (seen(x), seen(y)) != before:
            return False
    return bool(p) and len(p) == len(q) and all(
        i[:3] == j[:3] and i[3] & 0x2000 and not (i[3] | j[3]) & OPAQUE for i, j in zip(p, q))


def shared(d):
    a, b = f"{d}/a", f"{d}/b"
    with open(a, "wb") as f:
        f.write(os.urandom(64 << 20))
    try:
        with open(a, "rb") as x, open(b, "wb") as y:
            fcntl.ioctl(y.fileno(), FICLONE, x.fileno())
    except OSError as e:
        print(f"shared blocks: no clone here ({errno.errorcode[e.errno]})")
        return
    os.sync()
    t = time.perf_counter()
    proven = same_extents(a, b)
    ms = (time.perf_counter() - t) * 1000
    drop(a), drop(b)
    t = time.perf_counter()
    equal = open(a, "rb").read() == open(b, "rb").read()
    read_ms = (time.perf_counter() - t) * 1000
    assert equal
    print(f"shared blocks: a clone of 64 MiB proven identical from its map: {proven}, {ms:.1f} ms "
          f"(comparing the bytes: {read_ms:.0f} ms)")
    with open(b, "r+b") as y:
        y.write(b"!")
    os.sync()
    assert not same_extents(a, b), "a changed clone still looks identical"


def compressed_trap(d):
    """Two different 4 KiB pieces of one compressed extent: does the map tell them apart?"""
    whole = f"{d}/c"
    with open(whole, "wb") as f:
        f.write(b"A" * 65536 + b"B" * 65536)
    os.sync()
    try:
        for name, offset in (("c1", 0), ("c2", 65536)):
            with open(whole, "rb") as x, open(f"{d}/{name}", "wb") as y:
                fcntl.ioctl(y.fileno(), FICLONERANGE, struct.pack("=qQQQ", x.fileno(), offset, 4096, 0))
    except OSError:
        return
    os.sync()
    with open(f"{d}/c1", "rb") as x, open(f"{d}/c2", "rb") as y:
        p, q, differ = extents(x.fileno()), extents(y.fileno()), x.read() != y.read()
    print(f"trap, compressed extent: contents differ {differ}, addresses given equal "
          f"{[e[1] for e in p] == [e[1] for e in q]}, flagged encoded {bool(p[0][3] & 8)}; "
          f"taken as identical: {same_extents(f'{d}/c1', f'{d}/c2')}")


def in_place_trap(d):
    path = f"{d}/w"
    with open(path, "wb") as f:
        f.write(os.urandom(1 << 20))
    os.sync()
    with open(path, "r+b") as f:
        before = [e[:3] for e in extents(f.fileno())]
        f.write(b"changed!")
        f.flush()
        os.fsync(f.fileno())
        after = [e[:3] for e in extents(f.fileno())]
    print(f"trap, over time: after a rewrite the map is {'THE SAME' if before == after else 'different'}"
          " (a map kept from earlier says nothing about the bytes now)")


def rights(d):
    with open(f"{d}/a", "rb") as f:
        for name, request, size in (("stored checksums (TREE_SEARCH)", TREE_SEARCH, 4096),
                                    ("compressed bytes as they are (ENCODED_READ)", ENCODED_READ, 128)):
            try:
                fcntl.ioctl(f.fileno(), request, array.array("B", bytes(size)), True)
                answer = "allowed"
            except OSError as e:
                answer = errno.errorcode[e.errno]
            print(f"{name}: {answer}")


if __name__ == "__main__":
    work = tempfile.mkdtemp(prefix="known-", dir=sys.argv[1] if len(sys.argv) > 1 else ".")
    try:
        print(f"uid {os.getuid()}")
        holes(work)
        shared(work)
        compressed_trap(work)
        in_place_trap(work)
        rights(work)
    finally:
        shutil.rmtree(work, ignore_errors=True)
