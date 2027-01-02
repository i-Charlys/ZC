#!/usr/bin/env python3
"""check.py: mount zcfs on a generated log, change the log in every way a
program can, and compare each view, byte for byte, with a full pass."""
import collections, os, random, subprocess, sys, tempfile, time

here = os.path.dirname(os.path.abspath(__file__))
work = tempfile.mkdtemp(prefix="zcfs-check-")
store, mnt, sample = f"{work}/store", f"{work}/mnt", f"{work}/sample.log"
os.mkdir(mnt)
subprocess.run(["cc", "-O3", "-o", f"{work}/gen", f"{here}/gen.c"], check=True)
with open(sample, "wb") as f:
    subprocess.run([f"{work}/gen", "60000000", "1"], stdout=f, stderr=subprocess.DEVNULL, check=True)
daemon = subprocess.Popen([sys.executable, f"{here}/zcfs.py", f"{here}/rules.zc", store, mnt])
for _ in range(200):
    if os.path.ismount(mnt) or daemon.poll() is not None:
        break
    time.sleep(0.1)
assert os.path.ismount(mnt), "zcfs did not mount"

def expected(data):
    lines = data.split(b"\n")
    ends_nl = data.endswith(b"\n")
    if ends_nl: lines.pop()
    err, counts = [], collections.Counter()
    for i, l in enumerate(lines):
        w = l.split(b" ")
        nl = b"\n" if (ends_nl or i + 1 < len(lines)) else b""
        if len(w) > 4 and w[4][:1] == b"5": err.append(l + nl)
        parts = l.split(b" ", 4)
        if len(parts) == 5 and len(parts[4]) >= 3: counts[parts[4][:3]] += 1
    top = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))[:10]
    count = b"".join(b"%d %s\n" % (c, k) for k, c in top)
    return b"".join(err), data.upper(), count, data.translate(None, b"0123456789")

def check(name, data, what):
    for rule, want in zip(("errors", "upper", "by_status", "no_digits"), expected(data)):
        p = f"{mnt}/{rule}/{name}"
        size = os.stat(p).st_size
        got = open(p, "rb").read()
        assert got == want and size == len(want), (what, rule, len(got), len(want), size)
        if want:
            off = random.randrange(len(want))
            with open(p, "rb") as f:
                f.seek(off)
                assert f.read(70000) == want[off:off + 70000], (what, rule, "pread", off)

# find/TEXT/NAME against `grep -abF TEXT`, on the file kept beside the mount.
words = random.Random(5)
def find(name, data, what, extra=()):
    with open(f"{work}/plain", "wb") as f: f.write(data)
    at = words.randrange(max(len(data), 1))
    piece = data[at:at + words.randrange(1, 40)].split(b"\n")[0].split(b"\0")[0]
    for text in [piece, b"GET /", b"zzqqxxjj", words.choice([b"5", b" 5", b" 503 ", b"behind", b"10.0.", b"/new"]), *extra]:
        if not text or text in (b".", b".."): continue
        escaped = text.replace(b"%", b"%25").replace(b"/", b"%2F")
        if len(escaped) > 255: continue
        want = subprocess.run([b"grep", b"-abF", b"-e", text, os.fsencode(f"{work}/plain")], capture_output=True,
                              env={**os.environ, "LC_ALL": "C"}).stdout
        p = os.fsencode(f"{mnt}/find/") + escaped + b"/" + os.fsencode(name)
        size = os.stat(p).st_size
        got = open(p, "rb").read()
        assert got == want and size == len(want), (what, "find", text, len(got), len(want), size)

rng = random.Random(3)
data = bytearray(open(sample, "rb").read())
path = f"{mnt}/in/check.log"
open(path, "wb").write(data)
check("check.log", bytes(data), "fresh")
find("check.log", bytes(data), "fresh")
for step in range(120):
    kind = rng.choice(["overwrite", "insert", "delete", "append", "truncate", "newline", "behind", "rename"])
    at = rng.randrange(max(len(data), 1))
    if kind == "overwrite":
        piece = b"X" * rng.randrange(1, 5000)
        data[at:at + len(piece)] = piece
        with open(path, "r+b") as f: f.seek(at); f.write(piece)
    elif kind == "newline":
        data[at:at + 1] = b"\n"
        with open(path, "r+b") as f: f.seek(at); f.write(b"\n")
    elif kind in ("insert", "delete"):
        n = rng.randrange(1, 200000)
        if kind == "insert": data[at:at] = data[rng.randrange(len(data)):][:n]
        else: del data[at:at + n]
        open(path, "wb").write(data)
    elif kind == "append":
        piece = bytes(data[at:at + rng.randrange(1, 100000)])
        data += piece
        with open(path, "ab") as f: f.write(piece)
    elif kind == "truncate":
        n = rng.randrange(len(data) * 3 // 4, len(data) + 1)
        del data[n:]
        os.truncate(path, n)
    elif kind == "behind":  # changed in the backing store, not through the mount
        with open(store + "/in/check.log", "r+b") as f: f.seek(at); f.write(b"503 behind\n")
        data[at:at + 11] = b"503 behind\n"
    else:
        tmp = f"{mnt}/in/check.tmp"
        data[at:at] = b"2026-01-01T00:00:00.000 10.0.0.1 GET /new 599 1\n"
        open(tmp, "wb").write(data)
        os.rename(tmp, path)
    check("check.log", bytes(data), f"step {step} {kind}")
    find("check.log", bytes(data), f"step {step} {kind}")
for name, d in (("empty.log", b""), ("one.log", b"a b c d 500 e"), ("long.log", b"x" * 700000 + b"\n a b c d 503\n"), ("bin.log", os.urandom(900000))):
    open(f"{mnt}/in/{name}", "wb").write(d)
    check(name, d, name)
    find(name, d, name, extra=(d[-5:].split(b"\n")[-1].split(b"\0")[0], b"x" * 200, d[450000:450012].split(b"\n")[0].split(b"\0")[0]))
# The fingerprint: against its definition, and the same for the same bytes
# whatever blocks they went through.
def fingerprint(name):
    text = open(f"{mnt}/fingerprint/{name}").read().split()
    assert len(text) == 2, text
    return int(text[0], 16), int(text[1])

r, p = int.from_bytes(open(f"{store}/secret", "rb").read(), "little"), (1 << 61) - 1
small = os.urandom(200000) + b"\n" + bytes(data[:300000]) + b"tail"
open(f"{mnt}/in/print.log", "wb").write(small)
want = 0
for c in small:
    want = (want * r + c + 1) % p
assert fingerprint("print.log") == (want, len(small))
open(f"{mnt}/in/copy.log", "wb").write(bytes(data))
assert fingerprint("check.log") == fingerprint("copy.log") == fingerprint("check.log")
with open(f"{mnt}/in/copy.log", "r+b") as f:
    f.seek(len(data) // 2)
    f.write(bytes([data[len(data) // 2] ^ 1]))
assert fingerprint("check.log") != fingerprint("copy.log")
print("all views and searches match a full pass: 120 changes")
subprocess.run(["fusermount3", "-u", mnt], check=True)
daemon.wait()
print(open(store + "/last-run.txt").read().strip())

# The same checks with answers prepared as files are written.
if "ZCFS_AHEAD" not in os.environ:
    subprocess.run([sys.executable, *sys.argv], env={**os.environ, "ZCFS_AHEAD": "1"}, check=True)
