#!/usr/bin/env python3
"""check_json.py: mount zcfs, write random JSON, change it, and compare every
json/QUESTION answer with a full pass made here from the records themselves."""
import json, os, random, shutil, subprocess, sys, tempfile, time

here = os.path.dirname(os.path.abspath(__file__))
work = tempfile.mkdtemp(prefix="zcfs-json-")
store, mnt = f"{work}/store", f"{work}/mnt"
os.mkdir(mnt)
daemon = subprocess.Popen([sys.executable, f"{here}/zcfs.py", f"{here}/rules.zc", store, mnt])
for _ in range(200):
    if os.path.ismount(mnt) or daemon.poll() is not None:
        break
    time.sleep(0.1)
assert os.path.ismount(mnt), "zcfs did not mount"

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
STEPS = int(sys.argv[2]) if len(sys.argv) > 2 else 40
FIELDS = ["id", "v", "name", "age", "t\u00e9", 'q"x', "a/b", "p%", "deep"]
WORDS = ["abc", "", "x{y", "}]", '"', "\\", "v\":7", "\u00e9t\u00e9", "\U0001F600", "a/b", "50%", "l1\nl2", "\t", "7"]

def scalar():
    kind = rng.randrange(8)
    if kind == 0: return str(rng.choice([0, -1, 7, 255, 256, 65536, -(10 ** 12), 10 ** 17]))
    if kind == 1: return str(rng.randrange(-1000, 100000))
    if kind == 2: return rng.choice(["true", "false", "null", "1.5", "-2e3", "1.0"])
    text = rng.choice(WORDS) * rng.choice([1, 1, 1, 3]) if kind < 6 else "n%d" % rng.randrange(40)
    return json.dumps(text, ensure_ascii=rng.random() < 0.5)

def value(depth=0):
    if depth < 2 and rng.random() < 0.08:
        inner = ",".join(value(depth + 1) for _ in range(rng.randrange(3)))
        return "[" + inner + "]"
    if depth < 2 and rng.random() < 0.08:
        return "{" + ",".join(f'{json.dumps(rng.choice(FIELDS))}:{value(depth + 1)}' for _ in range(rng.randrange(3))) + "}"
    return scalar()

def member():
    return [rng.choice(FIELDS), value()]

def record(i):
    fields = [["id", str(i)], ["v", str(rng.randrange(100))]] if rng.random() < 0.9 else []
    fields += [member() for _ in range(rng.randrange(4))]
    return fields

def render(fields, pretty):
    items = [json.dumps(k, ensure_ascii=False) + (": " if pretty else ":") + v for k, v in fields]
    if pretty:
        return "{\n    " + ",\n    ".join(items) + "\n  }" if items else "{}"
    return "{" + ",".join(items) + "}"

def document(records, shape):
    """The file's bytes and, for each record, (offset, its bytes)."""
    pretty = shape == "pretty"
    out, where, at = [], [], 0
    def add(s):
        nonlocal at
        b = s.encode()
        out.append(b)
        at += len(b)
        return b
    if shape != "lines": add("[\n")
    for n, r in enumerate(records):
        if shape != "lines": add("  ")
        start = at
        where.append((start, add(render(r, pretty))))
        if shape != "lines" and n + 1 < len(records): add(",")
        add("\n")
    if shape != "lines": add("]\n")
    return b"".join(out), where

def meaning(token):
    if token[0] == '"': return "text", json.loads(token)
    body = token[1:] if token[0] == "-" else token
    if body.isdigit() and len(body) <= 18: return "int", int(token)
    return "raw", token

def expected(records, where, question):
    kind, rest = question.split(":", 1)
    if kind == "sum":
        field, want = rest, None
    else:
        field, want = rest.split("=", 1)
        want = meaning(want)
    total, found, rows = 0, 0, []
    for fields, (at, text) in zip(records, where):
        last = dict((k, v) for k, v in fields).get(field)
        if last is None: continue
        got = meaning(last)
        if kind == "sum":
            if got[0] == "int": total, found = total + got[1], found + 1
        elif got == want:
            found += 1
            rows.append(b"%d:%s\n" % (at, text))
    if kind == "sum": return b"%d %d\n" % (total, found)
    if kind == "count": return b"%d\n" % found
    return b"".join(rows)

def questions(records):
    out = ["sum:v", "sum:id", "count:v=7", "sum:nothing", "count:name=\"abc\""]
    for _ in range(6):
        fields = rng.choice(records) if records else []
        if not fields: continue
        k, v = rng.choice(fields)
        if "=" in k: continue
        out += [f"count:{k}={v}", f"sum:{k}"]
        if meaning(v)[0] != "int" or k == "id": out.append(f"rows:{k}={v}")
    if records: out.append(f"rows:id={rng.randrange(len(records))}")
    return out

asked = 0
def check(name, records, where, what):
    global asked
    for q in questions(records):
        escaped = q.replace("%", "%25").replace("/", "%2F")
        if len(escaped.encode()) > 255 or "\n" in escaped: continue
        want = expected(records, where, q)
        p = f"{mnt}/json/{escaped}/{name}"
        size = os.stat(p).st_size
        got = open(p, "rb").read()
        assert got == want and size == len(want), (what, name, q, got[:300], want[:300], len(got), len(want))
        asked += 1

try:
    for shape in ("lines", "pretty", "array"):
        name, path = f"{shape}.json", f"{mnt}/in/{shape}.json"
        records = [record(i) for i in range(rng.randrange(4000, 12000))]
        data, where = document(records, shape)
        open(path, "wb").write(data)
        check(name, records, where, "fresh")
        for step in range(STEPS):
            kind = rng.choice(["change", "insert", "delete", "append", "inplace", "big", "rename", "behind"])
            at = rng.randrange(max(len(records), 1))
            if kind == "change":
                records[at] = record(at)
            elif kind == "insert":
                records[at:at] = [record(len(records) + k) for k in range(rng.randrange(1, 2000))]
            elif kind == "delete":
                del records[at:at + rng.randrange(1, 2000)]
            elif kind == "append":
                records += [record(len(records) + k) for k in range(rng.randrange(1, 500))]
            elif kind == "big":  # one record longer than any block
                records.insert(at, [["id", "-5"], ["name", json.dumps("{[\"" * rng.randrange(1000, 120000))],
                                    ["deep", "[" + ",\n".join(["{}"] * rng.randrange(1, 40000)) + "]" if shape != "lines" else "[]"],
                                    ["v", "7"]])
            new, where_new = document(records, shape)
            if kind in ("inplace", "behind"):  # same length: one digit of one "v"
                for _ in range(100):
                    at = rng.randrange(max(len(records), 1))
                    f = [f for f in records[at] if f[0] == "v" and f[1].isdigit()] if records else []
                    if f:
                        f[-1][1] = "".join(rng.choice("123456789") for _ in f[-1][1])
                        break
                new, where_new = document(records, shape)
                assert len(new) == len(data)
                target = path if kind == "inplace" else f"{store}/in/{name}"
                with open(target, "r+b") as f:
                    for i in range(0, len(new), 4096):
                        if new[i:i + 4096] != data[i:i + 4096]:
                            f.seek(i); f.write(new[i:i + 4096])
            elif kind == "rename":
                open(path + ".tmp", "wb").write(new)
                os.rename(path + ".tmp", path)
            elif kind == "append" and new.startswith(data):
                with open(path, "ab") as f: f.write(new[len(data):])
            else:
                open(path, "wb").write(new)
            data, where = new, where_new
            check(name, records, where, f"step {step} {kind}")
        print(shape, len(data), "bytes", len(records), "records")
    for name, data in (("empty.json", b""), ("blank.json", b"\n\n"), ("none.json", b"[]\n")):
        open(f"{mnt}/in/{name}", "wb").write(data)
        check(name, [], [], name)
    # Text that is not records is refused, never answered.
    for name, data in (("cut.json", b'{"v":1}\n{"v":'), ("log.json", b'{"v":1}\nhello\n'),
                       ("numbers.json", b"[1,2]\n"), ("text.json", b"hello\n")):
        open(f"{mnt}/in/{name}", "wb").write(data)
        try:
            got = open(f"{mnt}/json/sum:v/{name}", "rb").read()
        except OSError:
            continue
        raise AssertionError((name, got))
    # Files the columns cannot hold are answered from their bytes, not refused:
    # the same indented lines over and over (no block ends between two records) on
    # more than 32 MiB, and more fields in a block than columns are made for.
    d = "[\n      " + ",\n      ".join("1" * 6) + "\n    ]"
    same = [[["id", str(i)], ["v", "3"], ["name", '"abc"'], ["d", d]] for i in range(420000)]
    many = [[[f"f{rng.randrange(200)}", str(i)], ["id", str(i)], ["v", str(i % 97)]] for i in range(20000)]
    for name, records, shape in (("same.json", same, "pretty"), ("many.json", many, "lines")):
        data, where = document(records, shape)
        open(f"{mnt}/in/{name}", "wb").write(data)
        check(name, records, where, name)
        print(name, len(data), "bytes", len(records), "records")
    print(f"all {asked} JSON answers match a full pass")
finally:
    subprocess.run(["fusermount3", "-u", "-z", mnt])
    daemon.wait()
    shutil.rmtree(work, ignore_errors=True)

# The same checks with answers prepared as files are written.
if "ZCFS_AHEAD" not in os.environ:
    subprocess.run([sys.executable, *sys.argv], env={**os.environ, "ZCFS_AHEAD": "1"}, check=True)
