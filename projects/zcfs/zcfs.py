#!/usr/bin/env python3
"""zcfs RULES.zc STORE MOUNTPOINT: a directory where a file is a ZC rule (no root needed).

MOUNTPOINT/in/NAME is an ordinary file, kept in STORE/in.
MOUNTPOINT/RULE/NAME is what RULE makes of it, computed when read.
MOUNTPOINT/find/TEXT/NAME is what `grep -abF TEXT` prints for it ("%2F" for "/").

The signature of a rule says what it does:
  fn keep(line: const u8[]) -> bool              keep the lines it accepts
  fn key(line: const u8[]) -> const u8[]         count lines by key, 10 largest
  fn change(input: const u8[], out: u8[]) -> i64 rewrite whole lines
  fn byte(c: u8) -> u8                           change each byte: same size,
                                                 so only what is read is computed
Nothing is prepared while a file is written: a question does its work when asked.
ZCFS_AHEAD=1 prepares answers in the background instead.

Every rule is `#[caps()]` and `#[deterministic]`: the compiler then checks that
its answer depends on its arguments only, so it may be reused.
"""

import hashlib
import os
import re
import shutil
import signal
import socket
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))

from zclang.parser import parse_source  # noqa: E402

KINDS = {
    ("const u8[]", "bool"): "FILTER",
    ("const u8[]", "const u8[]"): "COUNT",
    ("const u8[]", "u8[]", "i64"): "MAP",
    ("u8", "u8"): "BYTE",
}


def signature(source: str, name: str):
    m = re.search(r"\bfn\s+%s\s*\(([^)]*)\)\s*->\s*([^\n{]+)" % name, source)
    if not m:
        return None
    params = [p.split(":", 1)[1].strip() for p in m.group(1).split(",") if ":" in p]
    return tuple(params + [m.group(2).strip()])


def find_rules(path: Path):
    source = path.read_text()
    rules = []
    for item in parse_source(source, str(path)).items:
        if type(item).__name__ != "FnDef" or not getattr(item, "is_pub", False):
            continue
        kind = KINDS.get(signature(source, item.name))
        if item.name in ("in", "find", "json", "fingerprint", "col", "grp"):
            sys.exit(f"zcfs: `{item.name}` names a directory of its own")
        if kind is None:
            sys.exit(f"zcfs: `{item.name}` has no rule signature (see `zcfs.py --help`)")
        attrs = {a.name: a for a in item.attrs}
        if "deterministic" not in attrs or "caps" not in attrs or attrs["caps"].args:
            sys.exit(f"zcfs: rule `{item.name}` must be `#[caps()]` and `#[deterministic]`")
        rules.append((item.name, kind))
    if not rules:
        sys.exit("zcfs: no `pub fn` rule in " + str(path))
    return rules


def dispatch(rules):
    """The functions engine.zc calls: rule number to rule. `fingerprint` is the
    last one, built into the engine."""
    names = [n for n, _ in rules] + ["fingerprint"]
    kinds = [k for _, k in rules] + ["PRINT"]

    def chain(kind, body, other):
        arms = [f"    if i == {i}u64 {{ {body(n)} }}\n" for i, (n, k) in enumerate(rules) if k == kind]
        return "".join(arms) + f"    {other}\n"

    out = [f"fn rule_count() -> u64 {{ {len(names)}u64 }}\n"]
    out.append("fn rule_kind(i: u64) -> u32 {\n"
               + "".join(f"    if i == {i}u64 => return KIND_{k}\n" for i, k in enumerate(kinds))
               + "    0u32\n}\n")
    out.append("fn rule_name(i: u64, out: u8[]) -> u64 {\n"
               + "".join(f'    if i == {i}u64 {{\n        s := "{n}"\n        for k in 0u64..u64(s.len) '
                         f"{{ out[k] = s[k] }}\n        return u64(s.len)\n    }}\n" for i, n in enumerate(names))
               + "    0u64\n}\n")
    out.append("fn rule_filter(i: u64, line: const u8[]) -> bool {\n"
               + chain("FILTER", lambda n: f"return {n}(line)", "assert(len(line) < 0, \"no such filter\")\n    false")
               + "}\n")
    out.append("fn rule_map(i: u64, input: const u8[], out: u8[]) -> i64 {\n"
               + chain("MAP", lambda n: f"return {n}(input, out)", "assert(len(input) + len(out) < 0, \"no such map\")\n    0")
               + "}\n")
    out.append("fn rule_byte(i: u64, buf: u8[]) {\n"
               + chain("BYTE", lambda n: f"for k in 0u64..u64(buf.len) {{ buf[k] = {n}(buf[k]) }}\n        return",
                       "assert(len(buf) < 0, \"no such byte rule\")")
               + "}\n")
    # shortcut: a key is cut at the room given (4 KiB); no rule here makes longer ones.
    out.append("fn rule_key(i: u64, line: const u8[], out: u8[]) -> u64 {\n"
               + chain("COUNT", lambda n: f"key := {n}(line)\n        n := min(u64(key.len), u64(out.len))\n"
                       "        for k in 0u64..n { out[k] = key[k] }\n        return n",
                       "assert(len(line) + len(out) < 0, \"no such count\")\n    0u64")
               + "}\n")
    return "\n".join(out)


def build(rules_zc: Path, build_dir: Path):
    """One program: the engine, the rules and the dispatch between them."""
    rules = find_rules(rules_zc)
    if len(rules) > 8:
        sys.exit("zcfs: at most 8 rules")
    build_dir.mkdir(parents=True, exist_ok=True)
    (build_dir / "rules.zc").write_text(rules_zc.read_text())
    main_zc = build_dir / "main.zc"
    main_zc.write_text('import "rules.zc"\n' + (HERE / "engine.zc").read_text() + "\n" + dispatch(rules))
    daemon = build_dir / "zcfsd"
    subprocess.run(
        [str(ROOT / "bin" / "zc"), str(main_zc), "-o", str(daemon), "--opt", "O3", "--march", "native"],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    return daemon


def mount(mountpoint: Path) -> int:
    """Have the setuid helper `fusermount3` mount, and hand back the /dev/fuse
    descriptor it sends over a socket: no root needed."""
    ours, theirs = socket.socketpair()
    helper = subprocess.Popen(
        ["fusermount3", "-o", "fsname=zcfs,subtype=zcfs,default_permissions,nosuid,nodev", "--", str(mountpoint)],
        env={**os.environ, "_FUSE_COMMFD": str(theirs.fileno())},
        pass_fds=(theirs.fileno(),),
    )
    theirs.close()
    _, fds, _, _ = socket.recv_fds(ours, 1, 1)
    ours.close()
    if helper.wait() != 0 or not fds:
        sys.exit("zcfs: fusermount3 could not mount " + str(mountpoint))
    return fds[0]


def unmount(mountpoint: Path):
    subprocess.run(["fusermount3", "-u", "-z", "--", str(mountpoint)], stderr=subprocess.DEVNULL)


def serve(command: list, mountpoint: Path) -> int:
    """Run the daemon on a fresh mount; never leave a dead mount behind."""
    fd = mount(mountpoint)
    daemon = subprocess.Popen(command[:3] + [str(fd)] + command[3:], pass_fds=(fd,))
    os.close(fd)  # only the daemon holds it: if it dies, callers get an error

    def stop(signum, _frame):
        unmount(mountpoint)
        daemon.terminate()

    signal.signal(signal.SIGINT, stop)
    signal.signal(signal.SIGTERM, stop)
    status = daemon.wait()
    if status != 0:
        unmount(mountpoint)
    return 1 if status else 0


def main(argv):
    if len(argv) != 4:
        sys.exit(__doc__)
    rules_zc, store, mountpoint = (Path(a).resolve() for a in argv[1:])
    daemon = build(rules_zc, store / "build")
    # The rules, the compiler and its flags are all in the program: its hash
    # names the cache, so a changed rule never answers with an old result.
    identity = hashlib.sha256(daemon.read_bytes()).hexdigest()[:32]
    # Answers are renamed into place but not forced to the disk one by one. A mount
    # cut by a crash of the machine therefore leaves a cache that is not trusted.
    # (A killed daemon loses nothing: the system still holds what it wrote.)
    boot = Path("/proc/sys/kernel/random/boot_id").read_text()
    open_mark = store / "open"
    if open_mark.exists() and open_mark.read_text() != boot:
        shutil.rmtree(store / "cache", ignore_errors=True)
    for d in (store / "in", store / "cache" / identity, mountpoint):
        d.mkdir(parents=True, exist_ok=True)
    os.chmod(store / "cache", 0o700)
    with open_mark.open("w") as f:
        f.write(boot)
        f.flush()
        os.fsync(f.fileno())
    # ZCFS_AHEAD=1: prepare answers while files are written, instead of when asked.
    ahead = "1" if os.environ.get("ZCFS_AHEAD") == "1" else "0"
    command = [str(daemon), str(store), identity, os.environ.get("ZCFS_CACHE_MB", "4096"), ahead]
    status = serve(command, mountpoint)
    if status == 0:
        os.sync()
        open_mark.unlink()
    sys.exit(status)


if __name__ == "__main__":
    main(sys.argv)
