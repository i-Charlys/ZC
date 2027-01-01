#!/usr/bin/env python3
"""zcfs RULES.zc STORE MOUNTPOINT: a directory where a file is a ZC rule.

MOUNTPOINT/in/NAME is an ordinary file, kept in STORE/in.
MOUNTPOINT/RULE/NAME is what RULE makes of it, computed when read.

The signature of a rule says what it does:
  fn keep(line: const u8[]) -> bool              keep the lines it accepts
  fn key(line: const u8[]) -> const u8[]         count lines by key, 10 largest
  fn change(input: const u8[], out: u8[]) -> i64 rewrite whole lines
  fn byte(c: u8) -> u8                           change each byte: same size,
                                                 so only what is read is computed
Every rule is `#[caps()]` and `#[deterministic]`: the compiler then checks that
its answer depends on its arguments only, so it may be reused.
"""

import hashlib
import os
import re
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
        if item.name in ("in", "fingerprint"):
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


def build(rules_zc: Path, build_dir: Path):
    """Compile the rules to a library with one C entry point per rule."""
    rules = find_rules(rules_zc)
    build_dir.mkdir(parents=True, exist_ok=True)
    c_file = build_dir / "rules.c"
    subprocess.run(
        [str(ROOT / "bin" / "zc"), str(rules_zc), "--emit-lib", "--emit-c", str(c_file)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    code = c_file.read_text()
    glue = ['\n#include "zcfs_rule.h"\n']
    for name, kind in rules:
        proto = re.search(r"static inline (\w+) zc_fn_%s\(([^)]*)\);" % name, code)
        if not proto:
            sys.exit(f"zcfs: cannot find `{name}` in the compiled rules")
        types = [p.strip().split()[0] for p in proto.group(2).split(",")]
        arg = f"({types[0]}){{ .data = in, .len = (uint32_t)n }}"
        if kind == "BYTE":
            body = f"(void)cap; for (int64_t i = 0; i < n; i++) out[i] = zc_fn_{name}(in[i]); return n;"
        elif kind == "FILTER":
            body = f"(void)out; (void)cap; return zc_fn_{name}({arg}) ? 1 : 0;"
        elif kind == "COUNT":
            body = (f"{proto.group(1)} key = zc_fn_{name}({arg}); (void)cap;\n"
                    "    if (key.len) *(const uint8_t **)out = key.data;\n"
                    "    return (int64_t)key.len;")
        else:
            body = f"return zc_fn_{name}({arg}, ({types[1]}){{ .data = out, .len = (uint32_t)cap }});"
        glue.append(f"static int64_t zcfs_{name}(const uint8_t *in, int64_t n, uint8_t *out, int64_t cap) {{\n"
                    f"    {body}\n}}\n")
    glue.append("const ZcfsRule zcfs_rules[] = {\n")
    glue += [f'    {{"{name}", ZCFS_{kind}, zcfs_{name}}},\n' for name, kind in rules]
    glue.append("    {0, 0, 0},\n};\n")
    c_file.write_text(code + "".join(glue))
    library = build_dir / "rules.so"
    subprocess.run(
        ["cc", "-O3", "-march=native", "-fPIC", "-shared", "-w", "-I", str(HERE),
         "-I", str(ROOT / "csrc"), "-o", str(library), str(c_file)],
        check=True,
    )
    daemon = build_dir / "zcfsd"
    flags = subprocess.run(["pkg-config", "--cflags", "--libs", "fuse3"],
                           check=True, capture_output=True, text=True).stdout.split()
    subprocess.run(
        ["cc", "-O3", "-march=native", "-Wall", "-Wextra", "-Wno-format-truncation", "-o", str(daemon), str(HERE / "zcfs.c"),
         *flags, "-lcrypto", "-ldl", "-pthread"],
        check=True,
    )
    return daemon, library


def main(argv):
    if len(argv) != 4:
        sys.exit(__doc__)
    rules_zc, store, mountpoint = (Path(a).resolve() for a in argv[1:])
    daemon, library = build(rules_zc, store / "build")
    # The rules, the compiler and its flags are all in the library: its hash
    # names the cache, so a changed rule never answers with an old result.
    identity = hashlib.sha256(library.read_bytes()).hexdigest()[:32]
    for d in (store / "in", store / "cache" / identity):
        d.mkdir(parents=True, exist_ok=True)
    os.chmod(store / "cache", 0o700)
    os.execv(daemon, [str(daemon), str(library), str(store), identity, str(mountpoint)])


if __name__ == "__main__":
    main(sys.argv)
