#!/usr/bin/env python3
"""The ordered set and map of std/ordered against Rust's BTreeSet and BTreeMap,
and a C treap for the set.

usage: ZC=path/to/zc python3 mesure.py [runs [ensemble|table ...]]
Prints the median time of each phase in ms and the peak memory of the process.
"""
import os
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ZC = os.environ.get("ZC", str(HERE.parent.parent / "bin" / "zc"))
SIZES = [(1000, 3_000_000), (1_000_000, 3_000_000), (10_000_000, 30_000_000)]


def build(work: Path, program: str, keys: int, ops: int) -> dict[str, Path]:
    """Compiles `program` in each language it exists in, at this size."""
    sources = {}
    for ext in ("zc", "rs", "c"):
        path = HERE / f"{program}.{ext}"
        if not path.exists():
            continue
        text = path.read_text()
        text, one = re.subn(r"(KEYS(?:: \w+ :?=)?) 1000000", rf"\1 {keys}", text)
        text, two = re.subn(r"(OPS(?:: \w+ :?=)?) 3000000", rf"\1 {ops}", text)
        assert one == 1 and two == 1, path
        sources[ext] = work / path.name
        sources[ext].write_text(text)
    out = {}
    for cc in ("gcc", "clang"):
        if "c" in sources:
            out[f"c_{cc}"] = work / f"c_{cc}"
            subprocess.run([cc, "-O3", "-march=native", sources["c"], "-o", out[f"c_{cc}"]],
                           check=True, capture_output=True)
    out["rust"] = work / "rust"
    subprocess.run(["rustc", "--edition", "2021", "-C", "opt-level=3", "-C", "target-cpu=native",
                    "-C", "codegen-units=1", sources["rs"], "-o", out["rust"]], check=True)
    for cc in ("gcc", "clang"):
        out[f"zc_{cc}"] = work / f"zc_{cc}"
        # clang refuses `-march=native` as an error on some virtual processors.
        march = "native" if cc == "gcc" else "x86-64-v4"
        subprocess.run([ZC, sources["zc"], "--march", march, "--cc", cc, "-o", out[f"zc_{cc}"]],
                       check=True, capture_output=True)
    return out


def once(binary: Path) -> tuple[dict[str, int], float]:
    child = subprocess.Popen([binary], stdout=subprocess.PIPE, text=True)
    text = child.stdout.read()
    _, status, usage = os.wait4(child.pid, 0)
    child.returncode = os.waitstatus_to_exitcode(status)
    assert child.returncode == 0, binary
    values = {k: int(v) for k, v in (line.split(": ") for line in text.splitlines())}
    return values, usage.ru_maxrss / 1024


def main() -> None:
    runs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    programs = sys.argv[2:] or ["ensemble", "table"]
    for program, keys, ops in [(p, *size) for p in programs for size in SIZES]:
        with tempfile.TemporaryDirectory() as tmp:
            binaries = build(Path(tmp), program, keys, ops)
            seen: dict[str, list] = {n: [] for n in binaries}
            for _ in range(runs):
                for name, binary in binaries.items():
                    seen[name].append(once(binary))
        print(f"\n{program}: {keys} keys, {ops} operations", flush=True)
        print("phase " + " ".join(seen))
        first = seen["rust"][0][0]
        for phase in (k[:-3] for k in first if k.endswith("_ms")):
            answers = {v[phase] for all_runs in seen.values() for v, _ in all_runs}
            assert len(answers) == 1, (phase, answers)
            print(phase, " ".join(str(int(statistics.median(v[phase + "_ms"] for v, _ in all_runs)))
                                  for all_runs in seen.values()))
        print("memory_MB", " ".join(f"{statistics.median(m for _, m in all_runs):.0f}"
                                    for all_runs in seen.values()))


if __name__ == "__main__":
    main()
