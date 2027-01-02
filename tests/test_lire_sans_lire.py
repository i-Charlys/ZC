#!/usr/bin/env python3
"""experiments/lire-sans-lire/*.zc: each self-testing program builds and exits 0 with the Python compiler (zclang),
and parses with the self-hosted zc1. A mutated program (a wrong expectation) must make the same test exit non-zero,
so a program that cannot fail is caught."""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from zclang.driver import ensure_selfhost_zc1_binary

ZC = [sys.executable, "-B", "-m", "zclang"]
EXP = ROOT / "experiments" / "lire-sans-lire"
# program: (text to replace, replacement): the mutant must make the test fail
PROGRAMS = {
    "bitslice.zc": ("if got.n != want {", "if got.n != want + 1 {"),
    "text3_test.zc": ("if t.invalid != 13 {", "if t.invalid != 12 {"),
    "probable_test.zc": ("if cov_sure < 380 {", "if cov_sure < 401 {"),
}
# These two are written for POSIX: on Windows they are only parsed by zc1.
POSIX_ONLY = {
    "text3_test.zc": "its arrays need more than the 1 MiB stack of a Windows program",
    "probable_test.zc": "it writes its files under /tmp",
}


def run(src: Path, tmp: Path) -> int:
    exe = tmp / (src.stem + ".bin")
    # the tests import their siblings (text3, probable): build from the experiments folder
    subprocess.run(ZC + [str(src), "-o", str(exe)], cwd=ROOT, check=True, capture_output=True)
    return subprocess.run([str(exe)], cwd=ROOT, capture_output=True, text=True).returncode


def main() -> int:
    failed = []
    zc1 = ensure_selfhost_zc1_binary()
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for name, (old, new) in PROGRAMS.items():
            src = EXP / name
            skip = POSIX_ONLY.get(name) if sys.platform == "win32" else None
            if skip:
                print(f"SKIP running {name}: {skip}")
            else:
                rc = run(src, tmp)
                if rc != 0:
                    failed.append((name, "exit", rc))
            res = subprocess.run([str(zc1), "--check", str(src), "--stdlib-dir", str(ROOT / "stdlib")],
                                 capture_output=True, text=True)
            if res.returncode != 0:
                failed.append((name, "zc1", res.stderr[-200:] or res.stdout[-200:]))
            if skip:
                continue
            text = src.read_text()
            assert old in text, (name, "mutation site not found")
            mut = EXP / ("_mut_" + name)          # next to its siblings so that its imports resolve
            try:
                mut.write_text(text.replace(old, new, 1))
                mrc = run(mut, tmp)
            finally:
                mut.unlink(missing_ok=True)
            if mrc == 0:
                failed.append((name, "mutant survived", mrc))
    for f in failed:
        print("FAIL", f)
    print("OK" if not failed else f"{len(failed)} FAILED")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
