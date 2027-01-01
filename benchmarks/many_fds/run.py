"""CPU per event and latency of #[task] rows that each wait on their own pipe.

    python3 run.py                      # this checkout
    python3 run.py /path/to/other/zc    # compare with another checkout of the compiler
"""

import os
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOTS = [HERE.parent.parent] + [Path(p).resolve() for p in sys.argv[1:]]
REPS = 5

with tempfile.TemporaryDirectory() as td:
    bins = []
    for i, root in enumerate(ROOTS):
        out = f"{td}/m{i}"
        # Build with that checkout's compiler, from a fresh interpreter.
        code = (
            "import sys; from zclang.driver import compile_source; from pathlib import Path; "
            "rc, *_ = compile_source(Path(sys.argv[1]).read_text(), filename=sys.argv[1], out_bin=sys.argv[2], "
            "opt='O2'); sys.exit(rc)"
        )
        subprocess.run([sys.executable, "-c", code, str(HERE / "many_fds.zc"), out], cwd=root, check=True)
        bins.append(out)
    print("rows every_us tree cpu_ns/event p50_us p99_us")
    for rows in (64, 1024, 4000, 9000):
        for every in (20000, 5000):
            for rep_tree, (root, exe) in enumerate(zip(ROOTS, bins)):
                got = []
                for _ in range(REPS):
                    env = dict(os.environ, ROWS=str(rows), EVERY_NS=str(every), EVENTS="20000")
                    r = subprocess.run([exe], env=env, capture_output=True, text=True, timeout=120)
                    if r.returncode != 0:
                        got = None
                        break
                    got.append([float(x) for x in r.stdout.split()[1:]])
                name = "this" if rep_tree == 0 else "other"
                if got is None:
                    print(rows, every / 1000, name, "refused", (r.stderr.strip().splitlines() or [""])[-1])
                else:
                    print(rows, every / 1000, name, *(round(statistics.median(c), 1) for c in zip(*got)))
