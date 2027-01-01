"""Critical path of `run_phases` (`--critical-path`, `--phase-times`) and phase effects through calls."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from zclang import critical_path as cp  # noqa: E402
from zclang.driver import parse_source  # noqa: E402
from zclang.errors import ZcError  # noqa: E402
from zclang.phase_parallel import wave_may_share_cores  # noqa: E402
from zclang.typecheck import check_program  # noqa: E402

PROGRAM = """
table T [cap 8] {
    a: i64,
    b: i64,
    c: i64,
}

fn copy_a_to_b() {
    for r in T {
        r.b = r.a
    }
}

phase Fill writes(T.a) {
    for r in T {
        r.a = 7
    }
}

phase Copy reads(T.a) writes(T.b) {
    copy_a_to_b()
}

phase Reset writes(T.a) {
    for r in T {
        r.a = 0
    }
}

phase Count writes(T.c) {
    for r in T {
        r.c += 1
    }
}

fn main() -> i64 {
    _h := T.spawn(1, 0, 0)
    run_phases(Fill, Copy, Reset, Count)
    0
}
"""


class TestCriticalPath(unittest.TestCase):
    def test_slack_chain_and_bounds(self):
        # A(4) -> B(2) -> D(1), and C(3) -> D: C may start 3 late.
        steps = [
            cp.Step("A", 4),
            cp.Step("B", 2, ((0, "data"),)),
            cp.Step("C", 3),
            cp.Step("D", 1, ((1, "order"), (2, "data"))),
        ]
        rep = cp.analyze(steps, cores=2)
        self.assertEqual((rep.work, rep.span, rep.data_span), (10, 7, 6))
        self.assertEqual([t.slack for t in rep.timings], [0, 0, 3, 0])
        self.assertEqual((rep.timings[2].es, rep.timings[2].ls, rep.timings[2].lf), (0, 3, 6))
        self.assertEqual(rep.chain, (0, 1, 3))
        self.assertEqual(rep.list_time, 7)
        # A few nanoseconds are not worth waking a core: the program stays on one.
        self.assertEqual(rep.waves_time, 10)
        self.assertEqual(cp.analyze(steps, cores=2, measured=False).waves_time, 4 + 2 + 1)
        big = [cp.Step(s.name, s.dur * 100_000, s.preds) for s in steps]
        self.assertEqual(cp.analyze(big, cores=4).waves_time, 700_000)
        self.assertEqual(cp.analyze(big, cores=4, may_share=lambda wave: False).waves_time, 1_000_000)
        self.assertEqual(cp.gain_if_instant(rep, 0), 3)  # then C -> D, 4 long
        self.assertEqual(cp.analyze(steps, cores=1).list_time, 10)

    def test_data_edges_and_order_edges(self):
        tc = check_program(parse_source(PROGRAM, filename="p.zc"))
        plan_names = ("Fill", "Copy", "Reset", "Count")
        from zclang.phase_scheduler import build_phase_schedule

        plan = build_phase_schedule(0, plan_names, tc)
        steps = cp.steps_of_schedule(plan, tc, {"Fill": 5, "Copy": 3, "Reset": 2, "Count": 1})
        self.assertEqual(steps[1].preds, ((0, "data"),))  # through the helper
        self.assertEqual(steps[2].preds, ((0, "order"), (1, "order")))
        self.assertEqual(steps[3].preds, ())

    def test_phase_answers_for_what_it_calls(self):
        src = PROGRAM.replace("phase Copy reads(T.a) writes(T.b) {", "phase Copy reads() {")
        with self.assertRaises(ZcError) as ctx:
            check_program(parse_source(src, filename="p.zc"))
        msgs = [d.message for d in ctx.exception.diagnostics]
        self.assertIn("phase `Copy` reads undeclared column `T.a` through `copy_a_to_b`", msgs)
        self.assertIn("phase `Copy` writes undeclared column `T.b` through `copy_a_to_b`", msgs)

    def test_waves_that_must_stay_on_one_core(self):
        src = """
extern "C" { fn beep() -> i32 }
table T [cap 8] { a: i64, b: i64 }
table U [cap 8] { a: i64 }
fn grow() { _h := U.spawn(1) }
phase Grow writes(U.a) { grow() }
phase Look writes(T.a) { for r in T { r.a = U.count() } }
phase Quiet writes(T.b) { for r in T { r.b = 1 } }
phase Noise1 reads() { _x := beep() }
phase Noise2 reads() { _y := beep() }
fn main() -> i64 { 0 }
"""
        tc = check_program(parse_source(src, filename="w.zc"))
        self.assertTrue(wave_may_share_cores(["Grow", "Quiet"], tc.phase_traits, {}))
        self.assertTrue(wave_may_share_cores(["Noise1", "Quiet"], tc.phase_traits, {}))
        self.assertFalse(wave_may_share_cores(["Grow", "Look"], tc.phase_traits, {}))  # rows and count
        self.assertFalse(wave_may_share_cores(["Noise1", "Noise2"], tc.phase_traits, {}))  # two C calls
        view = {("T", "Default"): ("V",)}
        self.assertTrue(wave_may_share_cores(["Grow", "Quiet"], tc.phase_traits, view))
        self.assertFalse(wave_may_share_cores(["Look", "Quiet"], tc.phase_traits, view))  # one view, two writers

    @unittest.skipUnless(shutil.which("cc") or shutil.which("gcc"), "needs a C compiler")
    def test_same_result_on_one_core_or_several(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "p.zc"
            src.write_text(PROGRAM.replace("    0\n}", "    s: i64 := 0\n    for r in T { s = s + r.a * 100 + r.b * 10 + r.c }\n    s\n}"),
                           encoding="utf-8")
            codes = []
            for i, min_ns in enumerate(("0u", "1000000000000u")):
                exe = Path(tmp) / f"p{i}.exe"
                subprocess.run([sys.executable, "-B", "-m", "zclang", str(src), f"--cflag=-DZC_PHASE_PAR_MIN_NS={min_ns}",
                                "-o", str(exe)], cwd=ROOT, check=True)
                codes.append(subprocess.run([str(exe)]).returncode)
            self.assertEqual(codes, [71, 71])

    @unittest.skipUnless(shutil.which("cc") or shutil.which("gcc"), "needs a C compiler")
    def test_phase_times_then_critical_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, exe, times, svg = (Path(tmp) / n for n in ("p.zc", "p.exe", "t.json", "p.svg"))
            src.write_text(PROGRAM, encoding="utf-8")
            zc = [sys.executable, "-B", "-m", "zclang", str(src)]
            subprocess.run([*zc, "--phase-times", "-o", str(exe)], cwd=ROOT, check=True)
            subprocess.run([str(exe)], check=True, env={**os.environ, "ZC_PHASE_TIMES": str(times)})
            data = json.loads(times.read_text(encoding="utf-8"))["phases"]
            self.assertEqual(sorted(data), ["Copy", "Count", "Fill", "Reset"])
            self.assertEqual(data["Fill"]["calls"], 1)
            out = subprocess.run(
                [*zc, "--critical-path", "--durations", str(times), "--critical-svg", str(svg)],
                cwd=ROOT, check=True, capture_output=True, text=True,
            ).stdout
            self.assertIn("longest chain:", out)
            self.assertTrue(svg.read_text(encoding="utf-8").startswith("<svg"))


if __name__ == "__main__":
    unittest.main()
