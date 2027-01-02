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
from zclang.typesys import PhaseTraits  # noqa: E402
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
        gone = {"T": PhaseTraits(structural=("T",), touched=("T",)), "U": PhaseTraits(touched=("U",), written=("U",))}
        self.assertFalse(wave_may_share_cores(["T", "U"], gone, {("T", "Default"): ("V",), ("U", "Default"): ("V",)}))

    def test_rhythm_mistakes_are_refused(self):
        body = "table T [cap 1] { a: i64 }\nphase P every %s writes(T.a) { for r in T { r.a = 1 } }\n"
        for clause, call, says in (
            ("0", "run_phases_at(0, P)", "1 <= N"),
            ("4 after 4", "run_phases_at(0, P)", "0 <= K < N"),
            ("4", "run_phases(P)", "run_phases_at"),
            ("4", "run_phases_at(true, P)", "whole number"),
            ("4", "run_phases_at(0)", "at least one"),
        ):
            with self.assertRaises(ZcError) as cm:
                check_program(parse_source(body % clause + f"fn main() -> i64 {{\n    {call}\n    0\n}}", filename="r.zc"))
            self.assertIn(says, str(cm.exception), clause + " " + call)

    def test_worst_and_average_instant(self):
        a = cp.Step("A", 10, every=4)
        b = cp.Step("B", 30, ((0, "data"),), every=4, after=2)
        self.assertEqual(cp.rhythm([a, b]), (4, 2, 30, 40))  # never due together
        self.assertEqual(cp.rhythm([a, cp.Step("B", 30, ((0, "data"),), every=2)]), (4, 0, 40, 70))
        self.assertIsNone(cp.rhythm([cp.Step("A", 10)]))

    @unittest.skipUnless(shutil.which("cc") or shutil.which("gcc"), "needs a C compiler")
    def test_phases_run_on_their_instants(self):
        src = """
const ECON: i32 = 15
table T [cap 4] { eco: i64, forge: i64, fast: i64, late: i64 }
phase Fast writes(T.fast) { for r in T { r.fast = r.fast + 1 } }
phase Economy every ECON writes(T.eco) { for r in T { r.eco = r.eco + 1 } }
phase Forge every 45 writes(T.forge) { for r in T { r.forge = r.forge + 1 } }
phase Late every 15 after 7 writes(T.late) { for r in T { r.late = r.late + 1 } }
fn main() -> i32 {
    _h := T.spawn(0, 0, 0, 0)
    for t in 1i32..91i32 { run_phases_at(t, Fast, Economy, Forge, Late) }
    for t in (0i32 - 15i32)..0i32 { run_phases_at(t, Economy, Late) }
    code: i64 := 0
    for r in T { code = r.fast + r.eco * 1000 + r.forge * 100000 + r.late * 10000000 }
    if code == 70207090 { 0i32 } else { 1i32 }
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "r.zc").write_text(src, encoding="utf-8")
            for i, min_ns in enumerate(("0u", "1000000000000u")):
                exe = Path(tmp) / f"r{i}.exe"
                subprocess.run([sys.executable, "-B", "-m", "zclang", str(Path(tmp) / "r.zc"),
                                f"--cflag=-DZC_PHASE_PAR_MIN_NS={min_ns}", "-o", str(exe)], cwd=ROOT, check=True)
                self.assertEqual(subprocess.run([str(exe)]).returncode, 0)

    def test_skipping_an_optional_phase_cannot_change_the_result(self):
        head = """
table T [cap 4] { a: i64, b: i64 }
table U [cap 4] { a: i64 }
fn grow() { _h := U.spawn(1) }
"""
        for phases, says in (
            ("phase O optional writes(T.a) { for r in T { r.a = 1 } }\nphase R writes(T.b) reads(T.a) { for r in T { r.b = r.a } }", "`T.a`"),
            ("phase O optional writes(T.a) { for r in T { r.a = 1 } }\nphase R writes(T.a) { for r in T { r.a = 2 } }", "`T.a`"),
            ("phase O optional writes(U.a) { grow() }\nphase R writes(T.b) { for r in T { r.b = U.count() } }", "rows of `U`"),
            ("phase O optional { raw { } }", "`raw`"),
        ):
            with self.assertRaises(ZcError) as cm:
                check_program(parse_source(head + phases + "\nfn main() -> i64 { 0 }", filename="o.zc"))
            self.assertIn(says, str(cm.exception), phases)
        # Reading what the others compute is what an optional phase is for.
        check_program(parse_source(head + "phase R writes(T.a) { for r in T { r.a = 1 } }\n"
                                   "phase O optional reads(T.a) writes(T.b) { for r in T { r.b = r.a } }\n"
                                   "fn main() -> i64 { 0 }", filename="o.zc"))

    @unittest.skipUnless(shutil.which("cc") or shutil.which("gcc"), "needs a C compiler")
    def test_optional_phases_are_skipped_without_budget(self):
        src = """
table T [cap 4] { a: i64, spark: i64, dust: i64 }
phase Move writes(T.a) { for r in T { r.a = r.a + 1 } }
phase Sparks optional writes(T.spark) { for r in T { r.spark = r.spark + 1 } }
phase Dust optional every 2 reads(T.a) writes(T.dust) { for r in T { r.dust = r.dust + r.a } }
fn main() -> i32 {
    _h := T.spawn(0, 0, 0)
    for t in 1i32..11i32 { run_phases_within(0, Move, Sparks) }
    for t in 1i32..11i32 { run_phases_within(1000000000, Move, Sparks) }
    for t in 1i32..11i32 { run_phases_at_within(t, 1000000000, Move, Dust) }
    for t in 1i32..11i32 { run_phases_at_within(t, 0i64 - 5, Move, Dust) }
    for t in 1i32..6i32 { run_phases(Move, Sparks) }
    code: i64 := 0
    for r in T { code = r.a * 1000000 + r.spark * 1000 + r.dust }
    if code == 45015130 { 0i32 } else { 1i32 }
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "o.zc").write_text(src, encoding="utf-8")
            for i, min_ns in enumerate(("0u", "1000000000000u")):
                exe = Path(tmp) / f"o{i}.exe"
                subprocess.run([sys.executable, "-B", "-m", "zclang", str(Path(tmp) / "o.zc"),
                                f"--cflag=-DZC_PHASE_PAR_MIN_NS={min_ns}", "-o", str(exe)], cwd=ROOT, check=True)
                self.assertEqual(subprocess.run([str(exe)]).returncode, 0)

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
