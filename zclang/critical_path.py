"""Critical path of a `run_phases(...)` call (`--critical-path`).

The classic PERT / CPM table over the phase graph the compiler already builds: earliest
and latest start and finish of each phase, its slack, and the chain that sets the length
of a tick. Nothing is entered by hand: edges come from the columns each phase reads and
writes, durations from a `--phase-times` run.

Two kinds of edges:
  data   the later phase reads a column the earlier one writes: a value flows.
  order  the two only conflict (write after read, write after write): no value flows,
         so a second copy of the column could remove the wait.

With a limited number of cores, finding the shortest schedule is NP-hard in general. The
report uses list scheduling, longest remaining chain first. Any list schedule that never
leaves a core idle while work is ready ends by `work/p + (1 - 1/p) * span` (Graham).

Pure stdlib, integers only (nanoseconds).
"""

from __future__ import annotations

import json
import math
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

from zclang.phase_scheduler import PhaseSchedulePlan, _effective_reads_writes
from zclang.typesys import PHASE_WAVE_MIN_GAIN_NS, TypeCheckResult


@dataclass(frozen=True)
class Step:
    name: str
    dur: int
    preds: Tuple[Tuple[int, str], ...] = ()  # (index of an earlier step, "data" | "order")
    every: int = 1  # rhythm: due when instant % every == after
    after: int = 0
    optional: bool = False  # may be skipped by `run_phases_within`


@dataclass(frozen=True)
class Timing:
    es: int
    ef: int
    ls: int
    lf: int

    @property
    def slack(self) -> int:
        return self.ls - self.es


@dataclass(frozen=True)
class CriticalPathReport:
    steps: Tuple[Step, ...]
    timings: Tuple[Timing, ...]
    chain: Tuple[int, ...]  # one longest chain, in order
    work: int  # all durations added
    span: int  # length of the longest chain
    data_span: int  # same, keeping only data edges
    cores: int
    waves_time: int  # what `run_phases` does today
    list_time: int  # list scheduling, longest remaining chain first
    measured: bool


def _spans(steps: Sequence[Step], durs: Sequence[int], data_only: bool = False) -> List[int]:
    """Earliest finish of each step. Steps are in topological order."""
    ef: List[int] = []
    for i, st in enumerate(steps):
        es = max((ef[p] for p, kind in st.preds if not data_only or kind == "data"), default=0)
        ef.append(es + durs[i])
    return ef


def _succs(steps: Sequence[Step]) -> List[List[int]]:
    out: List[List[int]] = [[] for _ in steps]
    for i, st in enumerate(steps):
        for p, _ in st.preds:
            out[p].append(i)
    return out


def _tails(steps: Sequence[Step]) -> List[int]:
    """Length of the longest chain that starts at each step, itself included."""
    succ = _succs(steps)
    tail = [0] * len(steps)
    for i in range(len(steps) - 1, -1, -1):
        tail[i] = steps[i].dur + max((tail[s] for s in succ[i]), default=0)
    return tail


def list_schedule(
    steps: Sequence[Step], cores: int, subset: Optional[Sequence[int]] = None
) -> Tuple[int, Dict[int, Tuple[int, int]]]:
    """Schedule on `cores`, longest remaining chain first. Returns (end, step -> (core, start)).

    With `subset`, only those steps run and they must be independent of each other."""
    todo = list(range(len(steps))) if subset is None else list(subset)
    chosen = set(todo)
    tail = _tails(steps)
    left = {i: sum(1 for p, _ in steps[i].preds if p in chosen) for i in todo}
    succ = _succs(steps)
    ready = [i for i in todo if left[i] == 0]
    running: List[Tuple[int, int, int]] = []  # (finish, core, step)
    free = list(range(cores))
    placed: Dict[int, Tuple[int, int]] = {}
    now = 0
    while ready or running:
        ready.sort(key=lambda i: (-tail[i], i))
        free.sort()
        while ready and free:
            i = ready.pop(0)
            core = free.pop(0)
            placed[i] = (core, now)
            running.append((now + steps[i].dur, core, i))
        running.sort()
        now = running[0][0]
        while running and running[0][0] == now:
            _, core, i = running.pop(0)
            free.append(core)
            for s in succ[i]:
                if s in chosen:
                    left[s] -= 1
                    if left[s] == 0:
                        ready.append(s)
    return now, placed


def analyze(
    steps: Sequence[Step],
    cores: int = 4,
    measured: bool = True,
    may_share: Optional[Callable[[Sequence[int]], bool]] = None,
) -> CriticalPathReport:
    steps = tuple(steps)
    cores = max(1, cores)
    durs = [s.dur for s in steps]
    ef = _spans(steps, durs)
    span = max(ef, default=0)
    succ = _succs(steps)
    lf = [span] * len(steps)
    for i in range(len(steps) - 1, -1, -1):
        lf[i] = min((lf[s] - durs[s] for s in succ[i]), default=span)
    timings = tuple(Timing(ef[i] - durs[i], ef[i], lf[i] - durs[i], lf[i]) for i in range(len(steps)))

    chain: List[int] = []
    if steps:
        cur = next(i for i in range(len(steps)) if ef[i] == span)
        while True:
            chain.append(cur)
            prev = [p for p, _ in steps[cur].preds if ef[p] == timings[cur].es]
            if not prev:
                break
            cur = prev[0]
        chain.reverse()

    # Waves are by depth in the graph, as `phase_scheduler` builds them.
    depth: List[int] = []
    for st in steps:
        depth.append(max((depth[p] + 1 for p, _ in st.preds), default=0))
    waves_time = 0
    for w in range(max(depth, default=-1) + 1):
        wave = [i for i, d in enumerate(depth) if d == w]
        # As the compiled program does it: several cores only for a wave that is safe to
        # share and, once timings exist, where that can save enough to pay for waking them.
        total = sum(durs[i] for i in wave)
        pays = not measured or total - max(durs[i] for i in wave) >= PHASE_WAVE_MIN_GAIN_NS
        shared = len(wave) > 1 and pays and (may_share is None or may_share(wave))
        waves_time += list_schedule(steps, cores, wave)[0] if shared else total

    return CriticalPathReport(
        steps=steps,
        timings=timings,
        chain=tuple(chain),
        work=sum(durs),
        span=span,
        data_span=max(_spans(steps, durs, data_only=True), default=0),
        cores=cores,
        waves_time=waves_time,
        list_time=list_schedule(steps, cores)[0],
        measured=measured,
    )


def gain_if_instant(rep: CriticalPathReport, i: int) -> int:
    """How much shorter the longest chain gets if step `i` took no time at all."""
    durs = [0 if j == i else s.dur for j, s in enumerate(rep.steps)]
    return rep.span - max(_spans(rep.steps, durs), default=0)


def rhythm(steps: Sequence[Step], limit: int = 100_000) -> Optional[Tuple[int, int, int, int]]:
    """Longest chain instant by instant, when some phases have `every`.

    Returns (instants before the pattern repeats, worst instant, its chain, all chains added),
    or None when nothing has a rhythm or the pattern is longer than `limit`."""
    period = 1
    for st in steps:
        period = period * st.every // math.gcd(period, st.every)
        if period > limit:
            return None
    if period == 1:
        return None
    seen: Dict[Tuple[bool, ...], int] = {}
    worst, worst_at, total = -1, 0, 0
    for t in range(period):
        due = tuple(t % st.every == st.after for st in steps)
        if due not in seen:
            seen[due] = max(_spans(steps, [st.dur if d else 0 for st, d in zip(steps, due)]), default=0)
        total += seen[due]
        if seen[due] > worst:
            worst, worst_at = seen[due], t
    return period, worst_at, worst, total


def steps_of_schedule(
    plan: PhaseSchedulePlan, tc: TypeCheckResult, durations: Optional[Dict[str, int]] = None
) -> List[Step]:
    """One step per phase call of `plan`. Without measured durations every phase counts 1."""
    names = list(plan.phase_order)
    reads, writes, used = [], [], []
    for name in names:
        r, w = _effective_reads_writes(tc.phases[name], tc)
        reads.append(r)
        writes.append(w)
        used.append(frozenset(tc.phase_used_reads.get(name, ())))
    steps: List[Step] = []
    seen: Dict[str, int] = {}
    for j, name in enumerate(names):
        preds: List[Tuple[int, str]] = []
        for i in range(j):
            if not (writes[i] & reads[j] or reads[i] & writes[j] or writes[i] & writes[j]):
                if not (names[i] == name and writes[i]):
                    continue
            preds.append((i, "data" if writes[i] & used[j] else "order"))
        seen[name] = seen.get(name, 0) + 1
        label = name if seen[name] == 1 else f"{name}#{seen[name]}"
        dur = 1 if durations is None else durations.get(name, 0)
        info = tc.phases[name]
        steps.append(Step(label, dur, tuple(preds), info.every, info.after, info.optional))
    return steps


def load_durations(text: str) -> Dict[str, int]:
    """Read `--phase-times` output (`{"phases": {name: {"calls", "ns"}}}`) or `{name: ns}`."""
    data: Any = json.loads(text)
    if isinstance(data, dict) and isinstance(data.get("phases"), dict):
        data = data["phases"]
    if not isinstance(data, dict):
        raise ValueError("expected a JSON object of phase durations")
    out: Dict[str, int] = {}
    for name, val in data.items():
        if isinstance(val, dict):
            out[name] = int(val["ns"]) // max(1, int(val["calls"]))
        else:
            out[name] = int(val)
    return out


def _fmt(ns: int, measured: bool) -> str:
    if not measured:
        return str(ns)
    if ns >= 10_000_000:
        return f"{ns // 1_000_000} ms"
    if ns >= 1_000_000:
        return f"{ns // 1_000_000}.{ns // 100_000 % 10} ms"
    if ns >= 10_000:
        return f"{ns // 1000} us"
    if ns >= 1000:
        return f"{ns // 1000}.{ns // 100 % 10} us"
    return f"{ns} ns"


def format_report(rep: CriticalPathReport) -> str:
    m = rep.measured
    unit = "" if m else " (no --phase-times given: every phase counts 1)"
    lines = [f"=== Critical path{unit} ==="]
    width = max((len(s.name) for s in rep.steps), default=5)
    head = f"{'phase':<{width}}  {'duration':>9}  {'early start':>11}  {'early end':>9}  {'late start':>10}  {'late end':>9}  {'slack':>9}"
    lines.append(head)
    for i, (st, t) in enumerate(zip(rep.steps, rep.timings)):
        mark = " *" if t.slack == 0 else ""
        lines.append(
            f"{st.name:<{width}}  {_fmt(st.dur, m):>9}  {_fmt(t.es, m):>11}  {_fmt(t.ef, m):>9}  "
            f"{_fmt(t.ls, m):>10}  {_fmt(t.lf, m):>9}  {_fmt(t.slack, m):>9}{mark}"
        )
    lines.append("(* = no slack: delaying this phase delays the tick)")
    lines.append("")
    lines.append("longest chain: " + " -> ".join(rep.steps[i].name for i in rep.chain))
    for a, b in zip(rep.chain, rep.chain[1:]):
        kind = next(k for p, k in rep.steps[b].preds if p == a)
        if kind == "order":
            lines.append(
                f"  {rep.steps[a].name} -> {rep.steps[b].name} is order only: no value flows, a copy of the column could cut it"
            )
    gains = sorted(((gain_if_instant(rep, i), i) for i in rep.chain), key=lambda g: (-g[0], g[1]))
    for gain, i in gains[:3]:
        if gain > 0:
            lines.append(f"  if {rep.steps[i].name} took no time, the chain would be {_fmt(gain, m)} shorter")
    lines.append("")
    lines.append(f"work (one core):                 {_fmt(rep.work, m)}")
    lines.append(f"longest chain (any core count):  {_fmt(rep.span, m)}")
    lines.append(f"chain with data edges only:      {_fmt(rep.data_span, m)}")
    lines.append(f"{rep.cores} cores, run_phases, wave by wave:  {_fmt(rep.waves_time, m)}")
    lines.append(f"{rep.cores} cores, longest chain first:   {_fmt(rep.list_time, m)}")
    bound = rep.work // rep.cores + rep.span - rep.span // rep.cores
    lines.append(f"{rep.cores} cores, Graham upper bound:    {_fmt(bound, m)}")
    lines.append("These times leave out the cost of handing a phase to another core.")
    if any(st.optional for st in rep.steps):
        left = max(_spans(rep.steps, [0 if st.optional else st.dur for st in rep.steps]), default=0)
        lines.append("")
        lines.append("optional: " + ", ".join(st.name for st in rep.steps if st.optional))
        lines.append(f"with every optional phase skipped, the chain is {_fmt(left, m)}")
    timed = [st for st in rep.steps if st.every > 1]
    if timed:
        lines.append("")
        lines.append(
            "rhythms: "
            + ", ".join(f"{s.name} every {s.every}" + (f" after {s.after}" if s.after else "") for s in timed)
        )
        lines.append("(everything above is an instant where every phase is due)")
        r = rhythm(rep.steps)
        if r is None:
            lines.append("the pattern is too long to walk instant by instant")
        else:
            period, at, worst, total = r
            mean = _fmt(total // period, m) if m else f"{total / period:.2f}"
            lines.append(f"over the {period} instants of the pattern: average chain {mean}")
            lines.append(f"worst instant: {at} (mod {period}), chain {_fmt(worst, m)}")
    return "\n".join(lines)


def _esc(text: str) -> str:
    return text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def render_svg(rep: CriticalPathReport, title: str = "Critical path") -> str:
    """One bar per phase at its earliest start, its slack as a dashed tail."""
    label_w, plot_w, row_h, top = 190, 760, 30, 64
    total = max(rep.span, 1)
    height = top + row_h * len(rep.steps) + 74

    def x(v: int) -> int:
        return label_w + v * plot_w // total

    out = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{label_w + plot_w + 90}" height="{height}" '
        'font-family="system-ui, sans-serif" font-size="13">',
        f'<rect width="100%" height="100%" fill="#ffffff"/>',
        f'<text x="12" y="24" font-size="17" font-weight="bold" fill="#111111">{_esc(title)}</text>',
        f'<text x="12" y="44" fill="#555555">longest chain {_fmt(rep.span, rep.measured)}, '
        f"all work {_fmt(rep.work, rep.measured)}</text>",
    ]
    for i, (st, t) in enumerate(zip(rep.steps, rep.timings)):
        y = top + i * row_h
        crit = t.slack == 0
        color = "#d64545" if crit else "#5b8def"
        out.append(f'<text x="12" y="{y + 18}" fill="#111111">{_esc(st.name)}</text>')
        w = max(2, x(t.ef) - x(t.es))
        out.append(f'<rect x="{x(t.es)}" y="{y + 5}" width="{w}" height="18" rx="3" fill="{color}"/>')
        if t.slack:
            out.append(
                f'<line x1="{x(t.ef)}" y1="{y + 14}" x2="{x(t.lf)}" y2="{y + 14}" '
                'stroke="#5b8def" stroke-width="2" stroke-dasharray="4 3"/>'
            )
        note = _fmt(st.dur, rep.measured)
        end = x(t.lf) + 6
        if end > label_w + plot_w - 10:
            out.append(f'<text x="{x(t.es) - 6}" y="{y + 18}" text-anchor="end" fill="#555555">{note}</text>')
        else:
            out.append(f'<text x="{max(end, x(t.es) + w + 6)}" y="{y + 18}" fill="#555555">{note}</text>')
    base = top + row_h * len(rep.steps) + 8
    out.append(f'<line x1="{label_w}" y1="{base}" x2="{label_w + plot_w}" y2="{base}" stroke="#999999"/>')
    for k in range(5):
        v = total * k // 4
        out.append(f'<text x="{x(v)}" y="{base + 18}" text-anchor="middle" fill="#555555">{_fmt(v, rep.measured)}</text>')
    out.append(f'<rect x="12" y="{base + 34}" width="14" height="14" rx="3" fill="#d64545"/>')
    out.append(f'<text x="32" y="{base + 46}" fill="#111111">no slack (critical)</text>')
    out.append(f'<rect x="190" y="{base + 34}" width="14" height="14" rx="3" fill="#5b8def"/>')
    out.append(f'<text x="210" y="{base + 46}" fill="#111111">has slack (dashed line: how late it may end)</text>')
    out.append("</svg>")
    return "\n".join(out) + "\n"
