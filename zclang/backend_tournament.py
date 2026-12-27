#!/usr/bin/env python3
"""Multi-Backend GCC / Clang / Zig CC C11 Tournament Builder for ZC.

Auto-discovers available system C11 compilers (`gcc`, `clang`, `zig cc`) while
strictly skipping `.elan` Lean toolchain stubs, compiles each C11 translation
unit into relocatable `.o` object files across all backends (or portable
multi-flag tuning variants when only a single compiler is installed locally),
verifies binary C-ABI compatibility (ELF / Mach-O / COFF), benchmarks each
unit with exact checksum parity, selects the fastest `.o` per hot unit using
exact integer/`Fraction` arithmetic (zero floats), and links ONE unified binary
achieving `min(GCC, Clang, Zig, tuning)` across units.

Pure Python 3 standard library only — ZERO floats in exact math/checks.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Mapping, Sequence


# ============================================================================
# 1. Exact Integer & Rational Arithmetic Helpers (Zero Float)
# ============================================================================


def exact_median(samples: Sequence[int]) -> Fraction:
    """Return exact median of non-empty integer samples as a `Fraction`."""
    if not samples:
        raise ValueError("exact_median requires at least one sample")
    ordered = sorted(samples)
    n = len(ordered)
    mid = n // 2
    if n % 2 == 1:
        return Fraction(ordered[mid], 1)
    return Fraction(ordered[mid - 1] + ordered[mid], 2)


def exact_mean(samples: Sequence[int]) -> Fraction:
    """Return exact arithmetic mean of non-empty integer samples."""
    if not samples:
        raise ValueError("exact_mean requires at least one sample")
    return Fraction(sum(samples), len(samples))


def exact_variance(values: Sequence[Fraction]) -> Fraction:
    """Return exact population variance of a sequence of `Fraction` values."""
    if not values:
        return Fraction(0, 1)
    mean = sum(values, Fraction(0, 1)) * Fraction(1, len(values))
    acc = Fraction(0, 1)
    for v in values:
        diff = v - mean
        acc += diff * diff
    return acc * Fraction(1, len(values))


def format_fraction_decimal(value: Fraction, decimals: int = 2) -> str:
    """Format an exact `Fraction` as a rounded decimal string using pure ints."""
    if decimals < 0:
        raise ValueError("decimals must be >= 0")
    sign = "-" if value < 0 else ""
    mag = -value if value < 0 else value
    scale = 10 ** decimals
    num = mag.numerator * scale
    den = mag.denominator
    # Exact round-half-up: floor((2*num + den) / (2*den))
    scaled = (2 * num + den) // (2 * den)
    if decimals == 0:
        return f"{sign}{scaled}"
    whole = scaled // scale
    frac = scaled % scale
    return f"{sign}{whole}.{frac:0{decimals}d}"


def format_ns_as_ms(ns: Fraction | int, decimals: int = 3) -> str:
    """Format nanoseconds as milliseconds string using exact `Fraction`."""
    frac = ns if isinstance(ns, Fraction) else Fraction(ns, 1)
    ms = frac * Fraction(1, 1_000_000)
    return f"{format_fraction_decimal(ms, decimals)} ms"


def format_ratio_x(num: Fraction | int, den: Fraction | int, decimals: int = 2) -> str:
    """Format exact ratio `num / den` as `<d.dd>x` without floating point."""
    f_num = num if isinstance(num, Fraction) else Fraction(num, 1)
    f_den = den if isinstance(den, Fraction) else Fraction(den, 1)
    if f_den <= 0:
        return "N/A"
    ratio = Fraction(
        f_num.numerator * f_den.denominator,
        f_num.denominator * f_den.numerator,
    )
    return f"{format_fraction_decimal(ratio, decimals)}x"


def format_pct(frac: Fraction, decimals: int = 2) -> str:
    """Format exact fraction as percentage string `<d.dd>%`."""
    return f"{format_fraction_decimal(frac * 100, decimals)}%"


def fraction_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact division `a / b` without using the `/` operator."""
    if b == 0:
        raise ZeroDivisionError("fraction_div by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


# ============================================================================
# 2. Backend Discovery (Strictly Skipping `.elan` Clang Stubs)
# ============================================================================


def is_elan_path(path_str: str) -> bool:
    """Return True iff `path_str` or its resolved target lives inside `.elan`."""
    raw_norm = path_str.replace("\\", "/").lower()
    if "/.elan/" in raw_norm or raw_norm.endswith("/.elan") or raw_norm.startswith(".elan/"):
        return True
    try:
        resolved = os.path.realpath(path_str).replace("\\", "/").lower()
    except OSError:
        resolved = raw_norm
    if "/.elan/" in resolved or resolved.endswith("/.elan"):
        return True
    return False


@dataclass(frozen=True)
class BackendInfo:
    """A verified, non-`.elan` C11 compiler backend."""

    name: str
    cmd: tuple[str, ...]
    executable: str
    version: str


@dataclass(frozen=True)
class DiscoveryResult:
    """Result of auto-discovering local C11 backends."""

    backends: tuple[BackendInfo, ...]
    skipped_elan: tuple[str, ...]


def _is_executable_file(path: Path) -> bool:
    if not path.is_file():
        return False
    if sys.platform == "win32":
        return True
    return os.access(str(path), os.X_OK)


def _candidate_exe_names(tool: str) -> tuple[str, ...]:
    if sys.platform == "win32":
        return (f"{tool}.exe", tool)
    return (tool,)


def _probe_backend_version(cmd: Sequence[str], timeout_s: int = 15) -> str | None:
    try:
        proc = subprocess.run(
            list(cmd) + ["--version"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    out = (proc.stdout or proc.stderr or "").strip()
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    return lines[0] if lines else "unknown"


def _probe_zig_cc_version(zig_exe: str, timeout_s: int = 15) -> str | None:
    ver = _probe_backend_version((zig_exe, "cc"), timeout_s=timeout_s)
    if ver is not None:
        return ver
    try:
        proc = subprocess.run(
            [zig_exe, "version"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    out = (proc.stdout or "").strip()
    return f"zig cc {out}" if out else "zig cc"


def discover_backends(
    search_dirs: Sequence[str] | None = None,
    *,
    verify_exec: bool = True,
    preferred_names: Sequence[str] = ("gcc", "clang", "zig"),
) -> DiscoveryResult:
    """Auto-discover available C11 backends (`gcc`, `clang`, `zig cc`).

    Strictly skips any executable located inside `.elan` (such as Lean 4's
    bundled clang wrapper/stub) and continues scanning remaining directories
    so a real system `clang` later in `PATH` is still discovered.
    """
    if search_dirs is None:
        raw_path = os.environ.get("PATH", "")
        dirs = [d for d in raw_path.split(os.pathsep) if d]
        if sys.platform != "win32":
            for fallback in ("/usr/bin", "/usr/local/bin"):
                if fallback not in dirs and os.path.isdir(fallback):
                    dirs.append(fallback)
    else:
        dirs = [d for d in search_dirs if d]

    found: list[BackendInfo] = []
    skipped_elan: list[str] = []
    seen_real_paths: set[str] = set()

    for tool in preferred_names:
        tool_lower = tool.lower()
        backend_name = "zig_cc" if tool_lower == "zig" else tool_lower
        for directory in dirs:
            matched_backend: BackendInfo | None = None
            for exe_name in _candidate_exe_names(tool):
                cand = Path(directory).joinpath(exe_name)
                cand_str = str(cand)
                if not _is_executable_file(cand):
                    continue
                if is_elan_path(cand_str):
                    if cand_str not in skipped_elan:
                        skipped_elan.append(cand_str)
                    continue
                real_key = os.path.realpath(cand_str)
                if real_key in seen_real_paths:
                    matched_backend = BackendInfo(
                        name=backend_name,
                        cmd=(),
                        executable=cand_str,
                        version="",
                    )
                    break
                if tool_lower == "zig":
                    cmd: tuple[str, ...] = (cand_str, "cc")
                    ver = _probe_zig_cc_version(cand_str) if verify_exec else "zig cc (unverified)"
                else:
                    cmd = (cand_str,)
                    ver = _probe_backend_version(cmd) if verify_exec else f"{tool_lower} (unverified)"
                if ver is None:
                    continue
                seen_real_paths.add(real_key)
                matched_backend = BackendInfo(
                    name=backend_name,
                    cmd=cmd,
                    executable=cand_str,
                    version=ver,
                )
                found.append(matched_backend)
                break
            if matched_backend is not None:
                break

    return DiscoveryResult(
        backends=tuple(found),
        skipped_elan=tuple(skipped_elan),
    )


# ============================================================================
# 3. Compiler Candidates & Portable C-ABI Flag Variants
# ============================================================================


@dataclass(frozen=True)
class CompilerCandidate:
    """A concrete (backend, C11 flag set) contestant in the tournament."""

    candidate_id: str
    backend: BackendInfo
    variant_name: str
    cflags: tuple[str, ...]


def _base_arch_flags(
    arch_flag: str | None,
    backend_name: str = "",
) -> tuple[str, ...]:
    if not arch_flag:
        return ()
    if (
        arch_flag == "-march=native"
        and platform.system() == "Darwin"
        and platform.machine().lower() in ("arm64", "aarch64")
        and backend_name in ("clang", "zig_cc")
    ):
        return ("-mcpu=native",)
    return (arch_flag,)


def build_candidates(
    backends: Sequence[BackendInfo],
    *,
    include_tuning_variants: bool | None = None,
    arch_flag: str | None = "-march=native",
) -> tuple[CompilerCandidate, ...]:
    """Build tournament compiler candidates.

    - Every backend always gets the identical baseline `-std=c11 -O3 -march=native`
      candidate (mapped to `-mcpu=native` on Apple Silicon Clang/Zig).
    - When only 1 compiler is installed locally (e.g. GCC only) or when
      `include_tuning_variants=True`, portable C-ABI-preserving multi-flag
      tuning variants are automatically added so a genuine `.o` tournament runs.
    """
    if not backends:
        raise RuntimeError("No C11 compiler backends available for tournament")

    use_variants = (
        (len(backends) == 1)
        if include_tuning_variants is None
        else include_tuning_variants
    )
    candidates: list[CompilerCandidate] = []

    for backend in backends:
        arch = _base_arch_flags(arch_flag, backend.name)
        candidates.append(
            CompilerCandidate(
                candidate_id=f"{backend.name}:O3-native",
                backend=backend,
                variant_name="O3-native",
                cflags=("-std=c11", "-O3") + arch,
            )
        )
        if use_variants:
            candidates.append(
                CompilerCandidate(
                    candidate_id=f"{backend.name}:O3-native-unroll",
                    backend=backend,
                    variant_name="O3-native-unroll",
                    cflags=("-std=c11", "-O3") + arch + ("-funroll-loops",),
                )
            )
            if backend.name == "gcc":
                vec_flag = "-ftree-vectorize"
            else:
                vec_flag = "-fvectorize"
            candidates.append(
                CompilerCandidate(
                    candidate_id=f"{backend.name}:O2-vec-native",
                    backend=backend,
                    variant_name="O2-vec-native",
                    cflags=("-std=c11", "-O2", vec_flag) + arch,
                )
            )

    return tuple(candidates)


# ============================================================================
# 4. Binary Object C-ABI Compatibility Verifier (ELF / Mach-O / COFF)
# ============================================================================


@dataclass(frozen=True)
class ObjectAbiInfo:
    """Static binary ABI signature extracted from a relocatable `.o` file."""

    path: str
    obj_format: str
    bits: int
    endian: str
    machine: int
    size_bytes: int


def inspect_object_abi(obj_path: Path) -> ObjectAbiInfo:
    """Inspect ELF, Mach-O, or COFF header of a compiled `.o` file."""
    data = obj_path.read_bytes()
    size_bytes = len(data)
    if size_bytes < 20:
        raise ValueError(f"Object file too small ({size_bytes} bytes): {obj_path}")

    # ELF (Linux / BSD / generic POSIX)
    if data[:4] == b"\x7fELF":
        ei_class = data[4]
        ei_data = data[5]
        bits = 64 if ei_class == 2 else (32 if ei_class == 1 else 0)
        endian = "le" if ei_data == 1 else ("be" if ei_data == 2 else "unknown")
        fmt = "<H" if endian == "le" else ">H"
        e_machine = struct.unpack_from(fmt, data, 18)[0]
        return ObjectAbiInfo(
            path=str(obj_path),
            obj_format="ELF",
            bits=bits,
            endian=endian,
            machine=e_machine,
            size_bytes=size_bytes,
        )

    # Mach-O (macOS ARM64 / x86_64)
    magic_be = struct.unpack_from(">I", data, 0)[0]
    if magic_be in (0xFEEDFACF, 0xFEEDFACE):
        bits = 64 if magic_be == 0xFEEDFACF else 32
        cputype = struct.unpack_from(">I", data, 4)[0]
        return ObjectAbiInfo(
            path=str(obj_path),
            obj_format="Mach-O",
            bits=bits,
            endian="be",
            machine=cputype,
            size_bytes=size_bytes,
        )
    magic_le = struct.unpack_from("<I", data, 0)[0]
    if magic_le in (0xFEEDFACF, 0xFEEDFACE):
        bits = 64 if magic_le == 0xFEEDFACF else 32
        cputype = struct.unpack_from("<I", data, 4)[0]
        return ObjectAbiInfo(
            path=str(obj_path),
            obj_format="Mach-O",
            bits=bits,
            endian="le",
            machine=cputype,
            size_bytes=size_bytes,
        )

    # COFF / PE object (Windows MSVC / MinGW / Clang-CL)
    coff_machine = struct.unpack_from("<H", data, 0)[0]
    if coff_machine in (0x8664, 0xAA64, 0x014C):
        bits = 32 if coff_machine == 0x014C else 64
        return ObjectAbiInfo(
            path=str(obj_path),
            obj_format="COFF",
            bits=bits,
            endian="le",
            machine=coff_machine,
            size_bytes=size_bytes,
        )

    raise ValueError(f"Unrecognized relocatable object format for {obj_path}: magic={data[:4]!r}")


def verify_object_abi_compatible(
    obj_paths: Sequence[Path],
) -> tuple[bool, str, tuple[ObjectAbiInfo, ...]]:
    """Verify all `.o` object files share the exact same C-ABI binary target."""
    if not obj_paths:
        return (False, "no object files provided", ())
    infos = tuple(inspect_object_abi(p) for p in obj_paths)
    ref = infos[0]
    ref_key = (ref.obj_format, ref.bits, ref.endian, ref.machine)
    for info in infos[1:]:
        key = (info.obj_format, info.bits, info.endian, info.machine)
        if key != ref_key:
            return (
                False,
                f"ABI mismatch: {ref.path} {ref_key} != {info.path} {key}",
                infos,
            )
    summary = f"{ref.obj_format} {ref.bits}-bit {ref.endian} machine=0x{ref.machine:04x}"
    return (True, summary, infos)


# ============================================================================
# 5. Compilation, Benchmarking, Winner Selection & Mixed `.o` Linking
# ============================================================================


@dataclass(frozen=True)
class TranslationUnit:
    """A C11 translation unit participating in the tournament."""

    name: str
    source_path: Path
    bench_driver_path: Path | None = None
    extra_cflags: tuple[str, ...] = ()
    is_hot: bool = True


@dataclass(frozen=True)
class CompiledObject:
    """Compiled `.o` artifact for a `(unit, candidate)` pair."""

    unit_name: str
    candidate_id: str
    obj_path: Path
    compile_ns: int
    size_bytes: int
    abi: ObjectAbiInfo


@dataclass(frozen=True)
class ParsedBenchOutput:
    """Exact integer output parsed from a benchmark executable."""

    total_ns: int | None
    total_chk: int | None
    unit_ns: Mapping[str, int]
    unit_chk: Mapping[str, int]


@dataclass(frozen=True)
class UnitTiming:
    """Exact timing & checksum record for one `(unit, candidate)` pair."""

    unit_name: str
    candidate_id: str
    samples_ns: tuple[int, ...]
    median_ns: Fraction
    min_ns: int
    max_ns: int
    checksum: int
    obj_size_bytes: int
    compile_ns: int


@dataclass(frozen=True)
class UnitTournamentResult:
    """Tournament outcome for a single translation unit."""

    unit_name: str
    winner_candidate_id: str
    winner_obj_path: Path
    timings: tuple[UnitTiming, ...]
    checksum: int
    best_median_ns: Fraction
    worst_median_ns: Fraction
    spread_ns: Fraction


@dataclass(frozen=True)
class TournamentReport:
    """Complete, exact JSON/Markdown-serializable tournament report."""

    host_os: str
    host_arch: str
    discovery: DiscoveryResult
    candidates: tuple[CompilerCandidate, ...]
    unit_results: tuple[UnitTournamentResult, ...]
    pure_candidate_totals_ns: Mapping[str, Fraction]
    pure_candidate_checksums: Mapping[str, int]
    unified_binary_path: Path
    unified_samples_ns: tuple[int, ...]
    unified_median_ns: Fraction
    unified_checksum: int
    theoretical_min_ns: Fraction
    best_pure_candidate_id: str
    best_pure_median_ns: Fraction
    worst_pure_candidate_id: str
    worst_pure_median_ns: Fraction
    abi_verified: bool
    abi_summary: str
    checksum_parity_verified: bool
    pure_spread_ns: Fraction
    pure_variance_ns2: Fraction
    regret_eliminated_ns: Fraction
    speedup_vs_worst_num: int
    speedup_vs_worst_den: int
    speedup_vs_best_pure_num: int
    speedup_vs_best_pure_den: int

    def to_dict(self) -> dict[str, Any]:
        """Serialize report into a strictly integer/string JSON-safe dict (0 floats)."""
        speedup_vs_worst_frac = Fraction(
            self.speedup_vs_worst_num, self.speedup_vs_worst_den
        )
        speedup_vs_best_frac = Fraction(
            self.speedup_vs_best_pure_num, self.speedup_vs_best_pure_den
        )
        regret_reduction_pct = (
            fraction_div(self.regret_eliminated_ns, self.worst_pure_median_ns)
            if self.worst_pure_median_ns > 0
            else Fraction(0, 1)
        )
        return {
            "host": {
                "os": self.host_os,
                "arch": self.host_arch,
            },
            "discovery": {
                "backends": [
                    {
                        "name": b.name,
                        "cmd": list(b.cmd),
                        "executable": b.executable,
                        "version": b.version,
                    }
                    for b in self.discovery.backends
                ],
                "skipped_elan": list(self.discovery.skipped_elan),
            },
            "candidates": [
                {
                    "candidate_id": c.candidate_id,
                    "backend": c.backend.name,
                    "variant": c.variant_name,
                    "cflags": list(c.cflags),
                }
                for c in self.candidates
            ],
            "abi": {
                "verified": self.abi_verified,
                "summary": self.abi_summary,
            },
            "checksum_parity_verified": self.checksum_parity_verified,
            "units": [
                {
                    "unit_name": ur.unit_name,
                    "winner_candidate_id": ur.winner_candidate_id,
                    "winner_obj_path": str(ur.winner_obj_path),
                    "checksum": ur.checksum,
                    "best_median_ns": f"{ur.best_median_ns.numerator}/{ur.best_median_ns.denominator}",
                    "best_median_ms": format_ns_as_ms(ur.best_median_ns),
                    "worst_median_ns": f"{ur.worst_median_ns.numerator}/{ur.worst_median_ns.denominator}",
                    "worst_median_ms": format_ns_as_ms(ur.worst_median_ns),
                    "spread_ns": f"{ur.spread_ns.numerator}/{ur.spread_ns.denominator}",
                    "spread_ms": format_ns_as_ms(ur.spread_ns),
                    "timings": [
                        {
                            "candidate_id": t.candidate_id,
                            "samples_ns": list(t.samples_ns),
                            "median_ns": f"{t.median_ns.numerator}/{t.median_ns.denominator}",
                            "median_ms": format_ns_as_ms(t.median_ns),
                            "min_ns": t.min_ns,
                            "max_ns": t.max_ns,
                            "checksum": t.checksum,
                            "obj_size_bytes": t.obj_size_bytes,
                            "compile_ns": t.compile_ns,
                        }
                        for t in ur.timings
                    ],
                }
                for ur in self.unit_results
            ],
            "pure_candidates": {
                cid: {
                    "median_ns": f"{med.numerator}/{med.denominator}",
                    "median_ms": format_ns_as_ms(med),
                    "checksum": self.pure_candidate_checksums[cid],
                }
                for cid, med in self.pure_candidate_totals_ns.items()
            },
            "unified_binary": {
                "path": str(self.unified_binary_path),
                "samples_ns": list(self.unified_samples_ns),
                "median_ns": f"{self.unified_median_ns.numerator}/{self.unified_median_ns.denominator}",
                "median_ms": format_ns_as_ms(self.unified_median_ns),
                "checksum": self.unified_checksum,
                "theoretical_min_ns": f"{self.theoretical_min_ns.numerator}/{self.theoretical_min_ns.denominator}",
                "theoretical_min_ms": format_ns_as_ms(self.theoretical_min_ns),
            },
            "summary": {
                "best_pure_candidate_id": self.best_pure_candidate_id,
                "best_pure_median_ms": format_ns_as_ms(self.best_pure_median_ns),
                "worst_pure_candidate_id": self.worst_pure_candidate_id,
                "worst_pure_median_ms": format_ns_as_ms(self.worst_pure_median_ns),
                "pure_spread_ms": format_ns_as_ms(self.pure_spread_ns),
                "pure_variance_ns2": f"{self.pure_variance_ns2.numerator}/{self.pure_variance_ns2.denominator}",
                "regret_eliminated_ms": format_ns_as_ms(self.regret_eliminated_ns),
                "regret_reduction_pct": format_pct(regret_reduction_pct),
                "speedup_vs_worst": f"{format_fraction_decimal(speedup_vs_worst_frac, 2)}x",
                "speedup_vs_worst_exact": f"{self.speedup_vs_worst_num}/{self.speedup_vs_worst_den}",
                "speedup_vs_best_pure": f"{format_fraction_decimal(speedup_vs_best_frac, 2)}x",
                "speedup_vs_best_pure_exact": f"{self.speedup_vs_best_pure_num}/{self.speedup_vs_best_pure_den}",
            },
        }

    def to_json(self, indent: int = 2) -> str:
        return json.dumps(self.to_dict(), indent=indent, sort_keys=False)

    def to_markdown(self) -> str:
        lines: list[str] = []
        lines.append("# ZC Multi-Backend C11 Tournament Report")
        lines.append("")
        lines.append(f"- **Host:** `{self.host_os} {self.host_arch}`")
        lines.append(
            f"- **Discovered Backends ({len(self.discovery.backends)}):** "
            + ", ".join(f"`{b.name}` ({b.version})" for b in self.discovery.backends)
        )
        if self.discovery.skipped_elan:
            lines.append(
                "- **Skipped `.elan` Stubs:** "
                + ", ".join(f"`{p}`" for p in self.discovery.skipped_elan)
            )
        lines.append(
            f"- **C-ABI Verification:** `{'PASS' if self.abi_verified else 'FAIL'}` (`{self.abi_summary}`)"
        )
        lines.append(
            f"- **Checksum Parity:** `{'EXACT MATCH' if self.checksum_parity_verified else 'MISMATCH'}` (`chk={self.unified_checksum}`)"
        )
        lines.append("")
        lines.append("## Per-Unit Object Tournament")
        lines.append("")
        lines.append("| Unit | Winner | Best Median | Worst Median | Spread | Checksum |")
        lines.append("|------|--------|-------------|--------------|--------|----------|")
        for ur in self.unit_results:
            lines.append(
                f"| `{ur.unit_name}` | `{ur.winner_candidate_id}` | "
                f"{format_ns_as_ms(ur.best_median_ns)} | "
                f"{format_ns_as_ms(ur.worst_median_ns)} | "
                f"{format_ns_as_ms(ur.spread_ns)} | `{ur.checksum}` |"
            )
        lines.append("")
        lines.append("### Detailed Per-Candidate Unit Timings")
        lines.append("")
        lines.append("| Unit | Candidate | Median | Min | Max | `.o` Size | Selected |")
        lines.append("|------|-----------|--------|-----|-----|-----------|----------|")
        for ur in self.unit_results:
            for t in ur.timings:
                mark = "WINNER" if t.candidate_id == ur.winner_candidate_id else ""
                lines.append(
                    f"| `{ur.unit_name}` | `{t.candidate_id}` | "
                    f"{format_ns_as_ms(t.median_ns)} | "
                    f"{format_ns_as_ms(t.min_ns)} | "
                    f"{format_ns_as_ms(t.max_ns)} | "
                    f"{t.obj_size_bytes} B | {mark} |"
                )
        lines.append("")
        lines.append("## Unified Mixed-Object Binary vs Pure Candidates")
        lines.append("")
        lines.append("| Build | Median | Speedup vs Worst | Checksum |")
        lines.append("|-------|--------|------------------|----------|")
        for cid, med in self.pure_candidate_totals_ns.items():
            sp = format_ratio_x(self.worst_pure_median_ns, med)
            lines.append(
                f"| Pure `{cid}` | {format_ns_as_ms(med)} | {sp} | `{self.pure_candidate_checksums[cid]}` |"
            )
        sp_uni_worst = format_ratio_x(self.worst_pure_median_ns, self.unified_median_ns)
        sp_uni_best = format_ratio_x(self.best_pure_median_ns, self.unified_median_ns)
        regret_pct = (
            format_pct(fraction_div(self.regret_eliminated_ns, self.worst_pure_median_ns))
            if self.worst_pure_median_ns > 0
            else "0.00%"
        )
        lines.append(
            f"| **Unified Tournament Binary** | **{format_ns_as_ms(self.unified_median_ns)}** | "
            f"**{sp_uni_worst}** (vs best pure: {sp_uni_best}) | `{self.unified_checksum}` |"
        )
        lines.append("")
        lines.append(
            f"- **Inter-Candidate Spread:** {format_ns_as_ms(self.pure_spread_ns)} "
            f"(regret eliminated vs worst backend: {format_ns_as_ms(self.regret_eliminated_ns)} / {regret_pct})"
        )
        lines.append(
            f"- **Theoretical Unit-Sum Floor:** {format_ns_as_ms(self.theoretical_min_ns)}"
        )
        lines.append("")
        return "\n".join(lines)


def _sanitize_id(raw: str) -> str:
    return "".join(ch if (ch.isalnum() or ch in ("_", "-")) else "_" for ch in raw)


def parse_benchmark_output(stdout: str) -> ParsedBenchOutput:
    """Parse exact integer timing/checksum key-value pairs from stdout.

    Supported formats:
      ns=<int>
      chk=<int>
      unit:<name>:ns=<int>
      unit:<name>:chk=<int>
    """
    total_ns: int | None = None
    total_chk: int | None = None
    unit_ns: dict[str, int] = {}
    unit_chk: dict[str, int] = {}

    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if "=" not in line:
            continue
        key, val_str = line.split("=", 1)
        key = key.strip()
        val_str = val_str.strip()
        if key == "ns":
            total_ns = int(val_str)
        elif key == "chk":
            total_chk = int(val_str)
        elif key.startswith("unit:"):
            parts = key.split(":")
            if len(parts) == 3:
                uname, metric = parts[1].strip(), parts[2].strip()
                if metric == "ns":
                    unit_ns[uname] = int(val_str)
                elif metric == "chk":
                    unit_chk[uname] = int(val_str)

    return ParsedBenchOutput(
        total_ns=total_ns,
        total_chk=total_chk,
        unit_ns=unit_ns,
        unit_chk=unit_chk,
    )


def compile_object(
    unit: TranslationUnit,
    candidate: CompilerCandidate,
    out_obj: Path,
    *,
    include_dirs: Sequence[Path] = (),
    extra_cflags: Sequence[str] = (),
    timeout_s: int = 120,
) -> CompiledObject:
    """Compile a single C11 translation unit into a relocatable `.o` object."""
    cmd: list[str] = list(candidate.backend.cmd)
    cmd.extend(candidate.cflags)
    for inc in include_dirs:
        cmd.extend(["-I", str(inc)])
    cmd.extend(extra_cflags)
    cmd.extend(unit.extra_cflags)
    cmd.extend(["-c", str(unit.source_path), "-o", str(out_obj)])

    t0 = time.perf_counter_ns()
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
    compile_ns = time.perf_counter_ns() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"Compile failed for unit `{unit.name}` with `{candidate.candidate_id}`:\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )

    abi = inspect_object_abi(out_obj)
    return CompiledObject(
        unit_name=unit.name,
        candidate_id=candidate.candidate_id,
        obj_path=out_obj,
        compile_ns=compile_ns,
        size_bytes=abi.size_bytes,
        abi=abi,
    )


def link_objects(
    linker_backend: BackendInfo,
    obj_paths: Sequence[Path],
    out_bin: Path,
    *,
    ldflags: Sequence[str] = (),
    timeout_s: int = 120,
) -> tuple[bool, str]:
    """Verify binary C-ABI compatibility of `.o` files and link into one binary."""
    abi_ok, abi_summary, _ = verify_object_abi_compatible(obj_paths)
    if not abi_ok:
        raise RuntimeError(f"Refusing to link ABI-incompatible objects: {abi_summary}")

    cmd: list[str] = list(linker_backend.cmd)
    cmd.extend(str(p) for p in obj_paths)
    cmd.extend(["-o", str(out_bin)])
    cmd.extend(ldflags)

    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Link failed with `{linker_backend.name}`:\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return (abi_ok, abi_summary)


def _run_bench_exe(
    exe_path: Path,
    *,
    warmup: int = 1,
    trials: int = 5,
    timeout_s: int = 120,
) -> tuple[tuple[int, ...], int, dict[str, list[int]], dict[str, int]]:
    """Run benchmark executable `warmup + trials` times with exact checksum verification."""
    if trials < 1:
        raise ValueError("trials must be >= 1")
    if warmup < 0:
        raise ValueError("warmup must be >= 0")

    def _exec_once() -> ParsedBenchOutput:
        t0 = time.perf_counter_ns()
        proc = subprocess.run([str(exe_path)], capture_output=True, text=True, timeout=timeout_s)
        wall_ns = time.perf_counter_ns() - t0
        if proc.returncode != 0:
            raise RuntimeError(
                f"Benchmark executable failed ({exe_path}): rc={proc.returncode}\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )
        parsed = parse_benchmark_output(proc.stdout)
        if parsed.total_ns is None:
            parsed = ParsedBenchOutput(
                total_ns=wall_ns,
                total_chk=parsed.total_chk,
                unit_ns=parsed.unit_ns,
                unit_chk=parsed.unit_chk,
            )
        return parsed

    ref_chk: int | None = None
    ref_unit_chk: dict[str, int] = {}

    for _ in range(warmup):
        w = _exec_once()
        if w.total_chk is not None:
            if ref_chk is None:
                ref_chk = w.total_chk
            elif w.total_chk != ref_chk:
                raise RuntimeError(
                    f"Non-deterministic warmup checksum in {exe_path}: {w.total_chk} != {ref_chk}"
                )
        for uname, uchk in w.unit_chk.items():
            if uname in ref_unit_chk and ref_unit_chk[uname] != uchk:
                raise RuntimeError(
                    f"Non-deterministic warmup unit checksum for `{uname}` in {exe_path}: "
                    f"{uchk} != {ref_unit_chk[uname]}"
                )
            ref_unit_chk[uname] = uchk

    total_samples: list[int] = []
    unit_samples: dict[str, list[int]] = {}

    for _ in range(trials):
        p = _exec_once()
        assert p.total_ns is not None
        total_samples.append(p.total_ns)
        if p.total_chk is not None:
            if ref_chk is None:
                ref_chk = p.total_chk
            elif p.total_chk != ref_chk:
                raise RuntimeError(
                    f"Non-deterministic checksum in {exe_path}: {p.total_chk} != {ref_chk}"
                )
        for uname, uns in p.unit_ns.items():
            unit_samples.setdefault(uname, []).append(uns)
        for uname, uchk in p.unit_chk.items():
            if uname in ref_unit_chk and ref_unit_chk[uname] != uchk:
                raise RuntimeError(
                    f"Non-deterministic unit checksum for `{uname}` in {exe_path}: "
                    f"{uchk} != {ref_unit_chk[uname]}"
                )
            ref_unit_chk[uname] = uchk

    return (
        tuple(total_samples),
        0 if ref_chk is None else ref_chk,
        unit_samples,
        ref_unit_chk,
    )


def _select_winner_timing(timings: Sequence[UnitTiming]) -> UnitTiming:
    """Deterministic exact winner selection: lowest Fraction median_ns, then smaller `.o`."""
    best = timings[0]
    for cand in timings[1:]:
        if cand.median_ns < best.median_ns:
            best = cand
        elif cand.median_ns == best.median_ns and cand.obj_size_bytes < best.obj_size_bytes:
            best = cand
    return best


def run_tournament(
    units: Sequence[TranslationUnit],
    output_bin: Path,
    *,
    entry_unit: TranslationUnit | None = None,
    include_dirs: Sequence[Path] = (),
    extra_cflags: Sequence[str] = (),
    ldflags: Sequence[str] = (),
    trials: int = 5,
    warmup: int = 1,
    include_tuning_variants: bool | None = None,
    arch_flag: str | None = "-march=native",
    discovery: DiscoveryResult | None = None,
    candidates: Sequence[CompilerCandidate] | None = None,
    work_dir: Path | None = None,
) -> TournamentReport:
    """Execute the full multi-backend/multi-variant C11 object tournament.

    Workflow:
      1. Auto-discover backends (`gcc`, `clang`, `zig cc`, skipping `.elan`).
      2. Compile every unit `.c` -> `.o` across all candidates.
      3. Benchmark each unit per candidate (via per-unit `bench_driver_path` if
         provided, or via integrated `unit:<name>:ns=...` output from `entry_unit`),
         enforcing strict bit-exact checksum parity across all candidates.
      4. Select the fastest `.o` per unit using exact `Fraction` comparison.
      5. Verify binary C-ABI compatibility across the mixed winning `.o` set.
      6. Link ONE unified binary `output_bin` from the winning `.o` objects.
      7. Execute `output_bin` to verify checksum parity and measure unified
         runtime vs every pure-backend build.
    """
    if not units:
        raise ValueError("run_tournament requires at least one TranslationUnit")

    disc = discovery if discovery is not None else discover_backends()
    if not disc.backends:
        raise RuntimeError(
            "No usable C11 compiler found (checked gcc, clang, zig cc; skipped .elan)"
        )

    cands = (
        tuple(candidates)
        if candidates is not None
        else build_candidates(
            disc.backends,
            include_tuning_variants=include_tuning_variants,
            arch_flag=arch_flag,
        )
    )
    if not cands:
        raise ValueError("No compiler candidates configured")

    linker_backend = cands[0].backend
    all_units: list[TranslationUnit] = list(units)
    if entry_unit is not None:
        all_units.append(entry_unit)

    seen_names: set[str] = set()
    for u in all_units:
        if u.name in seen_names:
            raise ValueError(f"Duplicate translation unit name: {u.name}")
        seen_names.add(u.name)

    temp_ctx: tempfile.TemporaryDirectory[str] | None = None
    if work_dir is None:
        temp_ctx = tempfile.TemporaryDirectory(prefix="zc_backend_tournament_")
        wdir = Path(temp_ctx.name)
    else:
        wdir = work_dir
        wdir.mkdir(parents=True, exist_ok=True)

    try:
        # Step 1: Compile every unit with every candidate into `.o`
        compiled: dict[tuple[str, str], CompiledObject] = {}
        for u in all_units:
            for c in cands:
                obj_name = f"{_sanitize_id(u.name)}__{_sanitize_id(c.candidate_id)}.o"
                obj_path = wdir.joinpath(obj_name)
                compiled[(u.name, c.candidate_id)] = compile_object(
                    u,
                    c,
                    obj_path,
                    include_dirs=include_dirs,
                    extra_cflags=extra_cflags,
                )

        # Step 2: Compile any per-unit standalone benchmark drivers once (primary candidate)
        driver_objs: dict[str, CompiledObject] = {}
        for u in units:
            if u.bench_driver_path is not None:
                drv_unit = TranslationUnit(
                    name=f"__bench_driver_{u.name}",
                    source_path=u.bench_driver_path,
                    extra_cflags=u.extra_cflags,
                    is_hot=False,
                )
                drv_obj_path = wdir.joinpath(f"{_sanitize_id(drv_unit.name)}.o")
                driver_objs[u.name] = compile_object(
                    drv_unit,
                    cands[0],
                    drv_obj_path,
                    include_dirs=include_dirs,
                    extra_cflags=extra_cflags,
                )

        # Step 3: Build & benchmark every PURE candidate full binary
        pure_totals: dict[str, Fraction] = {}
        pure_checksums: dict[str, int] = {}
        pure_unit_samples: dict[tuple[str, str], tuple[int, ...]] = {}
        pure_unit_checksums: dict[tuple[str, str], int] = {}

        exe_suffix = ".exe" if sys.platform == "win32" else ""
        for c in cands:
            pure_objs = [compiled[(u.name, c.candidate_id)].obj_path for u in all_units]
            pure_bin = wdir.joinpath(f"pure__{_sanitize_id(c.candidate_id)}{exe_suffix}")
            link_objects(linker_backend, pure_objs, pure_bin, ldflags=ldflags)
            samples, chk, u_samples, u_chks = _run_bench_exe(
                pure_bin, warmup=warmup, trials=trials
            )
            pure_totals[c.candidate_id] = exact_median(samples)
            pure_checksums[c.candidate_id] = chk
            for uname, slist in u_samples.items():
                pure_unit_samples[(uname, c.candidate_id)] = tuple(slist)
            for uname, uchk in u_chks.items():
                pure_unit_checksums[(uname, c.candidate_id)] = uchk

        # Enforce pure-candidate total checksum parity
        unique_pure_chks = set(pure_checksums.values())
        if len(unique_pure_chks) != 1:
            raise RuntimeError(
                f"Checksum mismatch across pure candidates: {pure_checksums}"
            )
        expected_total_chk = next(iter(unique_pure_chks))

        # Step 4: Measure per-unit timings & pick winning `.o` per unit
        unit_results: list[UnitTournamentResult] = []
        chosen_objs: dict[str, Path] = {}

        for u in units:
            u_timings: list[UnitTiming] = []
            u_chks_seen: set[int] = set()

            for c in cands:
                co = compiled[(u.name, c.candidate_id)]
                if u.bench_driver_path is not None:
                    # Standalone per-unit benchmark binary: driver.o + unit.<cand>.o
                    ub_bin = wdir.joinpath(
                        f"unitbench__{_sanitize_id(u.name)}__{_sanitize_id(c.candidate_id)}{exe_suffix}"
                    )
                    link_objects(
                        linker_backend,
                        [driver_objs[u.name].obj_path, co.obj_path],
                        ub_bin,
                        ldflags=ldflags,
                    )
                    samples, chk, _, _ = _run_bench_exe(
                        ub_bin, warmup=warmup, trials=trials
                    )
                elif (u.name, c.candidate_id) in pure_unit_samples:
                    samples = pure_unit_samples[(u.name, c.candidate_id)]
                    chk = pure_unit_checksums.get(
                        (u.name, c.candidate_id), pure_checksums[c.candidate_id]
                    )
                else:
                    # Single-unit / whole-binary fallback
                    samples = (pure_totals[c.candidate_id].numerator // pure_totals[c.candidate_id].denominator,)
                    chk = pure_checksums[c.candidate_id]

                u_chks_seen.add(chk)
                med = exact_median(samples)
                u_timings.append(
                    UnitTiming(
                        unit_name=u.name,
                        candidate_id=c.candidate_id,
                        samples_ns=samples,
                        median_ns=med,
                        min_ns=min(samples),
                        max_ns=max(samples),
                        checksum=chk,
                        obj_size_bytes=co.size_bytes,
                        compile_ns=co.compile_ns,
                    )
                )

            if len(u_chks_seen) != 1:
                raise RuntimeError(
                    f"Per-unit checksum mismatch for `{u.name}`: "
                    + str({t.candidate_id: t.checksum for t in u_timings})
                )
            unit_chk = next(iter(u_chks_seen))
            winner = _select_winner_timing(u_timings)
            winner_obj = compiled[(u.name, winner.candidate_id)].obj_path
            chosen_objs[u.name] = winner_obj
            best_med = min(t.median_ns for t in u_timings)
            worst_med = max(t.median_ns for t in u_timings)
            unit_results.append(
                UnitTournamentResult(
                    unit_name=u.name,
                    winner_candidate_id=winner.candidate_id,
                    winner_obj_path=winner_obj,
                    timings=tuple(u_timings),
                    checksum=unit_chk,
                    best_median_ns=best_med,
                    worst_median_ns=worst_med,
                    spread_ns=worst_med - best_med,
                )
            )

        # Pick entry unit `.o` from the best overall pure candidate
        best_pure_cid = min(
            cands, key=lambda c: pure_totals[c.candidate_id]
        ).candidate_id
        worst_pure_cid = max(
            cands, key=lambda c: pure_totals[c.candidate_id]
        ).candidate_id
        best_pure_med = pure_totals[best_pure_cid]
        worst_pure_med = pure_totals[worst_pure_cid]

        if entry_unit is not None:
            chosen_objs[entry_unit.name] = compiled[
                (entry_unit.name, best_pure_cid)
            ].obj_path

        # Step 5: Verify C-ABI compatibility of mixed `.o` set & link unified binary
        unified_objs = [chosen_objs[u.name] for u in all_units]
        output_bin.parent.mkdir(parents=True, exist_ok=True)
        abi_ok, abi_summary = link_objects(
            linker_backend, unified_objs, output_bin, ldflags=ldflags
        )

        # Step 6: Execute unified binary & verify exact checksum parity
        uni_samples, uni_chk, _, _ = _run_bench_exe(
            output_bin, warmup=warmup, trials=trials
        )
        uni_med = exact_median(uni_samples)
        checksum_parity = uni_chk == expected_total_chk
        if not checksum_parity:
            raise RuntimeError(
                f"Unified tournament binary checksum mismatch: {uni_chk} != {expected_total_chk}"
            )

        theoretical_min = sum(
            (ur.best_median_ns for ur in unit_results), Fraction(0, 1)
        )
        pure_vals = tuple(pure_totals.values())
        pure_spread = worst_pure_med - best_pure_med
        pure_var = exact_variance(pure_vals)
        regret_elim = worst_pure_med - uni_med

        sp_worst = (
            fraction_div(worst_pure_med, uni_med)
            if uni_med > 0
            else Fraction(1, 1)
        )
        sp_best = (
            fraction_div(best_pure_med, uni_med)
            if uni_med > 0
            else Fraction(1, 1)
        )

        return TournamentReport(
            host_os=platform.system(),
            host_arch=platform.machine(),
            discovery=disc,
            candidates=cands,
            unit_results=tuple(unit_results),
            pure_candidate_totals_ns=pure_totals,
            pure_candidate_checksums=pure_checksums,
            unified_binary_path=output_bin,
            unified_samples_ns=uni_samples,
            unified_median_ns=uni_med,
            unified_checksum=uni_chk,
            theoretical_min_ns=theoretical_min,
            best_pure_candidate_id=best_pure_cid,
            best_pure_median_ns=best_pure_med,
            worst_pure_candidate_id=worst_pure_cid,
            worst_pure_median_ns=worst_pure_med,
            abi_verified=abi_ok,
            abi_summary=abi_summary,
            checksum_parity_verified=checksum_parity,
            pure_spread_ns=pure_spread,
            pure_variance_ns2=pure_var,
            regret_eliminated_ns=regret_elim,
            speedup_vs_worst_num=sp_worst.numerator,
            speedup_vs_worst_den=sp_worst.denominator,
            speedup_vs_best_pure_num=sp_best.numerator,
            speedup_vs_best_pure_den=sp_best.denominator,
        )
    finally:
        if temp_ctx is not None:
            temp_ctx.cleanup()


# ============================================================================
# 6. Command-Line Interface
# ============================================================================


def _parse_unit_spec(raw: str) -> TranslationUnit:
    """Parse `--unit name=src.c[,bench.c]` or `--unit name:src.c[:bench.c]` (Windows-drive safe)."""
    if "=" in raw:
        name, rest = raw.split("=", 1)
        if "," in rest:
            src_s, bench_s = rest.split(",", 1)
            return TranslationUnit(
                name=name,
                source_path=Path(src_s),
                bench_driver_path=Path(bench_s),
            )
        return TranslationUnit(name=name, source_path=Path(rest))

    if ":" not in raw:
        raise argparse.ArgumentTypeError(
            f"Invalid --unit spec `{raw}` (expected name:src.c or name=src.c,bench.c)"
        )
    name, rest = raw.split(":", 1)
    # Scan for a separator `:` that is not a Windows drive letter (e.g. C:\ or C:/)
    split_idx: int | None = None
    for idx, ch in enumerate(rest):
        if ch == ":":
            is_drive = (
                idx == 1
                and rest[0].isalpha()
                and idx + 1 < len(rest)
                and rest[idx + 1] in ("\\", "/")
            )
            if not is_drive:
                split_idx = idx
                break
    if split_idx is None:
        return TranslationUnit(name=name, source_path=Path(rest))
    return TranslationUnit(
        name=name,
        source_path=Path(rest[:split_idx]),
        bench_driver_path=Path(rest[split_idx + 1 :]),
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="ZC Multi-Backend GCC/Clang/Zig C11 Object Tournament Builder"
    )
    parser.add_argument(
        "--list-backends",
        action="store_true",
        help="Auto-discover available C11 backends (skipping .elan) and print JSON",
    )
    parser.add_argument(
        "--unit",
        action="append",
        default=[],
        help="Hot translation unit spec: name:src.c or name:src.c:bench.c",
    )
    parser.add_argument(
        "--entry",
        type=str,
        default=None,
        help="Entry translation unit C11 file (defines main)",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=str,
        default=None,
        help="Output path for the unified mixed-object tournament binary",
    )
    parser.add_argument(
        "-I",
        "--include",
        action="append",
        default=[],
        help="Additional C11 include directory",
    )
    parser.add_argument(
        "--cflag",
        action="append",
        default=[],
        help="Extra C11 compiler flag",
    )
    parser.add_argument(
        "--ldflag",
        action="append",
        default=[],
        help="Extra linker flag (e.g. -lm, -pthread)",
    )
    parser.add_argument("--trials", type=int, default=5, help="Timed trials per run")
    parser.add_argument("--warmup", type=int, default=1, help="Warmup runs")
    parser.add_argument(
        "--include-variants",
        action="store_true",
        help="Include multi-flag tuning variants even when >= 2 backends are installed",
    )
    parser.add_argument(
        "--json-out",
        type=str,
        default=None,
        help="Write exact JSON tournament report to file",
    )
    parser.add_argument(
        "--md-out",
        type=str,
        default=None,
        help="Write Markdown tournament report to file",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    disc = discover_backends()
    if args.list_backends:
        payload = {
            "backends": [
                {
                    "name": b.name,
                    "cmd": list(b.cmd),
                    "executable": b.executable,
                    "version": b.version,
                }
                for b in disc.backends
            ],
            "skipped_elan": list(disc.skipped_elan),
        }
        print(json.dumps(payload, indent=2))
        return 0

    if not args.unit or not args.output:
        parser.error("Provide at least one --unit and -o/--output (or use --list-backends)")

    units = [_parse_unit_spec(spec) for spec in args.unit]
    entry = (
        TranslationUnit(name="entry", source_path=Path(args.entry), is_hot=False)
        if args.entry
        else None
    )
    report = run_tournament(
        units=units,
        output_bin=Path(args.output),
        entry_unit=entry,
        include_dirs=[Path(p) for p in args.include],
        extra_cflags=tuple(args.cflag),
        ldflags=tuple(args.ldflag),
        trials=args.trials,
        warmup=args.warmup,
        include_tuning_variants=True if args.include_variants else None,
        discovery=disc,
    )
    if args.json_out:
        Path(args.json_out).write_text(report.to_json() + "\n", encoding="utf-8")
    if args.md_out:
        Path(args.md_out).write_text(report.to_markdown() + "\n", encoding="utf-8")
    print(report.to_markdown())
    return 0


def verify_tournament_invariants(
    report: TournamentReport,
    *,
    telemetry: object | None = None,
) -> tuple[object, ...]:
    """Run anti-reward-hacking verifier invariants on a completed `TournamentReport`."""
    from zclang.opt_invariants import InvariantCheck, audit_kernel_dodge

    checks: list[InvariantCheck] = []
    pos_timings = (
        report.unified_median_ns > 0
        and all(v > 0 for v in report.pure_candidate_totals_ns.values())
    )
    checks.append(
        InvariantCheck(
            name="positive_timings",
            passed=pos_timings,
            code="OK" if pos_timings else "OPT_INV_ZERO_TIMING",
            message=(
                "unified and pure backend timings are strictly positive"
                if pos_timings
                else "zero or negative timing observed in tournament report"
            ),
            facts={"unified_median_ns": str(report.unified_median_ns)},
        )
    )
    checks.append(
        InvariantCheck(
            name="checksum_parity",
            passed=bool(report.checksum_parity_verified),
            code="OK" if report.checksum_parity_verified else "OPT_INV_CHECKSUM_MISMATCH",
            message=(
                "exact checksum parity verified across all backends"
                if report.checksum_parity_verified
                else "checksum parity mismatch across backends"
            ),
            facts={"unified_checksum": report.unified_checksum},
        )
    )
    if telemetry is not None:
        checks.extend(audit_kernel_dodge(telemetry))  # type: ignore[arg-type]
    return tuple(checks)


if __name__ == "__main__":
    raise SystemExit(main())
