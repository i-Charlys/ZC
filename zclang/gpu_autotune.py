"""CubeCL Workgroup Size Autotuner with JSON Cache (Pure Stdlib, Zero Float Decisions).

Selects optimal `local_size_x` from `{32, 64, 128, 256}` and caches winning
configurations on disk keyed by `(vendor_id, device_id, kernel_hash)`.

Strict invariants:
  - Pure Python stdlib only (no `numpy`, no external deps).
  - Exact integer nanoseconds (`int`) for all timings and comparisons
    (ZERO Python `float()` calls in compiler/autotuner decisions).
  - Atomic JSON cache writes (`tempfile` + `os.replace`) for concurrency safety.
  - Deterministic tie-breaking: smallest `local_size_x` wins exact ties.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import tempfile
from typing import Callable, Dict, Mapping, Optional, Sequence, Tuple, Union

AUTOTUNE_CANDIDATES: Tuple[int, ...] = (32, 64, 128, 256)
DEFAULT_LOCAL_SIZE_X: int = 64
CACHE_SCHEMA_VERSION: int = 1


def default_cache_path() -> Path:
    """Return the default per-user JSON cache file for GPU autotuning."""
    base = os.environ.get("ZC_GPU_AUTOTUNE_CACHE")
    if base:
        return Path(base)
    xdg = os.environ.get("XDG_CACHE_HOME")
    if xdg:
        return Path(xdg) / "zc" / "gpu_autotune_cache.json"
    return Path.home() / ".cache" / "zc" / "gpu_autotune_cache.json"


def compute_kernel_hash(data: Union[bytes, str]) -> str:
    """Compute canonical SHA-256 hex digest identifying a compiled kernel."""
    raw = data.encode("utf-8") if isinstance(data, str) else bytes(data)
    return hashlib.sha256(raw).hexdigest()


def _make_cache_key(vendor_id: int, device_id: int, kernel_hash: str) -> str:
    if vendor_id < 0 or device_id < 0:
        raise ValueError(f"vendor_id/device_id must be non-negative, got ({vendor_id}, {device_id})")
    kh = str(kernel_hash).strip().lower()
    if not kh:
        raise ValueError("kernel_hash must be non-empty")
    return f"0x{vendor_id:04x}:0x{device_id:04x}:{kh}"


def _int_median(values: Sequence[int]) -> int:
    """Exact integer median (lower-middle for even count; zero float arithmetic)."""
    if not values:
        raise ValueError("cannot compute median of empty timing sequence")
    ordered = sorted(int(v) for v in values)
    mid = (len(ordered) - 1) // 2
    return ordered[mid]


@dataclass(frozen=True)
class AutotuneResult:
    """Outcome of selecting `local_size_x` for `(vendor_id, device_id, kernel_hash)`."""

    vendor_id: int
    device_id: int
    kernel_hash: str
    local_size_x: int
    best_ns: int
    timings_ns: Dict[int, int]
    cache_hit: bool


class GpuAutotuneCache:
    """JSON-backed cache indexed by `(vendor_id, device_id, kernel_hash)`."""

    def __init__(self, path: Optional[Union[str, Path]] = None) -> None:
        self.path = Path(path) if path is not None else default_cache_path()
        self._entries: Dict[str, Dict[str, object]] = {}
        self.load()

    def load(self) -> None:
        """Load cache entries from disk if present; ignore missing file."""
        if not self.path.exists():
            self._entries = {}
            return
        raw = json.loads(self.path.read_text(encoding="utf-8"))
        if not isinstance(raw, Mapping):
            raise ValueError(f"invalid autotune cache format in {self.path}")
        entries = raw.get("entries", {})
        if not isinstance(entries, Mapping):
            raise ValueError(f"invalid autotune cache entries in {self.path}")
        loaded: Dict[str, Dict[str, object]] = {}
        for k, v in entries.items():
            if isinstance(k, str) and isinstance(v, Mapping):
                loaded[k] = dict(v)
        self._entries = loaded

    def save(self) -> None:
        """Persist cache atomically as canonical JSON."""
        self.path.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "schema_version": CACHE_SCHEMA_VERSION,
            "candidates": list(AUTOTUNE_CANDIDATES),
            "entries": self._entries,
        }
        encoded = json.dumps(payload, indent=2, sort_keys=True) + "\n"
        fd, tmp_name = tempfile.mkstemp(prefix=".zc_autotune_", suffix=".json", dir=str(self.path.parent))
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(encoded)
            os.replace(tmp_name, self.path)
        except Exception:
            if os.path.exists(tmp_name):
                os.unlink(tmp_name)
            raise

    def get(self, vendor_id: int, device_id: int, kernel_hash: str) -> Optional[AutotuneResult]:
        """Look up cached winning `local_size_x` for `(vendor_id, device_id, kernel_hash)`."""
        key = _make_cache_key(vendor_id, device_id, kernel_hash)
        entry = self._entries.get(key)
        if entry is None:
            return None
        wg = entry.get("local_size_x")
        best_ns = entry.get("best_ns", 0)
        raw_timings = entry.get("timings_ns", {})
        if not isinstance(wg, int) or wg not in AUTOTUNE_CANDIDATES:
            return None
        timings: Dict[int, int] = {}
        if isinstance(raw_timings, Mapping):
            for tk, tv in raw_timings.items():
                timings[int(tk)] = int(tv)
        return AutotuneResult(
            vendor_id=vendor_id,
            device_id=device_id,
            kernel_hash=kernel_hash.strip().lower(),
            local_size_x=wg,
            best_ns=int(best_ns) if isinstance(best_ns, int) else 0,
            timings_ns=timings,
            cache_hit=True,
        )

    def put(self, result: AutotuneResult, *, persist: bool = True) -> None:
        """Insert or update a cached autotune decision."""
        key = _make_cache_key(result.vendor_id, result.device_id, result.kernel_hash)
        self._entries[key] = {
            "vendor_id": int(result.vendor_id),
            "device_id": int(result.device_id),
            "kernel_hash": result.kernel_hash.strip().lower(),
            "local_size_x": int(result.local_size_x),
            "best_ns": int(result.best_ns),
            "timings_ns": {str(int(k)): int(v) for k, v in sorted(result.timings_ns.items())},
        }
        if persist:
            self.save()

    def clear(self, *, persist: bool = True) -> None:
        """Remove all cached entries."""
        self._entries = {}
        if persist and self.path.exists():
            self.save()


def autotune_local_size_x(
    vendor_id: int,
    device_id: int,
    kernel_hash: str,
    bench_fn: Optional[Callable[[int], int]] = None,
    *,
    candidates: Sequence[int] = AUTOTUNE_CANDIDATES,
    cache_path: Optional[Union[str, Path]] = None,
    warmup: int = 1,
    repeats: int = 3,
    force_retune: bool = False,
    telemetry: Optional[object] = None,
) -> AutotuneResult:
    """Tune `local_size_x` over `candidates` (`{32, 64, 128, 256}`), backed by JSON cache.

    Parameters
    ----------
    vendor_id, device_id:
        PCI/Vulkan vendor & device integer IDs.
    kernel_hash:
        Canonical SHA-256 hex digest of kernel binary or IR.
    bench_fn:
        Optional callback `bench_fn(local_size_x: int) -> int` returning elapsed
        integer nanoseconds for one kernel dispatch.
    """
    cand_tuple = tuple(int(c) for c in candidates)
    if not cand_tuple:
        raise ValueError("autotune candidates must be non-empty")
    for c in cand_tuple:
        if c not in AUTOTUNE_CANDIDATES:
            raise ValueError(f"candidate local_size_x={c} not in allowed set {AUTOTUNE_CANDIDATES}")
    if warmup < 0 or repeats <= 0:
        raise ValueError("warmup must be >= 0 and repeats must be >= 1")

    if telemetry is not None:
        from zclang.opt_invariants import audit_kernel_dodge, is_all_passed

        kd_checks = audit_kernel_dodge(telemetry)  # type: ignore[arg-type]
        if not is_all_passed(kd_checks):
            bad = ", ".join(c.code for c in kd_checks if not c.passed)
            raise ValueError(f"KernelDodge anti-reward-hacking check failed: {bad}")

    cache = GpuAutotuneCache(cache_path) if cache_path is not None else None
    if cache is not None and not force_retune:
        cached = cache.get(vendor_id, device_id, kernel_hash)
        if cached is not None and cached.local_size_x in cand_tuple:
            return cached

    if bench_fn is None:
        return AutotuneResult(
            vendor_id=vendor_id,
            device_id=device_id,
            kernel_hash=kernel_hash.strip().lower(),
            local_size_x=(DEFAULT_LOCAL_SIZE_X if DEFAULT_LOCAL_SIZE_X in cand_tuple else cand_tuple[0]),
            best_ns=0,
            timings_ns={},
            cache_hit=False,
        )

    timings: Dict[int, int] = {}
    best_wg = cand_tuple[0]
    best_ns: Optional[int] = None

    for wg in sorted(cand_tuple):
        for _ in range(warmup):
            _ = int(bench_fn(wg))
        samples = [int(bench_fn(wg)) for _ in range(repeats)]
        if any(s < 0 for s in samples):
            raise ValueError(f"negative timing returned for local_size_x={wg}: {samples}")
        med_ns = _int_median(samples)
        timings[wg] = med_ns
        if best_ns is None or med_ns < best_ns:
            best_ns = med_ns
            best_wg = wg

    assert best_ns is not None
    result = AutotuneResult(
        vendor_id=vendor_id,
        device_id=device_id,
        kernel_hash=kernel_hash.strip().lower(),
        local_size_x=best_wg,
        best_ns=best_ns,
        timings_ns=timings,
        cache_hit=False,
    )
    if cache is not None:
        cache.put(result, persist=True)
    return result


def autotune_with_split_k(
    vendor_id: int,
    device_id: int,
    kernel_hash: str,
    *,
    m: int,
    n: int,
    k: int,
    tile_m: int,
    tile_n: int,
    num_sms: int,
    tile_rows: int = 32,
    tile_cols: int = 32,
    swizzle_xor: bool = False,
    bench_fn: Optional[Callable[[int], int]] = None,
    cache_path: Optional[Union[str, Path]] = None,
    telemetry: Optional[object] = None,
) -> Dict[str, object]:
    """Combine workgroup autotuning with CPU Split-K planning and 32-bank SRAM auditing."""
    from zclang.gpu_layout_oracle import analyze_sram_banks, plan_split_k

    tune = autotune_local_size_x(
        vendor_id,
        device_id,
        kernel_hash,
        bench_fn=bench_fn,
        cache_path=cache_path,
        telemetry=telemetry,
    )
    split_k = plan_split_k(m, n, k, tile_m, tile_n, num_sms)
    sram = analyze_sram_banks(tile_rows, tile_cols, swizzle_xor=swizzle_xor)
    return {
        "autotune": tune,
        "split_k": split_k,
        "sram_banks": sram,
    }


__all__ = [
    "AUTOTUNE_CANDIDATES",
    "DEFAULT_LOCAL_SIZE_X",
    "CACHE_SCHEMA_VERSION",
    "AutotuneResult",
    "GpuAutotuneCache",
    "default_cache_path",
    "compute_kernel_hash",
    "autotune_local_size_x",
]
