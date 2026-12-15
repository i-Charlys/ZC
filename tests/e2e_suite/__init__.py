"""ZC Independent Opaque-Box 4-Tier E2E Test Suite (`tests/e2e_suite/`).

Strictly opaque-box and Python 3 stdlib-only:
- NEVER imports `zclang` internals or third-party libraries.
- Exercises ZC exclusively through `./bin/zc`, `scripts/zc_ci_verify.py`,
  C11/ELF toolchain probes (`gcc`, `size`, `readelf`, `nm`), and OS metrics.
- All temporary compilation and runtime artifacts live under `/tmp` and are
  cleaned up unconditionally.
"""

from __future__ import annotations

from pathlib import Path

REPO_ROOT: Path = Path(__file__).resolve().parents[2]
ZC_BIN: Path = REPO_ROOT / "bin" / "zc"
CI_VERIFY_SCRIPT: Path = REPO_ROOT / "scripts" / "zc_ci_verify.py"

ALL_AREAS: tuple[str, ...] = ("A1", "A2", "A3", "A4", "A5", "A6", "A7")

AREA_NAMES: dict[str, str] = {
    "A1": "Core Types, Generics & Syntax Ergonomics",
    "A2": "Control Flow, Pattern Matching & Modules",
    "A3": "Memory Safety, Concurrency & Arithmetic Soundness",
    "A4": "CLI Toolchain, Diagnostics, Formatter & BuildSys",
    "A5": "Everyday Zero-Malloc Standard Library",
    "A6": "Peak-RAM Footprint, Static .bss & Runtime Efficiency",
    "A7": "Documentation Truth, Syntax Reference & CI Parity",
}
