# Scope & Decomposition — E2E Testing Track (F35)

## Complexity Assessment
Covering all 34 features (F01–F34) across 4 tiers with ≥5 Tier 1 tests per area, ≥5 Tier 2 tests per area, pairwise Tier 3 combinations, and ≥10 Tier 4 real-world scenarios requires ~11 files and ~3,500–4,500 lines of Python + Markdown. Therefore, we decompose cleanly into **2 sequential sub-milestones**, each staying within ≤10 files and ≤3,000 changed lines with full Explorer -> Test Writer -> Parallel Verification Wave (2 Reviewers + 2 Challengers + 1 Forensic Auditor) -> Gate.

## Feature Area Taxonomy (Requirement-Driven, NOT Milestone-Driven)
| Area ID | Requirement Area | Features Covered |
|---|---|---|
| A1 | Core Types, Generics & Syntax Ergonomics | F04, F05, F07, F11, F13, F19, F25 |
| A2 | Control Flow, Pattern Matching & Modules | F08, F12, F16, F17, F18, F20 |
| A3 | Memory Safety, Concurrency & Arithmetic Soundness | F01, F02, F03, F06, F09, F10, F14, F31 |
| A4 | CLI Toolchain, Diagnostics, Formatter & BuildSys | F12, F14, F21, F22, F26 |
| A5 | Everyday Zero-Malloc Standard Library | F23, F24 |
| A6 | Peak-RAM Footprint, Static `.bss` & Runtime Efficiency | F15, F27, F28, F29, F30, F31 |
| A7 | Documentation Truth, Syntax Reference & CI Parity | F32, F33, F34 |

## Sub-Milestones

### E2E-1: Test Infrastructure + Tier 1 (Feature Coverage) & Tier 2 (Boundary & Corner Cases)
- **Deliverables**:
  - `TEST_INFRA.md` (orchestrator-authored from Explorer findings + interface contracts)
  - `tests/e2e_suite/__init__.py`
  - `tests/e2e_suite/harness.py` (opaque-box CLI invocation, `tempfile.TemporaryDirectory`, canonical syntax checks, `--diag=ai|json|sarif` parsing, OS memory probes `ru_maxrss`/`VmHWM`/`size`/`readelf`, zero working-tree pollution)
  - `tests/e2e_suite/run_e2e.py` (CLI `--tier <1|2|3|4|all> [--verbose] [--filter <substr>]`, summary table, exit `0` iff all selected tests pass)
  - `tests/e2e_suite/tier1_core_lang.py` (Tier 1: A1 Core Types, Generics & Syntax Ergonomics + A3 safe happy paths — ≥12 tests)
  - `tests/e2e_suite/tier1_control_modules.py` (Tier 1: A2 Control Flow, Pattern Matching & Modules — ≥12 tests)
  - `tests/e2e_suite/tier1_cli_stdlib_docs.py` (Tier 1: A4 CLI/Tooling + A5 Stdlib + A6 Peak-RAM/Runtime + A7 Docs/CI Truth — ≥24 tests)
  - `tests/e2e_suite/tier2_soundness_safety.py` (Tier 2: A1/A3/A6 boundary & negative safety tests — ≥22 tests)
  - `tests/e2e_suite/tier2_parser_cli_stdlib_docs.py` (Tier 2: A2/A4/A5/A7 boundary & negative tests — ≥22 tests)
- **Total**: 9 files (~2,400–2,800 lines).
- **Gate**: 2 Reviewers + 2 Challengers + 1 Forensic Auditor (intermediate milestone audit of E2E-1 deliverables).

### E2E-2: Tier 3 (Cross-Feature Combinations) & Tier 4 (Real-World Scenarios) + Final Track Audit + `TEST_READY.md`
- **Deliverables**:
  - `tests/e2e_suite/tier3_combinations.py` (Tier 3: ≥20 pairwise cross-feature combination tests spanning A1–A7)
  - `tests/e2e_suite/tier4_scenarios.py` (Tier 4: ≥12 realistic multi-feature end-user application workloads including CLI JSON log analyzer, multi-module generic + `SwissMap` RSS benchmark, local TCP/UDP client-server with `defer`, parallel numeric `par for` + `soa struct` kernel, full `zc.toml` multi-file project build/check/test/fmt workflow, standalone `docs/syntax.md` + `README.md` snippet compilation audit, Peak-RAM & `--emit-lib` `.bss` audit, etc.)
  - Updates to `tests/e2e_suite/run_e2e.py` (wire Tier 3 & Tier 4 modules) and `TEST_INFRA.md` (reflect finalized Tier 3 & Tier 4 layout)
- **Final Track Gate**: 2 Reviewers + 2 Challengers + 1 Forensic Auditor (**intermediate track audit** naming `TEST_INFRA.md`, `TEST_READY.md`, `tests/e2e_suite/` across ALL 4 tiers).
- **Publication**: Immediately upon E2E-2 Gate PASS, publish `/home/antigravity/i-Charlys/ZC/TEST_READY.md` with exact independently verified counts, runner CLI commands, and baseline execution telemetry (distinguishing currently-passing baseline features from expected-failing not-yet-implemented M1–M5 features).

## Exclusive Ownership
Strictly limited to `TEST_INFRA.md`, `TEST_READY.md`, and `tests/e2e_suite/*`.
