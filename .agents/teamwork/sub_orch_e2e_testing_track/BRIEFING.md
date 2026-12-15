# Briefing — E2E Testing Track (`sub_orch_e2e_testing_track`)

## Current Phase
- Initializing E2E-1: Spawning 3 parallel Explorers to inspect existing `./bin/zc` CLI surface, stdlib APIs, error codes, syntax rules, docs/CI verifier contracts, and OS memory tooling (`size`/`readelf`/`ru_maxrss`/`/proc`) WITHOUT modifying any files.

## Key Constraints to Uphold Every Iteration
1. Opaque-box ONLY: never import `zclang.*` internals in `tests/e2e_suite/`; invoke `./bin/zc`, `python3 -B scripts/zc_ci_verify.py`, C compilers / `size` / `readelf` / OS process metrics as an end user.
2. Canonical ZC syntax ONLY for positive tests (`:=`, `T[]` mutable slice, `const T[]` read-only slice, `?T`, `T ! E`, `*T`, `switch`, `stop`/`next`, `.`). NOTE: per `PROJECT.md` Architectural Invariant #2, verified compiler rule (`strict_syntax.py` & `zc_ci_verify.py`) uses `T[]` for mutable slices (NO `mut` keyword!), `const T[]` for read-only slices! Explorers must double-check exact `strict_syntax.py` and existing `.zc` examples/tests so every test program uses 100% authentic ZC syntax!
3. Zero working-tree pollution: every test compiles/runs in `tempfile.TemporaryDirectory()` under `/tmp` and cleans up unconditionally.
4. No cheating / no fake passes / no xfail/skip hacks for unimplemented M1–M5 features: tests targeting not-yet-implemented features MUST assert the real contract from `PROJECT.md` and fail honestly until M1–M5 land.
5. Exclusive Write Ownership: ONLY `TEST_INFRA.md`, `TEST_READY.md`, `tests/e2e_suite/*`.
