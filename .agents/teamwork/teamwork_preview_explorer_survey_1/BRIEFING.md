# BRIEFING — 2026-12-15T19:53:37Z

## Mission
Perform a deep, read-only technical audit of the ZC language implementation (`zclang/`, `csrc/`, `bin/`, `stdlib/`, CLI, formatter, linter, tests, build system) to map the codebase, verify baselines, identify real bugs and language/tooling/stdlib gaps, and produce a prioritized inventory for Pillar 1 ("rend le digne d'un vrai langage, corrige aussi").

## 🔒 My Identity
- Archetype: Explorer (Read-only investigation)
- Roles: ZC Language & Compiler Auditor (Survey Explorer 1 of 3)
- Working directory: `/home/antigravity/i-Charlys/ZC`
- State folder: `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1`
- Original parent: `3ad5dec40e06d6752b1688e361fbf572`
- Milestone: Survey Phase — Pillar 1 Audit

## 🔒 Key Constraints
- Read-only investigation — do NOT modify any repository files (`git status` must stay clean except `.agents/teamwork/`)
- Write ALL state/report files ONLY in `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1`
- Use scratch space at `/home/antigravity/.gemini/jetski/scratch/teamwork_tmp/333f246983a8b4a9e142724fed1c307d` (clean up before handoff)
- Preserve all `GEMINI.md` invariants (single canonical compiler `zclang/`, canonical syntax, zero-borrow-checker safety model, hardware-first data plane, ARM64/UMA safety, Lean 4.36.0 pure Core)

## Current Parent
- Conversation ID: `3ad5dec40e06d6752b1688e361fbf572`
- Updated: 2026-12-15T19:53:37Z

## Investigation State
- **Explored paths**: Full top-level map (`zclang/`, `csrc/`, `bin/`, `stdlib/std/`, `compiler_zc/`, `native_zc/`, `tests/`, `examples/`, `projects/`, `python/`, `scripts/`, `editors/vscode-zc/`, `CMakeLists.txt`, `.github/workflows/zc_ci.yml`, `docs/syntax.md`); audited `lexer.py`, `parser.py`, `ast.py`, `typesys.py`, `typecheck.py`, `comptime.py`, `monomorphize.py`, `qtt_regions.py`, `codegen_c11.py`, `driver.py`, `buildsys.py`, `formatter.py`, `strict_syntax.py`, `errors.py`, `diag_explain.py`, `diag_fix.py`, `doctor.py`, `lsp_server.py`, `csrc/zc_ai_infer.h`, `csrc/test_supercore.c`, `csrc/zclang_std_shim.c`, and stdlib modules.
- **Key findings**:
  - Baseline: Clang 48/48 CTest pass, LSP/fmt/doctor/selfhost/core syntax suites pass, 53/53 `.zc` files pass `zc fmt --check` & `--strict-syntax`; GCC 13.3 fails `test_ai_infer` (`csrc/zc_ai_infer.h:314` `-Werror=stringop-overflow`); `--wrap-malloc-test` fails flaky `test_supercore.c:231`; `test_compiler_core.py:735` crashes without `lean`.
  - 15 verified P0 bugs (TSan data race & `-O2` corruption in `par for` static arrays, ASan stack-use-after-scope in closure slice capture, `.rodata` SEGFAULT via `as_bytes_ptr` const-stripping, dropped `const` on fixed arrays & broken `const Box[i64][]`, `comptime.py:1996` dropping `StructLitExpr.type_args`, closure `&T`/keyword/size-abort bugs, unescaped C keyword struct fields, `switch` const-shadowing/OOB `LitPat`/copy-paste `Block` pattern, swallowed comptime div/shift errors & runtime C11 UB, parser `RecursionError`, missing `isize`, module private-symbol collision & `--strict-syntax` import bypass, broken `impl[T] Box[T]`, 10 TB static BSS SEGFAULT & raw `ld` missing-`main` error).
  - 8 high-impact P1 areas (`defer`, module namespaces, `for x in slice` & `a[1..]`/`a[..n]`, type grouping `(T)`/`??T`/generic enums/`type` alias, `switch` OR/guards/flags & `while true` divergence, `zc check` & `buildsys` parity, canonical diagnostics & `E2008` collision, everyday zero-malloc stdlib completeness) + 6 P2 polish items.
- **Unexplored areas**: Full 376 KB `python/test_zclang_e2e.py` execution; Lean 4 / Zig / CompCert live runs (not installed on VM); Pillars 2 & 3 (handled by Survey Explorers 2 & 3).

## Key Decisions Made
- Completed full read-only audit, cleaned scratch directory, verified `git status` clean, and finalized 5-component `handoff.md`.

## Artifact Index
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1/DISPATCH.md` — Recorded dispatch message
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1/progress.md` — Heartbeat & step log
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1/handoff.md` — Final 5-component Pillar 1 audit report
