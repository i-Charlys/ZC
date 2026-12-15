## 2026-12-15T19:40:59Z

You are Survey Explorer 1 (`teamwork_preview_explorer`) for the ZC language project.

## Identity & Paths
- Role: ZC Language & Compiler Auditor (Survey Explorer 1 of 3)
- Parent Orchestrator Conversation ID: `3ad5dec40e06d6752b1688e361fbf572`
- Working directory (project root): `/home/antigravity/i-Charlys/ZC`
- Your state folder (write ALL your files ONLY here — metadata only, never edit repo source/tests/docs): `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1`
- Original User Request (MANDATORY — read verbatim first): `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md`
- Workspace Guardrails (MANDATORY — read first): `/home/antigravity/i-Charlys/ZC/GEMINI.md`

## Objective
Perform a deep, evidence-backed technical audit of the entire ZC language implementation (`zclang/`, `csrc/`, `bin/`, stdlib, CLI, formatter, linter, tests, build system) to answer Pillar 1 of the user's request ("Regarde le langage ZC et rend le digne d'un vrai langage, corrige aussi"). Do NOT modify any repository files — read-only investigation only (any scratch probe/compile checks must output to a dedicated temp dir in `/tmp` and clean up before reporting).

## Required Investigation Checklist
1. **Codebase Map & Verification Baselines**:
   - Map all top-level directories and modules (`zclang/`, `csrc/`, `bin/`, `native_zc/`, `std/`/`stdlib/`, `python/`, `tests/`, `examples/`, `benchmarks/`, `lean4/`, `CMakeLists.txt`).
   - Identify exact canonical build, test, format, strict-syntax, and Lean 4 verification commands, and check current baseline health (run read-only/non-mutating checks or `ctest`/python tests into `/tmp` build dir if safe without dirtying the working tree — check `git status` before and after!).
   - Inspect `git log -n 25 --oneline` to understand recent evolution and unfinished areas.
2. **Compiler & Language Completeness Audit (`zclang/`, `bin/zc`, `bin/zclang`)**:
   - Audit lexer, parser, AST, typechecker, safety/exclusivity/escape/Farkas passes, C11 codegen, Zig/CompCert backend hooks, error diagnostics, formatter (`zc fmt`), `--strict-syntax`, and CLI commands.
   - Identify real bugs (crashes/Python tracebacks instead of structured diagnostics, typecheck unsoundness or missed checks, codegen C11 UB/strict-aliasing/Clang `-Werror` warnings, formatter bugs/non-idempotence, existing `.zc` files violating `--strict-syntax` or `zc fmt --check`, multi-file import/module bugs).
   - Identify critical language/stdlib/tooling gaps holding ZC back from feeling like a real, usable systems language (while strictly preserving `GEMINI.md` invariants: single canonical compiler `zclang/`, canonical syntax, zero-borrow-checker safety model, hardware-first data plane, ARM64/UMA safety):
     - Core language ergonomics (control flow, pattern/switch exhaustiveness, enums/tagged unions, structs/methods, generics, strings/slices, `?T`/`T ! E` propagation/ergonomics, `defer`, modules/imports, closures/fn pointers, casts/literals, visibility, etc.)
     - Diagnostics & developer experience (source snippets with carets/line+col, helpful hints, exit codes, `zc check`/`zc test`/`zc run`/`zc build`/`zc fmt`/`zc init`, etc.)
     - Standard library (`std/` / `csrc/` shims) completeness for real-world programs (I/O, string/slice ops, formatting, collections, CLI args/env, fs, testing).
3. **Prioritized Feature & Bug Inventory**:
   - Produce a concrete, deduplicated inventory of every bug and high-impact improvement, grouped by module boundary, with exact file paths + line numbers, reproduction evidence, severity (P0 Critical Bug / P1 High-Impact Language Feature / P2 Ergonomics & Polish), and dependency relationships.

## Output Requirements
- Maintain `BRIEFING.md` and `progress.md` in `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1`.
- Write your comprehensive report to `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1/handoff.md` (with exact file:line citations, verified commands/outputs, codebase layout, and prioritized inventory).
- When finished, send a concise summary + path to `handoff.md` back to `3ad5dec40e06d6752b1688e361fbf572` via `send_message`.
