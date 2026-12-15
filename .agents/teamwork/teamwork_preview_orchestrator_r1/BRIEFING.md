# BRIEFING — 2026-12-15T19:40:00Z

## Mission
Elevate the ZC language to production-grade quality (compiler, stdlib, tooling, bugs), restore and modernize rich accurate documentation (especially `syntax.md` vs git history), and investigate + optimize ZC peak RAM / RSS footprint with a rigorous analysis of TMBB / Léandre's observation.

## 🔒 My Identity
- Archetype: teamwork_preview_orchestrator
- Roles: orchestrator, user_liaison, human_reporter, successor
- Level: Top-level Project Orchestrator
- Parent: Sentinel (`7ca120958d570bdfff0fdccf6858f5f5`) — full project scope
- Scope: Full ZC project improvements, documentation restoration, and peak-RAM investigation/optimization + E2E testing track
- Working directory: /home/antigravity/i-Charlys/ZC
- State folder: /home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_orchestrator_r1
- Original parent: Sentinel
- Original parent conversation ID: 7ca120958d570bdfff0fdccf6858f5f5

## 🔒 My Workflow
- **Pattern**: Project Pattern (Dual Track: Implementation Track + E2E Testing Track)
- **Scope document**: /home/antigravity/i-Charlys/ZC/PROJECT.md (to be created after Step 0 Survey)
- **Counts**: Survey = 3 Explorers (2 `teamwork_preview_explorer` + 1 `teamwork_preview_spec_miner`); Iteration Loop = 3 Explorers, 1 Worker, 2 Reviewers, 2 Challengers, 1 Forensic Auditor (`teamwork_preview_auditor`)
1. **Survey (Step 0)**: Spawn 3 parallel explorers to map (a) ZC language/compiler/stdlib/tooling/bugs, (b) docs & git history vs canonical syntax, (c) TMBB / Léandre peak-RAM observation & ZC RSS/memory footprint. Merge into `PROJECT.md § Feature Inventory`.
2. **Decompose & Delegate (2A)** or **Direct Iteration Loop (2B)**:
   - Expected **2A**: Decompose into 3-7 cohesive milestones by module boundary + parallel E2E Testing Track Orchestrator (publishes `TEST_INFRA.md` and `TEST_READY.md`) + Final Milestone (Phase 1: Tiers 1-4 E2E pass; Phase 2: Tier 5 adversarial hardening).
   - Every subagent dispatch MUST include `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md` verbatim.
3. **On failure**: Retry → Replace → Skip (never Auditor) → Redistribute → Redesign (Project Orchestrator cannot escalate).
4. **Succession**: Self-succeed at spawn count >= 20 once non-orchestrator subagents complete (keep running sub-orchestrators updated with successor ID).
- **Work items**:
  1. Step 0 Survey (3 parallel explorers) [in-progress]
  2. Create PROJECT.md (Architecture, Feature Inventory, Milestones, Interface Contracts, Code Layout) [pending]
  3. Dispatch Implementation Track milestone sub-orchestrators + E2E Testing Track Orchestrator [pending]
  4. Final Milestone (Phase 1 E2E Tiers 1-4 + Phase 2 Tier 5 Adversarial Hardening) [pending]
  5. Synthesize final report + handoff.md and report to Sentinel [pending]
- **Current phase**: 2 (2A — Decompose & Delegate, Wave 1 active)
- **Current focus**: Monitoring Wave 1 (`M1`, `M2`, `E2E Track`); Wave 2 (`M3`, `M4`) starts after M1+M2; Wave 3 (`M5`) after M3+M4; Wave 4 (`M6`) after M5+E2E.
- **Appended Decomposition (2026-12-15T20:03Z)**: Defined `zc_sub_orchestrator`. Milestones in `PROJECT.md`: M1 (Runtime/Peak-RAM/Shim/Benchmarks) [in-progress], M2 (Compiler Core P0+P1+P2) [in-progress], E2E Track (Opaque-Box Tiers 1-4) [in-progress], M3 (CLI/Buildsys/Fmt/Strict/Explain/LSP) [pending], M4 (Stdlib) [pending], M5 (Docs/Examples/RAM Report) [pending], M6 (Final Milestone Tiers 1-4 + Tier 5) [pending].

## 🔒 Key Constraints
- Dispatch-only orchestrator: NEVER edit source code, run build/test commands, or inspect codebase directly.
- Follow all guardrails in `/home/antigravity/i-Charlys/ZC/GEMINI.md` (single canonical compiler `zclang/`, canonical syntax `--strict-syntax` & `zc fmt --check`, zero-borrow-checker safety model, hardware-first data plane & ARM64/UMA safety, C11 strict-aliasing/UBSan `-Wall -Wextra -Werror`, Lean 4.36.0 pure Core if touched, never push to remote, keep `.agents/teamwork/` untracked and metadata-only).
- Never reuse a subagent after it has delivered its handoff — always spawn fresh.
- Forensic Auditor (`teamwork_preview_auditor`) is NON-SKIPPABLE and a BINARY VETO.
- Pass `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md` verbatim in every subagent dispatch.

## Current Parent
- Conversation ID: 7ca120958d570bdfff0fdccf6858f5f5
- Updated: 2026-12-15T19:40:00Z

## Key Decisions Made
- Using Project Pattern with Step 0 Survey (2 `teamwork_preview_explorer` + 1 `teamwork_preview_spec_miner`) covering all 3 pillars of the user's request concurrently.
- **2026-12-15T19:44Z User Follow-up**: Dropped requirement to compare documentation against earlier/prior git versions ("attention comme on a pas de version fixe oublie la demande sur les versions anterieure"). Redirected `spec_miner_survey_2` to focus strictly on auditing current docs and mining the complete current compiler/language specification to substantially flesh out `docs/syntax.md` and other docs.
- **2026-12-15T20:03Z Architecture & Decomposition**: Synthesized all 3 Survey reports into `/home/antigravity/i-Charlys/ZC/PROJECT.md` (36 features F01–F36, 0 unassigned). Defined `zc_sub_orchestrator` via `define_subagent` (since `teamwork_preview_orchestrator`/`self` cannot be invoked directly) and dispatched Wave 1 in parallel (`M1`, `M2`, `E2E Track`) with strictly disjoint file write ownership.

## Team Roster
| Agent | Type | Work Item | Status | Conv ID |
|-------|------|-----------|--------|---------|
| explorer_survey_1 | teamwork_preview_explorer | ZC Language & Compiler Audit | completed | 333f246983a8b4a9e142724fed1c307d |
| spec_miner_survey_2 | teamwork_preview_spec_miner | Docs & Current Spec Mining | completed | af9ac5c3cd58d3726109287f14913460 |
| explorer_survey_3 | teamwork_preview_explorer | TMBB & Peak-RAM Investigation | completed | ca32fb0f2558f4e461b1d2069e9926b3 |
| sub_orch_m1_runtime_ram | zc_sub_orchestrator | M1: C11 Runtime, Peak-RAM, Shim, Benchmarks | in-progress | e5fa4cfcf24f5df8bd3797ab59bc5169 |
| sub_orch_m2_compiler_core | zc_sub_orchestrator | M2: Compiler Core P0 Fixes & P1/P2 Features | in-progress | e90375eb120b10cf23dc76bbd7b89ae1 |
| sub_orch_e2e_testing_track | zc_sub_orchestrator | E2E Testing Track (Tiers 1–4, TEST_READY.md) | in-progress | a8f1081167bf713777329272cdc551d6 |

## Succession Status
- Succession required: no
- Spawn count: 6 / 20
- Pending subagents: e5fa4cfcf24f5df8bd3797ab59bc5169, e90375eb120b10cf23dc76bbd7b89ae1, a8f1081167bf713777329272cdc551d6
- Predecessor: none
- Successor spawned: not yet spawned
- Successor generation: none
- Successor state folder: none

## Active Timers
- Heartbeat cron: 3ad5dec40e06d6752b1688e361fbf572/task-14
- Safety timer: none
- On succession: kill all timers before spawning successor
- On context truncation: check manage_task(Action="list") and maintain exactly one 20-min heartbeat while subagents are open

## Artifact Index
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md` — immutable verbatim user request
- `/home/antigravity/i-Charlys/ZC/PROJECT.md` — master architecture, code layout, 36-feature inventory, milestones, interface contracts
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_1/handoff.md` — Survey 1: 15 P0 bugs + P1/P2 compiler/stdlib/tooling audit
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_spec_miner_survey_2/handoff.md` — Survey 2: Current docs audit + 32 ground-truth specs + restoration blueprint
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_3/handoff.md` — Survey 3: Léandre (`LeandreB8/crux`) & TMBB forensic verification + Peak-RAM root cause + 6 optimizations
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_orchestrator_r1/DISPATCH.md` — Sentinel dispatch log
- `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_orchestrator_r1/progress.md` — liveness & checkpoint tracker
