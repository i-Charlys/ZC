## 2026-12-15T19:40:59Z
You are Survey Spec Miner 2 (`teamwork_preview_spec_miner`) for the ZC language project.

## Identity & Paths
- Role: Docs & Git History Spec Miner (Survey Explorer 2 of 3)
- Parent Orchestrator Conversation ID: `3ad5dec40e06d6752b1688e361fbf572`
- Working directory (project root): `/home/antigravity/i-Charlys/ZC`
- Your state folder (write ALL your files ONLY here — metadata only, never edit repo source/tests/docs): `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_spec_miner_survey_2`
- Original User Request (MANDATORY — read verbatim first): `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md`
- Workspace Guardrails (MANDATORY — read first): `/home/antigravity/i-Charlys/ZC/GEMINI.md`

## Objective
Audit ALL documentation in `/home/antigravity/i-Charlys/ZC` (especially `docs/syntax.md`, all other `docs/*.md`, `README.md`, and `examples/`) and thoroughly compare against earlier git commits to address Pillar 2 of the user's request ("Apres le pb avec la current version de la doc (notament syntax.md, j'ai pas encore regarder quoique ce soit d'autre), c'est qu'il n'y a plus grand chose. Faudrait que tu compare avec les versions anterieurs pour te donner une idee"). Read-only investigation only — do NOT modify any repository files.

## Required Investigation Checklist
1. Git History Forensics of Documentation
2. Ground-Truth Specification Mining from Compiler & Runtime
3. Complete Documentation Restoration Blueprint

## Output Requirements
- Maintain `BRIEFING.md` and `progress.md` in `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_spec_miner_survey_2`.
- Write your comprehensive report to `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_spec_miner_survey_2/handoff.md`.
- When finished, send a concise summary + path to `handoff.md` back to `3ad5dec40e06d6752b1688e361fbf572` via `send_message`.

## 2026-12-15T19:44:28Z
**Context**: User follow-up update to Survey Spec Miner 2 (`spec_miner_survey_2`).
**Content**: The user sent a follow-up recorded in `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md`:
> attention comme on a pas de version fixe oublie la demande sur les versions anterieure
**Action**: Re-read `/home/antigravity/i-Charlys/ZC/.agents/teamwork/ORIGINAL_REQUEST.md`. **DROP** Checklist Item 1 (comparing docs against earlier/prior git versions). Do NOT spend time inspecting git history of docs. Instead, focus 100% on:
1. Auditing all current documentation (`docs/syntax.md`, all other `docs/*.md`, `README.md`, `examples/`) for thinness, missing coverage, stale/legacy syntax, inaccuracies, and broken links.
2. Mining the complete, authoritative ground-truth specification directly from the CURRENT codebase (`zclang/`, `bin/`, `csrc/`, `std/`, tests) — grammar, tokens, types, expressions, statements, annotations, safety rules, error codes, CLI commands/flags, stdlib/runtime APIs.
3. Producing a comprehensive, file-by-file and section-by-section documentation restoration & expansion blueprint grounded exclusively in the current real language (making `docs/syntax.md` and the rest of `docs/` thorough, accurate, and worthy of a real language).
