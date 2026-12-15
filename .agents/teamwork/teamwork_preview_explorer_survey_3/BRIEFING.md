# BRIEFING — 2026-12-15T19:56:00Z

## Mission
Investigate Pillar 3: verify "TMBB" and "Léandre", audit ZC's architectural and empirical Peak RAM/RSS footprint vs C and Rust, evaluate "average peak RAM" as a standalone metric, and propose concrete, legitimate Peak-RAM improvements for ZC.

## 🔒 My Identity
- Archetype: explorer (`teamwork_preview_explorer`)
- Roles: TMBB & Peak-RAM Investigator (Survey Explorer 3 of 3)
- Working directory: `/home/antigravity/i-Charlys/ZC`
- State folder: `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_3`
- Original parent: `3ad5dec40e06d6752b1688e361fbf572`
- Milestone: Survey Phase — Pillar 3 Investigation

## 🔒 Key Constraints
- Read-only investigation — do NOT modify any repository files (`ZC` or sibling repos).
- Write metadata/reports ONLY inside `/home/antigravity/i-Charlys/ZC/.agents/teamwork/teamwork_preview_explorer_survey_3`.
- Clean up any temporary scratch directories before handoff.
- Strictly verify unfamiliar technical terms ("TMBB", "Léandre") via web/repo search before assuming typos or guessing.
- Follow `GEMINI.md` honesty and brutal benchmarking guardrails.

## Current Parent
- Conversation ID: `3ad5dec40e06d6752b1688e361fbf572`
- Updated: 2026-12-15T19:56:00Z

## Investigation State
- **Explored paths**:
  - `ORIGINAL_REQUEST.md`, `GEMINI.md`, `README.md`, `docs/ultra_memory.md`
  - `benchmarks/zc_vs_c_vs_rust.py`, `stdlib/std/{io,vmem,json}.zc`
  - `csrc/{zclang_std_shim.c,zclang_std_shim_inline.h,zc_vmem.h,zc_boot_arena.h,zc_dataplane.h,zc_par_for.h,zc_ultra_mem.h,zc_region_dps.h,zc_bipolar_zipper_logaara.h,zc_multi_bipolar.h,zc_inplace_mutation.h,zc_packed_compact.h,zc_vm_graph.h,zclang_rt.h}`
  - `zclang/{driver.py,codegen_c11.py,mem_budget.py}`
  - Public GitHub repo `LeandreB8/crux` (`README.md`, `docs/benchmarks.md`, `docs/architecture.md`, `benchmarks/run_benchmarks.py`, `benchmarks/src/*.{c,crx,zc,rs}`, `src/{main.c,codegen.c}`)
- **Key findings**:
  - Léandre = Léandre Baudet (`LeandreB8`, L3 Info Le Mans Univ.), creator of **Crux** (`https://github.com/LeandreB8/crux`), directly benchmarking Crux vs C/C++/Rust/ZC (`../charles/zc/bin/zclang`). "TMBB" not found publicly anywhere (strictly flagged as unverified publicly).
  - 69.94% (`+1,650 Ko`) of ZC's higher average RSS in `LeandreB8/crux/docs/benchmarks.md` is `hashmap.zc` hardcoding `CAP=262,144` (2× C/Crux's `131,072` for 77,721 unique keys). Using `131,072` beats Crux by `-1,158 KB`; using ZC `SwissMap` ties at 77.7k keys and beats Crux by `-47.6%` (`3,744` vs `7,140 KB`) at 100k keys.
  - 30.06% (`+709 Ko` across 5 small tests, where Crux also beats raw C) is `zc_std_print_i64` calling `printf()` (`csrc/zclang_std_shim.c:250`) vs Crux's `fwrite()`: 0 B extra private `USS`/`RssAnon`, +32 KB shared `libc.so.6` `RssFile` quantized to `+128 KB` `ru_maxrss`.
  - Real ZC RAM/RSS issues found & scoped: `zc_std_print_i64` `printf`, monolithic `8.29 MiB` `.bss` `zclang_std_shim.c` leaking into `--emit-lib` & inflating `--flto` compiler RSS to `87 MB`, `ZcSwissMap` dual-`mmap` + global spinlock, eager `memset` in `zc_fbip_slab_init`/`zc_pack_init`/`C1`, forced 128 B align in `ZcBootArena`, static `.bss` retention on scope exit, and missing RSS/`MiB·s` metrics in `benchmarks/zc_vs_c_vs_rust.py`.
- **Unexplored areas**: None within Pillar 3 scope (cross-OS macOS/Windows empirical RSS noted as caveat).

## Key Decisions Made
- Built `LeandreB8/crux` cleanly in scratch dir and profiled unmodified binaries with zero-perturbation `ptrace(PTRACE_O_TRACEEXIT)` + Léandre's exact `crx_measure` (`wait4`), then deleted entire scratch dir and verified clean `git status`.
- Completed hard handoff report (`handoff.md`) and ready to notify parent orchestrator.

## Artifact Index
- `.agents/teamwork/teamwork_preview_explorer_survey_3/DISPATCH.md` — Dispatch log
- `.agents/teamwork/teamwork_preview_explorer_survey_3/progress.md` — Liveness heartbeat (completed)
- `.agents/teamwork/teamwork_preview_explorer_survey_3/handoff.md` — Final 5-component investigation report (complete)
