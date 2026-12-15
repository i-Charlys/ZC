# Progress — Survey Explorer 3 (TMBB & Peak-RAM Investigator)

Last visited: 2026-12-15T19:56:00Z

## Status
- [x] Read `ORIGINAL_REQUEST.md` and `GEMINI.md`
- [x] Initialize `DISPATCH.md`, `BRIEFING.md`, `progress.md`
- [x] Step 1: Verified "Léandre" (`LeandreB8` / Léandre Baudet, author of `https://github.com/LeandreB8/crux`) and audited "TMBB" (0 local/public PL hits, strictly distinguished as unverified publicly)
- [x] Step 2: Audited `benchmarks/`, `csrc/`, `zclang/codegen_c11.py`, `zclang/driver.py`, `stdlib/`
- [x] Step 3: Ran isolated empirical Peak RSS / `VmHWM` / `RssAnon` / `RssFile` / `PSS` / `USS` / `VmSize` / ELF section / `MiB·s` measurements across `empty`, all 6 `LeandreB8/crux` benchmarks + ablations (`fwrite`, `write`, `131k`, `SwissMap`, `h100k`), representative `benchmarks/zc_vs_c_vs_rust.py` workloads (`B1a`, `B8`, `C1`, `ZcVmemRegion`), `--emit-lib`, and compiler Peak RSS
- [x] Step 4: Quantitative & exact-rational critique of "average peak RAM" as a standalone metric
- [x] Step 5: Identified 6 prioritized, legitimate Peak-RAM improvements with exact `file:line` references
- [x] Step 6: Cleaned scratch directory, verified clean `git status`, updated `BRIEFING.md`, wrote `handoff.md`
- [ ] Step 7: Send concise handoff summary to parent orchestrator (`3ad5dec40e06d6752b1688e361fbf572`)
