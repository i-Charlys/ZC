# Error detection prototypes

Measurements behind `zc ask` (`zclang/ask.py`). Nothing here is part of the compiler.
Run from this directory; none of the results is a claim about code outside what was run.

| Script | What it measures |
| :--- | :--- |
| `finite_proof.py FILE IMPL SPEC` | Proof of equality on a finite input set (GF(2)-affine or wrapping polynomial) |
| `gen_targets.py`, `bench_finite.py` | 12 pairs, injected bugs, proof against random testing |
| `fuzz_classifier.py 60` | The prover's model against the compiled binary |
| `exact.py`, `bench_exact.py` | Decision diagrams and a random Galois-ring point (run `bench_finite.py` first) |
| `corpus.py DIR...`, `corpus_exact.py DIR...` | Share of real functions each engine reads |
| `contracts_corpus.py`, `blindspot.py` | Mutants of functions whose `ensures` is proved |
| `ask_stats.py DIR...` | Number of questions `zc ask` needs |
| `residue.py`, `residue_check.py`, `lift_requires.py` | Proved regions of unproved contracts |
| `ledger.c` | Double-entry sums over a table: detection and cost |

The residue and mutation numbers depend on the contract verifier of main at 0689992,
which has known gaps around loop invariants, `break`, `continue` and `defer`.
