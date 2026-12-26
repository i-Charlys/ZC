# The ZC CLDSM Paradigm: Certified Linear Dual-Semiring Machine

> **Architectural Manifesto** — Uniting ZC's pure Lean 4.36.0 Core proof library (0 imports, 0 warnings, 0 `sorry`, standard axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$) with its zero-malloc, strict ISO C11 hardware-first data-plane engines.

---

## 1. The Hidden Lock & The 4-Tuple Invariant State

### The Hidden Lock Shattered: Unconstrained Single-Algebra Erasure

Classical systems and AI stacks compress every computation into **one unconstrained algebra** and **erase its structural witness** before execution:

- **Tropical/neural layers** (`max`, ReLU, Top-$K$) lack additive inverses, blocking DBSP incrementalization ($I(D(s)) = s$) and forcing full $O(mn)$ recomputation on sparse state deltas.
- **Linear/ring kernels** (GEMV, NTT, PolyMAC) ignore the distinct arithmetic places of silicon ($\mathbb{Z}_2$ word/cache-set math, $\mathbb{R}$ reciprocal division, $\mathbb{F}_p$ modular transforms), paying hardware-divider stalls and set-associative cache thrashing.
- **Resource ownership** is either erased (C/C++ UAF, aliasing UB, silent leaks) or outsourced to GC and deep copies, while **cryptographic integrity** is bolted on post-hoc via full-buffer rescans.

**CLDSM (Certified Linear Dual-Semiring Machine)** shatters *Unconstrained Single-Algebra Erasure* by keeping **four coupled algebraic invariants** alive across every discrete data-plane transition $t \to t+1$ (strictly separating cold control-plane setup from a 0-syscall, 0-`malloc` hot path):

$$\Sigma_t = \Big(\; s_t \in \mathcal{A},\quad (\sigma_t,\, \mathbf{s}_t \ge 0),\quad \rho_t \in \mathbb{N}^P \hookrightarrow K_0(\mathbb{N}^P),\quad \pi_t \in \mathcal{A}_{\text{fold}} \;\Big)$$

| State Component | Algebraic Carrier | Hardware / C11 Realization | Certified Transition Invariant |
| :--- | :--- | :--- | :--- |
| $s_t \in \mathcal{A}$ | Abelian group / commutative ring Z-sets ($\mathbb{Z}$, $\mathbb{Z}_p[X]/(X^N \pm 1)$, sub-1-bit linear operators) | [`csrc/zc_cldms.h`](../csrc/zc_cldms.h), [`csrc/zc_dbsp.h`](../csrc/zc_dbsp.h), [`csrc/zc_subbit_codec.h`](../csrc/zc_subbit_codec.h) | Exact incremental updates $s_{t+1} = s_t + \Delta s_t$ with zero heap allocation and caller-owned scratch |
| $(\sigma_t, \mathbf{s}_t \ge 0)$ | Tropical chamber bit $\sigma_t \in \{0,1\}^m$ + Farkas slack $\mathbf{s}_t = (2\sigma_t - 1)\odot \mathbf{z}_t \ge 0$ | `ZcTropDbspLayer` ([`csrc/zc_cldms.h`](../csrc/zc_cldms.h)), Wall-4 Farkas/CG verifier ([`zclang/neurosym.py`](../zclang/neurosym.py)) | Intra-chamber tropical steps act as linear ring homomorphisms; wall flips resolve in exact closed form |
| $\rho_t \in \mathbb{N}^P \hookrightarrow K_0$ | Resource monoid $\mathbb{N}^P$ embedded into Grothendieck group $K_0(\mathbb{N}^P) = \mathbb{Z}^P$ | `linear struct`, `ZcKvPool` CoW refcounts ([`csrc/zc_ai_infer.h`](../csrc/zc_ai_infer.h)), `ZcStateTable` ([`csrc/zc_table_state.h`](../csrc/zc_table_state.h)) | Exact page/row conservation (zero leaks, zero UAF, in-place mutation iff $\text{refcnt} = 1$) |
| $\pi_t \in \mathcal{A}_{\text{fold}}$ | Dual-RNS keyed PolyMAC tags + bilinear cross-term folding accumulator | `ZcPolyMacTag`, `ZcRingDelta`, `zc_cldms_bilinear_fold_verify` ([`csrc/zc_cldms.h`](../csrc/zc_cldms.h)) | $O(\text{nnz})$ incremental authentication & shard-order-independent algebraic folding |

```
  Control Plane (cold setup: Arena / Vmem / sealed memfd / precomputed Montgomery & twiddle tables)
  ═════════════════════════════════════════════════════════════════════════════════════════════════
  Data Plane Hot Path (0 syscalls, 0 malloc, 0 hardware DIV, caller-owned scratch):
     Sparse Δx ──▶ [Bridge 1: Tropical-Ring DBSP + Farkas Slack (σ_t, s_t ≥ 0)] ──▶ Δy
        │                                                                            │
        ├──▶ [Bridge 2: Adelic 3-Place Silicon (2-adic Hensel/Mont, Magic-Div, NTT/WHT/XOR)]
        ├──▶ [Bridge 3: Sub-1-Bit Operators (BitNet/FP4/VQ05/LittleBit-2 + ZcLinearOp)]
        ├──▶ [Bridge 4: K_0(N^P) = Z^P CoW KV-Cache & Linear In-Place Purity (ρ_t)]
        └──▶ [Bridge 5: Dual-RNS PolyMAC + DBSP/IVC Bilinear Folding + Anti-TOCTOU SHM (π_t)]
```

---

## 2. The 5 Unified Bridges

### Bridge 1 — Chamber-Conditioned Tropical-Ring DBSP

ReLU ($y_i = \max(0, z_i)$) lives in the tropical semiring $(\mathbb{Z} \cup \{-\infty\}, \max, +)$, which has no subtraction and therefore breaks classical DBSP ($I(D(s)) = s$). CLDSM pairs every neuron's pre-activation $z_i$ with its active chamber $\sigma_i \in \{0,1\}$ and non-negative **Farkas slack certificate** $s_i = (2\sigma_i - 1)z_i \ge 0$:

- **Intra-chamber ($s_{\text{try}} = s_i + (2\sigma_i - 1)\Delta z_i \ge 0$)**: the tropical update collapses to an exact linear ring homomorphism $\text{relu}(z_i + \Delta z_i) - \text{relu}(z_i) = \sigma_i \Delta z_i$.
- **Wall crossing ($s_{\text{try}} < 0$)**: the chamber flips ($\sigma_i' = 1 - \sigma_i$), Farkas slack reflects strictly positively ($s_i' = -s_{\text{try}} > 0$), and the output hinges in exact closed form ($0 \to 1$: $\Delta y_i = \Delta z_i - s_i$; $1 \to 0$: $\Delta y_i = -s_i$).
- **Wall-4 Static Contracts**: the same cleared-denominator Farkas dual witness $(p \ge 0, q > 0)$ plus Chvátal-Gomory integer cuts ($\langle a, x \rangle \le \lfloor \langle p, b \rangle / q \rfloor$) powers static contract elision and zero-float CEGIS synthesis (`zc synth`).
- **Lean 4.36.0 Proofs**:
  - [`lean4/ZcCldsmAlgebra.lean`](../lean4/ZcCldsmAlgebra.lean): `tropical_dbsp_intrachamber_exact`, `tropical_dbsp_wall_crossing_0_to_1`, `tropical_dbsp_wall_crossing_1_to_0`.
  - [`lean4/ZcDbspAlgebra.lean`](../lean4/ZcDbspAlgebra.lean): `dbsp_integrate_differentiate`, `dbsp_differentiate_integrate`, `dbsp_linear_incremental`, `dbsp_bilinear_leibniz_join`, `zsetEquiJoin_bilinear`, `dbsp_chain_rule`, `snapshot_diff_patch_roundtrip`.
  - [`lean4/ZcContractCert.lean`](../lean4/ZcContractCert.lean): `farkas_upper_sound`, `cgCut_sound`, `checkCgCutCert_sound`, `inductive_inv_sound`, `decreases_terminates`, `contract_chain_sound`, `contract_farkas_elision_sound`.
- **Runtime**: `ZcTropDbspLayer` / `zc_trop_dbsp_step_sparse` ([`csrc/zc_cldms.h`](../csrc/zc_cldms.h)), [`csrc/zc_dbsp.h`](../csrc/zc_dbsp.h), [`stdlib/std/ring_algebra.zc`](../stdlib/std/ring_algebra.zc), [`stdlib/std/dbsp.zc`](../stdlib/std/dbsp.zc).

### Bridge 2 — Adelic 3-Place Silicon Arithmetic

CLDSM unifies division-free integer math, conflict-free cache/SRAM layouts, modular arithmetic, and orthogonal transforms across the **three arithmetic places of $\mathbb{Q}$**:

1. **2-adic place ($\mathbb{Z}_2$ — word & cache-set bijections)**: Every odd integer is a unit in $\mathbb{Z}/2^k\mathbb{Z}$. Constructive bit-by-bit Hensel lifting (`oddInvPow2`) and quadratic Newton-Hensel lifting ($x_{k+1} = x_k(2 - p x_k)$) simultaneously certify **odd-cache-line SoA strides** (100% uniform set-associative cache coverage) and **division-free 32-bit Montgomery reduction** (`zc_odd_inv_u32`, `zc_odd_inv_u64`, `ZcMont32Ctx`, `zc_mont32_reduce`: $m = (a \cdot p_{\text{neg\_inv}}) \bmod R \implies (a + m p) \bmod R = 0$, zero `DIV`, zero `__int128`).
2. **Archimedean place ($\mathbb{R}$ — reciprocal floor division)**: Exact Granlund–Montgomery / Barrett-family 32-bit mul-shift and 33-bit add-shift division across all $x < 2^{32}$ (20 protocol/media divisors) plus 6 conflict-free SoA stride profiles (`< 2*L` minimal padding), emitted directly from Lean into SHA-256 verified [`csrc/zc_magic_div_gen.h`](../csrc/zc_magic_div_gen.h).
3. **Finite-prime places ($\mathbb{F}_p$) & $\mathbb{Z}_2^k$ transforms**: Cyclic $\mathbb{Z}_p[X]/(X^N - 1)$ and negacyclic $\mathbb{Z}_p[X]/(X^N + 1)$ radix-2 Montgomery NTT over BabyBear ($p = 15\cdot 2^{27}+1 = 2013265921, g = 31$) and KoalaBear ($p = 127\cdot 2^{24}+1 = 2130706433, g = 3$); **0-mul Walsh-Hadamard** (`zc_wht_i64`, exact involution & Parseval conservation); and **0-padding XOR-involution SRAM bank swizzling** (`zc_xor_swizzle`: $(c \oplus r) \oplus r = c$).
- **Lean 4.36.0 Proofs**:
  - [`lean4/ZcCldsmAlgebra.lean`](../lean4/ZcCldsmAlgebra.lean): `adelic_hensel_newton_step`, `adelic_hensel_newton_step_mod`, `montgomery_reduction_divisible`, `montgomery_reduction_congruent`, `xor_swizzle_involution`, `xor_swizzle_col_bijective`, `wht_2pt_involution`, `wht_2pt_parseval`.
  - [`lean4/ZcAlgebraicLayout.lean`](../lean4/ZcAlgebraicLayout.lean): `odd_coprime_pow2`, `oddInvPow2_spec`, `oddInvPow2_lt`, `odd_cacheline_stride_injective`, `odd_cacheline_stride_surjective`, `conflict_free_stride_is_odd_lines`, `aos_soa_read_write_equiv`, `repack_aos_soa_roundtrip`, `brique8_end_to_end_soundness`.
  - [`lean4/ZcMagicDivGen.lean`](../lean4/ZcMagicDivGen.lean): `magic_div_exact_general`, `magic_div_mulhi_shift_exact`, `magic_div_addshift_exact`, `magicEntry_sound`, `all_magic_entries_sound`, `strideEntry_conflict_free_sound`, `all_stride_entries_sound`.

### Bridge 3 — Sub-1-Bit Algebraic Linear Operators

LLM decode is DRAM-bandwidth bound. CLDSM replaces dense FP32 weight matrices with a certified hierarchy of **packed and factorized linear operators** executing directly from compressed bitstreams with zero heap allocation and zero dense materialization:

- **BitNet 1.58-bit (`ZcBitNet158Matrix`)**: Base-3 mixed-radix bijection packing 5 ternary weights $\{-1,0,+1\}$ per byte ($3^5 = 243 \le 256$), executed via branchless sign-mask add/sub GEMV (0 `fmul` in the inner loop).
- **FP4 E2M1 Blackwell (`ZcFp4E2M1Matrix`) & Block `u4` (`ZcU4Group`)**: Tight 2-nibble/byte packing ($16^2 = 256$) with 32-element block scales, NEON/SDOT & AVX2 kernels, and globally optimal Top-2 Sparse MoE routing (`zc_ai_moe_top2_route`).
- **VQ 0.5-bit (`ZcVq05Matrix`)**: 16 weights/byte via a $256 \times 16$ codebook ($64\times$ payload compression vs FP32).
- **NanoQuant / LittleBit-2 (`ZcLittleBitMatrix`, `ZcBitSlicedVec`)**: Multi-factor binary low-rank operator
  $$W \approx \sum_{c=0}^{C-1} \mathrm{diag}(s_r^{(c)})\, B_1^{(c)}\, \mathrm{diag}(s_z^{(c)})\, B_2^{(c)}\, \mathrm{diag}(s_c^{(c)}), \quad B_1^{(c)} \in \{\pm 1\}^{m \times r},\; B_2^{(c)} \in \{\pm 1\}^{r \times n}$$
  evaluated strictly in $O(C r(m+n))$ without materializing $W$ — down to exact `0.25 bpw` ($C=1$) / `0.50 bpw` ($C=2$) at $4096\times 4096, r=512$ — supporting both 0-`fmul` FP32 activations and 64-MAC/word XNOR+popcount bit-sliced activations (`signDot b a = 2 * countEq b a - n`, `zc_littlebit_gemv_xnor_popcnt`).
- **Composable Operator Sum (`ZcLinearOp`)**: Uniform `y = Proved_Core(x) + LittleBit2_Residual(x)` dispatch (`zc_linear_op_apply`) combining any base codec with an optional low-rank binary residual/LoRA.
- **Lean 4.36.0 Proofs**:
  - [`lean4/ZcSubBitCodec.lean`](../lean4/ZcSubBitCodec.lean): `bitnet158_pack_capacity`, `fp4_pack_capacity`, `vq05_compression_ratio`, `ternary5_pack_unpack_roundtrip`, `ternary5_unpack_pack_roundtrip`, `ternary5_unpack_bounds`, `xnor_popcount_dot_identity`, `factorized_matvec_equiv`, `littlebit_scaled_factor_equiv`, `factorized_subbit_storage_strictly_less`, `littlebit_4096_exact_quarter_bpw`, `dual_sign_residual_linearity`, `multifactor_operator_linearity`.
  - [`lean4/ZcAiInferCert.lean`](../lean4/ZcAiInferCert.lean): `u4_pack_unpack_roundtrip`, `u4_unpack_pack_roundtrip`, `u4_nibble_in_range`, `moe_topk_distinct_and_bounded`.
- **Runtime**: [`csrc/zc_subbit_codec.h`](../csrc/zc_subbit_codec.h), [`csrc/zc_ai_infer.h`](../csrc/zc_ai_infer.h), [`stdlib/std/codec.zc`](../stdlib/std/codec.zc), [`stdlib/std/ai_infer.zc`](../stdlib/std/ai_infer.zc).

### Bridge 4 — Grothendieck $K_0(\mathbb{N}^P) = \mathbb{Z}^P$ Linear Resource Conservation & In-Place Purity

Physical resources (KV-cache pages, `linear struct` handles, state-partitioned table rows, caller-owned scratch slabs) form a commutative monoid $(\mathbb{N}^P, +)$ under allocation/fork. Embedding refcount update pairs `CowRefDelta := (inc, dec)` via the **Grothendieck group homomorphism** $\varphi(\text{inc}, \text{dec}) = \text{inc} - \text{dec} \in \mathbb{Z}^P$ embeds memory safety directly into DBSP Z-sets:

- **Zero-copy fork & CoW isolation**: `zc_kv_fork` increments shared prefix page refcounts in $O(\text{num\_pages})$ copying zero KV floats; `zc_kv_append` mutates in place whenever $\text{refcnt} = 1$ (**in-place purity**) and CoW-copies strictly one 16-token tail page when $\text{refcnt} \ge 2$, leaving sibling branches bit-for-bit identical.
- **Exact conservation & AARA bounds**: `zc_kv_release` reclaims a page iff `refcnt` transitions $1 \to 0$ (zero UAF, zero leaks); ZC's `linear struct` + Law of Exclusivity (`E2012`) + static scratch sizing (`zc_kv_pool_required_bytes`, `zc_littlebit_scratch_floats`, `zc_ntt_scratch_u32s`) provide AARA-style zero-malloc bounds without Rust-style `'a` lifetime annotations.
- **Lean 4.36.0 Proofs**:
  - [`lean4/ZcCldsmAlgebra.lean`](../lean4/ZcCldsmAlgebra.lean): `grothendieck_k0_cow_homomorphism` (additive homomorphism, faithful kernel, surjective onto `Int`).
  - [`lean4/ZcAiInferCert.lean`](../lean4/ZcAiInferCert.lean): `kv_fork_cow_isolation`, `kv_refcnt_conservation`.
  - [`lean4/ZcDbspAlgebra.lean`](../lean4/ZcDbspAlgebra.lean): `state_partition_transition_conserves_total`.

### Bridge 5 — Two-Characteristic Rule, Dual-RNS PolyMAC & DBSP $\equiv$ IVC Bilinear Folding

CLDSM enforces the **Two-Characteristic Rule** so algebraic fields match hardware datapaths:

- **Characteristic 2 ($\mathbb{F}_{2^8} / \mathbb{F}_{2^{128}}$ / $\mathbb{Z}_2^k$)**: Carryless `XOR` and binary extensions for bit-level layouts, 0-padding XOR-involution SRAM swizzles, CRC/GCM/Reed-Solomon coding, and Binius-style binary commitments.
- **Odd Prime Characteristic ($\mathbb{F}_p$ RNS-NTT)**: 2-adic smooth primes — Goldilocks ($2^{64}-2^{32}+1$), BabyBear ($15\cdot 2^{27}+1$), KoalaBear ($127\cdot 2^{24}+1$) — supporting exact arithmetic homomorphisms and radix-2 NTTs. Pairing BabyBear $\times$ KoalaBear forms a **62-bit Dual-RNS Keyed Homomorphic PolyMAC** (`ZcPolyMacCtx`, `ZcPolyMacTag`, `ZcRingDelta`) with $O(\text{nnz})$ sparse delta updates and shard-order-independent tag aggregation.

Crucially, **DBSP incremental joins and Nova / LatticeFold IVC folding are instances of a single bilinear identity**:

$$(a + r\,\Delta a)(b + r\,\Delta b) = a b + r(a\,\Delta b + \Delta a\,b) + r^2(\Delta a\,\Delta b)$$

Setting $r = 1$ yields the exact DBSP Leibniz delta-join rule (`(a + da)(b + db) - ab = a*db + da*b + da*db`); setting $r \in \mathbb{F}_p$ to a Fiat-Shamir challenge yields the cross-term folding check (`zc_cldms_bilinear_fold_verify`, `zc_cldms_bilinear_dot_fold_verify`). Across untrusted process boundaries, [`csrc/zc_bridge_shm.h`](../csrc/zc_bridge_shm.h) enforces split-page MMU `RO`/`RW` isolation, read-once/copy-once anti-TOCTOU validation, and sealed `memfd` immutability.

- **Lean 4.36.0 Proofs**:
  - [`lean4/ZcCldsmAlgebra.lean`](../lean4/ZcCldsmAlgebra.lean): `polymac_homomorphic_additive`, `polymac_shard_order_independent`, `bilinear_leibniz_is_ivc_folding`, `bilinear_leibniz_r1_dbsp`.
  - [`lean4/ZcBridgeAntiToctou.lean`](../lean4/ZcBridgeAntiToctou.lean): `split_page_mm_isolation`, `split_page_mm_isolation_trace`, `copy_once_immune_to_toctou`, `copy_once_immune_to_toctou_trace`, `sealed_memfd_immutable_zero_copy`, `sealed_memfd_trace_immutable`, `untrusted_ring_index_sanitized_no_oob`, `frame_encode_validate_roundtrip`, `tampered_frame_rejected`.

---

## 3. Verified ARM64 Benchmark Table

All measurements below are **exact measured runs on Apple M1 ARM64** (strict ISO C11 `-std=c11 -O3`, zero hot-path `malloc`, passing strict `-Wall -Wextra -Werror -Wpedantic` + ASan/UBSan).

| Subsystem & Kernel | Configuration / Size | Baseline | CLDSM / ZC Measured | Speedup / Compression / Throughput | Source |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Tropical-Ring DBSP** `ReLU(W*x)` | `1024×1024`, 1% sparse (`10 nnz`) | `430.71 µs` (dense) | `4.46 µs` (bit-exact) | **`96.63×`** (`52,000 / 2,048,000` wall flips) | `#125` (`test_cldms.py`) |
| **Tropical-Ring DBSP** `ReLU(W*x)` | `1024×1024`, 5% / 10% sparse | `430.71 µs` (dense) | `19.98 µs` / `38.11 µs` | **`21.56×`** / **`11.30×`** (bit-exact) | `#125` (`test_cldms.py`) |
| **Negacyclic NTT** $\mathbb{Z}_p[X]/(X^N+1)$ | `N = 1024`, BabyBear Mont32 | `1246.96 µs` ($O(N^2)$) | `44.45 µs` (bit-exact) | **`28.05×`** (0 hardware `DIV`) | `#125` (`test_cldms.py`) |
| **0-Mul Walsh-Hadamard** (`int64`) | `N = 4096`, in-place add/sub | — | `8.46 µs` | **`3.87 GB/s`** eff / **`92.95 GB/s`** stage R+W | `#125` (`test_cldms.py`) |
| **Dual-RNS PolyMAC** (62-bit) | `N = 1024`, 1% delta (`10 nnz`) | `5.613 µs` (full eval) | `0.020 µs` (bit-exact) | **`277.18×`** (BabyBear + KoalaBear) | `#125` (`test_cldms.py`) |
| **Sub-Bit GEMV: FP4 E2M1** | `1024×1024` (`4.00` / `5.00` bpw) | `190.14 µs` (`4096 KB` FP32) | `117.81 µs` (`640.0 KB`) | **`1.61×`** (`6.4×` RAM, `17.80 GOp/s`) | `#119` (`test_subbit_codec.py`) |
| **Sub-Bit GEMV: BitNet 1.58-bit** | `1024×1024` (`1.60` / `1.63` bpw) | `190.14 µs` (`4096 KB` FP32) | `280.56 µs` (`209.0 KB`) | `0.68×` speed (`19.6×` RAM, 0 `fmul`, `7.47 GOp/s`) | `#119` (`test_subbit_codec.py`) |
| **Sub-Bit GEMV: VQ 0.5-bit** | `1024×1024`, `256×16` CB (`0.50` bpw) | `190.14 µs` (`4096 KB` FP32) | `55.24 µs` (`84.0 KB`) | **`3.44×`** (`48.8×` RAM, `37.96 GOp/s`) | `#119` (`test_subbit_codec.py`) |
| **LittleBit** `C=1 r=128` (f32 / XNOR-1b) | `1024×1024` (`0.25` / `0.32` bpw) | `190.14 µs` (`4096 KB` FP32) | `18.48 µs` / `10.42 µs` (`40.5 KB`) | **`10.29×`** (`113.45 GOp/s`) / **`18.26×`** (`201.35 GOp/s`, `101.1×` RAM) | `#119`, `#122` |
| **LittleBit-2** `C=2 r=128` (f32 / XNOR-4b) | `1024×1024` (`0.50` / `0.63` bpw) | `190.14 µs` (`4096 KB` FP32) | `37.02 µs` / `24.57 µs` (`81.0 KB`) | **`5.14×`** (`56.64 GOp/s`) / **`7.74×`** (`85.37 GOp/s`, `50.6×` RAM) | `#119`, `#122` |
| **Composable `ZcLinearOp`** `VQ05+LB-r32` | `1024×1024` (`0.56` / `0.81` bpw) | `190.14 µs` (`4096 KB` FP32) | `75.65 µs` (`104.1 KB`) | **`2.51×`** (`39.3×` RAM, `27.72 GOp/s`) | `#119`, `#122` |
| **`u4` SDOT GEMV** (1T / 8T) | `2048×2048`, group-32 | `380.8–485.4 µs` (1T) / `223.9–438.4 µs` (8T) | `105.2–109.4 µs` (1T) / `69.2–118.1 µs` (8T) | **`3.48×–4.61×`** (1T) / **`3.23×–3.71×`** (8T), `26.6–45.4` real GB/s (`142.1–242.3` eff-FP32 GB/s, `cos_sim=0.99717`) | `#118`, `#122` |
| **MoE Top-2 of 8 Experts (`u4`)** | `dim=512, hidden=1024` | `369.5–382.6 µs` (Dense 8) | `85.2–85.8 µs` (Sparse Top-2) | **`4.34×–4.46×`** (`75.0%` weights skipped) | `#118`, `#122` |
| **16-Way `ZcKvCache` CoW Fork** | `512`-tok prompt, `dim=512` | `1163.9–1403.9 µs` (`32.00 MiB`) | `0.94 µs` (`2.00 MiB` shared, `3.00 MiB` +1 tok) | **`1239×–1494×`** faster (`16.0×` less RAM) | `#118`, `#122` |
| **Full `u4` Transformer Block** (1T) | `dim=512, hidden=1024, KV=512+64` | — | Dense `0.204 ms/tok` / MoE `0.249–0.252 ms/tok` | **`4,902–4,910 tok/s`** (Dense) / **`3,969–4,020 tok/s`** (MoE) | `#118`, `#122` |
| **Zero-Float Farkas CEGIS** (`zc synth`) | 6 systems fns (`abs_diff`..`clamp_i64`) + `agent-loop` | Manual write + verify | `11–35 ms`/fn; `5 holes` in `16 ms`; loop `20 ms -> 7 ms` | `PROVED_FARKAS` (0 floats); `E2091` `UNSAT_FARKAS` in `1 ms` | `#117`, `#122` |

---

## 4. Certified Module & Proof Index

| Bridge(s) | Pure Lean 4.36.0 Core Module | C11 Data-Plane Header | Zero-`mut` ZC Stdlib Wrapper |
| :--- | :--- | :--- | :--- |
| 1, 2, 4, 5 | [`lean4/ZcCldsmAlgebra.lean`](../lean4/ZcCldsmAlgebra.lean) (19 audited theorems) | [`csrc/zc_cldms.h`](../csrc/zc_cldms.h) | [`stdlib/std/ring_algebra.zc`](../stdlib/std/ring_algebra.zc) |
| 1, 4 | [`lean4/ZcDbspAlgebra.lean`](../lean4/ZcDbspAlgebra.lean) | [`csrc/zc_dbsp.h`](../csrc/zc_dbsp.h), [`csrc/zc_table_state.h`](../csrc/zc_table_state.h) | [`stdlib/std/dbsp.zc`](../stdlib/std/dbsp.zc) |
| 1 | [`lean4/ZcContractCert.lean`](../lean4/ZcContractCert.lean) | Wall-4 static verifier ([`zclang/neurosym.py`](../zclang/neurosym.py)) | `requires`/`ensures`/`synth()` |
| 2 | [`lean4/ZcAlgebraicLayout.lean`](../lean4/ZcAlgebraicLayout.lean), [`lean4/ZcMagicDivGen.lean`](../lean4/ZcMagicDivGen.lean) | [`csrc/zc_magic_div_gen.h`](../csrc/zc_magic_div_gen.h) (SHA-256 generated, wired into [`csrc/zclang_rt.h`](../csrc/zclang_rt.h)) | `soa` / `aosoa` / magic-div |
| 3 | [`lean4/ZcSubBitCodec.lean`](../lean4/ZcSubBitCodec.lean) (19 audited theorems) | [`csrc/zc_subbit_codec.h`](../csrc/zc_subbit_codec.h) | [`stdlib/std/codec.zc`](../stdlib/std/codec.zc) |
| 3, 4 | [`lean4/ZcAiInferCert.lean`](../lean4/ZcAiInferCert.lean) (14 audited theorems) | [`csrc/zc_ai_infer.h`](../csrc/zc_ai_infer.h) | [`stdlib/std/ai_infer.zc`](../stdlib/std/ai_infer.zc) |
| 5 | [`lean4/ZcBridgeAntiToctou.lean`](../lean4/ZcBridgeAntiToctou.lean) (21 audited public theorems) | [`csrc/zc_bridge_shm.h`](../csrc/zc_bridge_shm.h) | [`stdlib/std/bridge.zc`](../stdlib/std/bridge.zc) |

---

## 5. Honesty & 4-Guardrail Boundary Table

ZC enforces a strict **four-guardrail honesty discipline** separating formal kernel proofs, tested runtime engines, commodity-silicon performance, and hard mathematical complexity walls:

| Guardrail | What IS Formally Proved / Delivered Today | What Is NOT Claimed (Honest Boundary) |
| :--- | :--- | :--- |
| **1. Proof vs. Runtime & Stack TCB Separation** | All **8 Lean 4.36.0 Core modules** above compile with 0 imports, 0 warnings, 0 `sorry`, and standard axioms only; [`csrc/zc_magic_div_gen.h`](../csrc/zc_magic_div_gen.h) is emitted directly by Lean, SHA-256 checked, and wired into [`csrc/zclang_rt.h`](../csrc/zclang_rt.h). Hand-written C11 headers (`zc_cldms.h`, `zc_subbit_codec.h`, `zc_ai_infer.h`, `zc_bridge_shm.h`, `zc_dbsp.h`) are verified under `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic` + ASan/UBSan + bit-exact differential tests. | The `zclang` Python frontend/codegen is **not** CompCert-verified, and hand-written C11 headers (outside SHA-256 generated headers) are **not** mechanically extracted from Lean — they are audited and differentially tested against the Lean specifications. Likewise, ZC's AARA and `#[ram_budget]` checks bound source-level frame sizes, while final C-compiler register spills, frame padding, and ABI red-zones remain in the C compiler TCB and should be audited with `-Wstack-usage=<bytes>` (or `-fstack-usage`) on hard real-time targets. |
| **2. Commodity Silicon Today (15–90+ GB/s) vs. Custom ASICs** | Runs **today** on commodity ARM64 (Apple Silicon NEON+SDOT) and x86-64 (AVX2/FMA) CPUs: `u4` GEMV at `26.6–45.4` real GB/s (`142.1–242.3` eff-FP32 GB/s), 0-mul WHT at `92.95 GB/s` stage R+W, Negacyclic NTT (`44.45 µs`), Dual-RNS PolyMAC (`0.020 µs` sparse), Tropical-Ring DBSP (`4.46 µs` at 1% sparse), CoW KV-cache (`0.94 µs` 16-way fork), and LittleBit XNOR (`201.35 GOp/s`). | **Full FHE bootstrapping (L1-resident CKKS/TFHE gate evaluation)** and **zero-unpack ternary/1-bit systolic tensor arrays** require custom ASIC/FPGA silicon. On commodity CPUs, BitNet 1.58-bit LUT unpacking (`0.68×` vs dense FP32 at `1024×1024`) trades compute latency for `19.6×` memory compression until DRAM-bandwidth or specialized-ISA limits dominate. |
| **3. Exponential Worst-Case Crystallization Walls** | Tropical-Ring DBSP is exact and delivers `11.30×–96.63×` speedups when input deltas are sparse (`1%–10%` nnz) and most neurons remain intra-chamber; Farkas/Chvátal-Gomory cuts and CEGIS (`zclang/neurosym.py`) synthesize and prove bounded integer systems functions (`ring_advance`, `safe_sub_sat`, `clamp_i64`, `min_i64`, `max_i64`, `abs_diff`) in `11–35 ms` with exact `UNSAT_FARKAS` rejection (`1 ms`). | Exact crystallization hits **exponential worst-case walls** in: (a) dense/chaotic tropical hyperplane cascades ($O(n^d)$ linear regions — as sparsity $\to 100\%$, Tropical-Ring DBSP converges to dense $O(mn)$ cost); (b) Chvátal-Gomory cut rank and branching CEGIS search space (bounded by deterministic depth/iteration budgets rather than promising universal decidability). |
| **4. Exact Algebra vs. Lossy Quantization & IEEE-754** | Lean 4 theorems over `Int`/`Nat` certify exact integer ring identities, packing bijections, zero-materialization associativity `(S_r B1 S_z B2 S_c) * x = W_factorized * x`, cache-set injectivity, and CoW refcount conservation. Multi-threaded `u4` GEMV is bit-exact (`memcmp == 0`) across 1–8 threads. | Sub-1-bit factorized operators (`VQ05`, `LittleBit`, `u4`) are **lossy approximations** of dense FP32 weight matrices (e.g., `u4` GEMV `cos_sim=0.99717`); Lean certifies exactness of the compressed operator evaluation, **not** zero quantization error vs. FP32. Floating-point SIMD kernels are differentially tested within explicit tolerances or fixed reduction order rather than proved in IEEE-754 real arithmetic. |

---

## 6. Reproducibility & Verification Commands

Every proof, header hygiene gate, ASan/UBSan check, and ARM64 benchmark cited above is reproducible locally with zero external Python packages (stdlib only) and pure Lean 4.36.0 Core:

```bash
# 1. Verify all 8 Lean 4.36.0 Core modules (0 warnings, 0 sorry, standard axioms only)
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
for f in lean4/ZcCldsmAlgebra.lean lean4/ZcSubBitCodec.lean \
         lean4/ZcAiInferCert.lean lean4/ZcDbspAlgebra.lean \
         lean4/ZcBridgeAntiToctou.lean lean4/ZcContractCert.lean \
         lean4/ZcAlgebraicLayout.lean lean4/ZcMagicDivGen.lean; do
  "$LEAN" "$f"
done

# 2. Verify SHA-256 bit-exactness of Lean-generated magic-div & conflict-free stride header
"$LEAN" --run lean4/ZcMagicDivGen.lean --check csrc/zc_magic_div_gen.h

# 3. Run full CLDSM, Sub-1-Bit Codec, u4/CoW KV-Cache, and Neuro-Symbolic CEGIS suites
python3 tests/test_cldms.py
python3 tests/test_subbit_codec.py
python3 -B tests/test_ai_u4_inference.py
python3 tests/test_ai_neurosym.py
```

