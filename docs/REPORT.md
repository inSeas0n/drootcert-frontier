# DroOtCert: Pure-`Init` Lean `4.37.0` Formal Verification of Oracle-Based Optimal Transport DRO, Fractional-Knapsack Compression & Wasserstein Mean-CVaR

**Author:** Jordan D. Endres (Independent Researcher, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com)) · **AI Verification Assistance:** Gemini 4 Neon xHigh (Antigravity) · **Date:** `2026-12-25` · **Hardware Budget:** `0 B` GPU (`CUDA_VISIBLE_DEVICES='-1'`, Ollama `size_vram == 0`)

> **Independence & Non-Affiliation Disclaimer:** This is independent personal research by Jordan D. Endres with AI assistance from Gemini 4 Neon xHigh. All Lean `4.37.0` proofs, negative controls, exact-rational golden-vector parity checks, and `5/5` independent kernel replays were independently machine-verified. This work is not affiliated with, endorsed by, or sponsored by Guixian Chen, Salar Fattahi, Soroosh Shafiee, University of Michigan, Cornell University, Peyman Mohajerin Esfahani, Daniel Kuhn, TU Delft, EPFL, Springer Nature / Nature Portfolio, Google LLC, Google DeepMind, or Alphabet Inc.

---

## 1. Executive Summary & Two Original Mathematical Contributions

`DroOtCert` is a Pure-`Init` Lean `4.37.0` formal verification campaign (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) paired with a zero-dependency Python standard-library reference engine (`python/droot_engine.py`) certifying the end-to-end theory of oracle-based Optimal Transport Distributionally Robust Optimization (OT-DRO) in Chen, Fattahi, and Shafiee [1] unified with classical Wasserstein DRO Mean-CVaR portfolio optimization in Mohajerin Esfahani and Kuhn [2].

Consuming verbatim vendored `ConstellationCore v1.9.0` (`af9042a`, LF SHA-256 `9b57124608f46be2f360ac83cadcaab0e515cf2583e1e3532508c29244c13db1`, `310,459 B`, `6 / 14` pillars: `RatQ`, `LinAlg`, `FinSum`, `CertComb`, `WireJson`, `BugCert`; `28` canon refs, `0` duplicates, `PIN_VERIFIED`), the proof tower spans `15` positive Lean modules (`14` project-owned + `1` vendored canon), proves **`135`** audited project-owned public theorems (`33` zero-axiom `[]`, `102` `[propext]`), pins **`54`** headline theorems with **`20`** anonymous `example` restatements in `lean/Challenge.lean` across `5/5` independent Lean 4 kernels (`KERNEL_PARANOID`), refutes **`17 / 17`** lowercase negative controls (`lean/neg/neg_01..17_*.lean`), and matches **`144 / 144`** exact-rational golden vectors (`531` scalar comparisons, `r = 1.0`, `0.0` drift) against `python/droot_engine.py`.

Beyond mechanizing the core theorems (`OT-1..OT-10`), `DroOtCert` certifies two original mathematical contributions:

1. **Corrected Piecewise Tangent-Compression Bound & Refutation of the Printed Literal `min` Typo (`OT-9`, Theorem 6 of [1]):** The proof of Theorem 6 in [1] minimizes $`\frac{\zeta_T}{s} + \frac{\kappa s D^2}{2}`$ over $`s \in (0, 1]`$. Because the unconstrained minimizer $`s^\star = \sqrt{2\zeta_T / (\kappa D^2)}`$ exceeds `1` whenever $`2\zeta_T > \kappa D^2`$, the true constrained infimum is **piecewise**: $`D\sqrt{2\kappa\zeta_T}`$ when $`2\zeta_T \le \kappa D^2`$ and $`\zeta_T + \frac{\kappa D^2}{2}`$ when $`2\zeta_T > \kappa D^2`$ — **not** the printed unconditional $`\min\{D\sqrt{2\kappa\zeta_T},\; \zeta_T + \frac{\kappa D^2}{2}\}`$ (which collapses to `0` at $`\kappa = 0`$ even for $`\zeta_T > 0`$, contradicting Remark 5 of [1]). `DroOtCert` proves the unconditional additive bound (`DroOtCert.TangentCompressionAndGate.thm6_unconditional_additive_bound`), exactness at $`\kappa = 0`$ (`DroOtCert.TangentCompressionAndGate.thm6_remark5_exact_at_kappa_zero`), the constructive sqrt-free small-gap quadratic bound via exact rational $`s_0 = G_{\mathrm{tan}} / (\kappa D^2) \in (0, 1]`$ (`DroOtCert.TangentCompressionAndGate.thm6_small_gap_constructive_s0`, `DroOtCert.TangentCompressionAndGate.thm6_corrected_piecewise_bound`), and machine-checked counterexamples refuting the printed `min` (`DroOtCert.TangentCompressionAndGate.thm6_literal_min_typo_refuted` at $`\kappa = 1/100, D = 1, \zeta = 1, G_{\mathrm{tan}} = 1`$ and `DroOtCert.TangentCompressionAndGate.thm6_literal_min_kappa_zero_collapse` at $`\kappa = 0`$).
2. **Exact-Rational Pythagorean Realization of Dual Support Tightness `N + n + 1 > N + 1` (`OT-8`, Lemma 5 & Lemma 14 Eq. 31 of [1]):** Replacing irrational regular-simplex vertices with exact unit-norm Pythagorean vectors $`v_1 = (1, 0), v_2 = (-3/5, 4/5), v_3 = (-3/5, -4/5)`$ and anchored boundary samples $`\hat{z}_1 = (0, 0), \hat{z}_2 = (0, 1), \hat{z}_3 = (0, -1)`$ ($`n = 2, N = 3, M = 4/5, \gamma = 9/10, \epsilon = 1/20, \rho = 1/6`$), `DroOtCert` proves over `RatQ` exact unit norms and separation (`DroOtCert.DualSupportTightness.pythagorean_geometry_verified`), attainment of `91/120` with `6 = N + n + 1 > 4 = N + 1` positive atoms (`DroOtCert.DualSupportTightness.pythagorean_opt_attains_91_120`), uniqueness of the optimal split `(1/6, 1/16, 5/96, 5/96)` (`DroOtCert.DualSupportTightness.pythagorean_unique_optimal_split`), and universal strict suboptimality $`\mathrm{obj}(p) < 91/120`$ of **every** feasible split of $`\hat{z}_1`$ on the anchored Pythagorean candidate support (after Lemma 14's Cauchy-Schwarz efficiency reduction) missing any vertex $`v_k`$ (`DroOtCert.DualSupportTightness.pythagorean_missing_vertex_strictly_suboptimal`, covering all $`\le 5`$-atom and hence all $`\le N + 1 = 4`$-atom supports).

---

## 2. Five-Pillar Pure-`Init` Lean `4.37.0` Architecture (`OT-1..OT-10`)

Every public theorem across all 9 project namespaces is audited in `lean/VerifyAxioms.lean` with `-DwarningAsError=true -Dwarn.sorry=true`. Zero theorems depend on `Classical.choice`, `Quot.sound`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

### 2.1 Per-Module Axiom Breakdown (`135` Public Theorems)

| Module (`lean/DroOtCert/`) | Role / Laws | Public Theorems | Zero-Axiom `[]` | `[propext]` | Forbidden Axioms |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `Spec/CoreSpec.lean` | Tier-1 Normative Spec (`10` specs, `0` orphaned) | `0` | `0` | `0` | `0` |
| `Types.lean` | Transitive Tier-1 Core Types (`5` structs) | `0` | `0` | `0` | `0` |
| `Spec/VectorSchema.lean` | Typed `VectorCat` & `DroGoldenRow` bridge | `2` | `2` | `0` | `0` |
| `RatQBridge.lean` | Constructive `RatQ`/`FinSum`/`LinAlg` algebra (`sumFinQ`) | `75` | `5` | `70` | `0` |
| `OTDualityAndCVaR.lean` | Pillar 1 (`OT-1..OT-2`) | `9` | `4` | `5` | `0` |
| `KnapsackCompression.lean` | Pillar 2 (`OT-3..OT-4`) | `14` | `5` | `9` | `0` |
| `BestResponseGap.lean` | Pillar 3 (`OT-5..OT-6`) | `9` | `5` | `4` | `0` |
| `DualSupportTightness.lean` | Pillar 4 (`OT-7..OT-8`) | `10` | `6` | `4` | `0` |
| `TangentCompressionAndGate.lean` | Pillar 5 (`OT-9..OT-10`) | `12` | `6` | `6` | `0` |
| `Compositional.lean` | 5-Pillar Crown & 10-Slot `BugCert` Summary | `3` | `0` | `3` | `0` |
| `DroOtCert.lean` (root) | Unified Palomar Re-Export Pack | `1` | `0` | `1` | `0` |
| **Total (Project-Owned)** | **All 5 Pillars + Capstone (`OT-1..OT-10`)** | **`135`** | **`33`** | **`102`** | **`0`** |

### 2.2 Theorem-to-Literature Verification Matrix

| Law | Pillar | Literature Anchor | Verified Lean Theorem(s) |
| :---: | :---: | :--- | :--- |
| **`OT-1`** | P1 | [1] Prop. 1 & Eq. 14; [2] Thm. 4.2; Everett [5] | `DroOtCert.OTDualityAndCVaR.kantorovich_weak_duality_general`, `DroOtCert.OTDualityAndCVaR.everett_eps_optimality`, `DroOtCert.OTDualityAndCVaR.bugcert_ot1_disproof` |
| **`OT-2`** | P1 | [2] Cor. 5.1, §7.1 Eq. 50 & Prop. 7.2; Rockafellar–Uryasev [3] | `DroOtCert.OTDualityAndCVaR.mean_cvar_eq50_reformulation`, `DroOtCert.OTDualityAndCVaR.holder_and_simplex_floor_general`, `DroOtCert.OTDualityAndCVaR.equal_weight_unique_attainment`, `DroOtCert.OTDualityAndCVaR.bugcert_ot2_disproof` |
| **`OT-3`** | P2 | [1] Thm. 1 & Thm. 3 | `DroOtCert.KnapsackCompression.knapsack_elimination_obj_eqv`, `DroOtCert.KnapsackCompression.knapsack_elimination_feasible_and_box`, `DroOtCert.KnapsackCompression.bugcert_ot3_disproof` |
| **`OT-4`** | P2 | [1] Thm. 3 (`O(N log N)` Fractional Knapsack) | `DroOtCert.KnapsackCompression.greedyPack_dominates_any_feasible`, `DroOtCert.KnapsackCompression.greedyPack_active_atoms_le_n_plus_1`, `DroOtCert.KnapsackCompression.greedyPack_fracCount_le_one`, `DroOtCert.KnapsackCompression.greedyPack_cost_le`, `DroOtCert.KnapsackCompression.greedyPack_boxFeasible`, `DroOtCert.KnapsackCompression.bugcert_ot4_disproof` |
| **`OT-5`** | P3 | [1] Def. 2, Assumps. 3–4, Thm. 4 | `DroOtCert.BestResponseGap.thm4_distributional_best_response_gap`, `DroOtCert.BestResponseGap.thm4_divided_gap_bound`, `DroOtCert.BestResponseGap.bugcert_ot5_disproof` |
| **`OT-6`** | P3 | [1] Remark 3 (Exploitable BR Trap) | `DroOtCert.BestResponseGap.remark3_all_Qp_best_response_at_zero`, `DroOtCert.BestResponseGap.remark3_exploitable_br_gap`, `DroOtCert.BestResponseGap.bug_ot6_pure_br_plus1_explodes_gap`, `DroOtCert.BestResponseGap.bug_ot6_pure_br_minus1_explodes_gap`, `DroOtCert.BestResponseGap.bugcert_ot6_disproof` |
| **`OT-7`** | P4 | [1] Prop. 2 Eq. 18 & Remark 2 | `DroOtCert.DualSupportTightness.fenchel_conjugate_weak_duality_general`, `DroOtCert.DualSupportTightness.remark2_two_step_recovery_trap`, `DroOtCert.DualSupportTightness.bugcert_ot7_disproof` |
| **`OT-8`** | P4 | [1] Lemma 5 & Lemma 14 Eq. 31 | `DroOtCert.DualSupportTightness.pythagorean_geometry_verified`, `DroOtCert.DualSupportTightness.pythagorean_opt_attains_91_120`, `DroOtCert.DualSupportTightness.pythagorean_unique_optimal_split`, `DroOtCert.DualSupportTightness.pythagorean_missing_vertex_strictly_suboptimal`, `DroOtCert.DualSupportTightness.bugcert_ot8_disproof` |
| **`OT-9`** | P5 | [1] Thm. 5, Thm. 6 (Corrected) & Rem. 5 | `DroOtCert.TangentCompressionAndGate.thm5_restricted_dual_gap_mono`, `DroOtCert.TangentCompressionAndGate.thm6_unconditional_additive_bound`, `DroOtCert.TangentCompressionAndGate.thm6_remark5_exact_at_kappa_zero`, `DroOtCert.TangentCompressionAndGate.thm6_small_gap_constructive_s0`, `DroOtCert.TangentCompressionAndGate.thm6_corrected_piecewise_bound`, `DroOtCert.TangentCompressionAndGate.thm6_literal_min_typo_refuted`, `DroOtCert.TangentCompressionAndGate.thm6_literal_min_kappa_zero_collapse`, `DroOtCert.TangentCompressionAndGate.bugcert_ot9_disproof` |
| **`OT-10`** | P5 | [1] Thms. 3–6 Empirical DRO Gate & Crown | `DroOtCert.TangentCompressionAndGate.checkDroGate_iff_spec`, `DroOtCert.TangentCompressionAndGate.bugcert_ot10_disproof`, `DroOtCert.Compositional.bugcert_all_ten_ot_slots_pass`, `DroOtCert.Compositional.droOtBugSlots_every_slot_ok`, `DroOtCert.Compositional.drootcert_five_pillar_crown`, `DroOtCert.drootcert_frontier_complete_pack` |

### 2.3 Key Proof Techniques (Constructive Pure-`Init` Lean `4.37.0`)

- **Arbitrary-`N` Fractional Knapsack Optimality via Constructive Dual Multiplier (`OT-4`):** Rather than relying on finite exchange-argument indexing or classical well-founded sorting, `DroOtCert.KnapsackCompression.criticalSlope` computes the exact rational LP dual multiplier $`\lambda^\star`$ in one structural pass over `List SortedSlopeItem`. Complementary slackness (`criticalSlope_complementary_slackness`) and exact budget saturation (`criticalSlope_budget_saturation`) immediately yield `DroOtCert.KnapsackCompression.greedyPack_dominates_any_feasible` for arbitrary length $`N`$ with zero `Classical.choice` and zero `Quot.sound`.
- **Sqrt-Free Small-Gap Theorem 6 Proof (`OT-9`):** In the small-gap regime $`2\zeta_T \le \kappa D^2`$ with $`\kappa D^2 > 0`$ and $`G_{\mathrm{tan}} > 0`$, the additive bound implies $`G_{\mathrm{tan}} \le \kappa D^2`$, placing the purely rational step $`s_0 = G_{\mathrm{tan}} / (\kappa D^2)`$ constructively inside $`(0, 1]`$. Multiplying the smoothness-convexity sandwich by $`2\kappa D^2 > 0`$ eliminates $`s_0`$ algebraically to yield $`G_{\mathrm{tan}}^2 \le 2\kappa D^2\zeta_T`$ without irrational square roots.
- **Zero-`sorry` Negative Controls (`17 / 17`):** Seventeen lowercase files `lean/neg/neg_01..17_*.lean` refute every violated law (`OT-1..OT-10`), both Theorem 6 erratum claims, and `Classical.em` axiom leakage (`neg_17_classical_choice_axiom_breach.lean`), while `python/tests/test_drootcert.py` additionally verifies live `sorry` and custom `axiom` rejection in ephemeral `tmp_path` probes under `-D warningAsError=true -D warn.sorry=true`.

---

## 3. Zero-Dependency Python Engine, Golden Parity & 4-Class Red-Team Suite

### 3.1 Pure-Stdlib Engine & Exact Golden Parity (`144 / 144`, `r = 1.0`)

`python/droot_engine.py` implements Algorithms 1–5 (`PairEval`, `InnerSolver`, `LocalEval`, `BudgetEval`, `MasterEval`), Theorem 3 $`O(N \log N)`$ Fractional Knapsack $(N+1)$-atom compression, Theorem 6 Eq. (21) direct tangent-based LP compression on polyhedral $`\mathcal{X}`$, a pure-Python Two-Phase Bland's-rule Simplex LP solver (both exact `Fraction` mode and scale-relative `float64` mode with sparse pivot elimination), and classical $`\ell_1`$-Wasserstein Mean-CVaR portfolio optimization (`Eq. 50` via single shifted nonnegative variable $`\tau_{\mathrm{shift}} \ge 0`$ eliminating free-variable nullspace rays). Numerical hygiene is enforced fail-closed via `require_finite`, `inf * 0.0`-safe `_quantile`, `statistics.NormalDist().inv_cdf(1.0 - alpha / 2.0)`, and `|n| <= 2^53 - 1` JSON guards.

`lean/EmitGoldenVectors.lean` emits `144` balanced exact-rational vectors (`8` families × `18`: `9` accept, `9` reject) encoded as canonical `"p/q"` strings. `python/verify_parity.py --strict` verifies `144 / 144` exact vector matches across `531` rational/integer scalar comparisons (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).

### 3.2 Four-Class Adversarial & Monte Carlo Red-Team Results (`artifacts/redteam_report.json`)

| Red-Team Class | Paper Anchor | Measured Machine-Verified Outcome | Verdict |
| :--- | :--- | :--- | :---: |
| **`RT1_knapsack_n_plus_1_vs_lp`** | [1] Thm. 3 | Sweeps $`N \in \{10, 50, 200\}`$: `(N+1)`-atom greedy dominates `2N` on all sweeps (`1.6269 vs 1.3696`, `1.5734 vs 1.3151`, `1.4712 vs 1.2256`), matches reference Simplex LP to `<= 2.22e-16`, strictly beats naive raw-gain sorting (`BUG4a`), and obeys `active_atoms <= N + 1`. | `PASS` |
| **`RT2_remark3_exploiter_and_thm6_tangent`** | [1] Thm. 4, Rem. 3, Thm. 6 | `T = 80` POSM iterations yield $`\zeta_T(\bar{\mathbb{Q}}_T) = 0.013237`$. Discarding $`\bar{\mathbb{Q}}_T`$ for a pure best response explodes the gap to **`0.963237`**, whereas Eq. (21) LP tangent compression achieves gap **`0.013245`** (`72.7x` lower, well below corrected bound `0.102904`) with `4 <= 5` atoms; large-gap erratum witness refutes printed literal `min`. | `PASS` |
| **`RT3_remark2_recovery_and_pythagorean_6gt4`** | [1] Rem. 2, Lem. 5 & Lem. 14 | Two-step recovery at $`x_{\mathrm{rec}} = 1`$ achieves optimal dual loss `1/1` yet doubles worst-case risk to `2/1` (`+100.0%` blowup). On the Pythagorean $`n = 2, N = 3`$ instance, all `975` missing-vertex boundary candidates score `<= 0.752778` (and all `<= 4`-atom splits `<= 0.730556`), strictly below the unique `6`-atom optimum `91/120 = 0.758333`. | `PASS` |
| **`RT4_wasserstein_cvar_shift_and_equal_weight`** | [2] §7.1–7.2 & Prop. 7.2 | Across $`m = 5`$ shifted assets (`alpha = 0.20, rho_r = 2.0`, `10` trials each for $`N \in \{30, 100\}`$), DRO (`eps = 0.08`) cuts out-of-sample Mean-CVaR from **`0.4330 -> 0.0740`** ($`N = 30`$) and **`0.3487 -> 0.0740`** ($`N = 100`$), raises certificate reliability from `0.0 -> 1.0`, and converges to exact `(1/5) e` (`l_1` dist `0.0`) at `eps = 2.0`. | `PASS` |

---

## 4. Snapshot-Only Read-Only Channel-1 Connectome Audit (`artifacts/channel1_connectome_audit.json`)

`python/channel1_connectome_audit.py` audits two live Connectome telemetry stores without mutating host state (`0` external writes, `0 B` GPU, pre/post SHA-256 invariance asserted on `.sqlite`, `-wal`, `-shm`, and `.json`, SQLite opened inside a `TemporaryDirectory` via `file:...?mode=ro&immutable=1` + `PRAGMA query_only = ON`):

- **EV Calibration Brier Shortfalls (`75` resolved predictions):** Empirical SAA Mean-CVaR (`alpha = 0.20, rho_r = 2.0`) is `0.883527` (`mean = 0.154127`, `CVaR = 0.364700`), rising monotonically under `1`-Wasserstein ambiguity across $`\rho \in \{0.0, 0.01, 0.05, 0.10, 0.25\}`$ from `0.883527` to `3.633527`; Theorem 3 `(N+1)`-atom OT compression dominates `2N` at every radius (`<= 76` active atoms, `5/5` gates PASS).
- **Reflex A/B Reward Residuals (`13` proposals, `302` tasks):** Zero empirical regression (`SAA = 0.0`), while Wasserstein Mean-CVaR certifies monotone worst-case sensitivity (`0.0 -> 2.75`) and Theorem 3 `(N+1)`-atom compression bounds active support at `<= 303` atoms (`5/5` gates PASS).

---

## 5. Transitive Dual-TCB & Palomar `5/5` Verification

Full trust-boundary accounting is documented in [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md). Transitive Tier-1 TCB (`loc(Spec/CoreSpec.lean) + loc(Types.lean) = 41 + 39 = 80` LOC) represents **`1.1912%`** of `6,716` project-owned code LOC (`<= 5.0%`, strictly excluding `5,605` LOC of vendored `ConstellationCoreSingle.lean`; `0.6493%` of `12,321` positive full-repo LOC), matching `rc trust-audit boundary` with **`0`-LOC delta** (`beta_audit = 0.0`). All `54` theorem pins in `lean/Challenge.lean` replay cleanly across `5/5` independent Lean 4 kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) under `agy-verify.exe publish-audit --paranoid --palomar-ready --check-ux`.

---

## References

1. Guixian Chen, Salar Fattahi, and Soroosh Shafiee. "Oracle-Based Distributionally Robust Optimization under Optimal Transport Ambiguity Sets." arXiv preprint arXiv:2608.03075, 2026. https://arxiv.org/abs/2608.03075
2. Peyman Mohajerin Esfahani and Daniel Kuhn. "Data-driven distributionally robust optimization using the Wasserstein metric: performance guarantees and tractable reformulations." *Mathematical Programming*, 171(1-2):115-166, 2018. DOI: 10.1007/s10107-017-1172-1
3. R. Tyrrell Rockafellar and Stanislav Uryasev. "Optimization of conditional value-at-risk." *Journal of Risk*, 2(3):21-41, 2000. DOI: 10.21314/JOR.2000.038
4. Leonardo de Moura and Sebastian Ullrich. "The Lean 4 Theorem Prover and Programming Language." In *Automated Deduction – CADE 28*, Lecture Notes in Computer Science, vol. 12699, pp. 625-635. Springer, 2021. DOI: 10.1007/978-3-030-79876-5_37
5. Hugh Everett III. "Generalized Lagrange Multiplier Method for Solving Problems of Optimum Allocation of Resources." *Operations Research*, 11(3):399-417, 1963. DOI: 10.1287/opre.11.3.399
6. Maurice Sion. "On general minimax theorems." *Pacific Journal of Mathematics*, 8(1):171-176, 1958. DOI: 10.2140/pjm.1958.8.171
