<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="DroOtCert v1.0.0: Pure-Init Lean 4.37.0 Verification of Oracle-Based OT-DRO & Wasserstein Mean-CVaR (arXiv:2608.03075 + arXiv:1505.05116)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25642332) · [`fdrcert-frontier`](https://doi.org/10.5281/zenodo.25407629) · [`statcert-frontier`](https://doi.org/10.5281/zenodo.25323449) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# DroOtCert: Pure-`Init` Lean `4.37.0` Verification of Oracle-Based OT-DRO, Fractional-Knapsack Compression & Wasserstein Mean-CVaR

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![ConstellationCore v1.9.0](https://img.shields.io/badge/ConstellationCore-v1.9.0%20(6%2F14%20Pillars)-0D7A44)](https://doi.org/10.5281/zenodo.25448872)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-144%2F144%20(r%3D1.0)-7C3AED)](artifacts/parity_receipt.json)
[![Transitive TCB](https://img.shields.io/badge/Transitive%20Tier--1%20TCB-1.1912%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and zero-dependency Python reference engine for **Guixian Chen, Salar Fattahi, and Soroosh Shafiee ([`arXiv:2608.03075`](https://arxiv.org/abs/2608.03075))** and **Peyman Mohajerin Esfahani and Daniel Kuhn ([`arXiv:1505.05116`](https://arxiv.org/abs/1505.05116), *Mathematical Programming* 2018)**.

Consumes verbatim vendored **`ConstellationCore v1.9.0`** (`af9042a`, `6 / 14` pillars: `RatQ`, `LinAlg`, `FinSum`, `CertComb`, `WireJson`, `BugCert`; `28` canon refs, `0` duplicates, `PIN_VERIFIED`) across five formal pillars (`OT-1..OT-10`), certifying **`135`** project-owned public theorems, **`144 / 144`** bit-exact golden vectors (`r = 1.0`, `0.0` drift), a corrected piecewise Theorem 6 tangent-compression bound refuting the paper's printed unconditional `min`, and an exact-rational Pythagorean $`n = 2, N = 3`$ (`6 > 4` atoms) dual support tightness proof.

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean `4.37.0` Proof Tower (`lean/`)** | **15** positive modules (`14` project + `1` vendored `ConstellationCore v1.9.0`), **135** project public theorems (`33 []`, `102 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel Replay** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **20** anonymous `example`s, **54** `#guard_msgs` pins (`22 []`, `32 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Lean-to-Python Golden Parity** | **144 / 144** balanced exact-rational vectors (`8` families × `18`: `9` accept, `9` reject) emitted via `ConstellationCore.WireJson`, verified against zero-dep `python/droot_engine.py` (`531` scalars, `r = 1.0`, `0.0` drift) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) · [`python/droot_engine.py`](python/droot_engine.py) |
| **4-Class Red-Team & Channel-1 Audit** | **4 / 4** red-team classes PASS (`RT1` LP diff `<= 2.22e-16`, `RT2` `72.7x` gap cut + erratum, `RT3` `975` missing-vertex checks `< 91/120`, `RT4` DRO beats SAA & converges to `(1/5) e`); read-only snapshot Channel-1 audit (`0` writes, pre/post SHA-256 invariant) | [`artifacts/redteam_report.json`](artifacts/redteam_report.json) · [`artifacts/channel1_connectome_audit.json`](artifacts/channel1_connectome_audit.json) |
| **Anti-Goodhart Transitive Dual TCB** | **Transitive Tier-1 (`CoreSpec + Types`):** `80` LOC (**`1.1912%`** `<= 5.00%` of `6,716` project LOC; normative `CoreSpec` `41` LOC = `0.6105%`) · **Vendor (`5,605` LOC):** excluded (`12,321` positive full-repo, `0.6493%`; `0`-LOC delta vs `rc`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Governance** | **17 / 17** lowercase `lean/neg/neg_01..17_*.lean` refutations (`rc = 1`); **10 / 10** `BugCert` slots; **21 / 21** AST self-tests; `pytest` incl. `REPORT.md`/`README.md` Lean identifier guard; `0 B` GPU (`ollama_size_vram == 0`) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/verify_all_report.json`](artifacts/verify_all_report.json) |

## Five-Pillar Formal Tower (`lean/DroOtCert/`)

| Pillar | Lean Module | Certified Theorems & Original Contributions | Theorems (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **Tier-1** | [`Spec/CoreSpec.lean`](lean/DroOtCert/Spec/CoreSpec.lean) + [`Types.lean`](lean/DroOtCert/Types.lean) | Transitive Tier-1 specification (`80` LOC, `1.1912%`): `KantorovichWeakDualitySpec`, `EverettEpsOptSpec`, `MeanCVaRReformulationSpec`, `HolderSimplexSpec`, `KnapsackEliminationSpec`, `GreedyKnapsackOptSpec`, `BestResponseGapSpec`, `FenchelDualSpec`, `TangentPiecewiseBoundSpec`, `DroGateSpec` | Spec (`0`) |
| **Bridge** | [`RatQBridge.lean`](lean/DroOtCert/RatQBridge.lean) + [`Spec/VectorSchema.lean`](lean/DroOtCert/Spec/VectorSchema.lean) | Zero-choice `RatQ`, `sumFinQ`, `ConstellationCore.FinSum` / `LinAlg` bridges, and typed `VectorCat` / `DroGoldenRow` schema | `77` (`7` / `70`) |
| **P1** | [`OTDualityAndCVaR.lean`](lean/DroOtCert/OTDualityAndCVaR.lean) | **`OT-1..OT-2`:** `kantorovich_weak_duality_general`, `everett_eps_optimality`, `mean_cvar_eq50_reformulation`, `holder_and_simplex_floor_general`, `equal_weight_unique_attainment` | `9` (`4` / `5`) |
| **P2** | [`KnapsackCompression.lean`](lean/DroOtCert/KnapsackCompression.lean) | **`OT-3..OT-4`:** `knapsack_elimination_feasible_and_box`, `greedyPack_dominates_any_feasible`, `greedyPack_active_atoms_le_n_plus_1`, `greedyPack_fracCount_le_one`, `bug_ot4_raw_gain_sort_suboptimal` | `14` (`5` / `9`) |
| **P3** | [`BestResponseGap.lean`](lean/DroOtCert/BestResponseGap.lean) | **`OT-5..OT-6`:** `thm4_distributional_best_response_gap`, `thm4_divided_gap_bound`, `remark3_exploitable_br_gap`, `bug_ot6_pure_br_plus1_explodes_gap` | `9` (`5` / `4`) |
| **P4** | [`DualSupportTightness.lean`](lean/DroOtCert/DualSupportTightness.lean) | **`OT-7..OT-8`:** `fenchel_conjugate_weak_duality_general`, `remark2_two_step_recovery_trap`, exact-rational Pythagorean `pythagorean_unique_optimal_split` & `pythagorean_missing_vertex_strictly_suboptimal` (`6 > 4` atoms) | `10` (`6` / `4`) |
| **P5** | [`TangentCompressionAndGate.lean`](lean/DroOtCert/TangentCompressionAndGate.lean) | **`OT-9..OT-10`:** `thm5_restricted_dual_gap_mono`, `thm6_corrected_piecewise_bound`, `thm6_small_gap_constructive_s0`, `thm6_literal_min_typo_refuted`, `checkDroGate_iff_spec` | `12` (`6` / `6`) |
| **Crown** | [`Compositional.lean`](lean/DroOtCert/Compositional.lean) + [`DroOtCert.lean`](lean/DroOtCert.lean) | Genuine 5-pillar conjunction `drootcert_five_pillar_crown`, `bugcert_all_ten_ot_slots_pass`, `droOtBugSlots_every_slot_ok`, and `drootcert_frontier_complete_pack` | `4` (`0` / `4`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (drootcert-frontier/)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --strict
python -B python/redteam_suite.py --strict
python -B python/channel1_connectome_audit.py --read-only
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
pytest python/tests/ -v -p no:cacheprovider
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon xHigh**; all Lean `4.37.0` proofs, negative controls, Python golden-vector parity checks, and `5/5` independent kernel replays were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the authors of `arXiv:2608.03075` or `arXiv:1505.05116`, University of Michigan, Cornell University, TU Delft, EPFL, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
