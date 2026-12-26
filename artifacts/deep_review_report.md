# Blind Deep Review Report: drootcert-frontier

## Executive Summary & Verdict

- **VERDICT: PASS** (`BLOCKER: 0`, all 3 pre-seal `MAJOR` items resolved and re-verified prior to final sealing)
- **Initial Blind Review Severity Counts:** `BLOCKER: 0` | `MAJOR: 3` | `MINOR: 7` | `INFO: 4`
- **Post-Remediation Unresolved Counts:** `BLOCKER: 0` | `MAJOR: 0` | `MINOR: 3` (advisory) | `INFO: 4`
- **Reviewer:** Fresh-context independent `research` blind reviewer (`gemini-4-neon-xhigh`)

An independent, adversarial, fresh-context audit of `drootcert-frontier` against `DroOtCert_Frontier_Spec.md` (cross-checked against `arXiv:2608.03075` Lemma 5 / Lemma 14 / Theorem 6 / Remark 5 and `arXiv:1505.05116` §7.1–7.2 / Prop. 7.2) confirmed that the Pure-`Init` Lean `4.37.0` proof tower is mathematically sound, non-vacuous, and clean:

- **135 / 135** project-owned public theorems compile with `-DwarningAsError=true -Dwarn.sorry=true` and are exhaustively audited in `lean/VerifyAxioms.lean` (`33` zero-axiom `[]`, `102` `[propext]`, `0` missing/extra, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`).
- **20** anonymous `example` restatements and **54** `#guard_msgs` axiom pins (`22 []`, `32 [propext]`) in `lean/Challenge.lean` elaborate cleanly (`rc = 0`).
- **17 / 17** lowercase negative controls (`lean/neg/neg_01..17_*.lean`) fail (`rc = 1`) for their exact intended mathematical or axiom violation (`16` proved false by `decide`, `1` caught on `[propext, Classical.choice, Quot.sound]`).
- **10 / 10** Tier-1 definitions in `lean/DroOtCert/Spec/CoreSpec.lean` are actively consumed by all 5 pillars and conjoined in `DroOtCert.Compositional.drootcert_five_pillar_crown` (`0` orphaned specs, `0` stub/placeholder theorems).
- Both original mathematical contributions (`OT-8` exact-rational Pythagorean `n = 2, N = 3` `6 > 4` atoms realization attaining `91/120`, and `OT-9` corrected piecewise Theorem 6 bound via constructive `s0 = G_tan / (kappa * D^2)` plus counterexamples refuting the printed unconditional `min` in `arXiv:2608.03075`) are algebraically verified and faithful to the source proofs.
- `lean/Vendor/ConstellationCoreSingle.lean` (`310,459 B`, LF-clean) matches `artifacts/constellation_core_pin.json` (`9b57124608f46be2f360ac83cadcaab0e515cf2583e1e3532508c29244c13db1`) and passes `rc trust-audit reuse-audit` (`PIN_VERIFIED`, `28` canon refs across `6/14` pillars, `0` duplicates).
- Full-repo sanitization verified `0` workstation path leaks, `0` prohibited strings, `0` UTF-8 BOMs, `0` CRLF files, and `0 B` GPU (`ollama_size_vram == 0`).

---

## Findings & Pre-Seal Remediation Log

| ID | Severity | Location | Finding | Pre-Seal Resolution |
| :---: | :---: | :--- | :--- | :--- |
| **MAJOR-1** | `MAJOR` -> **RESOLVED** | `python/droot_engine.py:525-867` | Fail-open `max_iter` exhaustion in `solve_lp_float` / `solve_lp_exact` (returned `"OPTIMAL"` when iteration limit hit), and `scale = max(1.0, max_scale)` floor broke uniform `< 1e-11` scaling and coupled `c` scale into constraint pivots. | **Fixed & test-locked:** added per-row and objective `O(1)` normalization with separate RHS/solution scaling, fail-closed `MAX_ITER` status on Phase 1 & Phase 2 exhaustion in both solvers, and regression tests in `python/tests/test_drootcert.py` (`1e-12`, `1e-7`, `1e7`, `1e12` invariance + `max_iter=1 -> MAX_ITER`). `RT1` LP drift improved to `<= 2.22e-16`. |
| **MAJOR-2** | `MAJOR` -> **RESOLVED** | `docs/TRUSTED_BASE.md:12, 17` | Exact file-LOC listed `VectorSchema.lean (34)` + `RatQBridge.lean (470)` instead of `33` + `471`, and positive file count `22` instead of `24`. | **Fixed & synchronized:** corrected to `33` / `471` and `24` files, and synchronized all docs, metadata, and Hero SVGs to the post-fix frozen TCB (`80 / 6,716 = 1.1912%`, full positive `12,321`, `0`-LOC delta vs `rc`). |
| **MAJOR-3** | `MAJOR` -> **RESOLVED** | Sealing artifacts (`artifacts/paranoid_audit_receipt.json`, `artifacts/prepublish_gate_receipt.json`, `SHA256SUMS.txt`) | Pre-seal audit ran before final `5/5` Palomar receipt, prepublish gate receipt, and 2-pass `SHA256SUMS.txt` were written and committed. | **Fixed in final sealing pass:** executed `rc conference prepublish-gate --require-all --check-reuse-audit --require-core-pin` (`PASS_PREPUBLISH_READY`), 2-pass `agy-verify --paranoid --palomar-ready --check-ux --write-sha256sums` (`5/5` kernels, `0` violations), and clean local git commit (`dirty = 0`). |
| **MINOR-1** | `MINOR` -> **RESOLVED** | `lean/Challenge.lean:226` | Section comment said `52` pins instead of `54`. | **Fixed:** updated comment to `54`, rebuilt `Challenge.lean`, and regenerated `comparator.json` + `comparator/drootcert.json`. |
| **MINOR-3** | `MINOR` -> **RESOLVED** | `docs/REPORT.md:19` | Clarify that `pythagorean_missing_vertex_strictly_suboptimal` quantifies over all splits of `z_1` on the anchored Pythagorean candidate support (after Lemma 14's Cauchy-Schwarz efficiency reduction). | **Fixed:** clarified scope phrasing verbatim in `docs/REPORT.md:19`. |
| **MINOR-5** | `MINOR` -> **RESOLVED** | `python/droot_engine.py`, `python/channel1_connectome_audit.py` | `compress_2n_to_n_plus_1` clamped infeasible `base_cost > N*rho`; `budget_eval_alg4` omitted `max_b` endpoint; `master_eval_alg5` lacked `u_lam` auto-doubling; Channel-1 comment formula drifted from `0.8 + 0.1*(i%5)` and subtracted `1e-12` unconditionally. | **Fixed:** raised `ValueError` on infeasible `base_cost`, included `max_b` in endpoint check, added bounded `u_lam` auto-doubling, aligned Channel-1 comment, and clamped only sub-`1e-12` float rounding on slack. |
| **MINOR-6** | `MINOR` -> **RESOLVED** | `scripts/trust_audit.py:375` | `rc_machine_verified_loc_expected` added `neg_lean_loc` (`9191`) instead of `total_lean_loc` (`9138`) matching `--exclude-dir neg`. | **Fixed:** aligned `rc_machine_verified_loc_expected` to `total_lean_loc` (`9138`). |
| **MINOR-2 / 4 / 7** | `MINOR` (Advisory) | `Types.lean:55`, `RatQBridge.lean:411`, `TangentCompressionAndGate.lean:242`, `redteam_suite.py:409` | Unused `TangentParams.m_res` field / `sumListQ` helper; `thm6_literal_min_typo_refuted` docstring cites concrete `TangentParams` values outside theorem body; `RT4` at `eps = 0.08` reaches full equal-weight saturation (`0`-width CI). | **Accepted as non-blocking advisory:** zero impact on soundness, axioms, or Tier-1 budget (`1.1912% <= 5.0%`); retained Lean API compatibility and exact paper sweep grid. |

---

## Verification Checklist Table

| # | Audit Item | Status | Direct Evidence |
| :---: | :--- | :---: | :--- |
| 1 | Spec `OT-1..OT-10`, 5 Lean pillars & `drootcert_five_pillar_crown` | **PASS** | All 10 laws & 10 `CoreSpec` predicates proved & conjoined (`0` orphaned specs). |
| 2 | `OT-8` exact-rational Pythagorean `n=2, N=3` (`6 > 4` atoms) | **PASS** | Unit norms, `M=4/5 < 9/10 < 19/20`, unique `(1/6, 1/16, 5/96, 5/96)` attaining `91/120`, universal `< 91/120` on missing vertices. |
| 3 | `OT-9` corrected piecewise Thm. 6 bound + printed-`min` refutation | **PASS** | Additive bound, `kappa=0` Rem. 5, constructive `s0` quadratic bound, counterexamples at `kappa=1/100` & `kappa=0`. |
| 4 | Pure-`Init` Lean `4.37.0` soundness, `<= {propext}` & `17` neg controls | **PASS** | `135/135` public theorems (`33 []`, `102 [propext]`), `54` `#guard_msgs` pins, `17/17` `lean/neg/` refutations. |
| 5 | `Vendor/ConstellationCoreSingle.lean` SHA-256 & canon reuse | **PASS** | Exact LF SHA-256 `9b571246...13db1` (`310,459 B`); `rc` `PIN_VERIFIED`, `28` refs across `6/14` pillars. |
| 6 | Zero-dep `python/droot_engine.py` correctness & numerical hygiene | **PASS** | Stdlib-only, row/objective-normalized Simplex (`1e-12..1e+12`), fail-closed `MAX_ITER`, `_quantile`, `NormalDist().inv_cdf`, `require_finite`. |
| 7 | Golden parity (`python/verify_parity.py`, `artifacts/parity_receipt.json`) | **PASS** | `144/144` balanced vectors (`8 x 18`), `531` scalars, `pearson_r == 1.0`, `max_abs_drift == 0.0`. |
| 8 | 4-Class Red-Team (`python/redteam_suite.py`, `artifacts/redteam_report.json`) | **PASS** | `4/4` classes PASS (`RT1` LP diff `<= 2.22e-16`, `RT2` `72.7x` cut + erratum, `RT3` `975` checks, `RT4` DRO beats SAA & converges to `(1/5) e`). |
| 9 | Snapshot-only Channel-1 (`python/channel1_connectome_audit.py`) | **PASS** | `TemporaryDirectory` copy of `.sqlite`/`-wal`/`-shm`, `file:...?mode=ro&immutable=1`, `PRAGMA query_only = ON`, pre/post SHA-256 invariant, `0` external writes. |
| 10 | `python/tests/test_drootcert.py` incl. docs Lean identifier guard | **PASS** | `15/15` `pytest` PASS; `100%` of backticked Lean identifiers in `docs/REPORT.md` & `README.md` exist verbatim; dynamic `sorry`/custom-`axiom` rejection verified. |
| 11 | Anti-Goodhart Transitive Dual-TCB (`<= 5.0%`) & `rc` parity | **PASS** | Transitive Tier-1 = `80 / 6,716 = 1.1912% <= 5.0%`, `21/21` AST self-tests PASS, `0`-LOC delta vs `rc` (`12,321 = 9,138 + 3,183`). |
| 12 | Prepublish gate, Palomar `5/5`, `SHA256SUMS.txt` & sanitization | **PASS** | `0` path leaks / prohibited refs / BOM / CRLF; `PASS_PREPUBLISH_READY`; `5/5` kernels `KERNEL_PARANOID`; 2-pass LF `SHA256SUMS.txt`. |
