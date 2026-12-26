# Anti-Goodhart Transitive Dual-TCB Audit (`DroOtCert`)

`DroOtCert` enforces a strict **Transitive Tier-1 Trusted Computing Base (`<= 5.0%`)** over project-owned code LOC, strictly excluding the verbatim vendored proof canon `lean/Vendor/ConstellationCoreSingle.lean` (`v1.9.0 @ af9042a`, `5,605` code LOC) from both numerator and denominator (`anti_goodhart_vendor_excluded = true`).

## 1. Disjoint 4-Strata Project-Owned Partition + Stratum 5 Vendored Canon

Reconciled verbatim against `artifacts/trust_boundary_report.json` (`scripts/trust_audit.py --self-test`) and `rc trust-audit boundary . --exclude-dir neg` (**`0`-LOC delta**, `beta_audit = 0.0`):

| Stratum | Scope | Code LOC | Share of Project-Owned (`6,716`) | Share of Positive Full Repo (`12,321`) |
| :--- | :--- | ---: | ---: | ---: |
| **Stratum 1 (Transitive Tier-1 Spec)** | `lean/DroOtCert/Spec/CoreSpec.lean` (`41`) + `lean/DroOtCert/Types.lean` (`39`) | **`80`** | **`1.1912%`** (`<= 5.00%`) | `0.6493%` |
| **Stratum 2 (Tier-2 Bridge & Schema)** | `lean/DroOtCert/Spec/VectorSchema.lean` (`33`) + `lean/DroOtCert/RatQBridge.lean` (`471`) | `504` | `7.5045%` | `4.0906%` |
| **Stratum 3 (Disjoint Lean Proofs)** | Pillars 1–5, `Compositional`, `DroOtCert`, `Challenge`, `VerifyAxioms`, `EmitGoldenVectors` | `2,949` | `43.9101%` | `23.9347%` |
| **Stratum 4 (Safe Host Python)** | `python/*.py`, `python/tests/*.py`, `scripts/*.py` (`0` unsafe AST hits) | `3,183` | `47.3943%` | `25.8339%` |
| **Project-Owned Subtotal (4 Strata)** | **Anti-Goodhart Denominator (Vendor Excluded)** | **`6,716`** | **`100.0000%`** | `54.5086%` |
| **Stratum 5 (Vendored Canon)** | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.9.0`, SHA-256 locked) | `5,605` | *(excluded)* | `45.4914%` |
| **Positive Full-Repo Total (5 Strata)** | **All Positive Lean + Python Files (`24` files)** | **`12,321`** | — | **`100.0000%`** |
| *(Excluded Negative Controls)* | `lean/neg/neg_01..17_*.lean` (`17` files, `0` literal `sorry`/`axiom`) | `53` | — | — |

- **Normative Tier-1 (`Spec/CoreSpec.lean` alone):** `41 / 6,716 = 0.6105%`.
- **Transitive Tier-1 (`Spec/CoreSpec.lean + Types.lean`):** `80 / 6,716 = 1.1912% <= 5.00%`.
- **Hard-Negative Scanner Self-Tests:** `21 / 21` PASS (including `anti_goodhart_vendor_excluded_transitive`, `transitive_types_breaches_5pct`, Lean string/char/primed-ident hole guards, and Python AST `eval`/`exec`/`compile`/`importlib`/`pickle`/`ctypes`/`os.system`/`shell=` guards).

## 2. Modeling Boundaries & Explicit Assumptions

1. **Exact Rational Arithmetic (`RatQ`) vs. Continuous Reals:** All Lean `4.37.0` proofs operate over constructive exact rationals `ConstellationCore.RatQ` (`num : Int`, `den : Nat`, `0 < den`) with zero `Classical.choice` and zero `Quot.sound`. Continuous minimax existence (Sion's theorem [6] and Lemma 1 of [1]) and irrational square roots in Theorem 6 are algebraically lifted into exact cleared-denominator / squared rational inequalities (`G_tan^2 <= 2 * kappa * D^2 * zeta`) over arbitrary finite `Fin N` / `List` discretizations.
2. **Polyhedral Eq. (21) Tangent Compression & Mean-CVaR LP:** `python/droot_engine.py` implements exact `Fraction` and scale-relative `float64` Two-Phase Bland's-rule Simplex solvers for polyhedral domains $`\mathcal{X} = \{x : Ax \le b\}`$ and $`\ell_1`$-Wasserstein Mean-CVaR (`Eq. 50`). Floating-point Simplex outputs are checked against tolerance guards and cross-checked on `144 / 144` exact-rational Lean golden vectors (`0.0` drift).
3. **Channel-1 Snapshot Isolation:** `python/channel1_connectome_audit.py` copies live SQLite + `-wal`/`-shm` sidecars into a disposable `TemporaryDirectory`, opens them via `file:...?mode=ro&immutable=1` + `PRAGMA query_only = ON`, and asserts pre/post SHA-256 invariance on every live host file (`0` writes).
4. **Axiom & Kernel Ceiling:** Every project-owned public theorem is audited via `#guard_msgs` in `lean/VerifyAxioms.lean` (`<= {propext}`, `33 []`, `102 [propext]`), and all `54` headline pins in `lean/Challenge.lean` are replayed independently across `5/5` Lean 4 kernels (`KERNEL_PARANOID`).
