/-
  DroOtCert.Types — Minimal Core Data Structures over Exact `ConstellationCore.RatQ`
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound).
  Counted in transitive Tier-1 TCB alongside `Spec/CoreSpec.lean` (combined <= 5.0% project LOC).
-/
import Vendor.ConstellationCoreSingle

namespace DroOtCert

open ConstellationCore

/-- One empirical sample's two-point worst-case split `(l+, l-, c+, c-)` for Theorem 3 elimination (`OT-3`). -/
structure KnapsackItem where
  lPlus : RatQ
  lMinus : RatQ
  cPlus : RatQ
  cMinus : RatQ

/-- Residual fractional-knapsack item `(dl, dc)` with strictly positive cost increment `dc > 0` (`OT-4`). -/
structure SortedSlopeItem where
  dl : RatQ
  dc : RatQ
  dc_pos : RatQ.lt RatQ.zero dc

/-- Fail-closed empirical DRO diagnostic gate inputs (`OT-10`, Theorems 3–6). -/
structure DroGateInput where
  nSamples : Nat
  dimX : Nat
  activeAtoms : Nat
  rho : RatQ
  gap : RatQ
  gapTol : RatQ
  transportSlack : RatQ

/-- Exact-rational weights `(q0, q1, q2, q3)` on the Pythagorean `n = 2, N = 3` dual support instance (`OT-8`). -/
structure PythagoreanWeights where
  q0 : RatQ
  q1 : RatQ
  q2 : RatQ
  q3 : RatQ

/-- Parameters of the Theorem 5/6 tangent-compression sandwich (`OT-9`). -/
structure TangentParams where
  M_Q : RatQ
  m_Q : RatQ
  m_tilde : RatQ
  m_hat : RatQ
  f_bar : RatQ
  f_x1 : RatQ
  fhat_x1 : RatQ
  f_xs : RatQ
  fhat_xs : RatQ
  kappa : RatQ
  D : RatQ
  m_res : RatQ

end DroOtCert
