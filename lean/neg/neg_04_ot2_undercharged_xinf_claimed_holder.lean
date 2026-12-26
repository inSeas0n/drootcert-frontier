import DroOtCert
open ConstellationCore DroOtCert.Spec
theorem neg_04 : HolderSimplexSpec 3 (RatQ.ofNat 1) (RatQ.mkQ 1 4) (RatQ.ofNat 1) := by
  unfold HolderSimplexSpec; decide
