import DroOtCert
open ConstellationCore DroOtCert.Spec
theorem neg_02 : EverettEpsOptSpec (RatQ.ofNat 1) (RatQ.ofNat 2) (RatQ.mkQ 1 10) := by
  unfold EverettEpsOptSpec; decide
