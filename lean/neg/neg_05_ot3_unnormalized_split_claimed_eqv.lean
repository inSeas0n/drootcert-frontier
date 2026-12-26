import DroOtCert
open ConstellationCore DroOtCert.KnapsackCompression
theorem neg_05 : checkSplitObjEqv (RatQ.mkQ 1 2) (RatQ.mkQ 1 4) (RatQ.ofNat 4) (RatQ.ofNat 2) = true := by decide
