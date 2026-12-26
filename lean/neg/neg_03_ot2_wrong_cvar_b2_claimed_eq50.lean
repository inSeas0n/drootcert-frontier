import DroOtCert
open ConstellationCore DroOtCert.OTDualityAndCVaR
theorem neg_03 : checkMeanCVaREq50 (RatQ.mkQ 1 2) (RatQ.ofNat 1) (RatQ.ofInt (-1)) (RatQ.ofInt 1) (RatQ.ofInt (-1)) (RatQ.ofInt (-3)) (RatQ.ofInt 1) (RatQ.ofInt 3) = true := by decide
