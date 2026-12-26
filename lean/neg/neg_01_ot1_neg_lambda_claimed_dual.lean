import DroOtCert
open ConstellationCore DroOtCert.OTDualityAndCVaR
theorem neg_01 : checkKantorovichDuality RatQ.zero (RatQ.ofInt (-1)) RatQ.one (RatQ.ofNat 2) RatQ.zero = true := by decide
