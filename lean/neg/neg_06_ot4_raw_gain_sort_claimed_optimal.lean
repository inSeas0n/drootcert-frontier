import DroOtCert
open ConstellationCore DroOtCert.KnapsackCompression
theorem neg_06 : RatQ.bleRat (packVal bug4SlopeSortedItems (greedyPack bug4SlopeSortedItems (RatQ.ofNat 2))) (packVal bug4RawGainItems (greedyPack bug4RawGainItems (RatQ.ofNat 2))) = true := by decide
