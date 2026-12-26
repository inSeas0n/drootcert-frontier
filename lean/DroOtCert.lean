/-
  DroOtCert — Root Aggregator Re-Exporting All 5 Pure-Init Lean 4.37.0 Pillars (`OT-1..OT-10`)
  Zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx, axioms <= {propext}.
  Anchors: Chen, Fattahi & Shafiee (`arXiv:2608.03075`) + Mohajerin Esfahani & Kuhn (`arXiv:1505.05116`).
-/
import Vendor.ConstellationCoreSingle
import DroOtCert.Types
import DroOtCert.Spec.CoreSpec
import DroOtCert.Spec.VectorSchema
import DroOtCert.RatQBridge
import DroOtCert.OTDualityAndCVaR
import DroOtCert.KnapsackCompression
import DroOtCert.BestResponseGap
import DroOtCert.DualSupportTightness
import DroOtCert.TangentCompressionAndGate
import DroOtCert.Compositional

namespace DroOtCert

/-- Root frontier complete-pack alias re-exporting `Compositional.drootcert_five_pillar_crown`
    and `Compositional.bugcert_all_ten_ot_slots_pass` for single-pass Palomar `leanexport`. -/
theorem drootcert_frontier_complete_pack :
    (∀ (g : DroGateInput),
      TangentCompressionAndGate.checkDroGate g = true ↔ Spec.DroGateSpec g) ∧
    (ConstellationCore.BugCert.allSlotsPass Compositional.droOtBugSlots = true) ∧
    (TangentCompressionAndGate.checkThm6LiteralMinSq
      ConstellationCore.RatQ.one ConstellationCore.RatQ.one
      (ConstellationCore.RatQ.mkQ 1 100) ConstellationCore.RatQ.one = false) ∧
    (DualSupportTightness.pythagoreanActiveAtoms DualSupportTightness.pythagoreanOptWeights = 6) :=
  ⟨TangentCompressionAndGate.checkDroGate_iff_spec,
   Compositional.bugcert_all_ten_ot_slots_pass.1,
   TangentCompressionAndGate.thm6_literal_min_typo_refuted.2.2,
   DualSupportTightness.pythagorean_opt_attains_91_120.2.1⟩

end DroOtCert
