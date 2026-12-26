/-
  DroOtCert.Spec.VectorSchema — Typed Golden-Vector Categories & `WireJson.Golden` Bridge
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, <= {propext}).
  Uses a finite `inductive VectorCat` tag (never `String.beq`) so zero `Quot.sound` leaks into proofs.
-/
import Vendor.ConstellationCoreSingle

namespace DroOtCert.Spec

open ConstellationCore
open ConstellationCore.WireJson

/-- Eight balanced golden-vector families covering all 5 DroOtCert pillars (`OT-1..OT-10`). -/
inductive VectorCat where
  | f1KantorovichEverett
  | f2MeanCvarHolder
  | f3KnapsackElimination
  | f4GreedyCompression
  | f5BestResponseGap
  | f6Remark3Exploiter
  | f7PythagoreanTightness
  | f8TangentGate
  deriving Repr, DecidableEq

/-- Canonical string slug emitted strictly in `WireJson` output (never branched on in proofs). -/
def VectorCat.slug : VectorCat → String
  | .f1KantorovichEverett => "F1_kantorovich_everett"
  | .f2MeanCvarHolder => "F2_mean_cvar_holder"
  | .f3KnapsackElimination => "F3_knapsack_elimination"
  | .f4GreedyCompression => "F4_greedy_compression"
  | .f5BestResponseGap => "F5_best_response_gap"
  | .f6Remark3Exploiter => "F6_remark3_exploiter"
  | .f7PythagoreanTightness => "F7_pythagorean_tightness"
  | .f8TangentGate => "F8_tangent_gate"

/-- Canonical golden-vector row wrapping `ConstellationCore.WireJson.Golden.GoldenVector`. -/
structure DroGoldenRow where
  cat : VectorCat
  row : Golden.GoldenVector

/-- Construct a typed golden-vector row using `ConstellationCore.WireJson.Golden.mkRow`. -/
def mkDroGoldenRow (cat : VectorCat) (id : String) (expected : Bool) (payload : String) : DroGoldenRow :=
  ⟨cat, Golden.mkRow id cat.slug expected payload⟩

theorem mkDroGoldenRow_expected (cat : VectorCat) (id : String) (expected : Bool) (payload : String) :
    (mkDroGoldenRow cat id expected payload).row.expected = expected := rfl

theorem mkDroGoldenRow_cat (cat : VectorCat) (id : String) (expected : Bool) (payload : String) :
    (mkDroGoldenRow cat id expected payload).cat = cat := rfl

end DroOtCert.Spec
