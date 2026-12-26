/-
  DroOtCert.KnapsackCompression — Pillar 2 (`OT-3..OT-4`)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, <= {propext}).
  Certifies:
    * `OT-3`: Exact `2N`-to-Fractional-Knapsack elimination `α_i^- = 1 - α_i^+` over arbitrary
      `Fin N` (`2608.03075` Thm. 1 & Thm. 3), preserving exact objective, residual budget
      `ρ̃ = N ρ - ∑ c_i^-`, and `[0, 1]` box bounds.
    * `OT-4`: Constructive bang-per-buck greedy Fractional Knapsack algorithm over arbitrary-length
      slope-sorted `List SortedSlopeItem`, proving universal optimality over EVERY feasible `2N`
      competitor via exact dual-multiplier complementary slackness, budget feasibility, `[0, 1]`
      box bounds, at most `1` fractional item, and `<= N + 1` active atoms (`2608.03075` Thm. 3).
    * Sharpness disproofs via `ConstellationCore.BugCert`.
-/
import Vendor.ConstellationCoreSingle
import DroOtCert.Types
import DroOtCert.Spec.CoreSpec
import DroOtCert.RatQBridge

namespace DroOtCert.KnapsackCompression

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open DroOtCert.Spec
open DroOtCert.RatQBridge

/-! ### 1. `OT-3`: Exact `2N`-to-Fractional-Knapsack Elimination (Arbitrary `N`) -/

/-- Exact objective identity under `α_i^+ + α_i^- = 1`:
    `∑ (α_i^+ ℓ_i^+ + α_i^- ℓ_i^-) = ∑ ℓ_i^- + ∑ α_i^+ (ℓ_i^+ - ℓ_i^-)`. -/
theorem knapsack_elimination_obj_eqv {N : Nat}
    (items : Fin N → KnapsackItem) (aPlus aMinus : Fin N → RatQ)
    (hsum : ∀ i, RatQ.eqv (RatQ.add (aPlus i) (aMinus i)) RatQ.one) :
    RatQ.eqv
      (sumFinQ N (fun i =>
        RatQ.add (RatQ.mul (aPlus i) (items i).lPlus) (RatQ.mul (aMinus i) (items i).lMinus)))
      (RatQ.add
        (sumFinQ N (fun i => (items i).lMinus))
        (sumFinQ N (fun i => RatQ.mul (aPlus i) (RatQ.sub (items i).lPlus (items i).lMinus)))) := by
  have hpt : ∀ i : Fin N,
      RatQ.eqv
        (RatQ.add (RatQ.mul (aPlus i) (items i).lPlus) (RatQ.mul (aMinus i) (items i).lMinus))
        (RatQ.add (items i).lMinus (RatQ.mul (aPlus i) (RatQ.sub (items i).lPlus (items i).lMinus))) := by
    intro i
    have haM : RatQ.eqv (aMinus i) (RatQ.sub RatQ.one (aPlus i)) := by
      have h1 := ratq_sub_eqv_congr (hsum i) (RatQ.eqv_refl (aPlus i))
      have h2 := RatQ.eqv_trans (RatQ.add_comm_eqv (aPlus i) (aMinus i)) (RatQ.eqv_refl _)
      have h3 := ratq_sub_eqv_congr h2 (RatQ.eqv_refl (aPlus i))
      have h4 := ratq_add_sub_cancel_eqv (aMinus i) (aPlus i)
      exact RatQ.eqv_trans (RatQ.eqv_symm h4) (RatQ.eqv_trans (RatQ.eqv_symm h3) h1)
    let ap := aPlus i
    let lp := (items i).lPlus
    let lm := (items i).lMinus
    have hMmul : RatQ.eqv (RatQ.mul (aMinus i) lm) (RatQ.sub lm (RatQ.mul ap lm)) :=
      RatQ.eqv_trans (RatQ.mul_eqv_congr haM (RatQ.eqv_refl lm))
        (RatQ.eqv_trans (ratq_sub_mul_eqv RatQ.one ap lm)
          (ratq_sub_eqv_congr (RatQ.one_mul_eqv lm) (RatQ.eqv_refl (RatQ.mul ap lm))))
    have hL := RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.mul ap lp)) hMmul
    -- ap*lp + (lm - ap*lm) == lm + (ap*lp - ap*lm) == lm + ap*(lp - lm)
    have hre1 := RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.mul ap lp) lm (RatQ.neg (RatQ.mul ap lm)))
    have hre2 := RatQ.add_eqv_congr (RatQ.add_comm_eqv (RatQ.mul ap lp) lm)
                   (RatQ.eqv_refl (RatQ.neg (RatQ.mul ap lm)))
    have hre3 := RatQ.add_assoc_eqv lm (RatQ.mul ap lp) (RatQ.neg (RatQ.mul ap lm))
    have hdist := RatQ.eqv_symm (ratq_mul_sub_eqv ap lp lm)
    exact RatQ.eqv_trans hL
      (RatQ.eqv_trans hre1 (RatQ.eqv_trans hre2
        (RatQ.eqv_trans hre3 (RatQ.add_eqv_congr (RatQ.eqv_refl lm) hdist))))
  exact RatQ.eqv_trans (sumFinQ_congr_eqv hpt)
    (sumFinQ_add_eqv (fun i => (items i).lMinus)
      (fun i => RatQ.mul (aPlus i) (RatQ.sub (items i).lPlus (items i).lMinus)))

/-- `OT-3` Exact `2N`-to-Fractional-Knapsack elimination preserving objective, residual budget
    `ρ̃ = N ρ - ∑ c_i^-`, and `[0, 1]` box bounds (`2608.03075` Thm. 1 & Thm. 3). -/
theorem knapsack_elimination_feasible_and_box {N : Nat}
    (items : Fin N → KnapsackItem) (aPlus aMinus : Fin N → RatQ) (rho : RatQ)
    (haPlusNn : ∀ i, RatQ.le RatQ.zero (aPlus i))
    (haMinusNn : ∀ i, RatQ.le RatQ.zero (aMinus i))
    (hsum : ∀ i, RatQ.eqv (RatQ.add (aPlus i) (aMinus i)) RatQ.one)
    (hcost : RatQ.le
      (sumFinQ N (fun i =>
        RatQ.add (RatQ.mul (aPlus i) (items i).cPlus) (RatQ.mul (aMinus i) (items i).cMinus)))
      (RatQ.mul (RatQ.ofNat N) rho)) :
    KnapsackEliminationSpec
      (sumFinQ N (fun i =>
        RatQ.add (RatQ.mul (aPlus i) (items i).lPlus) (RatQ.mul (aMinus i) (items i).lMinus)))
      (RatQ.add
        (sumFinQ N (fun i => (items i).lMinus))
        (sumFinQ N (fun i => RatQ.mul (aPlus i) (RatQ.sub (items i).lPlus (items i).lMinus))))
      (sumFinQ N (fun i => RatQ.mul (aPlus i) (RatQ.sub (items i).cPlus (items i).cMinus)))
      (RatQ.sub (RatQ.mul (RatQ.ofNat N) rho) (sumFinQ N (fun i => (items i).cMinus))) ∧
    (∀ i, RatQ.le (aPlus i) RatQ.one ∧ RatQ.le (aMinus i) RatQ.one) := by
  refine ⟨⟨knapsack_elimination_obj_eqv items aPlus aMinus hsum, ?_⟩, ?_⟩
  · -- Apply exact elimination identity to the cost items
    let cItems : Fin N → KnapsackItem := fun i =>
      ⟨(items i).cPlus, (items i).cMinus, (items i).cPlus, (items i).cMinus⟩
    have hcostEqv := knapsack_elimination_obj_eqv cItems aPlus aMinus hsum
    have hle1 : RatQ.le
        (RatQ.add (sumFinQ N (fun i => (items i).cMinus))
                  (sumFinQ N (fun i => RatQ.mul (aPlus i) (RatQ.sub (items i).cPlus (items i).cMinus))))
        (RatQ.mul (RatQ.ofNat N) rho) :=
      ratq_le_of_eqv_left hcostEqv hcost
    have hle2 := ratq_le_of_eqv_left (RatQ.add_comm_eqv _ _) hle1
    exact ratq_le_sub_of_add_le hle2
  · intro i
    constructor
    · have h1 := RatQ.add_le_add (RatQ.le_refl (aPlus i)) (haMinusNn i)
      exact RatQ.le_congr (RatQ.add_zero_eqv (aPlus i)) (hsum i) h1
    · have h1 := RatQ.add_le_add (haPlusNn i) (RatQ.le_refl (aMinus i))
      exact RatQ.le_congr (RatQ.zero_add_eqv (aMinus i)) (hsum i) h1

/-! ### 2. `OT-4`: Constructive Bang-Per-Buck Fractional Knapsack Greedy & `<= N + 1` Atoms -/

/-- Slope-sorted predicate (`dl_i >= 0` and `dl_i * dc_j >= dl_j * dc_i` for all later `j`). -/
def isSlopeSorted : List SortedSlopeItem → Prop
  | [] => True
  | it :: rest =>
      RatQ.le RatQ.zero it.dl ∧
      (∀ j, j ∈ rest → RatQ.le (RatQ.mul j.dl it.dc) (RatQ.mul it.dl j.dc)) ∧
      isSlopeSorted rest

/-- Constructive `O(N)` bang-per-buck greedy packing over slope-sorted items (single-argument recursion). -/
def greedyPack : List SortedSlopeItem → RatQ → List RatQ
  | [], _ => []
  | it :: rest, rem =>
      if RatQ.bleRat rem RatQ.zero then
        RatQ.zero :: greedyPack rest RatQ.zero
      else if RatQ.bleRat it.dc rem then
        RatQ.one :: greedyPack rest (RatQ.sub rem it.dc)
      else
        RatQ.divPos rem it.dc it.dc_pos :: greedyPack rest RatQ.zero

/-- Objective value `∑ g_i dl_i` paired via single-argument recursion on `items`. -/
def packVal : List SortedSlopeItem → List RatQ → RatQ
  | [], _ => RatQ.zero
  | it :: rest, xs =>
      match xs with
      | [] => RatQ.zero
      | x :: xrest => RatQ.add (RatQ.mul x it.dl) (packVal rest xrest)

/-- Transport cost `∑ g_i dc_i` paired via single-argument recursion on `items`. -/
def packCost : List SortedSlopeItem → List RatQ → RatQ
  | [], _ => RatQ.zero
  | it :: rest, xs =>
      match xs with
      | [] => RatQ.zero
      | x :: xrest => RatQ.add (RatQ.mul x it.dc) (packCost rest xrest)

/-- Box-feasibility predicate `0 ≤ x_i ≤ 1` matching item list length via single-argument recursion. -/
def boxFeasible : List SortedSlopeItem → List RatQ → Prop
  | [], xs => xs = []
  | _ :: rest, xs =>
      match xs with
      | [] => False
      | x :: xrest => RatQ.le RatQ.zero x ∧ RatQ.le x RatQ.one ∧ boxFeasible rest xrest

/-- Strict fractionality indicator (`0 < g < 1`) contributing `2` active atoms instead of `1`. -/
def isFracWeight (g : RatQ) : Bool :=
  RatQ.bltRat RatQ.zero g && RatQ.bltRat g RatQ.one

/-- Count of strictly fractional weights in a weight list. -/
def fracCount : List RatQ → Nat
  | [] => 0
  | g :: rest => (if isFracWeight g then 1 else 0) + fracCount rest

/-- Total active atoms: `2` for each strictly fractional sample, `1` for each integral sample. -/
def activeAtomCount : List RatQ → Nat
  | [] => 0
  | g :: rest => (if isFracWeight g then 2 else 1) + activeAtomCount rest

theorem activeAtomCount_eq_len_add_frac (gs : List RatQ) :
    activeAtomCount gs = gs.length + fracCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    show (if isFracWeight g then 2 else 1) + activeAtomCount rest =
         (rest.length + 1) + ((if isFracWeight g then 1 else 0) + fracCount rest)
    rw [ih]
    cases isFracWeight g with
    | true =>
      show 2 + (rest.length + fracCount rest) = (rest.length + 1) + (1 + fracCount rest)
      have h1 : (rest.length + 1) + (1 + fracCount rest) =
                rest.length + ((1 + 1) + fracCount rest) := by
        rw [Nat.add_assoc rest.length 1 (1 + fracCount rest), ← Nat.add_assoc 1 1 (fracCount rest)]
      have h2 : rest.length + (2 + fracCount rest) = 2 + (rest.length + fracCount rest) := by
        rw [Nat.add_left_comm rest.length 2 (fracCount rest)]
      rw [h1]
      exact h2.symm
    | false =>
      show 1 + (rest.length + fracCount rest) = (rest.length + 1) + (0 + fracCount rest)
      rw [Nat.zero_add, Nat.add_comm rest.length 1, Nat.add_assoc]

private theorem isFracWeight_zero : isFracWeight RatQ.zero = false := by decide

private theorem isFracWeight_one : isFracWeight RatQ.one = false := by decide

private theorem greedyPack_zero_fracCount :
    ∀ items : List SortedSlopeItem, fracCount (greedyPack items RatQ.zero) = 0
  | [] => rfl
  | it :: rest => by
    unfold greedyPack
    have hz : RatQ.bleRat RatQ.zero RatQ.zero = true := (RatQ.bleRat_iff _ _).mpr (RatQ.le_refl _)
    rw [hz]
    show (if isFracWeight RatQ.zero then 1 else 0) + fracCount (greedyPack rest RatQ.zero) = 0
    rw [isFracWeight_zero, greedyPack_zero_fracCount rest]
    rfl

theorem greedyPack_length : ∀ (items : List SortedSlopeItem) (rem : RatQ),
    (greedyPack items rem).length = items.length
  | [], _ => rfl
  | it :: rest, rem => by
    unfold greedyPack
    cases RatQ.bleRat rem RatQ.zero with
    | true =>
      show (greedyPack rest RatQ.zero).length + 1 = rest.length + 1
      rw [greedyPack_length rest RatQ.zero]
    | false =>
      cases RatQ.bleRat it.dc rem with
      | true =>
        show (greedyPack rest (RatQ.sub rem it.dc)).length + 1 = rest.length + 1
        rw [greedyPack_length rest (RatQ.sub rem it.dc)]
      | false =>
        show (greedyPack rest RatQ.zero).length + 1 = rest.length + 1
        rw [greedyPack_length rest RatQ.zero]

/-- `OT-4` Greedy packing activates at most `1` fractional sample. -/
theorem greedyPack_fracCount_le_one :
    ∀ (items : List SortedSlopeItem) (rem : RatQ), fracCount (greedyPack items rem) ≤ 1
  | [], _ => Nat.zero_le 1
  | it :: rest, rem => by
    unfold greedyPack
    cases RatQ.bleRat rem RatQ.zero with
    | true =>
      show (if isFracWeight RatQ.zero then 1 else 0) + fracCount (greedyPack rest RatQ.zero) ≤ 1
      rw [isFracWeight_zero, greedyPack_zero_fracCount rest]
      exact Nat.zero_le 1
    | false =>
      cases RatQ.bleRat it.dc rem with
      | true =>
        show (if isFracWeight RatQ.one then 1 else 0) +
             fracCount (greedyPack rest (RatQ.sub rem it.dc)) ≤ 1
        rw [isFracWeight_one]
        show 0 + fracCount (greedyPack rest (RatQ.sub rem it.dc)) ≤ 1
        rw [Nat.zero_add]
        exact greedyPack_fracCount_le_one rest (RatQ.sub rem it.dc)
      | false =>
        show (if isFracWeight (RatQ.divPos rem it.dc it.dc_pos) then 1 else 0) +
             fracCount (greedyPack rest RatQ.zero) ≤ 1
        rw [greedyPack_zero_fracCount rest, Nat.add_zero]
        cases isFracWeight (RatQ.divPos rem it.dc it.dc_pos) with
        | true => exact Nat.le_refl 1
        | false => exact Nat.zero_le 1

/-- `OT-4` Greedy packing uses at most `N + 1` active atoms (`2608.03075` Thm. 3). -/
theorem greedyPack_active_atoms_le_n_plus_1 (items : List SortedSlopeItem) (rem : RatQ) :
    activeAtomCount (greedyPack items rem) ≤ items.length + 1 := by
  rw [activeAtomCount_eq_len_add_frac, greedyPack_length]
  exact Nat.add_le_add_left (greedyPack_fracCount_le_one items rem) items.length

/-- `OT-4` Greedy packing satisfies `[0, 1]` box bounds for every item. -/
theorem greedyPack_boxFeasible :
    ∀ (items : List SortedSlopeItem) (rem : RatQ), boxFeasible items (greedyPack items rem)
  | [], _ => rfl
  | it :: rest, rem => by
    unfold greedyPack
    cases hrem0 : RatQ.bleRat rem RatQ.zero with
    | true =>
      exact ⟨RatQ.le_refl RatQ.zero, by decide, greedyPack_boxFeasible rest RatQ.zero⟩
    | false =>
      have hpos : RatQ.lt RatQ.zero rem := by
        have hnot : ¬ RatQ.le rem RatQ.zero := by
          intro hle
          exact Bool.noConfusion (hrem0.symm.trans ((RatQ.bleRat_iff rem RatQ.zero).mpr hle))
        exact int_not_le_imp_lt hnot
      cases hdc : RatQ.bleRat it.dc rem with
      | true =>
        exact ⟨by decide, RatQ.le_refl RatQ.one, greedyPack_boxFeasible rest (RatQ.sub rem it.dc)⟩
      | false =>
        have hlt : RatQ.lt rem it.dc := by
          have hnot : ¬ RatQ.le it.dc rem := by
            intro hle
            exact Bool.noConfusion (hdc.symm.trans ((RatQ.bleRat_iff it.dc rem).mpr hle))
          exact int_not_le_imp_lt hnot
        have hnn : RatQ.le RatQ.zero (RatQ.divPos rem it.dc it.dc_pos) :=
          RatQ.divPos_nonneg (RatQ.le_of_lt hpos) it.dc_pos
        have hle1 : RatQ.le (RatQ.divPos rem it.dc it.dc_pos) RatQ.one :=
          (RatQ.divPos_le_iff rem it.dc RatQ.one it.dc_pos).mpr
            (ratq_le_of_eqv_right (RatQ.eqv_symm (RatQ.one_mul_eqv it.dc)) (RatQ.le_of_lt hlt))
        exact ⟨hnn, hle1, greedyPack_boxFeasible rest RatQ.zero⟩

private theorem packCost_greedy_zero :
    ∀ items : List SortedSlopeItem, RatQ.eqv (packCost items (greedyPack items RatQ.zero)) RatQ.zero
  | [] => RatQ.eqv_refl RatQ.zero
  | it :: rest => by
    unfold greedyPack
    have hz : RatQ.bleRat RatQ.zero RatQ.zero = true := (RatQ.bleRat_iff _ _).mpr (RatQ.le_refl _)
    rw [hz]
    show RatQ.eqv (RatQ.add (RatQ.mul RatQ.zero it.dc) (packCost rest (greedyPack rest RatQ.zero))) RatQ.zero
    exact RatQ.eqv_trans
      (RatQ.add_eqv_congr (ratq_zero_mul_eqv it.dc) (packCost_greedy_zero rest))
      (RatQ.add_zero_eqv RatQ.zero)

private theorem packVal_greedy_zero :
    ∀ items : List SortedSlopeItem, RatQ.eqv (packVal items (greedyPack items RatQ.zero)) RatQ.zero
  | [] => RatQ.eqv_refl RatQ.zero
  | it :: rest => by
    unfold greedyPack
    have hz : RatQ.bleRat RatQ.zero RatQ.zero = true := (RatQ.bleRat_iff _ _).mpr (RatQ.le_refl _)
    rw [hz]
    show RatQ.eqv (RatQ.add (RatQ.mul RatQ.zero it.dl) (packVal rest (greedyPack rest RatQ.zero))) RatQ.zero
    exact RatQ.eqv_trans
      (RatQ.add_eqv_congr (ratq_zero_mul_eqv it.dl) (packVal_greedy_zero rest))
      (RatQ.add_zero_eqv RatQ.zero)

/-- `OT-4` Greedy packing respects the residual budget `packCost ≤ rem` for any `rem ≥ 0`. -/
theorem greedyPack_cost_le :
    ∀ (items : List SortedSlopeItem) (rem : RatQ),
      RatQ.le RatQ.zero rem → RatQ.le (packCost items (greedyPack items rem)) rem
  | [], rem, hrem => hrem
  | it :: rest, rem, hrem => by
    unfold greedyPack
    cases hrem0 : RatQ.bleRat rem RatQ.zero with
    | true =>
      show RatQ.le (RatQ.add (RatQ.mul RatQ.zero it.dc) (packCost rest (greedyPack rest RatQ.zero))) rem
      have hz := RatQ.eqv_trans
        (RatQ.add_eqv_congr (ratq_zero_mul_eqv it.dc) (packCost_greedy_zero rest))
        (RatQ.add_zero_eqv RatQ.zero)
      exact ratq_le_of_eqv_left (RatQ.eqv_symm hz) hrem
    | false =>
      cases hdc : RatQ.bleRat it.dc rem with
      | true =>
        have hdcle : RatQ.le it.dc rem := (RatQ.bleRat_iff it.dc rem).mp hdc
        have hrem' : RatQ.le RatQ.zero (RatQ.sub rem it.dc) := ratq_sub_nonneg_of_le hdcle
        have ih := greedyPack_cost_le rest (RatQ.sub rem it.dc) hrem'
        show RatQ.le (RatQ.add (RatQ.mul RatQ.one it.dc) (packCost rest (greedyPack rest (RatQ.sub rem it.dc)))) rem
        have h1 := RatQ.add_le_add (RatQ.le_of_eqv (RatQ.one_mul_eqv it.dc)) ih
        have h2 : RatQ.eqv (RatQ.add it.dc (RatQ.sub rem it.dc)) rem :=
          RatQ.eqv_trans (RatQ.add_comm_eqv it.dc (RatQ.sub rem it.dc)) (ratq_sub_add_cancel_eqv rem it.dc)
        exact ratq_le_of_eqv_right h2 h1
      | false =>
        show RatQ.le (RatQ.add (RatQ.mul (RatQ.divPos rem it.dc it.dc_pos) it.dc)
                               (packCost rest (greedyPack rest RatQ.zero))) rem
        have h1 := ratq_divPos_mul_cancel_eqv rem it.dc it.dc_pos
        have h2 := packCost_greedy_zero rest
        have h3 := RatQ.eqv_trans (RatQ.add_eqv_congr h1 h2) (RatQ.add_zero_eqv rem)
        exact RatQ.le_of_eqv h3

/-- Constructive exact LP dual multiplier `λ*` certifying Fractional Knapsack optimality. -/
def criticalSlope : List SortedSlopeItem → RatQ → RatQ
  | [], _ => RatQ.zero
  | it :: rest, rem =>
      if RatQ.bleRat rem RatQ.zero then RatQ.divPos it.dl it.dc it.dc_pos
      else if RatQ.bleRat it.dc rem then criticalSlope rest (RatQ.sub rem it.dc)
      else RatQ.divPos it.dl it.dc it.dc_pos

private theorem criticalSlope_nonneg :
    ∀ (items : List SortedSlopeItem) (rem : RatQ),
      isSlopeSorted items → RatQ.le RatQ.zero (criticalSlope items rem)
  | [], _, _ => RatQ.le_refl RatQ.zero
  | it :: rest, rem, hsort => by
    unfold criticalSlope
    cases RatQ.bleRat rem RatQ.zero with
    | true => exact RatQ.divPos_nonneg hsort.1 it.dc_pos
    | false =>
      cases RatQ.bleRat it.dc rem with
      | true => exact criticalSlope_nonneg rest (RatQ.sub rem it.dc) hsort.2.2
      | false => exact RatQ.divPos_nonneg hsort.1 it.dc_pos

private theorem criticalSlope_mul_dc_le_dl :
    ∀ (items : List SortedSlopeItem) (rem : RatQ) (hd : SortedSlopeItem),
      isSlopeSorted items →
      RatQ.le RatQ.zero hd.dl →
      (∀ j, j ∈ items → RatQ.le (RatQ.mul j.dl hd.dc) (RatQ.mul hd.dl j.dc)) →
      RatQ.le (RatQ.mul (criticalSlope items rem) hd.dc) hd.dl
  | [], _, hd, _, hdl, _ =>
    ratq_le_of_eqv_left (RatQ.eqv_symm (ratq_zero_mul_eqv hd.dc)) hdl
  | it :: rest, rem, hd, hsort, hdl, hdom => by
    unfold criticalSlope
    have hitDom : RatQ.le (RatQ.mul it.dl hd.dc) (RatQ.mul hd.dl it.dc) :=
      hdom it (List.Mem.head rest)
    have hitSlope : RatQ.le (RatQ.mul (RatQ.divPos it.dl it.dc it.dc_pos) hd.dc) hd.dl := by
      apply ratq_le_of_mul_pos_right it.dc_pos
      have hre : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.divPos it.dl it.dc it.dc_pos) hd.dc) it.dc)
                          (RatQ.mul it.dl hd.dc) := by
        have h1 := RatQ.mul_assoc_eqv (RatQ.divPos it.dl it.dc it.dc_pos) hd.dc it.dc
        have h2 := RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.divPos it.dl it.dc it.dc_pos)) (RatQ.mul_comm_eqv hd.dc it.dc)
        have h3 := RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.divPos it.dl it.dc it.dc_pos) it.dc hd.dc)
        have h4 := RatQ.mul_eqv_congr (ratq_divPos_mul_cancel_eqv it.dl it.dc it.dc_pos) (RatQ.eqv_refl hd.dc)
        exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4))
      exact ratq_le_of_eqv_left (RatQ.eqv_symm hre) hitDom
    cases RatQ.bleRat rem RatQ.zero with
    | true => exact hitSlope
    | false =>
      cases RatQ.bleRat it.dc rem with
      | true =>
        exact criticalSlope_mul_dc_le_dl rest (RatQ.sub rem it.dc) hd hsort.2.2 hdl
          (fun j hj => hdom j (List.Mem.tail it hj))
      | false => exact hitSlope

private theorem comp_sub_lam_le_zero_of_all_le :
    ∀ (items : List SortedSlopeItem) (xs : List RatQ) (lam : RatQ),
      boxFeasible items xs →
      (∀ j, j ∈ items → RatQ.le j.dl (RatQ.mul lam j.dc)) →
      RatQ.le (RatQ.sub (packVal items xs) (RatQ.mul lam (packCost items xs))) RatQ.zero
  | [], xs, lam, hbox, _ => by
    subst hbox
    have h1 := ratq_mul_zero_eqv lam
    have h2 := ratq_sub_eqv_congr (RatQ.eqv_refl RatQ.zero) h1
    exact RatQ.le_of_eqv (RatQ.eqv_trans h2 (ratq_sub_self_eqv RatQ.zero))
  | it :: rest, xs, lam, hbox, hle => by
    cases xs with
    | nil => exact False.elim hbox
    | cons x xrest =>
      have ih := comp_sub_lam_le_zero_of_all_le rest xrest lam hbox.2.2
        (fun j hj => hle j (List.Mem.tail it hj))
      have hit := hle it (List.Mem.head rest)
      have hterm : RatQ.le (RatQ.sub (RatQ.mul x it.dl) (RatQ.mul lam (RatQ.mul x it.dc))) RatQ.zero := by
        have h1 := RatQ.mul_le_mul_of_nonneg_left hit hbox.1
        have hre : RatQ.eqv (RatQ.mul x (RatQ.mul lam it.dc)) (RatQ.mul lam (RatQ.mul x it.dc)) := by
          have s1 := RatQ.eqv_symm (RatQ.mul_assoc_eqv x lam it.dc)
          have s2 := RatQ.mul_eqv_congr (RatQ.mul_comm_eqv x lam) (RatQ.eqv_refl it.dc)
          have s3 := RatQ.mul_assoc_eqv lam x it.dc
          exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 s3)
        have h2 := ratq_le_of_eqv_right hre h1
        exact ratq_le_of_eqv_right (ratq_sub_self_eqv (RatQ.mul lam (RatQ.mul x it.dc)))
          (ratq_sub_le_sub h2 (RatQ.le_refl _))
      have hsum := RatQ.add_le_add hterm ih
      have h0 := RatQ.add_zero_eqv RatQ.zero
      have hcomb := ratq_le_of_eqv_right h0 hsum
      -- Reassociate (a - b) + (c - d) == (a + c) - (b + d) == (a + c) - lam*(c1 + c2)
      let a := RatQ.mul x it.dl
      let b := RatQ.mul lam (RatQ.mul x it.dc)
      let c := packVal rest xrest
      let d := RatQ.mul lam (packCost rest xrest)
      have hre : RatQ.eqv
          (RatQ.sub (RatQ.add a c) (RatQ.mul lam (RatQ.add (RatQ.mul x it.dc) (packCost rest xrest))))
          (RatQ.add (RatQ.sub a b) (RatQ.sub c d)) := by
        have hdist := RatQ.mul_add_eqv lam (RatQ.mul x it.dc) (packCost rest xrest)
        have hsub := ratq_sub_eqv_congr (RatQ.eqv_refl (RatQ.add a c)) hdist
        have hneg := ratq_neg_add_eqv b d
        have h1 := RatQ.eqv_trans hsub
          (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.add a c)) hneg)
        have h2 := RatQ.add_assoc_eqv a c (RatQ.add (RatQ.neg b) (RatQ.neg d))
        have h3 := RatQ.eqv_symm (RatQ.add_assoc_eqv c (RatQ.neg b) (RatQ.neg d))
        have h4 := RatQ.add_eqv_congr (RatQ.add_comm_eqv c (RatQ.neg b)) (RatQ.eqv_refl (RatQ.neg d))
        have h5 := RatQ.add_assoc_eqv (RatQ.neg b) c (RatQ.neg d)
        have h6 := RatQ.eqv_symm (RatQ.add_assoc_eqv a (RatQ.neg b) (RatQ.add c (RatQ.neg d)))
        exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2
          (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl a)
            (RatQ.eqv_trans h3 (RatQ.eqv_trans h4 h5))) h6))
      exact ratq_le_of_eqv_left (RatQ.eqv_symm hre) hcomb

private theorem criticalSlope_complementary_slackness :
    ∀ (items : List SortedSlopeItem) (rem : RatQ) (xs : List RatQ),
      isSlopeSorted items → RatQ.le RatQ.zero rem → boxFeasible items xs →
      let lam := criticalSlope items rem
      RatQ.le
        (RatQ.sub (packVal items xs) (RatQ.mul lam (packCost items xs)))
        (RatQ.sub (packVal items (greedyPack items rem))
                  (RatQ.mul lam (packCost items (greedyPack items rem))))
  | [], _, xs, _, _, hbox => by
    subst hbox
    exact RatQ.le_refl _
  | it :: rest, rem, xs, hsort, hrem, hbox => by
    cases xs with
    | nil => exact False.elim hbox
    | cons x xrest =>
      have hlamSelf : ∀ w : RatQ,
          RatQ.eqv (RatQ.sub (RatQ.mul w it.dl)
                             (RatQ.mul (RatQ.divPos it.dl it.dc it.dc_pos) (RatQ.mul w it.dc)))
                   RatQ.zero := by
        intro w
        let lam0 := RatQ.divPos it.dl it.dc it.dc_pos
        have h1 : RatQ.eqv (RatQ.mul lam0 (RatQ.mul w it.dc)) (RatQ.mul w it.dl) := by
          have s1 := RatQ.eqv_symm (RatQ.mul_assoc_eqv lam0 w it.dc)
          have s2 := RatQ.mul_eqv_congr (RatQ.mul_comm_eqv lam0 w) (RatQ.eqv_refl it.dc)
          have s3 := RatQ.mul_assoc_eqv w lam0 it.dc
          have s4 := RatQ.mul_eqv_congr (RatQ.eqv_refl w) (ratq_divPos_mul_cancel_eqv it.dl it.dc it.dc_pos)
          exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4))
        exact RatQ.eqv_trans (ratq_sub_eqv_congr (RatQ.eqv_refl _) h1) (ratq_sub_self_eqv _)
      have hrestDom : ∀ j, j ∈ rest →
          RatQ.le j.dl (RatQ.mul (RatQ.divPos it.dl it.dc it.dc_pos) j.dc) := by
        intro j hj
        have hdj := hsort.2.1 j hj
        apply ratq_le_of_mul_pos_right it.dc_pos
        have hre : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.divPos it.dl it.dc it.dc_pos) j.dc) it.dc)
                            (RatQ.mul it.dl j.dc) := by
          have s1 := RatQ.mul_assoc_eqv (RatQ.divPos it.dl it.dc it.dc_pos) j.dc it.dc
          have s2 := RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.divPos it.dl it.dc it.dc_pos)) (RatQ.mul_comm_eqv j.dc it.dc)
          have s3 := RatQ.eqv_symm (RatQ.mul_assoc_eqv (RatQ.divPos it.dl it.dc it.dc_pos) it.dc j.dc)
          have s4 := RatQ.mul_eqv_congr (ratq_divPos_mul_cancel_eqv it.dl it.dc it.dc_pos) (RatQ.eqv_refl j.dc)
          exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4))
        exact ratq_le_of_eqv_right (RatQ.eqv_symm hre) hdj
      have hsplitEqv : ∀ (lam : RatQ) (w : RatQ) (ws : List RatQ),
          RatQ.eqv
            (RatQ.sub (RatQ.add (RatQ.mul w it.dl) (packVal rest ws))
                      (RatQ.mul lam (RatQ.add (RatQ.mul w it.dc) (packCost rest ws))))
            (RatQ.add (RatQ.sub (RatQ.mul w it.dl) (RatQ.mul lam (RatQ.mul w it.dc)))
                      (RatQ.sub (packVal rest ws) (RatQ.mul lam (packCost rest ws)))) := by
        intro lam w ws
        let a := RatQ.mul w it.dl
        let b := RatQ.mul lam (RatQ.mul w it.dc)
        let c := packVal rest ws
        let d := RatQ.mul lam (packCost rest ws)
        have hdist := RatQ.mul_add_eqv lam (RatQ.mul w it.dc) (packCost rest ws)
        have h1 := RatQ.eqv_trans
          (ratq_sub_eqv_congr (RatQ.eqv_refl (RatQ.add a c)) hdist)
          (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.add a c)) (ratq_neg_add_eqv b d))
        have h2 := RatQ.add_assoc_eqv a c (RatQ.add (RatQ.neg b) (RatQ.neg d))
        have h3 := RatQ.eqv_symm (RatQ.add_assoc_eqv c (RatQ.neg b) (RatQ.neg d))
        have h4 := RatQ.add_eqv_congr (RatQ.add_comm_eqv c (RatQ.neg b)) (RatQ.eqv_refl (RatQ.neg d))
        have h5 := RatQ.add_assoc_eqv (RatQ.neg b) c (RatQ.neg d)
        have h6 := RatQ.eqv_symm (RatQ.add_assoc_eqv a (RatQ.neg b) (RatQ.add c (RatQ.neg d)))
        exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2
          (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl a)
            (RatQ.eqv_trans h3 (RatQ.eqv_trans h4 h5))) h6))
      dsimp only
      unfold criticalSlope greedyPack
      cases hrem0 : RatQ.bleRat rem RatQ.zero with
      | true =>
        let lam0 := RatQ.divPos it.dl it.dc it.dc_pos
        have hL := hsplitEqv lam0 x xrest
        have hR := hsplitEqv lam0 RatQ.zero (greedyPack rest RatQ.zero)
        have hRrest : RatQ.eqv
            (RatQ.sub (packVal rest (greedyPack rest RatQ.zero))
                      (RatQ.mul lam0 (packCost rest (greedyPack rest RatQ.zero))))
            RatQ.zero := by
          have hv := packVal_greedy_zero rest
          have hc := RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl lam0) (packCost_greedy_zero rest))
            (ratq_mul_zero_eqv lam0)
          exact RatQ.eqv_trans (ratq_sub_eqv_congr hv hc) (ratq_sub_self_eqv RatQ.zero)
        have hL1 := RatQ.le_of_eqv (RatQ.eqv_trans (hlamSelf x) (RatQ.eqv_symm (hlamSelf RatQ.zero)))
        have hL2 := ratq_le_of_eqv_right (RatQ.eqv_symm hRrest)
          (comp_sub_lam_le_zero_of_all_le rest xrest lam0 hbox.2.2 hrestDom)
        exact RatQ.le_congr (RatQ.eqv_symm hL) (RatQ.eqv_symm hR) (RatQ.add_le_add hL1 hL2)
      | false =>
        cases hdc : RatQ.bleRat it.dc rem with
        | true =>
          have hdcle : RatQ.le it.dc rem := (RatQ.bleRat_iff it.dc rem).mp hdc
          let rem' := RatQ.sub rem it.dc
          let lam := criticalSlope rest rem'
          have hL := hsplitEqv lam x xrest
          have hR := hsplitEqv lam RatQ.one (greedyPack rest rem')
          have ih := criticalSlope_complementary_slackness rest rem' xrest
            hsort.2.2 (ratq_sub_nonneg_of_le hdcle) hbox.2.2
          have hdlGe : RatQ.le (RatQ.mul lam it.dc) it.dl :=
            criticalSlope_mul_dc_le_dl rest rem' it hsort.2.2 hsort.1 hsort.2.1
          have hdiffNn : RatQ.le RatQ.zero (RatQ.sub it.dl (RatQ.mul lam it.dc)) :=
            ratq_sub_nonneg_of_le hdlGe
          have hheadMul := RatQ.mul_le_mul_of_nonneg_right hbox.2.1 hdiffNn
          have hfactor : ∀ w : RatQ,
              RatQ.eqv (RatQ.mul w (RatQ.sub it.dl (RatQ.mul lam it.dc)))
                       (RatQ.sub (RatQ.mul w it.dl) (RatQ.mul lam (RatQ.mul w it.dc))) := by
            intro w
            have s1 := ratq_mul_sub_eqv w it.dl (RatQ.mul lam it.dc)
            have s2 : RatQ.eqv (RatQ.mul w (RatQ.mul lam it.dc)) (RatQ.mul lam (RatQ.mul w it.dc)) :=
              RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc_eqv w lam it.dc))
                (RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.mul_comm_eqv w lam) (RatQ.eqv_refl it.dc))
                  (RatQ.mul_assoc_eqv lam w it.dc))
            exact RatQ.eqv_trans s1 (ratq_sub_eqv_congr (RatQ.eqv_refl _) s2)
          have hhead := RatQ.le_congr (hfactor x) (hfactor RatQ.one) hheadMul
          exact RatQ.le_congr (RatQ.eqv_symm hL) (RatQ.eqv_symm hR) (RatQ.add_le_add hhead ih)
        | false =>
          let lam0 := RatQ.divPos it.dl it.dc it.dc_pos
          let g := RatQ.divPos rem it.dc it.dc_pos
          have hL := hsplitEqv lam0 x xrest
          have hR := hsplitEqv lam0 g (greedyPack rest RatQ.zero)
          have hRrest : RatQ.eqv
              (RatQ.sub (packVal rest (greedyPack rest RatQ.zero))
                        (RatQ.mul lam0 (packCost rest (greedyPack rest RatQ.zero))))
              RatQ.zero := by
            have hv := packVal_greedy_zero rest
            have hc := RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl lam0) (packCost_greedy_zero rest))
              (ratq_mul_zero_eqv lam0)
            exact RatQ.eqv_trans (ratq_sub_eqv_congr hv hc) (ratq_sub_self_eqv RatQ.zero)
          have hL1 := RatQ.le_of_eqv (RatQ.eqv_trans (hlamSelf x) (RatQ.eqv_symm (hlamSelf g)))
          have hL2 := ratq_le_of_eqv_right (RatQ.eqv_symm hRrest)
            (comp_sub_lam_le_zero_of_all_le rest xrest lam0 hbox.2.2 hrestDom)
          exact RatQ.le_congr (RatQ.eqv_symm hL) (RatQ.eqv_symm hR) (RatQ.add_le_add hL1 hL2)

private theorem criticalSlope_budget_saturation :
    ∀ (items : List SortedSlopeItem) (rem : RatQ),
      RatQ.le RatQ.zero rem →
      RatQ.eqv (RatQ.mul (criticalSlope items rem) rem)
               (RatQ.mul (criticalSlope items rem) (packCost items (greedyPack items rem)))
  | [], rem, _ =>
    RatQ.eqv_trans (ratq_zero_mul_eqv rem) (RatQ.eqv_symm (ratq_zero_mul_eqv RatQ.zero))
  | it :: rest, rem, hrem => by
    unfold criticalSlope greedyPack
    cases hrem0 : RatQ.bleRat rem RatQ.zero with
    | true =>
      have hremEq0 : RatQ.eqv rem RatQ.zero :=
        RatQ.le_antisymm_eqv ((RatQ.bleRat_iff rem RatQ.zero).mp hrem0) hrem
      have hgc0 : RatQ.eqv
          (RatQ.add (RatQ.mul RatQ.zero it.dc) (packCost rest (greedyPack rest RatQ.zero)))
          RatQ.zero :=
        RatQ.eqv_trans (RatQ.add_eqv_congr (ratq_zero_mul_eqv it.dc) (packCost_greedy_zero rest))
          (RatQ.add_zero_eqv RatQ.zero)
      exact RatQ.mul_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_trans hremEq0 (RatQ.eqv_symm hgc0))
    | false =>
      cases hdc : RatQ.bleRat it.dc rem with
      | true =>
        have hdcle : RatQ.le it.dc rem := (RatQ.bleRat_iff it.dc rem).mp hdc
        let rem' := RatQ.sub rem it.dc
        let lam := criticalSlope rest rem'
        have ih := criticalSlope_budget_saturation rest rem' (ratq_sub_nonneg_of_le hdcle)
        have hremSplit : RatQ.eqv rem (RatQ.add (RatQ.mul RatQ.one it.dc) rem') :=
          RatQ.eqv_trans
            (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_comm_eqv it.dc rem') (ratq_sub_add_cancel_eqv rem it.dc)))
            (RatQ.add_eqv_congr (RatQ.eqv_symm (RatQ.one_mul_eqv it.dc)) (RatQ.eqv_refl rem'))
        have h1 := RatQ.mul_eqv_congr (RatQ.eqv_refl lam) hremSplit
        have h2 := RatQ.mul_add_eqv lam (RatQ.mul RatQ.one it.dc) rem'
        have h3 := RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.mul lam (RatQ.mul RatQ.one it.dc))) ih
        have h4 := RatQ.eqv_symm (RatQ.mul_add_eqv lam (RatQ.mul RatQ.one it.dc)
          (packCost rest (greedyPack rest rem')))
        exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4))
      | false =>
        have hgc : RatQ.eqv
            (RatQ.add (RatQ.mul (RatQ.divPos rem it.dc it.dc_pos) it.dc)
                      (packCost rest (greedyPack rest RatQ.zero)))
            rem :=
          RatQ.eqv_trans
            (RatQ.add_eqv_congr (ratq_divPos_mul_cancel_eqv rem it.dc it.dc_pos) (packCost_greedy_zero rest))
            (RatQ.add_zero_eqv rem)
        exact RatQ.mul_eqv_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hgc)

/-- `OT-4` Constructive bang-per-buck Fractional Knapsack greedy optimality & `<= N + 1` atoms
    (`2608.03075` Thm. 3) for ARBITRARY length `N = items.length`. -/
theorem greedyPack_dominates_any_feasible (items : List SortedSlopeItem) (rem : RatQ) (xs : List RatQ)
    (hsort : isSlopeSorted items)
    (hrem : RatQ.le RatQ.zero rem)
    (hbox : boxFeasible items xs)
    (hcost : RatQ.le (packCost items xs) rem) :
    GreedyKnapsackOptSpec items.length
      (packVal items (greedyPack items rem))
      (packVal items xs)
      (packCost items (greedyPack items rem))
      rem
      (activeAtomCount (greedyPack items rem)) := by
  refine ⟨?_, greedyPack_cost_le items rem hrem, greedyPack_active_atoms_le_n_plus_1 items rem⟩
  let lam := criticalSlope items rem
  have hlamNn : RatQ.le RatQ.zero lam := criticalSlope_nonneg items rem hsort
  have hcs := criticalSlope_complementary_slackness items rem xs hsort hrem hbox
  have hsat := criticalSlope_budget_saturation items rem hrem
  have hcostMul : RatQ.le (RatQ.mul lam (packCost items xs))
                          (RatQ.mul lam (packCost items (greedyPack items rem))) :=
    ratq_le_of_eqv_right hsat (RatQ.mul_le_mul_of_nonneg_left hcost hlamNn)
  have hsum := RatQ.add_le_add hcs hcostMul
  exact RatQ.le_congr
    (ratq_sub_add_cancel_eqv (packVal items xs) (RatQ.mul lam (packCost items xs)))
    (ratq_sub_add_cancel_eqv (packVal items (greedyPack items rem))
                             (RatQ.mul lam (packCost items (greedyPack items rem))))
    hsum

/-! ### 3. Constructive Sharpness & BugCert Disproofs (`OT-3`, `OT-4`) -/

/-- Decidable check for `OT-3` objective equivalence on a single sample split. -/
def checkSplitObjEqv (aPlus aMinus lPlus lMinus : RatQ) : Bool :=
  let orig := RatQ.add (RatQ.mul aPlus lPlus) (RatQ.mul aMinus lMinus)
  let knap := RatQ.add lMinus (RatQ.mul aPlus (RatQ.sub lPlus lMinus))
  RatQ.beqRat orig knap

/-- `OT-3` sharpness witness: unnormalized split `aPlus + aMinus != 1` breaks objective identity. -/
theorem bug_ot3_unnormalized_split_breaks_eqv :
    checkSplitObjEqv (RatQ.mkQ 1 2) (RatQ.mkQ 1 4) (RatQ.ofNat 4) (RatQ.ofNat 2) = false := by
  decide

/-- `OT-4` sharpness witness: raw-gain sort (`(dl=3, dc=3)` before `(dl=2, dc=1)` at budget `R=2`)
    gets `2` while slope-sorted greedy gets `3` (`BUG4a`). -/
def bug4RawGainItems : List SortedSlopeItem :=
  [⟨RatQ.ofNat 3, RatQ.ofNat 3, by decide⟩, ⟨RatQ.ofNat 2, RatQ.ofNat 1, by decide⟩]

def bug4SlopeSortedItems : List SortedSlopeItem :=
  [⟨RatQ.ofNat 2, RatQ.ofNat 1, by decide⟩, ⟨RatQ.ofNat 3, RatQ.ofNat 3, by decide⟩]

theorem bug_ot4_raw_gain_sort_suboptimal :
    RatQ.bltRat
      (packVal bug4RawGainItems (greedyPack bug4RawGainItems (RatQ.ofNat 2)))
      (packVal bug4SlopeSortedItems (greedyPack bug4SlopeSortedItems (RatQ.ofNat 2))) = true := by
  decide

/-- `OT-4` sharpness witness: two fractional items (`1/2, 1/2`) use `4 > 2 + 1 = 3` active atoms. -/
theorem bug_ot4_two_fractional_exceeds_n_plus_1 :
    decide (activeAtomCount [RatQ.mkQ 1 2, RatQ.mkQ 1 2] ≤ 2 + 1) = false := by
  decide

theorem bugcert_ot3_disproof :
    ¬ (∀ aMinus : RatQ, checkSplitObjEqv (RatQ.mkQ 1 2) aMinus (RatQ.ofNat 4) (RatQ.ofNat 2) = true) :=
  BugCert.disproof_forall_bool
    (fun aMinus => checkSplitObjEqv (RatQ.mkQ 1 2) aMinus (RatQ.ofNat 4) (RatQ.ofNat 2))
    (RatQ.mkQ 1 4) bug_ot3_unnormalized_split_breaks_eqv

theorem bugcert_ot4_disproof :
    ¬ (∀ gs : List RatQ, decide (activeAtomCount gs ≤ 3) = true) :=
  BugCert.disproof_forall_bool
    (fun gs => decide (activeAtomCount gs ≤ 3))
    [RatQ.mkQ 1 2, RatQ.mkQ 1 2] bug_ot4_two_fractional_exceeds_n_plus_1

end DroOtCert.KnapsackCompression
