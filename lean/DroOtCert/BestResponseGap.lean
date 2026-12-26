/-
  DroOtCert.BestResponseGap — Pillar 3 (`OT-5..OT-6`)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, <= {propext}).
  Certifies:
    * `OT-5`: Distributional Best-Response duality-gap bound `Gap(x̄_T, Q̄_T) <= R_T / T + δ`
      over arbitrary horizon `T >= 1` (`2608.03075` Thm. 4, Assumps. 3–4) and `Gap <= ζ` implies
      `ζ`-saddle point (`2608.03075` Def. 2).
    * `OT-6`: Exploitable Best-Response-to-`x̄_T` Trap (`2608.03075` Remark 3) on
      `ℓ(x, z) = max((x+1)z, (x-1)z) = x z + |z|` (`x, z ∈ [-1, 1]`, `ẑ_1 = 0`, `ρ = 1`):
      exact gap `Gap(0, Q_p) = |2p - 1|`, vanishing iff `p = 1/2`, exploding to `1` at `p ∈ {0, 1}`.
    * Sharpness disproofs via `ConstellationCore.BugCert`.
-/
import Vendor.ConstellationCoreSingle
import DroOtCert.Types
import DroOtCert.Spec.CoreSpec
import DroOtCert.RatQBridge

namespace DroOtCert.BestResponseGap

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open DroOtCert.Spec
open DroOtCert.RatQBridge

/-! ### 1. `OT-5`: Distributional Best-Response Duality Gap & `zeta`-Saddle Point (Arbitrary `T`) -/

/-- `OT-5` Theorem 4 (`2608.03075`): Arbitrary-horizon `T` Distributional Best-Response duality
    gap bound & `zeta`-saddle point certification (Def. 2, Assumps. 3–4). -/
theorem thm4_distributional_best_response_gap {T : Nat}
    (f_xbar_Qstar f_xstar_Qbar f_xbar_Qbar R_T delta zeta : RatQ)
    (f_xt_Qstar f_xt_Qt f_xstar_Qt : Fin T → RatQ)
    (hjensen : RatQ.le (RatQ.mul (RatQ.ofNat T) f_xbar_Qstar) (sumFinQ T f_xt_Qstar))
    (horacle : ∀ t : Fin T, RatQ.le (f_xt_Qstar t) (RatQ.add (f_xt_Qt t) delta))
    (hregret : RatQ.le (RatQ.sub (sumFinQ T f_xt_Qt) (sumFinQ T f_xstar_Qt)) R_T)
    (hlin : RatQ.eqv (RatQ.mul (RatQ.ofNat T) f_xstar_Qbar) (sumFinQ T f_xstar_Qt))
    (hmin : RatQ.le f_xstar_Qbar f_xbar_Qbar)
    (hmax : RatQ.le f_xbar_Qbar f_xbar_Qstar)
    (hTpos : 0 < T)
    (hzeta : RatQ.le (RatQ.add R_T (RatQ.mul (RatQ.ofNat T) delta)) (RatQ.mul (RatQ.ofNat T) zeta)) :
    BestResponseGapSpec T f_xbar_Qstar f_xstar_Qbar f_xbar_Qbar R_T delta zeta := by
  -- Step 1: T * f_xbar_Qstar <= sum f_xt_Qstar <= sum f_xt_Qt + T * delta
  have h1 : RatQ.le (sumFinQ T f_xt_Qstar)
                    (RatQ.add (sumFinQ T f_xt_Qt) (RatQ.mul (RatQ.ofNat T) delta)) := by
    have hs := sumFinQ_le_of_pointwise horacle
    have ha := sumFinQ_add_eqv f_xt_Qt (fun _ => delta)
    have hc := sumFinQ_const_eqv T delta
    exact ratq_le_of_eqv_right
      (RatQ.eqv_trans ha (RatQ.add_eqv_congr (RatQ.eqv_refl _) hc)) hs
  have h2 := RatQ.le_trans hjensen h1
  -- Step 2: Subtract T * f_xstar_Qbar == sum f_xstar_Qt from both sides
  have hsub1 : RatQ.le
      (RatQ.sub (RatQ.mul (RatQ.ofNat T) f_xbar_Qstar) (RatQ.mul (RatQ.ofNat T) f_xstar_Qbar))
      (RatQ.sub (RatQ.add (sumFinQ T f_xt_Qt) (RatQ.mul (RatQ.ofNat T) delta))
                (sumFinQ T f_xstar_Qt)) :=
    ratq_sub_le_sub h2 (RatQ.le_of_eqv (RatQ.eqv_symm hlin))
  have hLdist := RatQ.eqv_symm (ratq_mul_sub_eqv (RatQ.ofNat T) f_xbar_Qstar f_xstar_Qbar)
  have hRre : RatQ.eqv
      (RatQ.sub (RatQ.add (sumFinQ T f_xt_Qt) (RatQ.mul (RatQ.ofNat T) delta))
                (sumFinQ T f_xstar_Qt))
      (RatQ.add (RatQ.sub (sumFinQ T f_xt_Qt) (sumFinQ T f_xstar_Qt))
                (RatQ.mul (RatQ.ofNat T) delta)) := by
    have s1 := RatQ.add_assoc_eqv (sumFinQ T f_xt_Qt) (RatQ.mul (RatQ.ofNat T) delta)
                 (RatQ.neg (sumFinQ T f_xstar_Qt))
    have s2 := RatQ.add_eqv_congr (RatQ.eqv_refl (sumFinQ T f_xt_Qt))
                 (RatQ.add_comm_eqv (RatQ.mul (RatQ.ofNat T) delta) (RatQ.neg (sumFinQ T f_xstar_Qt)))
    have s3 := RatQ.eqv_symm (RatQ.add_assoc_eqv (sumFinQ T f_xt_Qt) (RatQ.neg (sumFinQ T f_xstar_Qt))
                 (RatQ.mul (RatQ.ofNat T) delta))
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 s3)
  have hgapScaled : RatQ.le
      (RatQ.mul (RatQ.ofNat T) (RatQ.sub f_xbar_Qstar f_xstar_Qbar))
      (RatQ.add R_T (RatQ.mul (RatQ.ofNat T) delta)) :=
    RatQ.le_trans (RatQ.le_congr hLdist hRre hsub1)
      (RatQ.add_le_add hregret (RatQ.le_refl (RatQ.mul (RatQ.ofNat T) delta)))
  -- Step 3: Divide by T > 0 to get Gap <= zeta, hence zeta-saddle point (Def. 2)
  have hgapZetaScaled : RatQ.le
      (RatQ.mul (RatQ.ofNat T) (RatQ.sub f_xbar_Qstar f_xstar_Qbar))
      (RatQ.mul (RatQ.ofNat T) zeta) :=
    RatQ.le_trans hgapScaled hzeta
  have hgapZeta : RatQ.le (RatQ.sub f_xbar_Qstar f_xstar_Qbar) zeta :=
    ratq_le_of_mul_pos_left (ratq_ofNat_pos hTpos) hgapZetaScaled
  have ha : RatQ.le f_xbar_Qstar (RatQ.add f_xstar_Qbar zeta) :=
    ratq_le_of_eqv_right (RatQ.add_comm_eqv zeta f_xstar_Qbar) (ratq_le_add_of_sub_le hgapZeta)
  have h1Saddle : RatQ.le (RatQ.sub f_xbar_Qstar zeta) f_xbar_Qbar :=
    RatQ.le_trans (ratq_sub_le_of_le_add ha) hmin
  have h2Saddle : RatQ.le f_xbar_Qbar (RatQ.add f_xstar_Qbar zeta) :=
    RatQ.le_trans hmax ha
  exact ⟨hgapScaled, h1Saddle, h2Saddle⟩

/-- Divided form of Theorem 4 (`Gap(x̄_T, Q̄_T) ≤ R_T / T + δ` for `T > 0`). -/
theorem thm4_divided_gap_bound {T : Nat} (hTpos : 0 < T)
    (gap R_T delta : RatQ)
    (hscaled : RatQ.le (RatQ.mul (RatQ.ofNat T) gap) (RatQ.add R_T (RatQ.mul (RatQ.ofNat T) delta))) :
    RatQ.le gap (RatQ.add (RatQ.divPos R_T (RatQ.ofNat T) (ratq_ofNat_pos hTpos)) delta) := by
  let tQ := RatQ.ofNat T
  have htPos : RatQ.lt RatQ.zero tQ := ratq_ofNat_pos hTpos
  apply ratq_le_of_mul_pos_left htPos
  have hrhs : RatQ.eqv
      (RatQ.mul tQ (RatQ.add (RatQ.divPos R_T tQ htPos) delta))
      (RatQ.add R_T (RatQ.mul tQ delta)) :=
    RatQ.eqv_trans (RatQ.mul_add_eqv tQ (RatQ.divPos R_T tQ htPos) delta)
      (RatQ.add_eqv_congr (ratq_mul_divPos_cancel_eqv R_T tQ htPos) (RatQ.eqv_refl _))
  exact ratq_le_of_eqv_right (RatQ.eqv_symm hrhs) hscaled

/-! ### 2. `OT-6`: Remark 3 Exploitable Best-Response-to-`x̄_T` Trap (`2608.03075` Rem. 3) -/

/-- Expected loss `f(x, Q_p) = x (2p - 1) + 1` on the Remark 3 game `ℓ(x, z) = x z + |z|`
    with `Q_p = p δ_{+1} + (1 - p) δ_{-1}`. -/
def remark3ExpectedLoss (x p : RatQ) : RatQ :=
  RatQ.add (RatQ.mul x (RatQ.sub (RatQ.mul (RatQ.ofNat 2) p) RatQ.one)) RatQ.one

/-- Optimal primal exploiter against `Q_p`: `-1` when `2p ≥ 1`, else `+1`. -/
def remark3Exploiter (p : RatQ) : RatQ :=
  if RatQ.bleRat RatQ.one (RatQ.mul (RatQ.ofNat 2) p) then RatQ.neg RatQ.one else RatQ.one

/-- Exact duality gap `Gap(0, Q_p) = f(0, Q_p) - f(x_exp(p), Q_p)`. -/
def remark3Gap (p : RatQ) : RatQ :=
  RatQ.sub RatQ.one (remark3ExpectedLoss (remark3Exploiter p) p)

/-- `OT-6` Every `Q_p` (`p ∈ [0, 1]`) achieves optimal value `1` at `x̄ = 0` (exact best response to `x̄ = 0`). -/
theorem remark3_all_Qp_best_response_at_zero (p : RatQ) :
    RatQ.eqv (remark3ExpectedLoss RatQ.zero p) RatQ.one :=
  RatQ.eqv_trans
    (RatQ.add_eqv_congr (ratq_zero_mul_eqv _) (RatQ.eqv_refl RatQ.one))
    (RatQ.zero_add_eqv RatQ.one)

/-- `OT-6` The exploiter `x_exp(p)` minimizes `f(x, Q_p)` over all `x ∈ [-1, 1]`, yielding
    exact gap `Gap(0, Q_p) = |2p - 1|`, vanishing iff `p = 1/2` (`2608.03075` Remark 3). -/
theorem remark3_exploitable_br_gap (p x : RatQ)
    (hp0 : RatQ.le RatQ.zero p) (hp1 : RatQ.le p RatQ.one)
    (hxLo : RatQ.le (RatQ.neg RatQ.one) x) (hxHi : RatQ.le x RatQ.one) :
    let bias := RatQ.sub (RatQ.mul (RatQ.ofNat 2) p) RatQ.one
    RatQ.le (remark3ExpectedLoss (remark3Exploiter p) p) (remark3ExpectedLoss x p) ∧
    RatQ.eqv (remark3Gap p) (RatQ.abs bias) ∧
    (RatQ.eqv (remark3Gap p) RatQ.zero ↔ RatQ.eqv p (RatQ.mkQ 1 2)) ∧
    RatQ.le (remark3Gap p) RatQ.one := by
  dsimp only
  let bias := RatQ.sub (RatQ.mul (RatQ.ofNat 2) p) RatQ.one
  have h2pGe0 : RatQ.le RatQ.zero (RatQ.mul (RatQ.ofNat 2) p) :=
    RatQ.mul_nonneg (by decide) hp0
  have h2pLe2 : RatQ.le (RatQ.mul (RatQ.ofNat 2) p) (RatQ.ofNat 2) :=
    ratq_le_of_eqv_right (RatQ.mul_one_eqv (RatQ.ofNat 2))
      (RatQ.mul_le_mul_of_nonneg_left hp1 (by decide))
  have hbiasLe1 : RatQ.le bias RatQ.one := by
    have h1 := ratq_sub_le_sub h2pLe2 (RatQ.le_refl RatQ.one)
    have h21 : RatQ.eqv (RatQ.sub (RatQ.ofNat 2) RatQ.one) RatQ.one := by decide
    exact ratq_le_of_eqv_right h21 h1
  have hnegBiasLe1 : RatQ.le (RatQ.neg bias) RatQ.one := by
    have h1 : RatQ.le (RatQ.neg RatQ.one) bias :=
      ratq_le_of_eqv_left (ratq_zero_sub_eqv RatQ.one) (ratq_sub_le_sub h2pGe0 (RatQ.le_refl RatQ.one))
    have h2 := RatQ.neg_le_neg h1
    exact ratq_le_of_eqv_right (ratq_neg_neg_eqv RatQ.one) h2
  have hgapEq : RatQ.eqv (remark3Gap p) (RatQ.abs bias) := by
    unfold remark3Gap remark3ExpectedLoss remark3Exploiter
    cases hle : RatQ.bleRat RatQ.one (RatQ.mul (RatQ.ofNat 2) p) with
    | true =>
      have hbiasNn : RatQ.le RatQ.zero bias :=
        ratq_sub_nonneg_of_le ((RatQ.bleRat_iff _ _).mp hle)
      have habs : RatQ.eqv (RatQ.abs bias) bias := by
        have hnumNn : (0 : Int) ≤ bias.num := (RatQ.zero_le_iff bias).mp hbiasNn
        show (bias.num.natAbs : Int) * (bias.den : Int) = bias.num * (bias.den : Int)
        cases hbn : bias.num with
        | ofNat k => rfl
        | negSucc k =>
          rw [hbn] at hnumNn
          exact False.elim (Int.lt_irrefl 0 (Int.lt_of_le_of_lt hnumNn (Int.negSucc_lt_zero k)))
      have h1 : RatQ.eqv (RatQ.mul (RatQ.neg RatQ.one) bias) (RatQ.neg bias) :=
        RatQ.eqv_trans (ratq_neg_mul_eqv RatQ.one bias) (ratq_neg_eqv_congr (RatQ.one_mul_eqv bias))
      have h2 := RatQ.eqv_trans
        (ratq_sub_eqv_congr (RatQ.eqv_refl RatQ.one) (RatQ.add_eqv_congr h1 (RatQ.eqv_refl RatQ.one)))
        (RatQ.eqv_trans
          (RatQ.add_eqv_congr (RatQ.eqv_refl RatQ.one) (ratq_neg_add_eqv (RatQ.neg bias) RatQ.one))
          (RatQ.eqv_trans
            (RatQ.add_eqv_congr (RatQ.eqv_refl RatQ.one)
              (RatQ.add_eqv_congr (ratq_neg_neg_eqv bias) (RatQ.eqv_refl (RatQ.neg RatQ.one))))
            (RatQ.eqv_trans
              (RatQ.add_eqv_congr (RatQ.eqv_refl RatQ.one) (RatQ.add_comm_eqv bias (RatQ.neg RatQ.one)))
              (RatQ.eqv_trans
                (RatQ.eqv_symm (RatQ.add_assoc_eqv RatQ.one (RatQ.neg RatQ.one) bias))
                (RatQ.eqv_trans
                  (RatQ.add_eqv_congr (ratq_add_neg_eqv RatQ.one) (RatQ.eqv_refl bias))
                  (RatQ.zero_add_eqv bias))))))
      exact RatQ.eqv_trans h2 (RatQ.eqv_symm habs)
    | false =>
      have hlt : RatQ.lt (RatQ.mul (RatQ.ofNat 2) p) RatQ.one := by
        have hnot : ¬ RatQ.le RatQ.one (RatQ.mul (RatQ.ofNat 2) p) := by
          intro h
          exact Bool.noConfusion (hle.symm.trans ((RatQ.bleRat_iff _ _).mpr h))
        exact int_not_le_imp_lt hnot
      have hbiasNeg : RatQ.lt bias RatQ.zero := by
        have hpos := ratq_sub_pos_of_lt hlt
        have heq := ratq_neg_sub_eqv (RatQ.mul (RatQ.ofNat 2) p) RatQ.one
        have hnegPos := ratq_lt_of_eqv_right (RatQ.eqv_symm heq) hpos
        have hnumPos : (0 : Int) < -bias.num := RatQ.pos_num_of_zero_lt hnegPos
        show bias.num * ((1 : Nat) : Int) < 0 * (bias.den : Int)
        rw [Int.natCast_one, Int.mul_one, Int.zero_mul]
        have h1 := Int.add_lt_add_right hnumPos bias.num
        rw [Int.zero_add, Int.add_left_neg] at h1
        exact h1
      have habs : RatQ.eqv (RatQ.abs bias) (RatQ.neg bias) := by
        have hbn : bias.num < 0 := by
          have h1 : bias.num * ((1 : Nat) : Int) < 0 * (bias.den : Int) := hbiasNeg
          rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h1
          exact h1
        show (bias.num.natAbs : Int) * (bias.den : Int) = (-bias.num) * (bias.den : Int)
        cases hnum : bias.num with
        | ofNat k =>
          rw [hnum] at hbn
          exact False.elim (Int.lt_irrefl 0 (Int.lt_of_le_of_lt (Int.natCast_nonneg k) hbn))
        | negSucc k => rfl
      have h1 := RatQ.one_mul_eqv bias
      have h2 := RatQ.eqv_trans
        (ratq_sub_eqv_congr (RatQ.eqv_refl RatQ.one) (RatQ.add_eqv_congr h1 (RatQ.eqv_refl RatQ.one)))
        (RatQ.eqv_trans
          (RatQ.add_eqv_congr (RatQ.eqv_refl RatQ.one) (ratq_neg_add_eqv bias RatQ.one))
          (RatQ.eqv_trans
            (RatQ.add_eqv_congr (RatQ.eqv_refl RatQ.one) (RatQ.add_comm_eqv (RatQ.neg bias) (RatQ.neg RatQ.one)))
            (RatQ.eqv_trans
              (RatQ.eqv_symm (RatQ.add_assoc_eqv RatQ.one (RatQ.neg RatQ.one) (RatQ.neg bias)))
              (RatQ.eqv_trans
                (RatQ.add_eqv_congr (ratq_add_neg_eqv RatQ.one) (RatQ.eqv_refl (RatQ.neg bias)))
                (RatQ.zero_add_eqv (RatQ.neg bias))))))
      exact RatQ.eqv_trans h2 (RatQ.eqv_symm habs)
  refine ⟨?_, hgapEq, ?_, ?_⟩
  · -- Minimality of remark3Exploiter p over x ∈ [-1, 1]
    unfold remark3ExpectedLoss remark3Exploiter
    apply RatQ.add_le_add _ (RatQ.le_refl RatQ.one)
    cases hle : RatQ.bleRat RatQ.one (RatQ.mul (RatQ.ofNat 2) p) with
    | true =>
      have hbiasNn : RatQ.le RatQ.zero bias :=
        ratq_sub_nonneg_of_le ((RatQ.bleRat_iff _ _).mp hle)
      exact RatQ.mul_le_mul_of_nonneg_right hxLo hbiasNn
    | false =>
      have hnot : ¬ RatQ.le RatQ.one (RatQ.mul (RatQ.ofNat 2) p) := by
        intro h
        exact Bool.noConfusion (hle.symm.trans ((RatQ.bleRat_iff _ _).mpr h))
      have hlt : RatQ.lt (RatQ.mul (RatQ.ofNat 2) p) RatQ.one := int_not_le_imp_lt hnot
      have hnegBiasNn : RatQ.le RatQ.zero (RatQ.neg bias) :=
        ratq_le_of_eqv_right (RatQ.eqv_symm (ratq_neg_sub_eqv (RatQ.mul (RatQ.ofNat 2) p) RatQ.one))
          (ratq_sub_nonneg_of_le (RatQ.le_of_lt hlt))
      have hm := RatQ.mul_le_mul_of_nonneg_right hxHi hnegBiasNn
      have h1 := RatQ.neg_le_neg hm
      have hL : RatQ.eqv (RatQ.neg (RatQ.mul RatQ.one (RatQ.neg bias))) (RatQ.mul RatQ.one bias) :=
        RatQ.eqv_trans (ratq_neg_eqv_congr (ratq_mul_neg_eqv RatQ.one bias)) (ratq_neg_neg_eqv _)
      have hR : RatQ.eqv (RatQ.neg (RatQ.mul x (RatQ.neg bias))) (RatQ.mul x bias) :=
        RatQ.eqv_trans (ratq_neg_eqv_congr (ratq_mul_neg_eqv x bias)) (ratq_neg_neg_eqv _)
      exact RatQ.le_congr hL hR h1
  · -- Gap == 0 ↔ p == 1/2
    constructor
    · intro h0
      have habs0 : RatQ.eqv (RatQ.abs bias) RatQ.zero :=
        RatQ.eqv_trans (RatQ.eqv_symm hgapEq) h0
      have hnat0 : bias.num.natAbs = 0 := by
        have h1 : (bias.num.natAbs : Int) * ((1 : Nat) : Int) = 0 * (bias.den : Int) := habs0
        rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h1
        exact Int.ofNat.inj h1
      have hnum0 : bias.num = 0 := Int.natAbs_eq_zero.mp hnat0
      have hbias0 : RatQ.eqv bias RatQ.zero := by
        show bias.num * ((1 : Nat) : Int) = 0 * (bias.den : Int)
        rw [hnum0, Int.zero_mul, Int.zero_mul]
      have h2p1 : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) p) RatQ.one :=
        RatQ.eqv_trans (RatQ.eqv_symm (ratq_sub_add_cancel_eqv (RatQ.mul (RatQ.ofNat 2) p) RatQ.one))
          (RatQ.eqv_trans (RatQ.add_eqv_congr hbias0 (RatQ.eqv_refl RatQ.one)) (RatQ.zero_add_eqv RatQ.one))
      have h2half : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) (RatQ.mkQ 1 2)) RatQ.one := by decide
      apply ratq_eqv_of_mul_pos_right (c := RatQ.ofNat 2) (by decide)
      exact RatQ.eqv_trans (RatQ.mul_comm_eqv p (RatQ.ofNat 2))
        (RatQ.eqv_trans h2p1
          (RatQ.eqv_trans (RatQ.eqv_symm h2half) (RatQ.mul_comm_eqv (RatQ.ofNat 2) (RatQ.mkQ 1 2))))
    · intro hpHalf
      have h2p1 : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) p) RatQ.one :=
        RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.ofNat 2)) hpHalf) (by decide)
      have hbias0 : RatQ.eqv bias RatQ.zero :=
        RatQ.eqv_trans (ratq_sub_eqv_congr h2p1 (RatQ.eqv_refl RatQ.one)) (ratq_sub_self_eqv RatQ.one)
      have hnum0 : bias.num = 0 := by
        have h1 : bias.num * ((1 : Nat) : Int) = 0 * (bias.den : Int) := hbias0
        rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h1
        exact h1
      have habs0 : RatQ.eqv (RatQ.abs bias) RatQ.zero := by
        show (bias.num.natAbs : Int) * ((1 : Nat) : Int) = 0 * (bias.den : Int)
        rw [hnum0, Int.zero_mul]
        rfl
      exact RatQ.eqv_trans hgapEq habs0
  · -- Gap <= 1
    apply ratq_le_of_eqv_left (RatQ.eqv_symm hgapEq)
    cases ratq_le_total RatQ.zero bias with
    | inl hnn =>
      have habs : RatQ.eqv (RatQ.abs bias) bias := by
        have hnumNn : (0 : Int) ≤ bias.num := (RatQ.zero_le_iff bias).mp hnn
        show (bias.num.natAbs : Int) * (bias.den : Int) = bias.num * (bias.den : Int)
        cases hbn : bias.num with
        | ofNat k => rfl
        | negSucc k =>
          rw [hbn] at hnumNn
          exact False.elim (Int.lt_irrefl 0 (Int.lt_of_le_of_lt hnumNn (Int.negSucc_lt_zero k)))
      exact ratq_le_of_eqv_left (RatQ.eqv_symm habs) hbiasLe1
    | inr hnp =>
      have habs : RatQ.eqv (RatQ.abs bias) (RatQ.neg bias) := by
        have hnumNp : bias.num ≤ 0 := by
          have h1 : bias.num * ((1 : Nat) : Int) ≤ 0 * (bias.den : Int) := hnp
          rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h1
          exact h1
        show (bias.num.natAbs : Int) * (bias.den : Int) = (-bias.num) * (bias.den : Int)
        cases hbn : bias.num with
        | ofNat k =>
          cases k with
          | zero => rfl
          | succ m =>
            rw [hbn] at hnumNp
            exact False.elim (Int.lt_irrefl 0
              (Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.zero_lt_succ m)) hnumNp))
        | negSucc k => rfl
      exact ratq_le_of_eqv_left (RatQ.eqv_symm habs) hnegBiasLe1

/-! ### 3. Constructive Sharpness & BugCert Disproofs (`OT-5`, `OT-6`) -/

/-- `OT-6` pure best response `p = 1` (`δ_{+1}`) explodes duality gap from `0` to `1`. -/
theorem bug_ot6_pure_br_plus1_explodes_gap :
    RatQ.beqRat (remark3Gap RatQ.one) RatQ.one = true ∧
    RatQ.beqRat (remark3Gap RatQ.one) RatQ.zero = false := by
  constructor <;> decide

/-- `OT-6` pure best response `p = 0` (`δ_{-1}`) explodes duality gap from `0` to `1`. -/
theorem bug_ot6_pure_br_minus1_explodes_gap :
    RatQ.beqRat (remark3Gap RatQ.zero) RatQ.one = true ∧
    RatQ.beqRat (remark3Gap RatQ.zero) RatQ.zero = false := by
  constructor <;> decide

/-- `OT-5` sharpness witness: omitting oracle error `δ = 1` breaks `2 * Gap <= R_T` when `R_T = 0, Gap = 1`. -/
def checkGapWithoutDelta (T : Nat) (gap R_T : RatQ) : Bool :=
  RatQ.bleRat (RatQ.mul (RatQ.ofNat T) gap) R_T

theorem bug_ot5_omitted_oracle_delta :
    checkGapWithoutDelta 2 RatQ.one RatQ.zero = false := by
  decide

theorem bugcert_ot5_disproof :
    ¬ (∀ gap : RatQ, checkGapWithoutDelta 2 gap RatQ.zero = true) :=
  BugCert.disproof_forall_bool (fun gap => checkGapWithoutDelta 2 gap RatQ.zero)
    RatQ.one bug_ot5_omitted_oracle_delta

theorem bugcert_ot6_disproof :
    ¬ (∀ p : RatQ, RatQ.beqRat (remark3Gap p) RatQ.zero = true) :=
  BugCert.disproof_forall_bool (fun p => RatQ.beqRat (remark3Gap p) RatQ.zero)
    RatQ.one bug_ot6_pure_br_plus1_explodes_gap.2

end DroOtCert.BestResponseGap
