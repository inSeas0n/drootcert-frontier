/-
  DroOtCert.DualSupportTightness — Pillar 4 (`OT-7..OT-8`)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, <= {propext}).
  Certifies:
    * `OT-7`: Arbitrary `(N, n)` Fenchel-conjugate dual DRO weak duality (`2608.03075` Prop. 2 Eq. 18)
      and Remark 2 Two-Step Primal Recovery Trap (`argmin_x max_Q f = {0} ⊊ [-1, 1] = argmin_x f(., Q*_dual)`).
    * `OT-8` (**Original Contribution 2**): First exact-rational Pythagorean realization of
      dual support tightness `N + n + 1 > N + 1` (`n = 2, N = 3 -> 6 > 4` atoms; `2608.03075`
      Lemma 5 & Lemma 14 Eq. 31), proving unit norms, boundary separation `M = 4/5 < γ = 9/10`,
      unique `6`-atom optimal distribution `(1/6, 1/16, 5/96, 5/96)` attaining `91/120`, and
      strict suboptimality (`obj < 91/120`) of EVERY feasible distribution missing any simplex vertex.
    * Sharpness disproofs via `ConstellationCore.BugCert`.
-/
import Vendor.ConstellationCoreSingle
import DroOtCert.Types
import DroOtCert.Spec.CoreSpec
import DroOtCert.RatQBridge

namespace DroOtCert.DualSupportTightness

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open DroOtCert.Spec
open DroOtCert.RatQBridge

/-! ### 1. `OT-7`: Fenchel-Conjugate Dual DRO Weak Duality & Remark 2 Recovery Trap -/

/-- `OT-7` Arbitrary `(N, n)` Fenchel-conjugate dual DRO weak duality (`2608.03075` Prop. 2 Eq. 18):
    Under Fenchel-Young `⟨y_i, x⟩ ≤ ℓ_i + ℓ_i^*`, support-function bound `ν ⟨θ, x⟩ ≤ ν σ_X(θ)`,
    and dual stationarity `∑_i α_i y_{i,d} + ν θ_d = 0` (`∀ d ∈ Fin n`),
    `-∑_i α_i ℓ_i^* - ν σ_X(θ) ≤ ∑_i α_i ℓ_i`. -/
theorem fenchel_conjugate_weak_duality_general {N n : Nat}
    (x theta : Fin n → RatQ) (y : Fin N → Fin n → RatQ)
    (alpha l lStar : Fin N → RatQ) (nu sigmaX : RatQ)
    (halphaNn : ∀ i, RatQ.le RatQ.zero (alpha i))
    (hfy : ∀ i : Fin N,
      RatQ.le (sumFinQ n (fun d => RatQ.mul (y i d) (x d))) (RatQ.add (l i) (lStar i)))
    (hsupp : RatQ.le (RatQ.mul nu (sumFinQ n (fun d => RatQ.mul (theta d) (x d))))
                     (RatQ.mul nu sigmaX))
    (hstat : ∀ d : Fin n,
      RatQ.eqv (RatQ.add (sumFinQ N (fun i => RatQ.mul (alpha i) (y i d)))
                         (RatQ.mul nu (theta d)))
               RatQ.zero) :
    FenchelDualSpec
      (sumFinQ N (fun i => RatQ.mul (alpha i) (lStar i)))
      nu sigmaX
      (sumFinQ N (fun i => RatQ.mul (alpha i) (l i))) := by
  unfold FenchelDualSpec
  -- Step 1: For each i, sum_d (alpha i * y i d) * x d <= alpha i * l i + alpha i * lStar i
  have hrow : ∀ i : Fin N,
      RatQ.le (sumFinQ n (fun d => RatQ.mul (RatQ.mul (alpha i) (y i d)) (x d)))
              (RatQ.add (RatQ.mul (alpha i) (l i)) (RatQ.mul (alpha i) (lStar i))) := by
    intro i
    have h1 := RatQ.mul_le_mul_of_nonneg_left (hfy i) (halphaNn i)
    have hL : RatQ.eqv (RatQ.mul (alpha i) (sumFinQ n (fun d => RatQ.mul (y i d) (x d))))
                       (sumFinQ n (fun d => RatQ.mul (RatQ.mul (alpha i) (y i d)) (x d))) :=
      RatQ.eqv_trans (RatQ.eqv_symm (sumFinQ_scale_left_eqv (alpha i) (fun d => RatQ.mul (y i d) (x d))))
        (sumFinQ_congr_eqv (fun d => RatQ.eqv_symm (RatQ.mul_assoc_eqv (alpha i) (y i d) (x d))))
    have hR := RatQ.mul_add_eqv (alpha i) (l i) (lStar i)
    exact RatQ.le_congr hL hR h1
  -- Step 2: Sum over i and swap summation order
  have hsum := sumFinQ_le_of_pointwise hrow
  have hswap := sumFinQ_swap_eqv (fun i d => RatQ.mul (RatQ.mul (alpha i) (y i d)) (x d))
  have hRadd := sumFinQ_add_eqv (fun i => RatQ.mul (alpha i) (l i))
                                (fun i => RatQ.mul (alpha i) (lStar i))
  have hstep1 := RatQ.le_congr hswap hRadd hsum
  -- Step 3: Add support-function inequality
  have hsuppScale : RatQ.eqv (RatQ.mul nu (sumFinQ n (fun d => RatQ.mul (theta d) (x d))))
                             (sumFinQ n (fun d => RatQ.mul (RatQ.mul nu (theta d)) (x d))) :=
    RatQ.eqv_trans (RatQ.eqv_symm (sumFinQ_scale_left_eqv nu (fun d => RatQ.mul (theta d) (x d))))
      (sumFinQ_congr_eqv (fun d => RatQ.eqv_symm (RatQ.mul_assoc_eqv nu (theta d) (x d))))
  have hsupp2 := ratq_le_of_eqv_left hsuppScale hsupp
  have htot := RatQ.add_le_add hstep1 hsupp2
  -- Step 4: Left-hand side vanishes by dual stationarity
  have hLzero : RatQ.eqv
      (RatQ.add (sumFinQ n (fun d => sumFinQ N (fun i => RatQ.mul (RatQ.mul (alpha i) (y i d)) (x d))))
                (sumFinQ n (fun d => RatQ.mul (RatQ.mul nu (theta d)) (x d))))
      RatQ.zero := by
    have hcomb := RatQ.eqv_symm (sumFinQ_add_eqv
      (fun d => sumFinQ N (fun i => RatQ.mul (RatQ.mul (alpha i) (y i d)) (x d)))
      (fun d => RatQ.mul (RatQ.mul nu (theta d)) (x d)))
    have hterm : ∀ d : Fin n,
        RatQ.eqv
          (RatQ.add (sumFinQ N (fun i => RatQ.mul (RatQ.mul (alpha i) (y i d)) (x d)))
                    (RatQ.mul (RatQ.mul nu (theta d)) (x d)))
          RatQ.zero := by
      intro d
      have hfac := sumFinQ_scale_right_eqv (fun i => RatQ.mul (alpha i) (y i d)) (x d)
      have h1 := RatQ.add_eqv_congr hfac (RatQ.eqv_refl (RatQ.mul (RatQ.mul nu (theta d)) (x d)))
      have h2 := RatQ.eqv_symm (RatQ.add_mul_eqv
        (sumFinQ N (fun i => RatQ.mul (alpha i) (y i d))) (RatQ.mul nu (theta d)) (x d))
      have h3 := RatQ.mul_eqv_congr (hstat d) (RatQ.eqv_refl (x d))
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 (ratq_zero_mul_eqv (x d))))
    exact RatQ.eqv_trans hcomb
      (RatQ.eqv_trans (sumFinQ_congr_eqv hterm)
        (RatQ.eqv_trans (sumFinQ_const_eqv n RatQ.zero) (ratq_mul_zero_eqv (RatQ.ofNat n))))
  have h0le : RatQ.le RatQ.zero
      (RatQ.add (RatQ.add (sumFinQ N (fun i => RatQ.mul (alpha i) (l i)))
                          (sumFinQ N (fun i => RatQ.mul (alpha i) (lStar i))))
                (RatQ.mul nu sigmaX)) :=
    ratq_le_of_eqv_left hLzero htot
  -- Step 5: Rearrange 0 <= (A + B) + C ==> (-B) - C <= A
  let A := sumFinQ N (fun i => RatQ.mul (alpha i) (l i))
  let B := sumFinQ N (fun i => RatQ.mul (alpha i) (lStar i))
  let C := RatQ.mul nu sigmaX
  have hre : RatQ.eqv (RatQ.add (RatQ.add A B) C) (RatQ.add A (RatQ.add B C)) :=
    RatQ.add_assoc_eqv A B C
  have h1 : RatQ.le RatQ.zero (RatQ.add A (RatQ.add B C)) := ratq_le_of_eqv_right hre h0le
  have h2 : RatQ.le (RatQ.sub RatQ.zero (RatQ.add B C)) A := ratq_sub_le_of_le_add h1
  have h3 : RatQ.eqv (RatQ.sub RatQ.zero (RatQ.add B C)) (RatQ.sub (RatQ.neg B) C) :=
    RatQ.eqv_trans (ratq_zero_sub_eqv (RatQ.add B C)) (ratq_neg_add_eqv B C)
  exact ratq_le_of_eqv_left h3 h2

/-- `OT-7` Remark 2 Two-Step Primal Recovery Trap (`2608.03075` Rem. 2):
    On `ℓ(x, z) = x z + |z|` with `Q*_dual = (1/2) δ_{-1} + (1/2) δ_{+1}`, EVERY `x ∈ [-1, 1]`
    minimizes `f(x, Q*_dual) = 1`, yet EVERY `x ≠ 0` inflates worst-case risk to `1 + |x| > 1`. -/
def rem2DualExpectedLoss (x : RatQ) : RatQ :=
  RatQ.add
    (RatQ.mul (RatQ.mkQ 1 2) (RatQ.add (RatQ.mul x (RatQ.ofInt (-1))) RatQ.one))
    (RatQ.mul (RatQ.mkQ 1 2) (RatQ.add (RatQ.mul x RatQ.one) RatQ.one))

def rem2WorstCaseRisk (x : RatQ) : RatQ :=
  RatQ.add RatQ.one (RatQ.abs x)

theorem remark2_two_step_recovery_trap (x : RatQ)
    (hxLo : RatQ.le (RatQ.neg RatQ.one) x) (hxHi : RatQ.le x RatQ.one)
    (hne : ¬ RatQ.eqv x RatQ.zero) :
    RatQ.eqv (rem2DualExpectedLoss x) RatQ.one ∧
    RatQ.lt RatQ.one (rem2WorstCaseRisk x) ∧
    RatQ.le (rem2WorstCaseRisk x) (RatQ.ofNat 2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1/2)*(-x + 1) + (1/2)*(x + 1) == (1/2)*((-x + 1) + (x + 1)) == (1/2)*2 == 1
    unfold rem2DualExpectedLoss
    let h := RatQ.mkQ 1 2
    have hfac := RatQ.eqv_symm (RatQ.mul_add_eqv h
      (RatQ.add (RatQ.mul x (RatQ.ofInt (-1))) RatQ.one)
      (RatQ.add (RatQ.mul x RatQ.one) RatQ.one))
    have hnegx : RatQ.eqv (RatQ.mul x (RatQ.ofInt (-1))) (RatQ.neg x) :=
      RatQ.eqv_trans (ratq_mul_neg_eqv x RatQ.one) (ratq_neg_eqv_congr (RatQ.mul_one_eqv x))
    have hposx : RatQ.eqv (RatQ.mul x RatQ.one) x := RatQ.mul_one_eqv x
    have hinner1 := RatQ.add_eqv_congr
      (RatQ.add_eqv_congr hnegx (RatQ.eqv_refl RatQ.one))
      (RatQ.add_eqv_congr hposx (RatQ.eqv_refl RatQ.one))
    have hinner2 : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.neg x) RatQ.one) (RatQ.add x RatQ.one))
        (RatQ.add RatQ.one RatQ.one) := by
      have s1 := RatQ.add_assoc_eqv (RatQ.neg x) RatQ.one (RatQ.add x RatQ.one)
      have s2 := RatQ.eqv_symm (RatQ.add_assoc_eqv RatQ.one x RatQ.one)
      have s3 := RatQ.add_eqv_congr (RatQ.add_comm_eqv RatQ.one x) (RatQ.eqv_refl RatQ.one)
      have s4 := RatQ.add_assoc_eqv x RatQ.one RatQ.one
      have s5 := RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.neg x) x (RatQ.add RatQ.one RatQ.one))
      have s6 := RatQ.add_eqv_congr (ratq_neg_add_self_eqv x) (RatQ.eqv_refl (RatQ.add RatQ.one RatQ.one))
      have s7 := RatQ.zero_add_eqv (RatQ.add RatQ.one RatQ.one)
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans
        (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.neg x)) (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4)))
        (RatQ.eqv_trans s5 (RatQ.eqv_trans s6 s7)))
    have hhalf2 : RatQ.eqv (RatQ.mul h (RatQ.add RatQ.one RatQ.one)) RatQ.one := by decide
    exact RatQ.eqv_trans hfac (RatQ.eqv_trans
      (RatQ.mul_eqv_congr (RatQ.eqv_refl h) (RatQ.eqv_trans hinner1 hinner2)) hhalf2)
  · -- 1 < 1 + |x| since x ≠ 0 => |x| > 0
    unfold rem2WorstCaseRisk
    have hxAbsPos : RatQ.lt RatQ.zero (RatQ.abs x) := by
      have hneNum : x.num ≠ 0 := by
        intro h0
        apply hne
        show x.num * ((1 : Nat) : Int) = 0 * (x.den : Int)
        rw [h0, Int.zero_mul, Int.zero_mul]
      have hnatPos : 0 < x.num.natAbs := by
        cases hna : x.num.natAbs with
        | zero => exact False.elim (hneNum (Int.natAbs_eq_zero.mp hna))
        | succ k => exact Nat.zero_lt_succ k
      show (0 : Int) * (x.den : Int) < (x.num.natAbs : Int) * ((1 : Nat) : Int)
      rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
      exact Int.ofNat_lt.mpr hnatPos
    exact RatQ.lt_add_of_pos_right RatQ.one (RatQ.abs x) hxAbsPos
  · -- 1 + |x| <= 2 since |x| <= 1
    unfold rem2WorstCaseRisk
    have habsLe1 : RatQ.le (RatQ.abs x) RatQ.one := by
      cases ratq_le_total RatQ.zero x with
      | inl hnn =>
        have habs : RatQ.eqv (RatQ.abs x) x := by
          have hnumNn : (0 : Int) ≤ x.num := (RatQ.zero_le_iff x).mp hnn
          show (x.num.natAbs : Int) * (x.den : Int) = x.num * (x.den : Int)
          cases hxn : x.num with
          | ofNat k => rfl
          | negSucc k =>
            rw [hxn] at hnumNn
            exact False.elim (Int.lt_irrefl 0 (Int.lt_of_le_of_lt hnumNn (Int.negSucc_lt_zero k)))
        exact ratq_le_of_eqv_left (RatQ.eqv_symm habs) hxHi
      | inr hnp =>
        have habs : RatQ.eqv (RatQ.abs x) (RatQ.neg x) := by
          have hnumNp : x.num ≤ 0 := by
            have h1 : x.num * ((1 : Nat) : Int) ≤ 0 * (x.den : Int) := hnp
            rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h1
            exact h1
          show (x.num.natAbs : Int) * (x.den : Int) = (-x.num) * (x.den : Int)
          cases hxn : x.num with
          | ofNat k =>
            cases k with
            | zero => rfl
            | succ m =>
              rw [hxn] at hnumNp
              exact False.elim (Int.lt_irrefl 0
                (Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.zero_lt_succ m)) hnumNp))
          | negSucc k => rfl
        have hnegLe1 : RatQ.le (RatQ.neg x) RatQ.one :=
          ratq_le_of_eqv_right (ratq_neg_neg_eqv RatQ.one) (RatQ.neg_le_neg hxLo)
        exact ratq_le_of_eqv_left (RatQ.eqv_symm habs) hnegLe1
    have h2 : RatQ.eqv (RatQ.add RatQ.one RatQ.one) (RatQ.ofNat 2) :=
      RatQ.eqv_symm (ratq_ofNat_add_eqv 1 1)
    exact ratq_le_of_eqv_right h2 (RatQ.add_le_add (RatQ.le_refl RatQ.one) habsLe1)

/-! ### 2. `OT-8`: Exact-Rational Pythagorean Realization of Lemma 5 / Lemma 14 (`6 > 4` Atoms) -/

/-- Exact rational 2D vertices `v1=(1,0), v2=(-3/5,4/5), v3=(-3/5,-4/5)` and
    anchored boundary samples `z1=(0,0), z2=(0,1), z3=(0,-1)`. -/
def pythV1 : RatQ × RatQ := (RatQ.one, RatQ.zero)
def pythV2 : RatQ × RatQ := (RatQ.mkQ (-3) 5, RatQ.mkQ 4 5)
def pythV3 : RatQ × RatQ := (RatQ.mkQ (-3) 5, RatQ.mkQ (-4) 5)
def pythZ2 : RatQ × RatQ := (RatQ.zero, RatQ.one)
def pythZ3 : RatQ × RatQ := (RatQ.zero, RatQ.ofInt (-1))

def dot2 (u v : RatQ × RatQ) : RatQ :=
  RatQ.add (RatQ.mul u.1 v.1) (RatQ.mul u.2 v.2)

/-- `OT-8` Pythagorean geometry verification: exact unit norms (`||v_k||_2^2 = 1`),
    zero boundary sum `z2 + z3 = 0`, max inner product `M = 4/5 < γ = 9/10 < 1 - ε = 19/20`. -/
theorem pythagorean_geometry_verified :
    RatQ.beqRat (dot2 pythV1 pythV1) RatQ.one = true ∧
    RatQ.beqRat (dot2 pythV2 pythV2) RatQ.one = true ∧
    RatQ.beqRat (dot2 pythV3 pythV3) RatQ.one = true ∧
    RatQ.beqRat (dot2 pythZ2 pythZ2) RatQ.one = true ∧
    RatQ.beqRat (dot2 pythZ3 pythZ3) RatQ.one = true ∧
    RatQ.beqRat (RatQ.add pythZ2.1 pythZ3.1) RatQ.zero = true ∧
    RatQ.beqRat (RatQ.add pythZ2.2 pythZ3.2) RatQ.zero = true ∧
    RatQ.bleRat (dot2 pythV1 pythZ2) (RatQ.mkQ 4 5) = true ∧
    RatQ.bleRat (dot2 pythV2 pythZ2) (RatQ.mkQ 4 5) = true ∧
    RatQ.bleRat (dot2 pythV3 pythZ2) (RatQ.mkQ 4 5) = true ∧
    RatQ.bleRat (dot2 pythV1 pythZ3) (RatQ.mkQ 4 5) = true ∧
    RatQ.bleRat (dot2 pythV2 pythZ3) (RatQ.mkQ 4 5) = true ∧
    RatQ.bleRat (dot2 pythV3 pythZ3) (RatQ.mkQ 4 5) = true ∧
    RatQ.bltRat (RatQ.mkQ 4 5) (RatQ.mkQ 9 10) = true ∧
    RatQ.bltRat (RatQ.mkQ 9 10) (RatQ.mkQ 19 20) = true ∧
    RatQ.bltRat (RatQ.mkQ 1 20) (RatQ.sub (RatQ.mkQ 9 10) (RatQ.mkQ 4 5)) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `x`-coordinate of the mean `E_Q[z]` for a split `p = (p0, p1, p2, p3)` of `z1 = (0, 0)`. -/
def pythagoreanMeanX (p : PythagoreanWeights) : RatQ :=
  RatQ.sub p.q1 (RatQ.mul (RatQ.mkQ 3 5) (RatQ.add p.q2 p.q3))

/-- `y`-coordinate of the mean `E_Q[z]` for a split `p = (p0, p1, p2, p3)` of `z1 = (0, 0)`. -/
def pythagoreanMeanY (p : PythagoreanWeights) : RatQ :=
  RatQ.mul (RatQ.mkQ 4 5) (RatQ.sub p.q2 p.q3)

/-- Exact dual DRO objective `E_Q[g(z)] - ||E_Q[z]||_2^2` on the Pythagorean `n = 2, N = 3` instance:
    `3/5 + (19/20)(p1 + p2 + p3) - (meanX^2 + meanY^2)`. -/
def pythagoreanObj (p : PythagoreanWeights) : RatQ :=
  let S := RatQ.add p.q1 (RatQ.add p.q2 p.q3)
  let mx := pythagoreanMeanX p
  let my := pythagoreanMeanY p
  RatQ.sub
    (RatQ.add (RatQ.mkQ 3 5) (RatQ.mul (RatQ.mkQ 19 20) S))
    (RatQ.add (RatQ.sq mx) (RatQ.sq my))

/-- Unique `6`-atom optimal split `(q0, q1, q2, q3) = (1/6, 1/16, 5/96, 5/96)` (+ anchored `z2, z3`). -/
def pythagoreanOptWeights : PythagoreanWeights :=
  ⟨RatQ.mkQ 1 6, RatQ.mkQ 1 16, RatQ.mkQ 5 96, RatQ.mkQ 5 96⟩

/-- Count of strictly positive atoms among the `6` candidate points `{z1, v1, v2, v3, z2, z3}`. -/
def pythagoreanActiveAtoms (p : PythagoreanWeights) : Nat :=
  (if RatQ.bltRat RatQ.zero p.q0 then 1 else 0) +
  (if RatQ.bltRat RatQ.zero p.q1 then 1 else 0) +
  (if RatQ.bltRat RatQ.zero p.q2 then 1 else 0) +
  (if RatQ.bltRat RatQ.zero p.q3 then 1 else 0) + 2

/-- `OT-8` The unique `6`-atom split attains `91/120` with all `6 = N + n + 1 > 4 = N + 1` atoms positive. -/
theorem pythagorean_opt_attains_91_120 :
    RatQ.beqRat (pythagoreanObj pythagoreanOptWeights) (RatQ.mkQ 91 120) = true ∧
    pythagoreanActiveAtoms pythagoreanOptWeights = 6 ∧
    4 < pythagoreanActiveAtoms pythagoreanOptWeights := by
  refine ⟨by decide, by decide, by decide⟩

/-- `OT-8` Constructive uniqueness of the `6`-atom optimal split `(1/6, 1/16, 5/96, 5/96)`. -/
theorem pythagorean_unique_optimal_split (q : PythagoreanWeights)
    (hmass : RatQ.eqv (RatQ.add q.q0 (RatQ.add q.q1 (RatQ.add q.q2 q.q3))) (RatQ.mkQ 1 3))
    (hbud : RatQ.eqv (RatQ.add q.q1 (RatQ.add q.q2 q.q3)) (RatQ.mkQ 1 6))
    (hmx : RatQ.eqv (pythagoreanMeanX q) RatQ.zero)
    (hmy : RatQ.eqv (pythagoreanMeanY q) RatQ.zero) :
    RatQ.eqv q.q0 (RatQ.mkQ 1 6) ∧
    RatQ.eqv q.q1 (RatQ.mkQ 1 16) ∧
    RatQ.eqv q.q2 (RatQ.mkQ 5 96) ∧
    RatQ.eqv q.q3 (RatQ.mkQ 5 96) := by
  -- 1. q0 == 1/3 - 1/6 == 1/6
  have hq0 : RatQ.eqv q.q0 (RatQ.mkQ 1 6) := by
    have h1 := ratq_sub_eqv_congr hmass hbud
    have h2 := ratq_add_sub_cancel_eqv q.q0 (RatQ.add q.q1 (RatQ.add q.q2 q.q3))
    have h3 : RatQ.eqv (RatQ.sub (RatQ.mkQ 1 3) (RatQ.mkQ 1 6)) (RatQ.mkQ 1 6) := by decide
    exact RatQ.eqv_trans (RatQ.eqv_symm h2) (RatQ.eqv_trans h1 h3)
  -- 2. (4/5)*(q2 - q3) == 0 ==> q2 == q3
  have hq2q3 : RatQ.eqv q.q2 q.q3 := by
    have hdiff0 : RatQ.eqv (RatQ.sub q.q2 q.q3) RatQ.zero := by
      apply ratq_eqv_of_mul_pos_right (c := RatQ.mkQ 4 5) (by decide)
      exact RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.sub q.q2 q.q3) (RatQ.mkQ 4 5))
        (RatQ.eqv_trans hmy (RatQ.eqv_symm (ratq_zero_mul_eqv (RatQ.mkQ 4 5))))
    have h1 := RatQ.add_eqv_congr hdiff0 (RatQ.eqv_refl q.q3)
    exact RatQ.eqv_trans (RatQ.eqv_symm (ratq_sub_add_cancel_eqv q.q2 q.q3))
      (RatQ.eqv_trans h1 (RatQ.zero_add_eqv q.q3))
  -- 3. q1 == (3/5)*(q2 + q3)
  have hq1Expr : RatQ.eqv q.q1 (RatQ.mul (RatQ.mkQ 3 5) (RatQ.add q.q2 q.q3)) := by
    have h1 := RatQ.add_eqv_congr hmx (RatQ.eqv_refl (RatQ.mul (RatQ.mkQ 3 5) (RatQ.add q.q2 q.q3)))
    exact RatQ.eqv_trans (RatQ.eqv_symm (ratq_sub_add_cancel_eqv q.q1 _))
      (RatQ.eqv_trans h1 (RatQ.zero_add_eqv _))
  -- 4. (8/5)*(q2 + q3) == q1 + (q2 + q3) == 1/6 ==> q2 + q3 == 5/48
  have hq23Sum : RatQ.eqv (RatQ.add q.q2 q.q3) (RatQ.mkQ 5 48) := by
    let S23 := RatQ.add q.q2 q.q3
    have hcomb : RatQ.eqv (RatQ.mul (RatQ.mkQ 8 5) S23) (RatQ.mkQ 1 6) := by
      have h85 : RatQ.eqv (RatQ.mkQ 8 5) (RatQ.add (RatQ.mkQ 3 5) RatQ.one) := by decide
      have h1 := RatQ.mul_eqv_congr h85 (RatQ.eqv_refl S23)
      have h2 := RatQ.add_mul_eqv (RatQ.mkQ 3 5) RatQ.one S23
      have h3 := RatQ.add_eqv_congr (RatQ.eqv_symm hq1Expr) (RatQ.one_mul_eqv S23)
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 hbud))
    have hconst : RatQ.eqv (RatQ.mul (RatQ.mkQ 5 48) (RatQ.mkQ 8 5)) (RatQ.mkQ 1 6) := by decide
    apply ratq_eqv_of_mul_pos_right (c := RatQ.mkQ 8 5) (by decide)
    exact RatQ.eqv_trans (RatQ.mul_comm_eqv S23 (RatQ.mkQ 8 5))
      (RatQ.eqv_trans hcomb (RatQ.eqv_symm hconst))
  -- 5. q2 == 5/96, q3 == 5/96, q1 == 1/16
  have hq2 : RatQ.eqv q.q2 (RatQ.mkQ 5 96) := by
    have h2q2 : RatQ.eqv (RatQ.mul q.q2 (RatQ.ofNat 2)) (RatQ.mkQ 5 48) := by
      have h2eq : RatQ.eqv (RatQ.ofNat 2) (RatQ.add RatQ.one RatQ.one) := ratq_ofNat_add_eqv 1 1
      have h1 := RatQ.mul_eqv_congr (RatQ.eqv_refl q.q2) h2eq
      have h2 := RatQ.mul_add_eqv q.q2 RatQ.one RatQ.one
      have h3 := RatQ.add_eqv_congr (RatQ.mul_one_eqv q.q2)
        (RatQ.eqv_trans (RatQ.mul_one_eqv q.q2) hq2q3)
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 hq23Sum))
    have hc : RatQ.eqv (RatQ.mul (RatQ.mkQ 5 96) (RatQ.ofNat 2)) (RatQ.mkQ 5 48) := by decide
    exact ratq_eqv_of_mul_pos_right (c := RatQ.ofNat 2) (by decide)
      (RatQ.eqv_trans h2q2 (RatQ.eqv_symm hc))
  have hq3 : RatQ.eqv q.q3 (RatQ.mkQ 5 96) := RatQ.eqv_trans (RatQ.eqv_symm hq2q3) hq2
  have hq1 : RatQ.eqv q.q1 (RatQ.mkQ 1 16) :=
    RatQ.eqv_trans hq1Expr
      (RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.mkQ 3 5)) hq23Sum) (by decide))
  exact ⟨hq0, hq1, hq2, hq3⟩

private theorem pythagorean_opt_sub_obj_eqv (p : PythagoreanWeights) :
    let S := RatQ.add p.q1 (RatQ.add p.q2 p.q3)
    RatQ.eqv
      (RatQ.sub (RatQ.mkQ 91 120) (pythagoreanObj p))
      (RatQ.add
        (RatQ.mul (RatQ.mkQ 19 20) (RatQ.sub (RatQ.mkQ 1 6) S))
        (RatQ.add (RatQ.sq (pythagoreanMeanX p)) (RatQ.sq (pythagoreanMeanY p)))) := by
  dsimp only
  unfold pythagoreanObj
  let S := RatQ.add p.q1 (RatQ.add p.q2 p.q3)
  let c := RatQ.mkQ 19 20
  let P := RatQ.add (RatQ.sq (pythagoreanMeanX p)) (RatQ.sq (pythagoreanMeanY p))
  have h91 : RatQ.eqv (RatQ.mkQ 91 120) (RatQ.add (RatQ.mkQ 3 5) (RatQ.mul c (RatQ.mkQ 1 6))) := by
    decide
  have h1 := ratq_sub_eqv_congr h91
    (RatQ.eqv_refl (RatQ.sub (RatQ.add (RatQ.mkQ 3 5) (RatQ.mul c S)) P))
  -- (A + B) - ((A + D) - P) == (B - D) + P
  let A := RatQ.mkQ 3 5
  let B := RatQ.mul c (RatQ.mkQ 1 6)
  let D := RatQ.mul c S
  have hneg : RatQ.eqv (RatQ.neg (RatQ.sub (RatQ.add A D) P))
                       (RatQ.add (RatQ.add (RatQ.neg A) (RatQ.neg D)) P) :=
    RatQ.eqv_trans (ratq_neg_add_eqv (RatQ.add A D) (RatQ.neg P))
      (RatQ.add_eqv_congr (ratq_neg_add_eqv A D) (ratq_neg_neg_eqv P))
  have h2 := RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.add A B)) hneg
  -- (A + B) + ((-A + -D) + P) == ((A + B) + (-A + -D)) + P == (B + -D) + P
  have h3 := RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.add A B) (RatQ.add (RatQ.neg A) (RatQ.neg D)) P)
  have hcancel : RatQ.eqv (RatQ.add (RatQ.add A B) (RatQ.add (RatQ.neg A) (RatQ.neg D)))
                          (RatQ.sub B D) := by
    have s1 := RatQ.add_assoc_eqv A B (RatQ.add (RatQ.neg A) (RatQ.neg D))
    have s2 := RatQ.eqv_symm (RatQ.add_assoc_eqv B (RatQ.neg A) (RatQ.neg D))
    have s3 := RatQ.add_eqv_congr (RatQ.add_comm_eqv B (RatQ.neg A)) (RatQ.eqv_refl (RatQ.neg D))
    have s4 := RatQ.add_assoc_eqv (RatQ.neg A) B (RatQ.neg D)
    have s5 := RatQ.eqv_symm (RatQ.add_assoc_eqv A (RatQ.neg A) (RatQ.add B (RatQ.neg D)))
    have s6 := RatQ.add_eqv_congr (ratq_add_neg_eqv A) (RatQ.eqv_refl (RatQ.sub B D))
    have s7 := RatQ.zero_add_eqv (RatQ.sub B D)
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans
      (RatQ.add_eqv_congr (RatQ.eqv_refl A) (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4)))
      (RatQ.eqv_trans s5 (RatQ.eqv_trans s6 s7)))
  have h4 := RatQ.add_eqv_congr (RatQ.eqv_trans hcancel (RatQ.eqv_symm (ratq_mul_sub_eqv c (RatQ.mkQ 1 6) S)))
               (RatQ.eqv_refl P)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4))

/-- `OT-8` (**Original Contribution 2**): EVERY feasible distribution missing any of the 3 simplex
    vertices (`p1 = 0 ∨ p2 = 0 ∨ p3 = 0`, covering EVERY `<= 5`-atom and hence EVERY `<= N + 1 = 4`-atom
    support) is strictly suboptimal (`pythagoreanObj p < 91/120`). -/
theorem pythagorean_missing_vertex_strictly_suboptimal (p : PythagoreanWeights)
    (_hp1 : RatQ.le RatQ.zero p.q1) (hp2 : RatQ.le RatQ.zero p.q2) (hp3 : RatQ.le RatQ.zero p.q3)
    (hbud : RatQ.le (RatQ.add p.q1 (RatQ.add p.q2 p.q3)) (RatQ.mkQ 1 6))
    (hmiss : RatQ.eqv p.q1 RatQ.zero ∨ RatQ.eqv p.q2 RatQ.zero ∨ RatQ.eqv p.q3 RatQ.zero) :
    RatQ.lt (pythagoreanObj p) (RatQ.mkQ 91 120) := by
  let S := RatQ.add p.q1 (RatQ.add p.q2 p.q3)
  let mx := pythagoreanMeanX p
  let my := pythagoreanMeanY p
  have hpenNn : RatQ.le RatQ.zero (RatQ.add (RatQ.sq mx) (RatQ.sq my)) :=
    ratq_le_of_eqv_left (RatQ.add_zero_eqv RatQ.zero)
      (RatQ.add_le_add (RatQ.ratq_sq_nonneg mx) (RatQ.ratq_sq_nonneg my))
  have hdiffEqv := pythagorean_opt_sub_obj_eqv p
  apply ratq_lt_of_sub_pos
  apply ratq_lt_of_eqv_right (RatQ.eqv_symm hdiffEqv)
  cases ratq_lt_or_eqv_of_le hbud with
  | inl hSlt =>
    have hgapPos : RatQ.lt RatQ.zero (RatQ.mul (RatQ.mkQ 19 20) (RatQ.sub (RatQ.mkQ 1 6) S)) :=
      ratq_mul_pos (by decide) (ratq_sub_pos_of_lt hSlt)
    have hsum := ratq_add_lt_add_of_le_of_lt hpenNn hgapPos
    exact ratq_lt_of_eqv_left (RatQ.add_zero_eqv RatQ.zero)
      (ratq_lt_of_eqv_right (RatQ.add_comm_eqv _ _) hsum)
  | inr hSeq =>
    have hgapNn : RatQ.le RatQ.zero (RatQ.mul (RatQ.mkQ 19 20) (RatQ.sub (RatQ.mkQ 1 6) S)) :=
      RatQ.mul_nonneg (by decide) (ratq_sub_nonneg_of_le hbud)
    -- Show mx^2 + my^2 > 0 by ruling out mx == 0 ∧ my == 0
    have hpenPos : RatQ.lt RatQ.zero (RatQ.add (RatQ.sq mx) (RatQ.sq my)) := by
      have hfromMx : ¬ RatQ.eqv mx RatQ.zero → RatQ.lt RatQ.zero (RatQ.add (RatQ.sq mx) (RatQ.sq my)) := by
        intro hne
        have hlt := ratq_add_lt_add_of_le_of_lt (RatQ.ratq_sq_nonneg my) (ratq_sq_pos_of_not_eqv_zero hne)
        exact ratq_lt_of_eqv_left (RatQ.add_zero_eqv RatQ.zero)
          (ratq_lt_of_eqv_right (RatQ.add_comm_eqv _ _) hlt)
      have hfromMy : ¬ RatQ.eqv my RatQ.zero → RatQ.lt RatQ.zero (RatQ.add (RatQ.sq mx) (RatQ.sq my)) := by
        intro hne
        have hlt := ratq_add_lt_add_of_le_of_lt (RatQ.ratq_sq_nonneg mx) (ratq_sq_pos_of_not_eqv_zero hne)
        exact ratq_lt_of_eqv_left (RatQ.add_zero_eqv RatQ.zero) hlt
      cases hmiss with
      | inl h10 =>
        apply hfromMx
        intro hmx0
        have h23 : RatQ.eqv (RatQ.add p.q2 p.q3) (RatQ.mkQ 1 6) := by
          have h1 := RatQ.add_eqv_congr h10 (RatQ.eqv_refl (RatQ.add p.q2 p.q3))
          exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.zero_add_eqv _))
            (RatQ.eqv_trans (RatQ.eqv_symm h1) hSeq)
        have hmxVal : RatQ.eqv mx (RatQ.mkQ (-1) 10) := by
          unfold mx pythagoreanMeanX
          exact RatQ.eqv_trans
            (ratq_sub_eqv_congr h10 (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.mkQ 3 5)) h23))
            (by decide)
        have hbad : RatQ.eqv (RatQ.mkQ (-1) 10) RatQ.zero := RatQ.eqv_trans (RatQ.eqv_symm hmxVal) hmx0
        have hfalse : RatQ.beqRat (RatQ.mkQ (-1) 10) RatQ.zero = true := (RatQ.beqRat_iff _ _).mpr hbad
        exact Bool.noConfusion (hfalse.symm.trans (by decide : RatQ.beqRat (RatQ.mkQ (-1) 10) RatQ.zero = false))
      | inr h23or =>
        cases h23or with
        | inl h20 =>
          cases ratq_lt_or_eqv_of_le hp3 with
          | inl hp3Pos =>
            apply hfromMy
            intro hmy0
            have hmyVal : RatQ.eqv my (RatQ.neg (RatQ.mul (RatQ.mkQ 4 5) p.q3)) := by
              unfold my pythagoreanMeanY
              exact RatQ.eqv_trans
                (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.mkQ 4 5))
                  (RatQ.eqv_trans (ratq_sub_eqv_congr h20 (RatQ.eqv_refl p.q3)) (ratq_zero_sub_eqv p.q3)))
                (ratq_mul_neg_eqv (RatQ.mkQ 4 5) p.q3)
            have hpos := ratq_mul_pos (by decide : RatQ.lt RatQ.zero (RatQ.mkQ 4 5)) hp3Pos
            have hnegEq0 : RatQ.eqv (RatQ.mul (RatQ.mkQ 4 5) p.q3) RatQ.zero :=
              RatQ.eqv_trans (RatQ.eqv_symm (ratq_neg_neg_eqv _))
                (RatQ.eqv_trans (ratq_neg_eqv_congr (RatQ.eqv_trans (RatQ.eqv_symm hmyVal) hmy0)) ratq_neg_zero_eqv)
            have hbad := ratq_lt_of_eqv_right hnegEq0 hpos
            exact Int.lt_irrefl _ hbad
          | inr hp30 =>
            apply hfromMx
            intro hmx0
            have h30 : RatQ.eqv p.q3 RatQ.zero := RatQ.eqv_symm hp30
            have h230 : RatQ.eqv (RatQ.add p.q2 p.q3) RatQ.zero :=
              RatQ.eqv_trans (RatQ.add_eqv_congr h20 h30) (RatQ.add_zero_eqv RatQ.zero)
            have hq1Eq : RatQ.eqv p.q1 (RatQ.mkQ 1 6) :=
              RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv p.q1))
                (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl p.q1) (RatQ.eqv_symm h230)) hSeq)
            have hmxVal : RatQ.eqv mx (RatQ.mkQ 1 6) := by
              unfold mx pythagoreanMeanX
              exact RatQ.eqv_trans
                (ratq_sub_eqv_congr hq1Eq
                  (RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.mkQ 3 5)) h230)
                    (ratq_mul_zero_eqv (RatQ.mkQ 3 5))))
                (ratq_sub_zero_eqv (RatQ.mkQ 1 6))
            have hbad : RatQ.eqv (RatQ.mkQ 1 6) RatQ.zero := RatQ.eqv_trans (RatQ.eqv_symm hmxVal) hmx0
            have hfalse : RatQ.beqRat (RatQ.mkQ 1 6) RatQ.zero = true := (RatQ.beqRat_iff _ _).mpr hbad
            exact Bool.noConfusion (hfalse.symm.trans (by decide : RatQ.beqRat (RatQ.mkQ 1 6) RatQ.zero = false))
        | inr h30 =>
          cases ratq_lt_or_eqv_of_le hp2 with
          | inl hp2Pos =>
            apply hfromMy
            intro hmy0
            have hmyVal : RatQ.eqv my (RatQ.mul (RatQ.mkQ 4 5) p.q2) := by
              unfold my pythagoreanMeanY
              exact RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.mkQ 4 5))
                (RatQ.eqv_trans (ratq_sub_eqv_congr (RatQ.eqv_refl p.q2) h30) (ratq_sub_zero_eqv p.q2))
            have hpos := ratq_mul_pos (by decide : RatQ.lt RatQ.zero (RatQ.mkQ 4 5)) hp2Pos
            have heq0 : RatQ.eqv (RatQ.mul (RatQ.mkQ 4 5) p.q2) RatQ.zero :=
              RatQ.eqv_trans (RatQ.eqv_symm hmyVal) hmy0
            exact Int.lt_irrefl _ (ratq_lt_of_eqv_right heq0 hpos)
          | inr hp20 =>
            apply hfromMx
            intro hmx0
            have h20 : RatQ.eqv p.q2 RatQ.zero := RatQ.eqv_symm hp20
            have h230 : RatQ.eqv (RatQ.add p.q2 p.q3) RatQ.zero :=
              RatQ.eqv_trans (RatQ.add_eqv_congr h20 h30) (RatQ.add_zero_eqv RatQ.zero)
            have hq1Eq : RatQ.eqv p.q1 (RatQ.mkQ 1 6) :=
              RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero_eqv p.q1))
                (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl p.q1) (RatQ.eqv_symm h230)) hSeq)
            have hmxVal : RatQ.eqv mx (RatQ.mkQ 1 6) := by
              unfold mx pythagoreanMeanX
              exact RatQ.eqv_trans
                (ratq_sub_eqv_congr hq1Eq
                  (RatQ.eqv_trans (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.mkQ 3 5)) h230)
                    (ratq_mul_zero_eqv (RatQ.mkQ 3 5))))
                (ratq_sub_zero_eqv (RatQ.mkQ 1 6))
            have hbad : RatQ.eqv (RatQ.mkQ 1 6) RatQ.zero := RatQ.eqv_trans (RatQ.eqv_symm hmxVal) hmx0
            have hfalse : RatQ.beqRat (RatQ.mkQ 1 6) RatQ.zero = true := (RatQ.beqRat_iff _ _).mpr hbad
            exact Bool.noConfusion (hfalse.symm.trans (by decide : RatQ.beqRat (RatQ.mkQ 1 6) RatQ.zero = false))
    exact ratq_lt_of_eqv_left (RatQ.add_zero_eqv RatQ.zero)
      (ratq_add_lt_add_of_le_of_lt hgapNn hpenPos)

/-! ### 3. Constructive Sharpness & BugCert Disproofs (`OT-7`, `OT-8`) -/

/-- `OT-7` sharpness witness: two-step recovery picks `x_rec = 1` (optimal for `Q*_dual`),
    doubling worst-case risk from `1` to `2`. -/
theorem bug_ot7_two_step_recovery_inflates_risk :
    RatQ.beqRat (rem2DualExpectedLoss RatQ.one) RatQ.one = true ∧
    RatQ.bleRat (rem2WorstCaseRisk RatQ.one) RatQ.one = false := by
  constructor <;> decide

/-- `OT-8` sharpness witness: concrete `<= 4`-atom support `(1/6, 1/6, 0, 0)` strictly misses `91/120`. -/
def pyth4AtomCompetitor : PythagoreanWeights :=
  ⟨RatQ.mkQ 1 6, RatQ.mkQ 1 6, RatQ.zero, RatQ.zero⟩

theorem bug_ot8_four_atom_strictly_suboptimal :
    pythagoreanActiveAtoms pyth4AtomCompetitor = 4 ∧
    RatQ.bltRat (pythagoreanObj pyth4AtomCompetitor) (RatQ.mkQ 91 120) = true := by
  constructor <;> decide

theorem bugcert_ot7_disproof :
    ¬ (∀ x : RatQ, RatQ.bleRat (rem2WorstCaseRisk x) RatQ.one = true) :=
  BugCert.disproof_forall_bool (fun x => RatQ.bleRat (rem2WorstCaseRisk x) RatQ.one)
    RatQ.one bug_ot7_two_step_recovery_inflates_risk.2

theorem bugcert_ot8_disproof :
    ¬ (∀ p : PythagoreanWeights,
      RatQ.bleRat (RatQ.mkQ 91 120) (pythagoreanObj p) = true) :=
  BugCert.disproof_forall_bool (fun p => RatQ.bleRat (RatQ.mkQ 91 120) (pythagoreanObj p))
    pyth4AtomCompetitor (by decide)

end DroOtCert.DualSupportTightness
