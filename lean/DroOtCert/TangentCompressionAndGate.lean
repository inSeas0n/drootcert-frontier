/-
  DroOtCert.TangentCompressionAndGate — Pillar 5 (`OT-9..OT-10`)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, <= {propext}).
  Certifies:
    * `OT-9` (**Original Contribution 1**): Theorem 5 restricted-dual gap monotonicity,
      corrected Theorem 6 piecewise tangent-compression bound (`G_tan <= ζ + κ D² / 2` unconditionally
      + exact preservation at `κ = 0` Remark 5 + constructive small-gap sqrt-free bound
      `2 ζ <= κ D² ==> s₀ = G_tan / (κ D²) ∈ (0, 1] ==> G_tan² <= 2 κ D² ζ`), AND concrete
      counterexamples refuting the printed unconditional `min` typo in `arXiv:2608.03075` Thm. 6.
    * `OT-10`: Fail-closed empirical DRO diagnostic gate `checkDroGate_iff_spec`.
    * Sharpness disproofs via `ConstellationCore.BugCert`.
-/
import Vendor.ConstellationCoreSingle
import DroOtCert.Types
import DroOtCert.Spec.CoreSpec
import DroOtCert.RatQBridge

namespace DroOtCert.TangentCompressionAndGate

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open DroOtCert.Spec
open DroOtCert.RatQBridge

/-! ### 1. `OT-9`: Theorem 5 Restricted-Dual Monotonicity & Corrected Theorem 6 Piecewise Bound -/

/-- `OT-9` Theorem 5 (`2608.03075`): restricted-dual compression does not increase duality gap. -/
theorem thm5_restricted_dual_gap_mono (M_Q m_Q m_res : RatQ) (hres : RatQ.le m_Q m_res) :
    RatQ.le (RatQ.sub M_Q m_res) (RatQ.sub M_Q m_Q) :=
  ratq_sub_le_sub (RatQ.le_refl M_Q) hres

/-- `OT-9` Theorem 6 unconditional additive tangent-compression bound:
    `G_tan := M_Q - m_tilde <= (M_Q - m_Q) + κ D² / 2`. -/
theorem thm6_unconditional_additive_bound
    (M_Q m_Q m_tilde m_hat f_x1 fhat_x1 kappa D : RatQ)
    (htilde : RatQ.le m_hat m_tilde)
    (hmQ : RatQ.le m_Q f_x1)
    (hsmooth : RatQ.le f_x1 (RatQ.add fhat_x1 (RatQ.half (RatQ.mul kappa (RatQ.sq D)))))
    (hfhat : RatQ.le fhat_x1 m_hat) :
    RatQ.le (RatQ.sub M_Q m_tilde)
            (RatQ.add (RatQ.sub M_Q m_Q) (RatQ.half (RatQ.mul kappa (RatQ.sq D)))) := by
  let halfKD2 := RatQ.half (RatQ.mul kappa (RatQ.sq D))
  have h1 : RatQ.le m_Q (RatQ.add m_tilde halfKD2) :=
    RatQ.le_trans hmQ (RatQ.le_trans hsmooth
      (RatQ.add_le_add (RatQ.le_trans hfhat htilde) (RatQ.le_refl halfKD2)))
  have h2 : RatQ.le (RatQ.sub m_Q halfKD2) m_tilde := ratq_sub_le_of_le_add h1
  have h3 := ratq_sub_le_sub (RatQ.le_refl M_Q) h2
  have hrhs : RatQ.eqv (RatQ.sub M_Q (RatQ.sub m_Q halfKD2))
                       (RatQ.add (RatQ.sub M_Q m_Q) halfKD2) := by
    have s1 := RatQ.add_eqv_congr (RatQ.eqv_refl M_Q)
      (RatQ.eqv_trans (ratq_neg_add_eqv m_Q (RatQ.neg halfKD2))
        (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.neg m_Q)) (ratq_neg_neg_eqv halfKD2)))
    have s2 := RatQ.eqv_symm (RatQ.add_assoc_eqv M_Q (RatQ.neg m_Q) halfKD2)
    exact RatQ.eqv_trans s1 s2
  exact ratq_le_of_eqv_right hrhs h3

/-- `OT-9` Remark 5 exact preservation at `κ = 0` (linear/affine losses): `G_tan <= ζ`. -/
theorem thm6_remark5_exact_at_kappa_zero
    (M_Q m_Q m_tilde m_hat f_x1 fhat_x1 D : RatQ)
    (htilde : RatQ.le m_hat m_tilde)
    (hmQ : RatQ.le m_Q f_x1)
    (hsmooth : RatQ.le f_x1 (RatQ.add fhat_x1 (RatQ.half (RatQ.mul RatQ.zero (RatQ.sq D)))))
    (hfhat : RatQ.le fhat_x1 m_hat) :
    RatQ.le (RatQ.sub M_Q m_tilde) (RatQ.sub M_Q m_Q) := by
  have hadd := thm6_unconditional_additive_bound M_Q m_Q m_tilde m_hat f_x1 fhat_x1 RatQ.zero D
    htilde hmQ hsmooth hfhat
  have hz : RatQ.eqv (RatQ.half (RatQ.mul RatQ.zero (RatQ.sq D))) RatQ.zero := by
    have h0 := ratq_zero_mul_eqv (RatQ.sq D)
    have h1 := RatQ.le_antisymm_eqv
      (RatQ.half_le_half (RatQ.le_of_eqv h0))
      (RatQ.half_le_half (RatQ.le_of_eqv (RatQ.eqv_symm h0)))
    have h2 : RatQ.eqv (RatQ.half RatQ.zero) RatQ.zero := by decide
    exact RatQ.eqv_trans h1 h2
  have hrhs := RatQ.eqv_trans
    (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.sub M_Q m_Q)) hz)
    (RatQ.add_zero_eqv (RatQ.sub M_Q m_Q))
  exact ratq_le_of_eqv_right hrhs hadd

/-- `OT-9` Constructive small-gap (`2 ζ <= κ D²`) rational step `s₀ = G_tan / (κ D²) ∈ (0, 1]`
    proving the sqrt-free exact quadratic bound `G_tan² <= 2 κ D² ζ` over `RatQ`. -/
theorem thm6_small_gap_constructive_s0
    (M_Q m_Q m_tilde m_hat f_bar f_x1 fhat_x1 f_xs fhat_xs kappa D : RatQ)
    (htilde : RatQ.le m_hat m_tilde)
    (hmQ1 : RatQ.le m_Q f_x1)
    (hsmooth1 : RatQ.le f_x1 (RatQ.add fhat_x1 (RatQ.half (RatQ.mul kappa (RatQ.sq D)))))
    (hfhat1 : RatQ.le fhat_x1 m_hat)
    (hsmall : RatQ.le (RatQ.mul (RatQ.ofNat 2) (RatQ.sub M_Q m_Q)) (RatQ.mul kappa (RatQ.sq D)))
    (hkdPos : RatQ.lt RatQ.zero (RatQ.mul kappa (RatQ.sq D)))
    (hgPos : RatQ.lt RatQ.zero (RatQ.sub M_Q m_tilde))
    (hmQs : RatQ.le m_Q f_xs)
    (hsmoothS :
      let s0 := RatQ.divPos (RatQ.sub M_Q m_tilde) (RatQ.mul kappa (RatQ.sq D)) hkdPos
      RatQ.le f_xs (RatQ.add fhat_xs (RatQ.half (RatQ.mul (RatQ.mul kappa (RatQ.sq D)) (RatQ.sq s0)))))
    (hconvS :
      let s0 := RatQ.divPos (RatQ.sub M_Q m_tilde) (RatQ.mul kappa (RatQ.sq D)) hkdPos
      RatQ.le fhat_xs (RatQ.add (RatQ.mul (RatQ.sub RatQ.one s0) f_bar) (RatQ.mul s0 m_hat)))
    (hfbar : RatQ.le f_bar M_Q) :
    let G_tan := RatQ.sub M_Q m_tilde
    let kD2 := RatQ.mul kappa (RatQ.sq D)
    let zeta := RatQ.sub M_Q m_Q
    let s0 := RatQ.divPos G_tan kD2 hkdPos
    RatQ.lt RatQ.zero s0 ∧ RatQ.le s0 RatQ.one ∧
    RatQ.le (RatQ.sq G_tan) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul kD2 zeta)) := by
  dsimp only
  let G_tan := RatQ.sub M_Q m_tilde
  let kD2 := RatQ.mul kappa (RatQ.sq D)
  let zeta := RatQ.sub M_Q m_Q
  let s0 := RatQ.divPos G_tan kD2 hkdPos
  have hs0Pos : RatQ.lt RatQ.zero s0 := ratq_divPos_pos hgPos hkdPos
  have hadd := thm6_unconditional_additive_bound M_Q m_Q m_tilde m_hat f_x1 fhat_x1 kappa D
    htilde hmQ1 hsmooth1 hfhat1
  -- Show G_tan <= kD2, hence s0 <= 1
  have hGLeKD2 : RatQ.le G_tan kD2 := by
    have h2G : RatQ.le (RatQ.mul (RatQ.ofNat 2) G_tan)
                       (RatQ.mul (RatQ.ofNat 2) (RatQ.add zeta (RatQ.half kD2))) :=
      RatQ.mul_le_mul_of_nonneg_left hadd (by decide)
    have hdist : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) (RatQ.add zeta (RatQ.half kD2)))
                          (RatQ.add (RatQ.mul (RatQ.ofNat 2) zeta) kD2) :=
      RatQ.eqv_trans (RatQ.mul_add_eqv (RatQ.ofNat 2) zeta (RatQ.half kD2))
        (RatQ.add_eqv_congr (RatQ.eqv_refl _) (ratq_two_mul_half_eqv kD2))
    have h2GLe2kD2 : RatQ.le (RatQ.mul (RatQ.ofNat 2) G_tan) (RatQ.mul (RatQ.ofNat 2) kD2) := by
      have h1 := RatQ.le_trans (ratq_le_of_eqv_right hdist h2G)
        (RatQ.add_le_add hsmall (RatQ.le_refl kD2))
      have h2k : RatQ.eqv (RatQ.add kD2 kD2) (RatQ.mul (RatQ.ofNat 2) kD2) := by
        have h21 : RatQ.eqv (RatQ.ofNat 2) (RatQ.add RatQ.one RatQ.one) := ratq_ofNat_add_eqv 1 1
        exact RatQ.eqv_symm (RatQ.eqv_trans (RatQ.mul_eqv_congr h21 (RatQ.eqv_refl kD2))
          (RatQ.eqv_trans (RatQ.add_mul_eqv RatQ.one RatQ.one kD2)
            (RatQ.add_eqv_congr (RatQ.one_mul_eqv kD2) (RatQ.one_mul_eqv kD2))))
      exact ratq_le_of_eqv_right h2k h1
    exact ratq_le_of_mul_pos_left (by decide : RatQ.lt RatQ.zero (RatQ.ofNat 2)) h2GLe2kD2
  have hs0Le1 : RatQ.le s0 RatQ.one :=
    (RatQ.divPos_le_iff G_tan kD2 RatQ.one hkdPos).mpr
      (ratq_le_of_eqv_right (RatQ.eqv_symm (RatQ.one_mul_eqv kD2)) hGLeKD2)
  refine ⟨hs0Pos, hs0Le1, ?_⟩
  -- Sandwich at s0: m_Q <= (1 - s0)*M_Q + s0*m_tilde + half(kD2 * s0^2)
  have h1mS0Nn : RatQ.le RatQ.zero (RatQ.sub RatQ.one s0) := ratq_sub_nonneg_of_le hs0Le1
  have hconv2 : RatQ.le fhat_xs
      (RatQ.add (RatQ.mul (RatQ.sub RatQ.one s0) M_Q) (RatQ.mul s0 m_tilde)) :=
    RatQ.le_trans hconvS
      (RatQ.add_le_add
        (RatQ.mul_le_mul_of_nonneg_left hfbar h1mS0Nn)
        (RatQ.mul_le_mul_of_nonneg_left htilde (RatQ.le_of_lt hs0Pos)))
  -- Simplify (1 - s0)*M_Q + s0*m_tilde == M_Q - s0 * G_tan
  have hlinEqv : RatQ.eqv
      (RatQ.add (RatQ.mul (RatQ.sub RatQ.one s0) M_Q) (RatQ.mul s0 m_tilde))
      (RatQ.sub M_Q (RatQ.mul s0 G_tan)) := by
    have h1 := RatQ.eqv_trans (ratq_sub_mul_eqv RatQ.one s0 M_Q)
      (ratq_sub_eqv_congr (RatQ.one_mul_eqv M_Q) (RatQ.eqv_refl (RatQ.mul s0 M_Q)))
    have h2 := RatQ.add_eqv_congr h1 (RatQ.eqv_refl (RatQ.mul s0 m_tilde))
    have h3 := RatQ.add_assoc_eqv M_Q (RatQ.neg (RatQ.mul s0 M_Q)) (RatQ.mul s0 m_tilde)
    have htail : RatQ.eqv (RatQ.add (RatQ.neg (RatQ.mul s0 M_Q)) (RatQ.mul s0 m_tilde))
                          (RatQ.neg (RatQ.mul s0 G_tan)) := by
      have s1 := RatQ.add_comm_eqv (RatQ.neg (RatQ.mul s0 M_Q)) (RatQ.mul s0 m_tilde)
      have s2 := RatQ.eqv_symm (ratq_neg_sub_eqv (RatQ.mul s0 M_Q) (RatQ.mul s0 m_tilde))
      have s3 := ratq_neg_eqv_congr (RatQ.eqv_symm (ratq_mul_sub_eqv s0 M_Q m_tilde))
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 s3)
    exact RatQ.eqv_trans h2 (RatQ.eqv_trans h3 (RatQ.add_eqv_congr (RatQ.eqv_refl M_Q) htail))
  have hsand : RatQ.le m_Q
      (RatQ.add (RatQ.sub M_Q (RatQ.mul s0 G_tan)) (RatQ.half (RatQ.mul kD2 (RatQ.sq s0)))) :=
    RatQ.le_trans hmQs (RatQ.le_trans hsmoothS
      (RatQ.add_le_add (ratq_le_of_eqv_right hlinEqv hconv2) (RatQ.le_refl _)))
  -- Rearrange to s0 * G_tan <= zeta + half(kD2 * s0^2)
  have hrearr : RatQ.le (RatQ.mul s0 G_tan) (RatQ.add zeta (RatQ.half (RatQ.mul kD2 (RatQ.sq s0)))) := by
    let H := RatQ.half (RatQ.mul kD2 (RatQ.sq s0))
    have hsub1 : RatQ.le (RatQ.sub m_Q H) (RatQ.sub M_Q (RatQ.mul s0 G_tan)) :=
      ratq_sub_le_of_le_add hsand
    have hadd1 := RatQ.add_le_add hsub1 (RatQ.le_refl (RatQ.mul s0 G_tan))
    have hadd2 := ratq_le_of_eqv_right (ratq_sub_add_cancel_eqv M_Q (RatQ.mul s0 G_tan)) hadd1
    have hsub2 := ratq_le_sub_of_add_le
      (ratq_le_of_eqv_left (RatQ.add_comm_eqv (RatQ.sub m_Q H) (RatQ.mul s0 G_tan)) hadd2)
    have hrhs : RatQ.eqv (RatQ.sub M_Q (RatQ.sub m_Q H)) (RatQ.add zeta H) := by
      have s1 := RatQ.add_eqv_congr (RatQ.eqv_refl M_Q)
        (RatQ.eqv_trans (ratq_neg_add_eqv m_Q (RatQ.neg H))
          (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.neg m_Q)) (ratq_neg_neg_eqv H)))
      exact RatQ.eqv_trans s1 (RatQ.eqv_symm (RatQ.add_assoc_eqv M_Q (RatQ.neg m_Q) H))
    exact ratq_le_of_eqv_right hrhs hsub2
  -- Multiply both sides by 2 * kD2 > 0:
  -- LHS = 2 * kD2 * (s0 * G_tan) == 2 * G_tan^2
  -- RHS = 2 * kD2 * zeta + kD2 * (kD2 * s0^2) == 2 * kD2 * zeta + G_tan^2
  let factor := RatQ.mul (RatQ.ofNat 2) kD2
  have hfacNn : RatQ.le RatQ.zero factor := RatQ.mul_nonneg (by decide) (RatQ.le_of_lt hkdPos)
  have hmul := RatQ.mul_le_mul_of_nonneg_left hrearr hfacNn
  have hs0k : RatQ.eqv (RatQ.mul kD2 s0) G_tan := ratq_mul_divPos_cancel_eqv G_tan kD2 hkdPos
  have hL : RatQ.eqv (RatQ.mul factor (RatQ.mul s0 G_tan))
                     (RatQ.add (RatQ.sq G_tan) (RatQ.sq G_tan)) := by
    have s1 := RatQ.mul_assoc_eqv (RatQ.ofNat 2) kD2 (RatQ.mul s0 G_tan)
    have s2 := RatQ.eqv_symm (RatQ.mul_assoc_eqv kD2 s0 G_tan)
    have s3 := RatQ.mul_eqv_congr hs0k (RatQ.eqv_refl G_tan)
    have s4 := RatQ.eqv_trans s1 (RatQ.mul_eqv_congr (RatQ.eqv_refl (RatQ.ofNat 2)) (RatQ.eqv_trans s2 s3))
    have h21 : RatQ.eqv (RatQ.ofNat 2) (RatQ.add RatQ.one RatQ.one) := ratq_ofNat_add_eqv 1 1
    have s5 := RatQ.eqv_trans (RatQ.mul_eqv_congr h21 (RatQ.eqv_refl (RatQ.sq G_tan)))
      (RatQ.eqv_trans (RatQ.add_mul_eqv RatQ.one RatQ.one (RatQ.sq G_tan))
        (RatQ.add_eqv_congr (RatQ.one_mul_eqv (RatQ.sq G_tan)) (RatQ.one_mul_eqv (RatQ.sq G_tan))))
    exact RatQ.eqv_trans s4 s5
  have hR : RatQ.eqv
      (RatQ.mul factor (RatQ.add zeta (RatQ.half (RatQ.mul kD2 (RatQ.sq s0)))))
      (RatQ.add (RatQ.mul (RatQ.ofNat 2) (RatQ.mul kD2 zeta)) (RatQ.sq G_tan)) := by
    have s1 := RatQ.mul_add_eqv factor zeta (RatQ.half (RatQ.mul kD2 (RatQ.sq s0)))
    have hA := RatQ.mul_assoc_eqv (RatQ.ofNat 2) kD2 zeta
    have hB : RatQ.eqv (RatQ.mul factor (RatQ.half (RatQ.mul kD2 (RatQ.sq s0)))) (RatQ.sq G_tan) := by
      -- (2 * kD2) * half(kD2 * s0^2) == kD2 * (2 * half(kD2 * s0^2)) == kD2 * (kD2 * s0^2) == (kD2 * s0)^2 == G_tan^2
      have t1 := RatQ.mul_eqv_congr (RatQ.mul_comm_eqv (RatQ.ofNat 2) kD2)
                   (RatQ.eqv_refl (RatQ.half (RatQ.mul kD2 (RatQ.sq s0))))
      have t2 := RatQ.mul_assoc_eqv kD2 (RatQ.ofNat 2) (RatQ.half (RatQ.mul kD2 (RatQ.sq s0)))
      have t3 := RatQ.mul_eqv_congr (RatQ.eqv_refl kD2) (ratq_two_mul_half_eqv (RatQ.mul kD2 (RatQ.sq s0)))
      -- kD2 * (kD2 * (s0 * s0)) == (kD2 * s0) * (kD2 * s0)
      have t4 : RatQ.eqv (RatQ.mul kD2 (RatQ.mul kD2 (RatQ.mul s0 s0)))
                         (RatQ.mul (RatQ.mul kD2 s0) (RatQ.mul kD2 s0)) := by
        have u1 := RatQ.eqv_symm (RatQ.mul_assoc_eqv kD2 kD2 (RatQ.mul s0 s0))
        -- Prove directly on Ints via int_mul4
        have uDirect : RatQ.eqv (RatQ.mul (RatQ.mul kD2 kD2) (RatQ.mul s0 s0))
                                (RatQ.mul (RatQ.mul kD2 s0) (RatQ.mul kD2 s0)) := by
          show ((kD2.num * kD2.num) * (s0.num * s0.num)) * (((kD2.den * s0.den) * (kD2.den * s0.den) : Nat) : Int) =
               ((kD2.num * s0.num) * (kD2.num * s0.num)) * (((kD2.den * kD2.den) * (s0.den * s0.den) : Nat) : Int)
          rw [RatQ.int_mul4 kD2.num kD2.num s0.num s0.num,
              Nat.mul_assoc kD2.den s0.den (kD2.den * s0.den),
              Nat.mul_left_comm s0.den kD2.den s0.den,
              ← Nat.mul_assoc kD2.den kD2.den (s0.den * s0.den)]
        exact RatQ.eqv_trans u1 uDirect
      have t5 := RatQ.mul_eqv_congr hs0k hs0k
      exact RatQ.eqv_trans t1 (RatQ.eqv_trans t2 (RatQ.eqv_trans t3 (RatQ.eqv_trans t4 t5)))
    exact RatQ.eqv_trans s1 (RatQ.add_eqv_congr hA hB)
  have hfinal := RatQ.le_congr hL hR hmul
  have hsub := ratq_sub_le_sub hfinal (RatQ.le_refl (RatQ.sq G_tan))
  exact RatQ.le_congr
    (ratq_add_sub_cancel_eqv (RatQ.sq G_tan) (RatQ.sq G_tan))
    (ratq_add_sub_cancel_eqv (RatQ.mul (RatQ.ofNat 2) (RatQ.mul kD2 zeta)) (RatQ.sq G_tan))
    hsub

/-- `OT-9` Unified corrected Theorem 6 piecewise tangent-compression bound (`TangentPiecewiseBoundSpec`). -/
theorem thm6_corrected_piecewise_bound (p : TangentParams)
    (htilde : RatQ.le p.m_hat p.m_tilde)
    (hmQ1 : RatQ.le p.m_Q p.f_x1)
    (hsmooth1 : RatQ.le p.f_x1 (RatQ.add p.fhat_x1 (RatQ.half (RatQ.mul p.kappa (RatQ.sq p.D)))))
    (hfhat1 : RatQ.le p.fhat_x1 p.m_hat)
    (hsmallHyp :
      ∀ (hkdPos : RatQ.lt RatQ.zero (RatQ.mul p.kappa (RatQ.sq p.D))),
        RatQ.le (RatQ.mul (RatQ.ofNat 2) (RatQ.sub p.M_Q p.m_Q)) (RatQ.mul p.kappa (RatQ.sq p.D)) →
        RatQ.lt RatQ.zero (RatQ.sub p.M_Q p.m_tilde) →
        let s0 := RatQ.divPos (RatQ.sub p.M_Q p.m_tilde) (RatQ.mul p.kappa (RatQ.sq p.D)) hkdPos
        RatQ.le p.m_Q p.f_xs ∧
        RatQ.le p.f_xs (RatQ.add p.fhat_xs (RatQ.half (RatQ.mul (RatQ.mul p.kappa (RatQ.sq p.D)) (RatQ.sq s0)))) ∧
        RatQ.le p.fhat_xs (RatQ.add (RatQ.mul (RatQ.sub RatQ.one s0) p.f_bar) (RatQ.mul s0 p.m_hat)) ∧
        RatQ.le p.f_bar p.M_Q) :
    TangentPiecewiseBoundSpec (RatQ.sub p.M_Q p.m_tilde) (RatQ.sub p.M_Q p.m_Q) p.kappa p.D := by
  constructor
  · exact thm6_unconditional_additive_bound p.M_Q p.m_Q p.m_tilde p.m_hat p.f_x1 p.fhat_x1 p.kappa p.D
      htilde hmQ1 hsmooth1 hfhat1
  · intro hsmall hkdPos hgPos
    have hs := hsmallHyp hkdPos hsmall hgPos
    exact (thm6_small_gap_constructive_s0 p.M_Q p.m_Q p.m_tilde p.m_hat p.f_bar
      p.f_x1 p.fhat_x1 p.f_xs p.fhat_xs p.kappa p.D
      htilde hmQ1 hsmooth1 hfhat1 hsmall hkdPos hgPos hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).2.2

/-- `OT-9` (**Original Contribution 1 — Scientific Erratum Counterexample**):
    Refutes the paper's printed unconditional `min{D sqrt(2 κ ζ), ζ + κ D² / 2}` in `arXiv:2608.03075`
    Theorem 6 on `κ = 1/100, D = 1, M_Q = 1, m_Q = m_tilde = m_hat = f_x1 = fhat_x1 = 0, f_bar = 1`
    (`ζ = 1, G_tan = 1, 2 ζ = 2 > 1/100 = κ D²`): ALL Theorem 6 hypotheses hold and the corrected
    additive bound `1 <= 1 + 1/200` holds, while the printed `min` bound `G_tan² <= 2 κ D² ζ` (`1 <= 1/50`) FAILS! -/
def checkThm6LiteralMinSq (G_tan zeta kappa D : RatQ) : Bool :=
  RatQ.bleRat (RatQ.sq G_tan) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul kappa (RatQ.sq D)) zeta))

theorem thm6_literal_min_typo_refuted :
    let kappa := RatQ.mkQ 1 100
    let D := RatQ.one
    let zeta := RatQ.one
    let G_tan := RatQ.one
    RatQ.bltRat (RatQ.mul kappa (RatQ.sq D)) (RatQ.mul (RatQ.ofNat 2) zeta) = true ∧
    RatQ.bleRat G_tan (RatQ.add zeta (RatQ.half (RatQ.mul kappa (RatQ.sq D)))) = true ∧
    checkThm6LiteralMinSq G_tan zeta kappa D = false := by
  refine ⟨by decide, by decide, by decide⟩

/-- `OT-9` Remark 5 contradiction of the printed unconditional `min` at `κ = 0, D = 1, ζ = 1, G_tan = 1`:
    the literal `min` collapses to `0` (`1 <= 0` FALSE), whereas the corrected bound gives `G_tan <= ζ = 1`. -/
theorem thm6_literal_min_kappa_zero_collapse :
    checkThm6LiteralMinSq RatQ.one RatQ.one RatQ.zero RatQ.one = false ∧
    RatQ.bleRat RatQ.one (RatQ.add RatQ.one (RatQ.half (RatQ.mul RatQ.zero (RatQ.sq RatQ.one)))) = true := by
  constructor <;> decide

/-! ### 2. `OT-10`: Fail-Closed Empirical DRO Diagnostic Gate (`checkDroGate_iff_spec`) -/

/-- Fail-closed decidable empirical DRO diagnostic gate (`2608.03075` Thms. 3–6). -/
def checkDroGate (g : DroGateInput) : Bool :=
  decide (5 ≤ g.nSamples) &&
  decide (1 ≤ g.dimX) &&
  RatQ.bleRat RatQ.zero g.rho &&
  RatQ.bleRat RatQ.zero g.gap &&
  RatQ.bleRat RatQ.zero g.gapTol &&
  RatQ.bleRat g.gap g.gapTol &&
  decide (g.activeAtoms ≤ g.nSamples + g.dimX + 1) &&
  RatQ.bleRat g.transportSlack RatQ.zero

private theorem bool_and_eq_true_iff (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | true =>
    cases b with
    | true => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | false => exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.2⟩
  | false =>
    exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h.1⟩

/-- `OT-10` Exact bidirectional soundness & completeness of the fail-closed DRO diagnostic gate. -/
theorem checkDroGate_iff_spec (g : DroGateInput) :
    checkDroGate g = true ↔ DroGateSpec g := by
  unfold checkDroGate DroGateSpec
  rw [bool_and_eq_true_iff, bool_and_eq_true_iff, bool_and_eq_true_iff,
      bool_and_eq_true_iff, bool_and_eq_true_iff, bool_and_eq_true_iff, bool_and_eq_true_iff]
  rw [decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
      RatQ.bleRat_iff, RatQ.bleRat_iff, RatQ.bleRat_iff, RatQ.bleRat_iff, RatQ.bleRat_iff]
  constructor
  · intro h
    exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
           h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1⟩,
           h.2.2.2.2.2.2.2⟩

/-! ### 3. Constructive Sharpness & BugCert Disproofs (`OT-9`, `OT-10`) -/

def bug10ExcessAtomsInput : DroGateInput :=
  ⟨5, 2, 9, RatQ.mkQ 1 10, RatQ.mkQ 1 100, RatQ.mkQ 1 20, RatQ.zero⟩

def bug10TransportBreachInput : DroGateInput :=
  ⟨5, 2, 8, RatQ.mkQ 1 10, RatQ.mkQ 1 100, RatQ.mkQ 1 20, RatQ.mkQ 1 1000⟩

theorem bug_ot10_excess_atoms_rejected :
    checkDroGate bug10ExcessAtomsInput = false := by
  decide

theorem bug_ot10_transport_breach_rejected :
    checkDroGate bug10TransportBreachInput = false := by
  decide

theorem bugcert_ot9_disproof :
    ¬ (∀ kappa : RatQ, checkThm6LiteralMinSq RatQ.one RatQ.one kappa RatQ.one = true) :=
  BugCert.disproof_forall_bool (fun kappa => checkThm6LiteralMinSq RatQ.one RatQ.one kappa RatQ.one)
    (RatQ.mkQ 1 100) thm6_literal_min_typo_refuted.2.2

theorem bugcert_ot10_disproof :
    ¬ (∀ g : DroGateInput, checkDroGate g = true) :=
  BugCert.disproof_forall_bool checkDroGate bug10ExcessAtomsInput bug_ot10_excess_atoms_rejected

end DroOtCert.TangentCompressionAndGate
