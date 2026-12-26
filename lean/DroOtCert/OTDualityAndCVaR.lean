/-
  DroOtCert.OTDualityAndCVaR — Pillar 1 (`OT-1..OT-2`)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, <= {propext}).
  Certifies:
    * `OT-1`: Arbitrary `(N, K)` finite-support Kantorovich weak duality (`2608.03075` Prop. 1;
      `1505.05116` Thm. 4.2) & Everett epsilon-optimality (`2608.03075` Eq. 14).
    * `OT-2`: Cleared-denominator Rockafellar-Uryasev Mean-CVaR reformulation (`1505.05116` §7.1
      Eq. 50), arbitrary-dimension Holder `l_inf / l_1` Lipschitz bound (Cor. 5.1), simplex
      dual-norm floor `m * ||x||_inf >= 1` & unique equal-weight attainment (Prop. 7.2).
    * Sharpness disproofs via `ConstellationCore.BugCert`.
-/
import Vendor.ConstellationCoreSingle
import DroOtCert.Types
import DroOtCert.Spec.CoreSpec
import DroOtCert.RatQBridge

namespace DroOtCert.OTDualityAndCVaR

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open DroOtCert.Spec
open DroOtCert.RatQBridge

/-! ### 1. `OT-1`: Finite-Support Kantorovich Weak Duality & Everett Epsilon-Optimality -/

/-- Arbitrary `(N, K)` finite-support Kantorovich weak duality (`2608.03075` Prop. 1; `1505.05116` Thm. 4.2):
    `∑_i ∑_k α_{ik} ℓ_{ik} ≤ λ (N ρ) + ∑_i s_i` whenever `λ ≥ 0`, `α_{ik} ≥ 0`, `∑_k α_{ik} = 1`,
    `∑_i ∑_k α_{ik} c_{ik} ≤ N ρ`, and `ℓ_{ik} - λ c_{ik} ≤ s_i`. -/
theorem kantorovich_weak_duality_general {N K : Nat}
    (lam rho : RatQ) (alpha c l : Fin N → Fin K → RatQ) (s : Fin N → RatQ)
    (hlam : RatQ.le RatQ.zero lam)
    (halphaNn : ∀ i k, RatQ.le RatQ.zero (alpha i k))
    (halphaSum : ∀ i, RatQ.eqv (sumFinQ K (fun k => alpha i k)) RatQ.one)
    (hbudget : RatQ.le (sumFinQ N (fun i => sumFinQ K (fun k => RatQ.mul (alpha i k) (c i k))))
                       (RatQ.mul (RatQ.ofNat N) rho))
    (hslack : ∀ i k, RatQ.le (RatQ.sub (l i k) (RatQ.mul lam (c i k))) (s i)) :
    KantorovichWeakDualitySpec
      (sumFinQ N (fun i => sumFinQ K (fun k => RatQ.mul (alpha i k) (l i k))))
      lam rho (RatQ.ofNat N) (sumFinQ N s) := by
  unfold KantorovichWeakDualitySpec
  have hrow : ∀ i : Fin N,
      RatQ.le (sumFinQ K (fun k => RatQ.mul (alpha i k) (l i k)))
              (RatQ.add (s i) (RatQ.mul lam (sumFinQ K (fun k => RatQ.mul (alpha i k) (c i k))))) := by
    intro i
    have hpt : ∀ k : Fin K,
        RatQ.le (RatQ.mul (alpha i k) (l i k))
                (RatQ.add (RatQ.mul (alpha i k) (s i))
                          (RatQ.mul lam (RatQ.mul (alpha i k) (c i k)))) := by
      intro k
      have h1 : RatQ.le (l i k) (RatQ.add (s i) (RatQ.mul lam (c i k))) :=
        ratq_le_add_of_sub_le (hslack i k)
      have h2 := RatQ.mul_le_mul_of_nonneg_left h1 (halphaNn i k)
      have hdist := RatQ.mul_add_eqv (alpha i k) (s i) (RatQ.mul lam (c i k))
      have hreassoc : RatQ.eqv (RatQ.mul (alpha i k) (RatQ.mul lam (c i k)))
                               (RatQ.mul lam (RatQ.mul (alpha i k) (c i k))) := by
        have ha := RatQ.eqv_symm (RatQ.mul_assoc_eqv (alpha i k) lam (c i k))
        have hb := RatQ.mul_eqv_congr (RatQ.mul_comm_eqv (alpha i k) lam) (RatQ.eqv_refl (c i k))
        have hc := RatQ.mul_assoc_eqv lam (alpha i k) (c i k)
        exact RatQ.eqv_trans ha (RatQ.eqv_trans hb hc)
      have hrhs := RatQ.eqv_trans hdist
        (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.mul (alpha i k) (s i))) hreassoc)
      exact ratq_le_of_eqv_right hrhs h2
    have hsum := sumFinQ_le_of_pointwise hpt
    have hsplit := sumFinQ_add_eqv
      (fun k => RatQ.mul (alpha i k) (s i))
      (fun k => RatQ.mul lam (RatQ.mul (alpha i k) (c i k)))
    have hleft : RatQ.eqv (sumFinQ K (fun k => RatQ.mul (alpha i k) (s i))) (s i) :=
      RatQ.eqv_trans (sumFinQ_scale_right_eqv (fun k => alpha i k) (s i))
        (RatQ.eqv_trans (RatQ.mul_eqv_congr (halphaSum i) (RatQ.eqv_refl (s i)))
          (RatQ.one_mul_eqv (s i)))
    have hright := sumFinQ_scale_left_eqv lam (fun k => RatQ.mul (alpha i k) (c i k))
    have hcomb := RatQ.eqv_trans hsplit (RatQ.add_eqv_congr hleft hright)
    exact ratq_le_of_eqv_right hcomb hsum
  have htot := sumFinQ_le_of_pointwise hrow
  have hadd := sumFinQ_add_eqv s
    (fun i => RatQ.mul lam (sumFinQ K (fun k => RatQ.mul (alpha i k) (c i k))))
  have hscale := sumFinQ_scale_left_eqv lam
    (fun i => sumFinQ K (fun k => RatQ.mul (alpha i k) (c i k)))
  have htot2 := ratq_le_of_eqv_right
    (RatQ.eqv_trans hadd (RatQ.add_eqv_congr (RatQ.eqv_refl (sumFinQ N s)) hscale)) htot
  have hlamB := RatQ.mul_le_mul_of_nonneg_left hbudget hlam
  have hstep := RatQ.le_trans htot2 (RatQ.add_le_add (RatQ.le_refl (sumFinQ N s)) hlamB)
  exact ratq_le_of_eqv_right (RatQ.add_comm_eqv (sumFinQ N s) (RatQ.mul lam (RatQ.mul (RatQ.ofNat N) rho))) hstep

/-- `OT-1` Everett epsilon-optimality (`2608.03075` Eq. 14):
    If `λ ≥ 0`, `b_opt ≤ b_bar`, and `v_bar - λ b_bar ≥ v_opt - λ b_opt - ε`, then `v_bar ≥ v_opt - ε`. -/
theorem everett_eps_optimality (lam vBar bBar vOpt bOpt eps : RatQ)
    (hlam : RatQ.le RatQ.zero lam)
    (hb : RatQ.le bOpt bBar)
    (hlag : RatQ.le (RatQ.sub (RatQ.sub vOpt (RatQ.mul lam bOpt)) eps)
                    (RatQ.sub vBar (RatQ.mul lam bBar))) :
    EverettEpsOptSpec vBar vOpt eps := by
  unfold EverettEpsOptSpec
  have h1 := RatQ.add_le_add hlag (RatQ.le_refl (RatQ.mul lam bBar))
  have hrhs := ratq_sub_add_cancel_eqv vBar (RatQ.mul lam bBar)
  have h2 : RatQ.le (RatQ.add (RatQ.sub (RatQ.sub vOpt (RatQ.mul lam bOpt)) eps) (RatQ.mul lam bBar)) vBar :=
    ratq_le_of_eqv_right hrhs h1
  have hdiffNn : RatQ.le RatQ.zero (RatQ.sub (RatQ.mul lam bBar) (RatQ.mul lam bOpt)) :=
    ratq_sub_nonneg_of_le (RatQ.mul_le_mul_of_nonneg_left hb hlam)
  have hlb : RatQ.le (RatQ.sub vOpt eps)
                     (RatQ.add (RatQ.sub vOpt eps) (RatQ.sub (RatQ.mul lam bBar) (RatQ.mul lam bOpt))) :=
    ratq_le_of_eqv_left (RatQ.add_zero_eqv (RatQ.sub vOpt eps))
      (RatQ.add_le_add (RatQ.le_refl (RatQ.sub vOpt eps)) hdiffNn)
  have heqv : RatQ.eqv
      (RatQ.add (RatQ.sub vOpt eps) (RatQ.sub (RatQ.mul lam bBar) (RatQ.mul lam bOpt)))
      (RatQ.add (RatQ.sub (RatQ.sub vOpt (RatQ.mul lam bOpt)) eps) (RatQ.mul lam bBar)) := by
    -- Both expand to vOpt + (-eps) + lam*bBar + (-(lam*bOpt))
    let A := vOpt
    let B := RatQ.neg eps
    let C := RatQ.mul lam bBar
    let D := RatQ.neg (RatQ.mul lam bOpt)
    -- LHS: (A + B) + (C + D)
    -- RHS: ((A + D) + B) + C
    have hl1 : RatQ.eqv (RatQ.add (RatQ.add A B) (RatQ.add C D))
                        (RatQ.add (RatQ.add (RatQ.add A B) C) D) :=
      RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.add A B) C D)
    have hr1 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.add A D) B) C)
                        (RatQ.add (RatQ.add (RatQ.add A B) D) C) := by
      have ha := RatQ.add_assoc_eqv A D B
      have hb := RatQ.add_eqv_congr (RatQ.eqv_refl A) (RatQ.add_comm_eqv D B)
      have hc := RatQ.eqv_symm (RatQ.add_assoc_eqv A B D)
      exact RatQ.add_eqv_congr (RatQ.eqv_trans ha (RatQ.eqv_trans hb hc)) (RatQ.eqv_refl C)
    have hr2 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.add A B) D) C)
                        (RatQ.add (RatQ.add (RatQ.add A B) C) D) := by
      have ha := RatQ.add_assoc_eqv (RatQ.add A B) D C
      have hb := RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.add A B)) (RatQ.add_comm_eqv D C)
      have hc := RatQ.eqv_symm (RatQ.add_assoc_eqv (RatQ.add A B) C D)
      exact RatQ.eqv_trans ha (RatQ.eqv_trans hb hc)
    exact RatQ.eqv_trans hl1 (RatQ.eqv_symm (RatQ.eqv_trans hr1 hr2))
  exact RatQ.le_trans hlb (ratq_le_of_eqv_left (RatQ.eqv_symm heqv) h2)

/-! ### 2. `OT-2`: Mean-CVaR Eq. (50), Holder Dual-Norm Lipschitz & Equal-Weight Optimality -/

private theorem ratq_add_maxQ_left (c a b : RatQ) :
    RatQ.eqv (RatQ.add c (RatQ.maxQ a b)) (RatQ.maxQ (RatQ.add c a) (RatQ.add c b)) := by
  cases ratq_le_total a b with
  | inl hab =>
    have hca := RatQ.add_le_add (RatQ.le_refl c) hab
    exact RatQ.eqv_trans
      (RatQ.add_eqv_congr (RatQ.eqv_refl c) (ratq_maxQ_eqv_right hab))
      (RatQ.eqv_symm (ratq_maxQ_eqv_right hca))
  | inr hba =>
    have hca := RatQ.add_le_add (RatQ.le_refl c) hba
    exact RatQ.eqv_trans
      (RatQ.add_eqv_congr (RatQ.eqv_refl c) (ratq_maxQ_eqv_left hba))
      (RatQ.eqv_symm (ratq_maxQ_eqv_left hca))

private theorem ratq_maxQ_eqv_congr {a1 a2 b1 b2 : RatQ}
    (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2) :
    RatQ.eqv (RatQ.maxQ a1 b1) (RatQ.maxQ a2 b2) :=
  RatQ.le_antisymm_eqv
    (ratq_maxQ_le_of_le
      (RatQ.le_trans (RatQ.le_of_eqv ha) (RatQ.left_le_maxQ a2 b2))
      (RatQ.le_trans (RatQ.le_of_eqv hb) (RatQ.right_le_maxQ a2 b2)))
    (ratq_maxQ_le_of_le
      (RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.left_le_maxQ a1 b1))
      (RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm hb)) (RatQ.right_le_maxQ a1 b1)))

/-- `OT-2` Exact cleared-denominator Rockafellar-Uryasev Mean-CVaR reformulation
    (`1505.05116` §7.1 Eq. 50): `K = 2`, `a1 = -1`, `α a2 = -α - ρ_r`, `b1 = ρ_r`, `α b2 = ρ_r (α - 1)`. -/
theorem mean_cvar_eq50_reformulation (alpha rhoR ret tau a1 a2 b1 b2 : RatQ)
    (halpha : RatQ.le RatQ.zero alpha)
    (hrho : RatQ.le RatQ.zero rhoR)
    (ha1 : RatQ.eqv a1 (RatQ.neg RatQ.one))
    (ha2 : RatQ.eqv (RatQ.mul alpha a2) (RatQ.sub (RatQ.neg alpha) rhoR))
    (hb1 : RatQ.eqv b1 rhoR)
    (hb2 : RatQ.eqv (RatQ.mul alpha b2) (RatQ.mul rhoR (RatQ.sub alpha RatQ.one))) :
    MeanCVaRReformulationSpec alpha rhoR ret tau a1 a2 b1 b2 := by
  unfold MeanCVaRReformulationSpec
  let loss := RatQ.neg ret
  let p1 := RatQ.add (RatQ.mul a1 ret) (RatQ.mul b1 tau)
  let p2 := RatQ.add (RatQ.mul a2 ret) (RatQ.mul b2 tau)
  let t1 := RatQ.add (RatQ.mul alpha loss)
              (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) RatQ.zero))
  let t2 := RatQ.add (RatQ.mul alpha loss)
              (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) (RatQ.sub loss tau)))
  -- Step 1: alpha * p1 == t1
  have hp1 : RatQ.eqv (RatQ.mul alpha p1) t1 := by
    have hd := RatQ.mul_add_eqv alpha (RatQ.mul a1 ret) (RatQ.mul b1 tau)
    have hL : RatQ.eqv (RatQ.mul alpha (RatQ.mul a1 ret)) (RatQ.mul alpha loss) := by
      have h1 := RatQ.mul_eqv_congr ha1 (RatQ.eqv_refl ret)
      have h2 := RatQ.eqv_trans h1 (RatQ.eqv_trans (ratq_neg_mul_eqv RatQ.one ret)
        (ratq_neg_eqv_congr (RatQ.one_mul_eqv ret)))
      exact RatQ.mul_eqv_congr (RatQ.eqv_refl alpha) h2
    have hR : RatQ.eqv (RatQ.mul alpha (RatQ.mul b1 tau))
                       (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) RatQ.zero)) := by
      have h1 := RatQ.mul_eqv_congr (RatQ.eqv_refl alpha) (RatQ.mul_eqv_congr hb1 (RatQ.eqv_refl tau))
      have h2 := RatQ.eqv_symm (RatQ.mul_assoc_eqv alpha rhoR tau)
      have h3 := RatQ.mul_eqv_congr (RatQ.mul_comm_eqv alpha rhoR) (RatQ.eqv_refl tau)
      have h4 := RatQ.mul_assoc_eqv rhoR alpha tau
      have h5 := RatQ.mul_eqv_congr (RatQ.eqv_refl rhoR) (RatQ.eqv_symm (RatQ.add_zero_eqv (RatQ.mul alpha tau)))
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 (RatQ.eqv_trans h4 h5)))
    exact RatQ.eqv_trans hd (RatQ.add_eqv_congr hL hR)
  -- Step 2: alpha * p2 == t2
  have hp2 : RatQ.eqv (RatQ.mul alpha p2) t2 := by
    have hd := RatQ.mul_add_eqv alpha (RatQ.mul a2 ret) (RatQ.mul b2 tau)
    have hL : RatQ.eqv (RatQ.mul alpha (RatQ.mul a2 ret))
                       (RatQ.add (RatQ.mul alpha loss) (RatQ.mul rhoR loss)) := by
      have h1 := RatQ.eqv_symm (RatQ.mul_assoc_eqv alpha a2 ret)
      have h2 := RatQ.mul_eqv_congr ha2 (RatQ.eqv_refl ret)
      have h3 := ratq_sub_mul_eqv (RatQ.neg alpha) rhoR ret
      have h4 := RatQ.eqv_trans (ratq_neg_mul_eqv alpha ret) (RatQ.eqv_symm (ratq_mul_neg_eqv alpha ret))
      have h5 := RatQ.eqv_symm (ratq_mul_neg_eqv rhoR ret)
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 (RatQ.add_eqv_congr h4 h5)))
    have hR : RatQ.eqv (RatQ.mul alpha (RatQ.mul b2 tau))
                       (RatQ.sub (RatQ.mul rhoR (RatQ.mul alpha tau)) (RatQ.mul rhoR tau)) := by
      have h1 := RatQ.eqv_symm (RatQ.mul_assoc_eqv alpha b2 tau)
      have h2 := RatQ.mul_eqv_congr hb2 (RatQ.eqv_refl tau)
      have h3 := RatQ.mul_assoc_eqv rhoR (RatQ.sub alpha RatQ.one) tau
      have h4 := RatQ.mul_eqv_congr (RatQ.eqv_refl rhoR)
        (RatQ.eqv_trans (ratq_sub_mul_eqv alpha RatQ.one tau)
          (ratq_sub_eqv_congr (RatQ.eqv_refl (RatQ.mul alpha tau)) (RatQ.one_mul_eqv tau)))
      have h5 := ratq_mul_sub_eqv rhoR (RatQ.mul alpha tau) tau
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 (RatQ.eqv_trans h4 h5)))
    have hcomb := RatQ.eqv_trans hd (RatQ.add_eqv_congr hL hR)
    -- Reassociate (A + B) + (C - D) == A + (C + (B - D)) == A + rhoR * (alpha*tau + (loss - tau))
    let A := RatQ.mul alpha loss
    let B := RatQ.mul rhoR loss
    let C := RatQ.mul rhoR (RatQ.mul alpha tau)
    let D := RatQ.neg (RatQ.mul rhoR tau)
    have hre1 : RatQ.eqv (RatQ.add (RatQ.add A B) (RatQ.add C D))
                         (RatQ.add A (RatQ.add C (RatQ.add B D))) := by
      have s1 := RatQ.add_assoc_eqv A B (RatQ.add C D)
      have s2 := RatQ.eqv_symm (RatQ.add_assoc_eqv B C D)
      have s3 := RatQ.add_eqv_congr (RatQ.add_comm_eqv B C) (RatQ.eqv_refl D)
      have s4 := RatQ.add_assoc_eqv C B D
      exact RatQ.eqv_trans s1 (RatQ.add_eqv_congr (RatQ.eqv_refl A)
        (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 s4)))
    have hbd : RatQ.eqv (RatQ.add B D) (RatQ.mul rhoR (RatQ.sub loss tau)) :=
      RatQ.eqv_symm (ratq_mul_sub_eqv rhoR loss tau)
    have hcbd : RatQ.eqv (RatQ.add C (RatQ.add B D))
                         (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) (RatQ.sub loss tau))) :=
      RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl C) hbd)
        (RatQ.eqv_symm (RatQ.mul_add_eqv rhoR (RatQ.mul alpha tau) (RatQ.sub loss tau)))
    exact RatQ.eqv_trans hcomb (RatQ.eqv_trans hre1 (RatQ.add_eqv_congr (RatQ.eqv_refl A) hcbd))
  -- Step 3: alpha * max(p1, p2) == max(t1, t2) == ru
  have hmax1 := ratq_mul_maxQ_nonneg_left (c := alpha) (a := p1) (b := p2) halpha
  have hmax2 := ratq_maxQ_eqv_congr hp1 hp2
  have hmaxComm : RatQ.eqv (RatQ.maxQ t1 t2) (RatQ.maxQ t2 t1) :=
    RatQ.le_antisymm_eqv
      (ratq_maxQ_le_of_le (RatQ.right_le_maxQ t2 t1) (RatQ.left_le_maxQ t2 t1))
      (ratq_maxQ_le_of_le (RatQ.right_le_maxQ t1 t2) (RatQ.left_le_maxQ t1 t2))
  have hpull1 := RatQ.eqv_symm (ratq_add_maxQ_left (RatQ.mul alpha loss)
    (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) (RatQ.sub loss tau)))
    (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) RatQ.zero)))
  have hpull2 := RatQ.eqv_symm (ratq_mul_maxQ_nonneg_left (c := rhoR)
    (a := RatQ.add (RatQ.mul alpha tau) (RatQ.sub loss tau))
    (b := RatQ.add (RatQ.mul alpha tau) RatQ.zero) hrho)
  have hpull3 := RatQ.eqv_symm (ratq_add_maxQ_left (RatQ.mul alpha tau) (RatQ.sub loss tau) RatQ.zero)
  have hpull := RatQ.eqv_trans hpull1
    (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.mul alpha loss))
      (RatQ.eqv_trans hpull2 (RatQ.mul_eqv_congr (RatQ.eqv_refl rhoR) hpull3)))
  exact RatQ.eqv_trans hmax1 (RatQ.eqv_trans hmax2 (RatQ.eqv_trans hmaxComm hpull))

/-- `OT-2` Arbitrary-dimension Holder `l_inf / l_1` dual-norm Lipschitz bound & simplex floor
    (`1505.05116` Cor. 5.1 & Prop. 7.2). -/
theorem holder_and_simplex_floor_general {m : Nat}
    (x dz : Fin m → RatQ) (xInf dL1 : RatQ)
    (hxNn : ∀ i, RatQ.le RatQ.zero (x i))
    (hxSum : RatQ.eqv (sumFinQ m x) RatQ.one)
    (hxInf : ∀ i, RatQ.le (x i) xInf)
    (hxInfNn : RatQ.le RatQ.zero xInf)
    (hdzL1 : RatQ.le (sumFinQ m (fun i => RatQ.abs (dz i))) dL1) :
    HolderSimplexSpec m (sumFinQ m (fun i => RatQ.mul (x i) (dz i))) xInf dL1 := by
  constructor
  · have hpt : ∀ i : Fin m, RatQ.le (RatQ.mul (x i) (dz i)) (RatQ.mul xInf (RatQ.abs (dz i))) := by
      intro i
      have h1 := RatQ.mul_le_mul_of_nonneg_left (ratq_le_abs (dz i)) (hxNn i)
      have h2 := RatQ.mul_le_mul_of_nonneg_right (hxInf i) (RatQ.abs_nonneg (dz i))
      exact RatQ.le_trans h1 h2
    have hsum := sumFinQ_le_of_pointwise hpt
    have hsc := sumFinQ_scale_left_eqv xInf (fun i => RatQ.abs (dz i))
    have hstep := ratq_le_of_eqv_right hsc hsum
    exact RatQ.le_trans hstep (RatQ.mul_le_mul_of_nonneg_left hdzL1 hxInfNn)
  · have hsum := sumFinQ_le_mul_card hxInf
    exact ratq_le_of_eqv_left hxSum hsum

private theorem sumFinQ_lt_of_le_and_one_lt :
    ∀ {n : Nat} {f g : Fin n → RatQ},
      (∀ i, RatQ.le (f i) (g i)) → (∃ j, RatQ.lt (f j) (g j)) →
      RatQ.lt (sumFinQ n f) (sumFinQ n g)
  | 0, _, _, _, ⟨j, _⟩ => Fin.elim0 j
  | n + 1, f, g, hle, ⟨j, hlt⟩ => by
    rw [sumFinQ_succ, sumFinQ_succ]
    cases hlast : Nat.decLt j.val n with
    | isTrue hjlt =>
      have ih := sumFinQ_lt_of_le_and_one_lt
        (f := fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (g := fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨⟨j.val, hjlt⟩, hlt⟩
      have hcomm := ratq_add_lt_add_of_le_of_lt (hle ⟨n, Nat.lt_succ_self n⟩) ih
      exact ratq_lt_of_eqv_left (RatQ.add_comm_eqv _ _)
        (ratq_lt_of_eqv_right (RatQ.add_comm_eqv _ _) hcomm)
    | isFalse hnot =>
      have hjEq : j.val = n := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hnot)
      have hfinEq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.eq_of_val_eq hjEq
      have hlastLt : RatQ.lt (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩) := by
        rw [← hfinEq]
        exact hlt
      have hpreLe := sumFinQ_le_of_pointwise
        (f := fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (g := fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      exact ratq_add_lt_add_of_le_of_lt hpreLe hlastLt

/-- `OT-2` Equal-weight portfolio uniqueness (`1505.05116` Prop. 7.2):
    If `x ∈ Δ_m` attains the `l_inf` floor `m * xInf = 1`, then every coordinate equals `xInf` (`1/m`). -/
theorem equal_weight_unique_attainment {m : Nat} (x : Fin m → RatQ) (xInf : RatQ)
    (hxSum : RatQ.eqv (sumFinQ m x) RatQ.one)
    (hxInf : ∀ i, RatQ.le (x i) xInf)
    (hattain : RatQ.eqv (RatQ.mul (RatQ.ofNat m) xInf) RatQ.one) :
    ∀ i : Fin m, RatQ.eqv (x i) xInf := by
  intro i
  cases ratq_lt_or_eqv_of_le (hxInf i) with
  | inr heqv => exact heqv
  | inl hlt =>
    have hsumLt : RatQ.lt (sumFinQ m x) (sumFinQ m (fun _ => xInf)) :=
      sumFinQ_lt_of_le_and_one_lt hxInf ⟨i, hlt⟩
    have h1 : RatQ.lt RatQ.one (RatQ.mul (RatQ.ofNat m) xInf) :=
      ratq_lt_of_eqv_right (sumFinQ_const_eqv m xInf) (ratq_lt_of_eqv_left hxSum hsumLt)
    have h2 : RatQ.lt RatQ.one RatQ.one := ratq_lt_of_eqv_right hattain h1
    exact False.elim (Int.lt_irrefl _ h2)

/-! ### 3. Constructive Sharpness & BugCert Disproofs (`OT-1`, `OT-2`) -/

/-- Decidable check for the `OT-1` Kantorovich weak duality inequality. -/
def checkKantorovichDuality (primalLoss lam rho nScale sumS : RatQ) : Bool :=
  RatQ.bleRat primalLoss (RatQ.add (RatQ.mul lam (RatQ.mul nScale rho)) sumS)

/-- Decidable check for the `OT-2` Mean-CVaR Eq. (50) cleared-denominator identity. -/
def checkMeanCVaREq50 (alpha rhoR ret tau a1 a2 b1 b2 : RatQ) : Bool :=
  let p1 := RatQ.add (RatQ.mul a1 ret) (RatQ.mul b1 tau)
  let p2 := RatQ.add (RatQ.mul a2 ret) (RatQ.mul b2 tau)
  let loss := RatQ.neg ret
  let ru := RatQ.add (RatQ.mul alpha loss)
    (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) (RatQ.maxQ (RatQ.sub loss tau) RatQ.zero)))
  RatQ.beqRat (RatQ.mul alpha (RatQ.maxQ p1 p2)) ru

/-- `OT-1` sharpness witness: negative multiplier `λ = -1` violates Kantorovich weak duality
    (`primalLoss = 0 > -2 = λ(2ρ) + s1 + s2` with `ρ = 1, c = 0, l = 0, s = 0`). -/
theorem bug_ot1_neg_lambda_breaks_duality :
    checkKantorovichDuality RatQ.zero (RatQ.ofInt (-1)) RatQ.one (RatQ.ofNat 2) RatQ.zero = false := by
  decide

/-- `OT-2` sharpness witness: flipping the sign in `b2` (`ρ_r(1 + 1/α)`) breaks Mean-CVaR Eq. (50). -/
theorem bug_ot2_wrong_b2_breaks_eq50 :
    checkMeanCVaREq50
      (RatQ.mkQ 1 2) (RatQ.ofNat 1) (RatQ.ofInt (-1)) (RatQ.ofInt 1)
      (RatQ.ofInt (-1)) (RatQ.ofInt (-3)) (RatQ.ofInt 1) (RatQ.ofInt 3) = false := by
  decide

/-- `OT-1` BugCert constructive disproof certifying negative `λ` cannot satisfy duality. -/
theorem bugcert_ot1_disproof :
    ¬ (∀ lam : RatQ, checkKantorovichDuality RatQ.zero lam RatQ.one (RatQ.ofNat 2) RatQ.zero = true) :=
  BugCert.disproof_forall_bool (fun lam => checkKantorovichDuality RatQ.zero lam RatQ.one (RatQ.ofNat 2) RatQ.zero)
    (RatQ.ofInt (-1)) bug_ot1_neg_lambda_breaks_duality

/-- `OT-2` BugCert constructive disproof certifying wrong `b2` fails Eq. (50). -/
theorem bugcert_ot2_disproof :
    ¬ (∀ b2 : RatQ,
      checkMeanCVaREq50
        (RatQ.mkQ 1 2) (RatQ.ofNat 1) (RatQ.ofInt (-1)) (RatQ.ofInt 1)
        (RatQ.ofInt (-1)) (RatQ.ofInt (-3)) (RatQ.ofInt 1) b2 = true) :=
  BugCert.disproof_forall_bool
    (fun b2 => checkMeanCVaREq50
      (RatQ.mkQ 1 2) (RatQ.ofNat 1) (RatQ.ofInt (-1)) (RatQ.ofInt 1)
      (RatQ.ofInt (-1)) (RatQ.ofInt (-3)) (RatQ.ofInt 1) b2)
    (RatQ.ofInt 3) bug_ot2_wrong_b2_breaks_eq50

end DroOtCert.OTDualityAndCVaR
