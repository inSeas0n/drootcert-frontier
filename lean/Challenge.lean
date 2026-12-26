/-
  Challenge — Palomar 5-Kernel Replay Mirror for `#97 DroOtCert-Frontier`
  (`arXiv:2608.03075` + `arXiv:1505.05116`).
  Restates all headline theorems as anonymous `example`s across Pillars P1–P5 (`OT-1..OT-10`)
  and pins >= 50 theorems strictly `<= {propext}` (0 Classical.choice, 0 Quot.sound, 0 sorryAx).
-/
import DroOtCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open DroOtCert
open DroOtCert.Spec
open DroOtCert.RatQBridge
open DroOtCert.OTDualityAndCVaR
open DroOtCert.KnapsackCompression
open DroOtCert.BestResponseGap
open DroOtCert.DualSupportTightness
open DroOtCert.TangentCompressionAndGate
open DroOtCert.Compositional

/-! ### Pillar 1: Kantorovich Weak Duality, Everett Eq. 14, Mean-CVaR Eq. 50 & Prop. 7.2 (`OT-1..OT-2`) -/

/-- Headline 1 (`2608.03075` Prop. 1; `1505.05116` Thm. 4.2): Arbitrary `(N, K)` Kantorovich weak duality. -/
example {N K : Nat} (lam rho : RatQ) (alpha c l : Fin N → Fin K → RatQ) (s : Fin N → RatQ)
    (hlam : RatQ.le RatQ.zero lam)
    (halphaNn : ∀ i k, RatQ.le RatQ.zero (alpha i k))
    (halphaSum : ∀ i, RatQ.eqv (sumFinQ K (fun k => alpha i k)) RatQ.one)
    (hbudget : RatQ.le (sumFinQ N (fun i => sumFinQ K (fun k => RatQ.mul (alpha i k) (c i k))))
                       (RatQ.mul (RatQ.ofNat N) rho))
    (hslack : ∀ i k, RatQ.le (RatQ.sub (l i k) (RatQ.mul lam (c i k))) (s i)) :
    KantorovichWeakDualitySpec
      (sumFinQ N (fun i => sumFinQ K (fun k => RatQ.mul (alpha i k) (l i k))))
      lam rho (RatQ.ofNat N) (sumFinQ N s) :=
  kantorovich_weak_duality_general lam rho alpha c l s hlam halphaNn halphaSum hbudget hslack

/-- Headline 2 (`2608.03075` Eq. 14): Everett epsilon-optimality. -/
example (lam vBar bBar vOpt bOpt eps : RatQ)
    (hlam : RatQ.le RatQ.zero lam) (hb : RatQ.le bOpt bBar)
    (hlag : RatQ.le (RatQ.sub (RatQ.sub vOpt (RatQ.mul lam bOpt)) eps)
                    (RatQ.sub vBar (RatQ.mul lam bBar))) :
    EverettEpsOptSpec vBar vOpt eps :=
  everett_eps_optimality lam vBar bBar vOpt bOpt eps hlam hb hlag

/-- Headline 3 (`1505.05116` §7.1 Eq. 50): Cleared-denominator Mean-CVaR reformulation. -/
example (alpha rhoR ret tau a1 a2 b1 b2 : RatQ)
    (halpha : RatQ.le RatQ.zero alpha) (hrho : RatQ.le RatQ.zero rhoR)
    (ha1 : RatQ.eqv a1 (RatQ.neg RatQ.one))
    (ha2 : RatQ.eqv (RatQ.mul alpha a2) (RatQ.sub (RatQ.neg alpha) rhoR))
    (hb1 : RatQ.eqv b1 rhoR)
    (hb2 : RatQ.eqv (RatQ.mul alpha b2) (RatQ.mul rhoR (RatQ.sub alpha RatQ.one))) :
    MeanCVaRReformulationSpec alpha rhoR ret tau a1 a2 b1 b2 :=
  mean_cvar_eq50_reformulation alpha rhoR ret tau a1 a2 b1 b2 halpha hrho ha1 ha2 hb1 hb2

/-- Headline 4 (`1505.05116` Cor. 5.1 & Prop. 7.2): Arbitrary-dim Holder `l_inf / l_1` & simplex floor. -/
example {m : Nat} (x dz : Fin m → RatQ) (xInf dL1 : RatQ)
    (hxNn : ∀ i, RatQ.le RatQ.zero (x i))
    (hxSum : RatQ.eqv (sumFinQ m x) RatQ.one)
    (hxInf : ∀ i, RatQ.le (x i) xInf)
    (hxInfNn : RatQ.le RatQ.zero xInf)
    (hdzL1 : RatQ.le (sumFinQ m (fun i => RatQ.abs (dz i))) dL1) :
    HolderSimplexSpec m (sumFinQ m (fun i => RatQ.mul (x i) (dz i))) xInf dL1 :=
  holder_and_simplex_floor_general x dz xInf dL1 hxNn hxSum hxInf hxInfNn hdzL1

/-- Headline 5 (`1505.05116` Prop. 7.2): Unique equal-weight attainment of simplex `l_inf` floor. -/
example {m : Nat} (x : Fin m → RatQ) (xInf : RatQ)
    (hxSum : RatQ.eqv (sumFinQ m x) RatQ.one)
    (hxInf : ∀ i, RatQ.le (x i) xInf)
    (hattain : RatQ.eqv (RatQ.mul (RatQ.ofNat m) xInf) RatQ.one) :
    ∀ i : Fin m, RatQ.eqv (x i) xInf :=
  equal_weight_unique_attainment x xInf hxSum hxInf hattain

/-! ### Pillar 2: `2N`-to-Fractional-Knapsack Elimination & Greedy `<= N + 1` Dominance (`OT-3..OT-4`) -/

/-- Headline 6 (`2608.03075` Thm. 1 & Thm. 3): Exact `2N`-to-Fractional-Knapsack elimination. -/
example {N : Nat} (items : Fin N → KnapsackItem) (aPlus aMinus : Fin N → RatQ) (rho : RatQ)
    (haP : ∀ i, RatQ.le RatQ.zero (aPlus i)) (haM : ∀ i, RatQ.le RatQ.zero (aMinus i))
    (hsum : ∀ i, RatQ.eqv (RatQ.add (aPlus i) (aMinus i)) RatQ.one)
    (hcost : RatQ.le
      (sumFinQ N (fun i =>
        RatQ.add (RatQ.mul (aPlus i) (items i).cPlus) (RatQ.mul (aMinus i) (items i).cMinus)))
      (RatQ.mul (RatQ.ofNat N) rho)) :
    KnapsackEliminationSpec
      (sumFinQ N (fun i =>
        RatQ.add (RatQ.mul (aPlus i) (items i).lPlus) (RatQ.mul (aMinus i) (items i).lMinus)))
      (RatQ.add (sumFinQ N (fun i => (items i).lMinus))
        (sumFinQ N (fun i => RatQ.mul (aPlus i) (RatQ.sub (items i).lPlus (items i).lMinus))))
      (sumFinQ N (fun i => RatQ.mul (aPlus i) (RatQ.sub (items i).cPlus (items i).cMinus)))
      (RatQ.sub (RatQ.mul (RatQ.ofNat N) rho) (sumFinQ N (fun i => (items i).cMinus))) ∧
    (∀ i, RatQ.le (aPlus i) RatQ.one ∧ RatQ.le (aMinus i) RatQ.one) :=
  knapsack_elimination_feasible_and_box items aPlus aMinus rho haP haM hsum hcost

/-- Headline 7 (`2608.03075` Thm. 3): Bang-per-buck greedy dominates EVERY feasible competitor & `<= N + 1` atoms. -/
example (items : List SortedSlopeItem) (rem : RatQ) (xs : List RatQ)
    (hsort : isSlopeSorted items) (hrem : RatQ.le RatQ.zero rem)
    (hbox : boxFeasible items xs) (hcost : RatQ.le (packCost items xs) rem) :
    GreedyKnapsackOptSpec items.length
      (packVal items (greedyPack items rem))
      (packVal items xs)
      (packCost items (greedyPack items rem))
      rem (activeAtomCount (greedyPack items rem)) :=
  greedyPack_dominates_any_feasible items rem xs hsort hrem hbox hcost

/-- Headline 8 (`2608.03075` Thm. 3): Greedy packing activates at most `N + 1` atoms. -/
example (items : List SortedSlopeItem) (rem : RatQ) :
    activeAtomCount (greedyPack items rem) ≤ items.length + 1 :=
  greedyPack_active_atoms_le_n_plus_1 items rem

/-! ### Pillar 3: Distributional Best-Response Gap & Remark 3 Trap (`OT-5..OT-6`) -/

/-- Headline 9 (`2608.03075` Def. 2, Thm. 4): Arbitrary-horizon duality gap & `zeta`-saddle point. -/
example {T : Nat} (f_xbar_Qstar f_xstar_Qbar f_xbar_Qbar R_T delta zeta : RatQ)
    (f_xt_Qstar f_xt_Qt f_xstar_Qt : Fin T → RatQ)
    (hjensen : RatQ.le (RatQ.mul (RatQ.ofNat T) f_xbar_Qstar) (sumFinQ T f_xt_Qstar))
    (horacle : ∀ t : Fin T, RatQ.le (f_xt_Qstar t) (RatQ.add (f_xt_Qt t) delta))
    (hregret : RatQ.le (RatQ.sub (sumFinQ T f_xt_Qt) (sumFinQ T f_xstar_Qt)) R_T)
    (hlin : RatQ.eqv (RatQ.mul (RatQ.ofNat T) f_xstar_Qbar) (sumFinQ T f_xstar_Qt))
    (hmin : RatQ.le f_xstar_Qbar f_xbar_Qbar) (hmax : RatQ.le f_xbar_Qbar f_xbar_Qstar)
    (hTpos : 0 < T)
    (hzeta : RatQ.le (RatQ.add R_T (RatQ.mul (RatQ.ofNat T) delta)) (RatQ.mul (RatQ.ofNat T) zeta)) :
    BestResponseGapSpec T f_xbar_Qstar f_xstar_Qbar f_xbar_Qbar R_T delta zeta :=
  thm4_distributional_best_response_gap f_xbar_Qstar f_xstar_Qbar f_xbar_Qbar R_T delta zeta
    f_xt_Qstar f_xt_Qt f_xstar_Qt hjensen horacle hregret hlin hmin hmax hTpos hzeta

/-- Headline 10 (`2608.03075` Rem. 3): Exploitable best-response gap `|2p - 1|` vanishes iff `p = 1/2`. -/
example (p x : RatQ) (hp0 : RatQ.le RatQ.zero p) (hp1 : RatQ.le p RatQ.one)
    (hxLo : RatQ.le (RatQ.neg RatQ.one) x) (hxHi : RatQ.le x RatQ.one) :
    let bias := RatQ.sub (RatQ.mul (RatQ.ofNat 2) p) RatQ.one
    RatQ.le (remark3ExpectedLoss (remark3Exploiter p) p) (remark3ExpectedLoss x p) ∧
    RatQ.eqv (remark3Gap p) (RatQ.abs bias) ∧
    (RatQ.eqv (remark3Gap p) RatQ.zero ↔ RatQ.eqv p (RatQ.mkQ 1 2)) ∧
    RatQ.le (remark3Gap p) RatQ.one :=
  remark3_exploitable_br_gap p x hp0 hp1 hxLo hxHi

/-! ### Pillar 4: Fenchel Dual, Remark 2 Trap & Exact-Rational Pythagorean `6 > 4` Atoms (`OT-7..OT-8`) -/

/-- Headline 11 (`2608.03075` Prop. 2 Eq. 18): Arbitrary `(N, n)` Fenchel-conjugate weak duality. -/
example {N n : Nat} (x theta : Fin n → RatQ) (y : Fin N → Fin n → RatQ)
    (alpha l lStar : Fin N → RatQ) (nu sigmaX : RatQ)
    (halphaNn : ∀ i, RatQ.le RatQ.zero (alpha i))
    (hfy : ∀ i, RatQ.le (sumFinQ n (fun d => RatQ.mul (y i d) (x d))) (RatQ.add (l i) (lStar i)))
    (hsupp : RatQ.le (RatQ.mul nu (sumFinQ n (fun d => RatQ.mul (theta d) (x d)))) (RatQ.mul nu sigmaX))
    (hstat : ∀ d, RatQ.eqv (RatQ.add (sumFinQ N (fun i => RatQ.mul (alpha i) (y i d)))
                                     (RatQ.mul nu (theta d))) RatQ.zero) :
    FenchelDualSpec (sumFinQ N (fun i => RatQ.mul (alpha i) (lStar i)))
                    nu sigmaX (sumFinQ N (fun i => RatQ.mul (alpha i) (l i))) :=
  fenchel_conjugate_weak_duality_general x theta y alpha l lStar nu sigmaX halphaNn hfy hsupp hstat

/-- Headline 12 (`2608.03075` Rem. 2): Non-unique two-step recovery trap. -/
example (x : RatQ) (hxLo : RatQ.le (RatQ.neg RatQ.one) x) (hxHi : RatQ.le x RatQ.one)
    (hne : ¬ RatQ.eqv x RatQ.zero) :
    RatQ.eqv (rem2DualExpectedLoss x) RatQ.one ∧
    RatQ.lt RatQ.one (rem2WorstCaseRisk x) ∧
    RatQ.le (rem2WorstCaseRisk x) (RatQ.ofNat 2) :=
  remark2_two_step_recovery_trap x hxLo hxHi hne

/-- Headline 13 (`2608.03075` Lem. 5 & Lem. 14, Original Contribution 2): Unique `6`-atom Pythagorean optimum. -/
example (q : PythagoreanWeights)
    (hmass : RatQ.eqv (RatQ.add q.q0 (RatQ.add q.q1 (RatQ.add q.q2 q.q3))) (RatQ.mkQ 1 3))
    (hbud : RatQ.eqv (RatQ.add q.q1 (RatQ.add q.q2 q.q3)) (RatQ.mkQ 1 6))
    (hmx : RatQ.eqv (pythagoreanMeanX q) RatQ.zero)
    (hmy : RatQ.eqv (pythagoreanMeanY q) RatQ.zero) :
    RatQ.eqv q.q0 (RatQ.mkQ 1 6) ∧ RatQ.eqv q.q1 (RatQ.mkQ 1 16) ∧
    RatQ.eqv q.q2 (RatQ.mkQ 5 96) ∧ RatQ.eqv q.q3 (RatQ.mkQ 5 96) :=
  pythagorean_unique_optimal_split q hmass hbud hmx hmy

/-- Headline 14 (`2608.03075` Lem. 5 & Lem. 14, Original Contribution 2): Every missing-vertex (`<= 5`-atom) support is `< 91/120`. -/
example (p : PythagoreanWeights)
    (hp1 : RatQ.le RatQ.zero p.q1) (hp2 : RatQ.le RatQ.zero p.q2) (hp3 : RatQ.le RatQ.zero p.q3)
    (hbud : RatQ.le (RatQ.add p.q1 (RatQ.add p.q2 p.q3)) (RatQ.mkQ 1 6))
    (hmiss : RatQ.eqv p.q1 RatQ.zero ∨ RatQ.eqv p.q2 RatQ.zero ∨ RatQ.eqv p.q3 RatQ.zero) :
    RatQ.lt (pythagoreanObj p) (RatQ.mkQ 91 120) :=
  pythagorean_missing_vertex_strictly_suboptimal p hp1 hp2 hp3 hbud hmiss

/-! ### Pillar 5: Corrected Piecewise Theorem 6 + Erratum Refutation & Gate (`OT-9..OT-10`) -/

/-- Headline 15 (`2608.03075` Thm. 5): Restricted-dual gap monotonicity. -/
example (M_Q m_Q m_res : RatQ) (hres : RatQ.le m_Q m_res) :
    RatQ.le (RatQ.sub M_Q m_res) (RatQ.sub M_Q m_Q) :=
  thm5_restricted_dual_gap_mono M_Q m_Q m_res hres

/-- Headline 16 (`2608.03075` Thm. 6, Original Contribution 1): Corrected piecewise tangent bound. -/
example (p : TangentParams)
    (htilde : RatQ.le p.m_hat p.m_tilde) (hmQ1 : RatQ.le p.m_Q p.f_x1)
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
    TangentPiecewiseBoundSpec (RatQ.sub p.M_Q p.m_tilde) (RatQ.sub p.M_Q p.m_Q) p.kappa p.D :=
  thm6_corrected_piecewise_bound p htilde hmQ1 hsmooth1 hfhat1 hsmallHyp

/-- Headline 17 (`2608.03075` Thm. 6, Original Contribution 1): Refutation of the printed unconditional `min`. -/
example :
    let kappa := RatQ.mkQ 1 100
    let D := RatQ.one
    let zeta := RatQ.one
    let G_tan := RatQ.one
    RatQ.bltRat (RatQ.mul kappa (RatQ.sq D)) (RatQ.mul (RatQ.ofNat 2) zeta) = true ∧
    RatQ.bleRat G_tan (RatQ.add zeta (RatQ.half (RatQ.mul kappa (RatQ.sq D)))) = true ∧
    checkThm6LiteralMinSq G_tan zeta kappa D = false :=
  thm6_literal_min_typo_refuted

/-- Headline 18 (`OT-10`): Fail-closed empirical DRO diagnostic gate `checkDroGate_iff_spec`. -/
example (g : DroGateInput) : checkDroGate g = true ↔ DroGateSpec g :=
  checkDroGate_iff_spec g

/-- Headline 19 (10-Slot BugCert): All 10 live-computed sharpness disproof slots pass. -/
example : allSlotsPass droOtBugSlots = true ∧ droOtBugSlots.length = 10 :=
  bugcert_all_ten_ot_slots_pass

/-- Headline 20 (Root Pack): Five-pillar frontier complete pack. -/
example :
    (∀ (g : DroGateInput), checkDroGate g = true ↔ DroGateSpec g) ∧
    (allSlotsPass droOtBugSlots = true) ∧
    (checkThm6LiteralMinSq RatQ.one RatQ.one (RatQ.mkQ 1 100) RatQ.one = false) ∧
    (pythagoreanActiveAtoms pythagoreanOptWeights = 6) :=
  drootcert_frontier_complete_pack

/-! ### Palomar `#guard_msgs` Axiom Pins (54 Domain & Bridge Theorems, Strictly `<= {propext}`) -/

/-- info: 'DroOtCert.OTDualityAndCVaR.kantorovich_weak_duality_general' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.kantorovich_weak_duality_general
/-- info: 'DroOtCert.OTDualityAndCVaR.everett_eps_optimality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.everett_eps_optimality
/-- info: 'DroOtCert.OTDualityAndCVaR.mean_cvar_eq50_reformulation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.mean_cvar_eq50_reformulation
/-- info: 'DroOtCert.OTDualityAndCVaR.holder_and_simplex_floor_general' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.holder_and_simplex_floor_general
/-- info: 'DroOtCert.OTDualityAndCVaR.equal_weight_unique_attainment' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.equal_weight_unique_attainment
/-- info: 'DroOtCert.OTDualityAndCVaR.bug_ot1_neg_lambda_breaks_duality' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.bug_ot1_neg_lambda_breaks_duality
/-- info: 'DroOtCert.OTDualityAndCVaR.bug_ot2_wrong_b2_breaks_eq50' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.bug_ot2_wrong_b2_breaks_eq50
/-- info: 'DroOtCert.OTDualityAndCVaR.bugcert_ot1_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.bugcert_ot1_disproof
/-- info: 'DroOtCert.OTDualityAndCVaR.bugcert_ot2_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.OTDualityAndCVaR.bugcert_ot2_disproof
/-- info: 'DroOtCert.KnapsackCompression.knapsack_elimination_obj_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.knapsack_elimination_obj_eqv
/-- info: 'DroOtCert.KnapsackCompression.knapsack_elimination_feasible_and_box' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.knapsack_elimination_feasible_and_box
/-- info: 'DroOtCert.KnapsackCompression.activeAtomCount_eq_len_add_frac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.activeAtomCount_eq_len_add_frac
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_length
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_fracCount_le_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_fracCount_le_one
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_active_atoms_le_n_plus_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_active_atoms_le_n_plus_1
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_boxFeasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_boxFeasible
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_cost_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_cost_le
/-- info: 'DroOtCert.KnapsackCompression.greedyPack_dominates_any_feasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.greedyPack_dominates_any_feasible
/-- info: 'DroOtCert.KnapsackCompression.bug_ot3_unnormalized_split_breaks_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bug_ot3_unnormalized_split_breaks_eqv
/-- info: 'DroOtCert.KnapsackCompression.bug_ot4_raw_gain_sort_suboptimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bug_ot4_raw_gain_sort_suboptimal
/-- info: 'DroOtCert.KnapsackCompression.bug_ot4_two_fractional_exceeds_n_plus_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bug_ot4_two_fractional_exceeds_n_plus_1
/-- info: 'DroOtCert.KnapsackCompression.bugcert_ot3_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bugcert_ot3_disproof
/-- info: 'DroOtCert.KnapsackCompression.bugcert_ot4_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.KnapsackCompression.bugcert_ot4_disproof
/-- info: 'DroOtCert.BestResponseGap.thm4_distributional_best_response_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.thm4_distributional_best_response_gap
/-- info: 'DroOtCert.BestResponseGap.thm4_divided_gap_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.thm4_divided_gap_bound
/-- info: 'DroOtCert.BestResponseGap.remark3_all_Qp_best_response_at_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.remark3_all_Qp_best_response_at_zero
/-- info: 'DroOtCert.BestResponseGap.remark3_exploitable_br_gap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.remark3_exploitable_br_gap
/-- info: 'DroOtCert.BestResponseGap.bug_ot6_pure_br_plus1_explodes_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bug_ot6_pure_br_plus1_explodes_gap
/-- info: 'DroOtCert.BestResponseGap.bug_ot6_pure_br_minus1_explodes_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bug_ot6_pure_br_minus1_explodes_gap
/-- info: 'DroOtCert.BestResponseGap.bug_ot5_omitted_oracle_delta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bug_ot5_omitted_oracle_delta
/-- info: 'DroOtCert.BestResponseGap.bugcert_ot5_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bugcert_ot5_disproof
/-- info: 'DroOtCert.BestResponseGap.bugcert_ot6_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.BestResponseGap.bugcert_ot6_disproof
/-- info: 'DroOtCert.DualSupportTightness.fenchel_conjugate_weak_duality_general' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.fenchel_conjugate_weak_duality_general
/-- info: 'DroOtCert.DualSupportTightness.remark2_two_step_recovery_trap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.remark2_two_step_recovery_trap
/-- info: 'DroOtCert.DualSupportTightness.pythagorean_geometry_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.pythagorean_geometry_verified
/-- info: 'DroOtCert.DualSupportTightness.pythagorean_opt_attains_91_120' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.pythagorean_opt_attains_91_120
/-- info: 'DroOtCert.DualSupportTightness.pythagorean_unique_optimal_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.pythagorean_unique_optimal_split
/-- info: 'DroOtCert.DualSupportTightness.pythagorean_missing_vertex_strictly_suboptimal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.pythagorean_missing_vertex_strictly_suboptimal
/-- info: 'DroOtCert.DualSupportTightness.bug_ot7_two_step_recovery_inflates_risk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.bug_ot7_two_step_recovery_inflates_risk
/-- info: 'DroOtCert.DualSupportTightness.bug_ot8_four_atom_strictly_suboptimal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.bug_ot8_four_atom_strictly_suboptimal
/-- info: 'DroOtCert.DualSupportTightness.bugcert_ot7_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.bugcert_ot7_disproof
/-- info: 'DroOtCert.DualSupportTightness.bugcert_ot8_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.DualSupportTightness.bugcert_ot8_disproof
/-- info: 'DroOtCert.TangentCompressionAndGate.thm5_restricted_dual_gap_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm5_restricted_dual_gap_mono
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_unconditional_additive_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_unconditional_additive_bound
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_remark5_exact_at_kappa_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_remark5_exact_at_kappa_zero
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_small_gap_constructive_s0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_small_gap_constructive_s0
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_corrected_piecewise_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_corrected_piecewise_bound
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_literal_min_typo_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_literal_min_typo_refuted
/-- info: 'DroOtCert.TangentCompressionAndGate.thm6_literal_min_kappa_zero_collapse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.thm6_literal_min_kappa_zero_collapse
/-- info: 'DroOtCert.TangentCompressionAndGate.checkDroGate_iff_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.TangentCompressionAndGate.checkDroGate_iff_spec
/-- info: 'DroOtCert.Compositional.bugcert_all_ten_ot_slots_pass' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.Compositional.bugcert_all_ten_ot_slots_pass
/-- info: 'DroOtCert.Compositional.droOtBugSlots_every_slot_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.Compositional.droOtBugSlots_every_slot_ok
/-- info: 'DroOtCert.Compositional.drootcert_five_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.Compositional.drootcert_five_pillar_crown
/-- info: 'DroOtCert.drootcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms DroOtCert.drootcert_frontier_complete_pack
