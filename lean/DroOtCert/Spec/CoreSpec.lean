/-
  DroOtCert.Spec.CoreSpec — Minimal Tier-1 Normative Declarative Specification (`OT-1..OT-10`)
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound).
  Transitive Tier-1 TCB = `loc(Spec/CoreSpec.lean) + loc(Types.lean) <= 5.0%` project-owned LOC.
-/
import Vendor.ConstellationCoreSingle
import DroOtCert.Types

namespace DroOtCert.Spec

open ConstellationCore
open ConstellationCore.RatQ

/-- `OT-1` Kantorovich weak duality target (`2608.03075` Prop. 1; `1505.05116` Thm. 4.2). -/
def KantorovichWeakDualitySpec (primalLoss lam rho nScale sumS : RatQ) : Prop :=
  RatQ.le primalLoss (RatQ.add (RatQ.mul lam (RatQ.mul nScale rho)) sumS)

/-- `OT-1` Everett epsilon-optimality target (`2608.03075` Eq. 14). -/
def EverettEpsOptSpec (vBar vOpt eps : RatQ) : Prop :=
  RatQ.le (RatQ.sub vOpt eps) vBar

/-- `OT-2` Cleared-denominator Mean-CVaR reformulation (`1505.05116` §7.1 Eq. 50). -/
def MeanCVaRReformulationSpec (alpha rhoR ret tau a1 a2 b1 b2 : RatQ) : Prop :=
  let p1 := RatQ.add (RatQ.mul a1 ret) (RatQ.mul b1 tau)
  let p2 := RatQ.add (RatQ.mul a2 ret) (RatQ.mul b2 tau)
  let loss := RatQ.neg ret
  let ru := RatQ.add (RatQ.mul alpha loss)
    (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) (RatQ.maxQ (RatQ.sub loss tau) RatQ.zero)))
  RatQ.eqv (RatQ.mul alpha (RatQ.maxQ p1 p2)) ru

/-- `OT-2` Holder `l_inf / l_1` dual-norm Lipschitz & simplex floor (`1505.05116` Cor. 5.1 & Prop. 7.2). -/
def HolderSimplexSpec (m : Nat) (dotVal xInf dL1 : RatQ) : Prop :=
  RatQ.le dotVal (RatQ.mul xInf dL1) ∧ RatQ.le RatQ.one (RatQ.mul (RatQ.ofNat m) xInf)

/-- `OT-3` Exact `2N`-to-Fractional-Knapsack elimination (`2608.03075` Thm. 1 & Thm. 3). -/
def KnapsackEliminationSpec (origObj knapObj knapCost rhoTilde : RatQ) : Prop :=
  RatQ.eqv origObj knapObj ∧ RatQ.le knapCost rhoTilde

/-- `OT-4` Greedy Fractional Knapsack dominance, feasibility & `<= N + 1` support (`2608.03075` Thm. 3). -/
def GreedyKnapsackOptSpec (n : Nat) (greedyVal compVal greedyCost R : RatQ) (atoms : Nat) : Prop :=
  RatQ.le compVal greedyVal ∧ RatQ.le greedyCost R ∧ atoms ≤ n + 1

/-- `OT-5` Distributional Best-Response duality gap & `zeta`-saddle point (`2608.03075` Def. 2, Thm. 4). -/
def BestResponseGapSpec (T : Nat) (f_xbar_Qstar f_xstar_Qbar f_xbar_Qbar R_T delta zeta : RatQ) : Prop :=
  RatQ.le (RatQ.mul (RatQ.ofNat T) (RatQ.sub f_xbar_Qstar f_xstar_Qbar))
    (RatQ.add R_T (RatQ.mul (RatQ.ofNat T) delta)) ∧
  RatQ.le (RatQ.sub f_xbar_Qstar zeta) f_xbar_Qbar ∧
  RatQ.le f_xbar_Qbar (RatQ.add f_xstar_Qbar zeta)

/-- `OT-7` Fenchel-conjugate dual DRO weak duality (`2608.03075` Prop. 2 Eq. 18). -/
def FenchelDualSpec (sumAlphaLStar nu sigmaX sumAlphaL : RatQ) : Prop :=
  RatQ.le (RatQ.sub (RatQ.neg sumAlphaLStar) (RatQ.mul nu sigmaX)) sumAlphaL

/-- `OT-9` Corrected piecewise Theorem 6 tangent-compression bound (`2608.03075` Thm. 6 & Rem. 5). -/
def TangentPiecewiseBoundSpec (G_tan zeta kappa D : RatQ) : Prop :=
  let kD2 := RatQ.mul kappa (RatQ.sq D)
  RatQ.le G_tan (RatQ.add zeta (RatQ.half kD2)) ∧
  (RatQ.le (RatQ.mul (RatQ.ofNat 2) zeta) kD2 →
   RatQ.lt RatQ.zero kD2 → RatQ.lt RatQ.zero G_tan →
   RatQ.le (RatQ.sq G_tan) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul kD2 zeta)))

/-- `OT-10` Fail-closed empirical DRO diagnostic gate specification (`2608.03075` Thms. 3–6). -/
def DroGateSpec (g : DroGateInput) : Prop :=
  5 ≤ g.nSamples ∧ 1 ≤ g.dimX ∧
  RatQ.le RatQ.zero g.rho ∧ RatQ.le RatQ.zero g.gap ∧ RatQ.le RatQ.zero g.gapTol ∧
  RatQ.le g.gap g.gapTol ∧ g.activeAtoms ≤ g.nSamples + g.dimX + 1 ∧
  RatQ.le g.transportSlack RatQ.zero

end DroOtCert.Spec
