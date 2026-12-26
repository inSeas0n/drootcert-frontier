/-
  EmitGoldenVectors — Exact Rational Golden-Vector Emitter for DroOtCert
  (`arXiv:2608.03075` + `arXiv:1505.05116`).
  Uses `ConstellationCore.WireJson` + `ConstellationCore.WireJson.Golden` to emit 144 balanced
  vectors (8 families x 18: 9 accept, 9 reject) with string-encoded reduced `"p/q"` rationals
  (and safe integer magnitudes `<= 2^53 - 1`) matching Python `fractions.Fraction` bit-for-bit.
  Honors `--stdout` for deterministic CI diffing against `artifacts/golden_vectors.json`.
-/
import Vendor.ConstellationCoreSingle
import DroOtCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open DroOtCert
open DroOtCert.Spec
open DroOtCert.RatQBridge
open DroOtCert.OTDualityAndCVaR
open DroOtCert.KnapsackCompression
open DroOtCert.BestResponseGap
open DroOtCert.DualSupportTightness
open DroOtCert.TangentCompressionAndGate

private def reduceRat (r : RatQ) : Int × Nat :=
  let g := Nat.gcd r.num.natAbs r.den
  if g == 0 then (r.num, r.den)
  else (r.num / (g : Int), r.den / g)

/-- String-encoded exact rational `"p/q"` (reduced, canonical denominator `q >= 1`). -/
private def jRatStr (r : RatQ) : String :=
  let (n, d) := reduceRat r
  jStr (jInt n ++ "/" ++ jNat d)

private def jRatStrList (xs : List RatQ) : String :=
  jArr (xs.map jRatStr)

private def mkQPos (n : Int) (d : Nat) : RatQ :=
  if h : 0 < d then ⟨n, d, h⟩ else RatQ.zero

private def mkVec (cat : VectorCat) (vid : String) (expectedOk : Bool)
    (paramsJson : String) (outJson : String) : String :=
  let row := mkDroGoldenRow cat vid expectedOk
    (jObj [jField "params" paramsJson, jField "expected_output" outJson])
  jObj [
    jField "id" (jStr row.row.id),
    jField "family" (jStr row.row.label),
    jField "expected_ok" (jBool row.row.expected),
    jField "params" paramsJson,
    jField "expected_output" outJson
  ]

/-! ### Family 1 (18): `OT-1` Kantorovich Weak Duality & Everett Epsilon-Optimality -/
private def buildF1 : List String :=
  -- (id, primalLoss, lam, rho, nScale, sumS, vBar, vOpt, eps)
  let specs : List (String × (Int × Nat) × (Int × Nat) × (Int × Nat) × Nat × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)) := [
    -- 9 accept
    ("F1_01", (1, 2), (1, 1), (1, 4), 2, (0, 1), (9, 10), (1, 1), (1, 10)),
    ("F1_02", (3, 4), (2, 1), (1, 4), 2, (1, 4), (1, 1), (1, 1), (0, 1)),
    ("F1_03", (0, 1), (0, 1), (1, 2), 3, (0, 1), (5, 4), (5, 4), (1, 20)),
    ("F1_04", (7, 5), (1, 2), (2, 5), 3, (4, 5), (2, 1), (21, 10), (1, 5)),
    ("F1_05", (11, 10), (3, 5), (1, 3), 2, (7, 10), (3, 2), (16, 10), (1, 10)),
    ("F1_06", (2, 1), (1, 1), (1, 2), 4, (0, 1), (7, 4), (2, 1), (1, 4)),
    ("F1_07", (5, 6), (1, 3), (1, 2), 3, (1, 3), (1, 2), (3, 5), (1, 10)),
    ("F1_08", (9, 8), (3, 4), (1, 6), 2, (7, 8), (5, 8), (3, 4), (1, 8)),
    ("F1_09", (4, 3), (2, 3), (1, 4), 2, (1, 1), (4, 5), (9, 10), (1, 10)),
    -- 9 reject
    ("F1_10", (0, 1), (-1, 1), (1, 1), 2, (0, 1), (1, 1), (1, 1), (0, 1)),
    ("F1_11", (3, 2), (1, 2), (1, 4), 2, (1, 1), (1, 1), (1, 1), (0, 1)),
    ("F1_12", (1, 1), (1, 1), (1, 4), 2, (0, 1), (3, 4), (1, 1), (1, 10)),
    ("F1_13", (5, 4), (0, 1), (1, 2), 2, (1, 1), (1, 1), (1, 1), (0, 1)),
    ("F1_14", (1, 2), (1, 1), (1, 4), 2, (0, 1), (1, 2), (1, 1), (1, 4)),
    ("F1_15", (9, 4), (1, 2), (1, 3), 3, (3, 2), (1, 1), (1, 1), (0, 1)),
    ("F1_16", (2, 1), (-1, 2), (1, 2), 4, (2, 1), (1, 1), (1, 1), (0, 1)),
    ("F1_17", (7, 8), (1, 4), (1, 4), 2, (1, 2), (3, 5), (4, 5), (1, 10)),
    ("F1_18", (1, 1), (1, 3), (1, 6), 3, (1, 2), (2, 5), (3, 5), (1, 20))
  ]
  specs.map fun (vid, pl, lm, rh, ns, ss, vb, vo, ep) =>
    let pL := mkQPos pl.1 pl.2
    let lam := mkQPos lm.1 lm.2
    let rho := mkQPos rh.1 rh.2
    let nSc := RatQ.ofNat ns
    let sS := mkQPos ss.1 ss.2
    let vB := mkQPos vb.1 vb.2
    let vO := mkQPos vo.1 vo.2
    let eps := mkQPos ep.1 ep.2
    let dualUb := RatQ.add (RatQ.mul lam (RatQ.mul nSc rho)) sS
    let everettRhs := RatQ.sub vO eps
    let dualOk := RatQ.bleRat RatQ.zero lam && checkKantorovichDuality pL lam rho nSc sS
    let evOk := RatQ.bleRat everettRhs vB
    let ok := dualOk && evOk
    let params := jObj [
      jField "primal_loss" (jRatStr pL), jField "lam" (jRatStr lam),
      jField "rho" (jRatStr rho), jField "n_samples" (jNat ns),
      jField "sum_s" (jRatStr sS), jField "v_bar" (jRatStr vB),
      jField "v_opt" (jRatStr vO), jField "eps" (jRatStr eps)
    ]
    let out := jObj [
      jField "dual_ub" (jRatStr dualUb),
      jField "everett_rhs" (jRatStr everettRhs),
      jField "duality_ok" (jBool dualOk),
      jField "everett_ok" (jBool evOk)
    ]
    mkVec .f1KantorovichEverett vid ok params out

/-! ### Family 2 (18): `OT-2` Mean-CVaR Eq. (50) & Holder `l_inf / l_1` Simplex Floor -/
private def emitterDivPos (a b : RatQ) : RatQ :=
  if hb : RatQ.lt RatQ.zero b then RatQ.divPos a b hb else RatQ.zero

private def buildF2Clean : List String :=
  let specs : List (String × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) ×
      (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)) := [
    ("F2_01", (1, 5), (2, 1), (-1, 2), (1, 4), (-8, 1), (1, 3), (1, 3), (1, 3), (1, 3), (1, 2), (-1, 4), (1, 4)),
    ("F2_02", (1, 2), (1, 1), (-1, 1), (1, 2), (-1, 1), (1, 2), (1, 4), (1, 4), (1, 2), (-1, 3), (1, 6), (1, 2)),
    ("F2_03", (1, 4), (1, 2), (1, 5), (-1, 10), (-3, 2), (2, 5), (2, 5), (1, 5), (2, 5), (1, 1), (0, 1), (-1, 2)),
    ("F2_04", (1, 2), (2, 1), (0, 1), (0, 1), (-2, 1), (1, 3), (1, 3), (1, 3), (1, 2), (1, 5), (1, 5), (1, 5)),
    ("F2_05", (1, 5), (1, 1), (-3, 5), (1, 5), (-4, 1), (1, 2), (1, 3), (1, 6), (1, 2), (-1, 1), (1, 2), (-1, 2)),
    ("F2_06", (1, 10), (1, 2), (-1, 4), (1, 8), (-9, 2), (3, 5), (1, 5), (1, 5), (3, 5), (1, 4), (-3, 4), (1, 2)),
    ("F2_07", (1, 3), (3, 2), (2, 5), (1, 5), (-3, 1), (1, 4), (1, 4), (1, 2), (1, 2), (-2, 5), (-1, 5), (3, 5)),
    ("F2_08", (1, 2), (3, 2), (-1, 4), (-1, 4), (-3, 2), (1, 3), (1, 3), (1, 3), (1, 3), (0, 1), (0, 1), (0, 1)),
    ("F2_09", (1, 4), (1, 1), (-2, 5), (1, 10), (-3, 1), (7, 10), (1, 5), (1, 10), (7, 10), (1, 2), (1, 2), (-1, 1)),
    ("F2_10", (1, 2), (1, 1), (-1, 1), (1, 1), (3, 1), (1, 3), (1, 3), (1, 3), (1, 3), (1, 1), (0, 1), (0, 1)),
    ("F2_11", (1, 5), (2, 1), (-1, 2), (1, 4), (8, 1), (1, 3), (1, 3), (1, 3), (1, 3), (1, 2), (1, 2), (0, 1)),
    ("F2_12", (1, 2), (1, 1), (-1, 1), (1, 2), (-1, 1), (1, 2), (1, 4), (1, 4), (1, 4), (1, 1), (0, 1), (0, 1)),
    ("F2_13", (1, 4), (1, 2), (-1, 2), (1, 10), (3, 2), (2, 5), (2, 5), (1, 5), (2, 5), (1, 1), (0, 1), (0, 1)),
    ("F2_14", (1, 2), (2, 1), (-1, 2), (1, 2), (0, 1), (1, 3), (1, 3), (1, 3), (1, 3), (1, 1), (-1, 1), (0, 1)),
    ("F2_15", (1, 5), (1, 1), (-3, 5), (1, 5), (-4, 1), (1, 2), (1, 3), (1, 6), (1, 3), (1, 1), (0, 1), (0, 1)),
    ("F2_16", (1, 3), (3, 2), (-1, 3), (1, 3), (-3, 1), (1, 4), (1, 4), (1, 2), (1, 4), (0, 1), (0, 1), (1, 1)),
    ("F2_17", (1, 4), (1, 1), (-1, 2), (1, 4), (-1, 1), (1, 3), (1, 3), (1, 3), (1, 3), (1, 2), (0, 1), (0, 1)),
    ("F2_18", (1, 2), (1, 1), (-1, 2), (1, 4), (-1, 1), (3, 5), (1, 5), (1, 5), (1, 5), (1, 1), (0, 1), (0, 1))
  ]
  specs.map fun (vid, al, rr, rt, ta, b2p, x1p, x2p, x3p, xip, d1p, d2p, d3p) =>
    let alpha := mkQPos al.1 al.2
    let rhoR := mkQPos rr.1 rr.2
    let ret := mkQPos rt.1 rt.2
    let tau := mkQPos ta.1 ta.2
    let a1 := RatQ.ofInt (-1)
    let a2 := RatQ.sub (RatQ.ofInt (-1)) (emitterDivPos rhoR alpha)
    let b1 := rhoR
    let b2 := mkQPos b2p.1 b2p.2
    let x1 := mkQPos x1p.1 x1p.2
    let x2 := mkQPos x2p.1 x2p.2
    let x3 := mkQPos x3p.1 x3p.2
    let xInf := mkQPos xip.1 xip.2
    let dz1 := mkQPos d1p.1 d1p.2
    let dz2 := mkQPos d2p.1 d2p.2
    let dz3 := mkQPos d3p.1 d3p.2
    let eq50Ok := checkMeanCVaREq50 alpha rhoR ret tau a1 a2 b1 b2
    let dotVal := RatQ.add (RatQ.mul x1 dz1) (RatQ.add (RatQ.mul x2 dz2) (RatQ.mul x3 dz3))
    let dL1 := RatQ.add (RatQ.abs dz1) (RatQ.add (RatQ.abs dz2) (RatQ.abs dz3))
    let holderUb := RatQ.mul xInf dL1
    let xInfOk := RatQ.bleRat x1 xInf && RatQ.bleRat x2 xInf && RatQ.bleRat x3 xInf
    let floorOk := RatQ.bleRat RatQ.one (RatQ.mul (RatQ.ofNat 3) xInf)
    let holderOk := xInfOk && floorOk && RatQ.bleRat dotVal holderUb
    let ok := eq50Ok && holderOk
    let p1 := RatQ.add (RatQ.mul a1 ret) (RatQ.mul b1 tau)
    let p2 := RatQ.add (RatQ.mul a2 ret) (RatQ.mul b2 tau)
    let lhsScaled := RatQ.mul alpha (RatQ.maxQ p1 p2)
    let loss := RatQ.neg ret
    let ruScaled := RatQ.add (RatQ.mul alpha loss)
      (RatQ.mul rhoR (RatQ.add (RatQ.mul alpha tau) (RatQ.maxQ (RatQ.sub loss tau) RatQ.zero)))
    let params := jObj [
      jField "alpha" (jRatStr alpha), jField "rho_r" (jRatStr rhoR),
      jField "ret" (jRatStr ret), jField "tau" (jRatStr tau),
      jField "a1" (jRatStr a1), jField "a2" (jRatStr a2),
      jField "b1" (jRatStr b1), jField "b2" (jRatStr b2),
      jField "x" (jRatStrList [x1, x2, x3]), jField "x_inf" (jRatStr xInf),
      jField "dz" (jRatStrList [dz1, dz2, dz3])
    ]
    let out := jObj [
      jField "lhs_scaled" (jRatStr lhsScaled),
      jField "ru_scaled" (jRatStr ruScaled),
      jField "dot_val" (jRatStr dotVal),
      jField "holder_ub" (jRatStr holderUb),
      jField "eq50_ok" (jBool eq50Ok),
      jField "holder_ok" (jBool holderOk)
    ]
    mkVec .f2MeanCvarHolder vid ok params out

/-! ### Family 3 (18): `OT-3` Exact `2N`-to-Fractional-Knapsack Elimination -/
private def buildF3 : List String :=
  -- (id, a1p, a1m, l1p, l1m, c1p, c1m, rho)
  let specs : List (String × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)) := [
    -- 9 accept: a1p + a1m = 1, knapCost <= rhoTilde
    ("F3_01", (1, 2), (1, 2), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1)),
    ("F3_02", (0, 1), (1, 1), (5, 1), (1, 1), (4, 1), (1, 1), (1, 1)),
    ("F3_03", (1, 1), (0, 1), (7, 2), (1, 2), (2, 1), (1, 2), (2, 1)),
    ("F3_04", (1, 4), (3, 4), (9, 2), (1, 2), (5, 1), (1, 1), (2, 1)),
    ("F3_05", (3, 4), (1, 4), (6, 1), (2, 1), (3, 1), (1, 1), (5, 2)),
    ("F3_06", (1, 3), (2, 3), (10, 3), (1, 3), (7, 2), (1, 2), (3, 2)),
    ("F3_07", (2, 5), (3, 5), (5, 1), (0, 1), (5, 2), (0, 1), (1, 1)),
    ("F3_08", (4, 5), (1, 5), (3, 1), (1, 1), (2, 1), (3, 4), (2, 1)),
    ("F3_09", (1, 5), (4, 5), (11, 2), (3, 2), (6, 1), (1, 1), (2, 1)),
    -- 9 reject: unnormalized split or budget violation
    ("F3_10", (1, 2), (1, 4), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1)),
    ("F3_11", (2, 3), (2, 3), (5, 1), (1, 1), (2, 1), (1, 1), (5, 1)),
    ("F3_12", (1, 2), (1, 2), (4, 1), (2, 1), (5, 1), (1, 1), (2, 1)),
    ("F3_13", (1, 1), (0, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1)),
    ("F3_14", (3, 4), (1, 4), (4, 1), (1, 1), (6, 1), (2, 1), (4, 1)),
    ("F3_15", (1, 4), (1, 2), (7, 1), (3, 1), (2, 1), (0, 1), (3, 1)),
    ("F3_16", (1, 1), (1, 4), (3, 1), (1, 1), (2, 1), (1, 1), (5, 1)),
    ("F3_17", (4, 5), (1, 5), (5, 1), (1, 1), (5, 1), (0, 1), (3, 1)),
    ("F3_18", (1, 2), (1, 2), (8, 1), (2, 1), (7, 1), (3, 1), (4, 1))
  ]
  specs.map fun (vid, ap, am, lp, lm, cp, cm, rh) =>
    let aP := mkQPos ap.1 ap.2
    let aM := mkQPos am.1 am.2
    let lP := mkQPos lp.1 lp.2
    let lM := mkQPos lm.1 lm.2
    let cP := mkQPos cp.1 cp.2
    let cM := mkQPos cm.1 cm.2
    let rho := mkQPos rh.1 rh.2
    let origObj := RatQ.add (RatQ.mul aP lP) (RatQ.mul aM lM)
    let knapObj := RatQ.add lM (RatQ.mul aP (RatQ.sub lP lM))
    let knapCost := RatQ.mul aP (RatQ.sub cP cM)
    let rhoTilde := RatQ.sub rho cM
    let splitOk := RatQ.beqRat (RatQ.add aP aM) RatQ.one
    let objOk := checkSplitObjEqv aP aM lP lM
    let budOk := RatQ.bleRat knapCost rhoTilde
    let ok := splitOk && objOk && budOk
    let params := jObj [
      jField "a_plus" (jRatStr aP), jField "a_minus" (jRatStr aM),
      jField "l_plus" (jRatStr lP), jField "l_minus" (jRatStr lM),
      jField "c_plus" (jRatStr cP), jField "c_minus" (jRatStr cM),
      jField "rho" (jRatStr rho)
    ]
    let out := jObj [
      jField "orig_obj" (jRatStr origObj), jField "knap_obj" (jRatStr knapObj),
      jField "knap_cost" (jRatStr knapCost), jField "rho_tilde" (jRatStr rhoTilde),
      jField "elim_ok" (jBool ok)
    ]
    mkVec .f3KnapsackElimination vid ok params out

/-! ### Family 4 (18): `OT-4` Greedy Fractional Knapsack Dominance & `<= N + 1` Atoms -/
private def buildF4 : List String :=
  -- (id, [(dl, dc)], rem, comp_xs)
  let specs : List (String × List ((Int × Nat) × (Int × Nat)) × (Int × Nat) × List (Int × Nat)) := [
    -- 9 accept: slope-sorted, feasible comp_xs, greedy >= comp and atoms <= N+1
    ("F4_01", [((6, 1), (2, 1)), ((4, 1), (2, 1)), ((1, 1), (2, 1))], (3, 1), [(1, 2), (1, 1), (0, 1)]),
    ("F4_02", [((5, 1), (1, 1)), ((6, 1), (2, 1)), ((2, 1), (2, 1))], (2, 1), [(1, 1), (1, 2), (0, 1)]),
    ("F4_03", [((4, 1), (1, 1)), ((3, 1), (1, 1)), ((2, 1), (1, 1))], (3, 2), [(1, 2), (1, 2), (1, 2)]),
    ("F4_04", [((8, 1), (2, 1)), ((3, 1), (1, 1)), ((1, 1), (1, 1))], (0, 1), [(0, 1), (0, 1), (0, 1)]),
    ("F4_05", [((3, 1), (1, 1)), ((2, 1), (1, 1)), ((1, 1), (1, 1))], (5, 1), [(1, 1), (1, 1), (1, 1)]),
    ("F4_06", [((9, 2), (3, 2)), ((2, 1), (1, 1)), ((1, 2), (1, 2))], (2, 1), [(1, 3), (1, 1), (1, 1)]),
    ("F4_07", [((5, 2), (1, 2)), ((3, 1), (1, 1)), ((2, 1), (2, 1))], (1, 1), [(1, 1), (1, 2), (0, 1)]),
    ("F4_08", [((7, 1), (2, 1)), ((3, 1), (1, 1)), ((2, 1), (1, 1))], (5, 2), [(0, 1), (1, 1), (1, 1)]),
    ("F4_09", [((2, 1), (1, 1)), ((3, 1), (3, 1))], (2, 1), [(1, 2), (1, 2)]),
    -- 9 reject: either unsorted (raw-gain) losing to competitor OR competitor has > N+1 atoms
    ("F4_10", [((3, 1), (3, 1)), ((2, 1), (1, 1))], (2, 1), [(1, 3), (1, 1)]),
    ("F4_11", [((4, 1), (4, 1)), ((3, 1), (1, 1))], (2, 1), [(1, 4), (1, 1)]),
    ("F4_12", [((5, 1), (5, 1)), ((4, 1), (1, 1))], (2, 1), [(1, 5), (1, 1)]),
    ("F4_13", [((6, 1), (3, 1)), ((4, 1), (1, 1))], (2, 1), [(1, 3), (1, 1)]),
    ("F4_14", [((10, 1), (5, 1)), ((9, 1), (2, 1))], (3, 1), [(1, 5), (1, 1)]),
    ("F4_15", [((2, 1), (2, 1)), ((3, 1), (1, 1)), ((1, 1), (1, 1))], (2, 1), [(0, 1), (1, 1), (1, 1)]),
    ("F4_16", [((3, 1), (2, 1)), ((5, 1), (2, 1))], (2, 1), [(0, 1), (1, 1)]),
    ("F4_17", [((1, 1), (2, 1)), ((4, 1), (2, 1))], (2, 1), [(0, 1), (1, 1)]),
    ("F4_18", [((5, 1), (4, 1)), ((6, 1), (2, 1))], (2, 1), [(0, 1), (1, 1)])
  ]
  specs.map fun (vid, rawItems, remP, compP) =>
    let items : List SortedSlopeItem := rawItems.map fun (dlp, dcp) =>
      let dl := mkQPos dlp.1 dlp.2
      let dc := mkQPos dcp.1 dcp.2
      if h : RatQ.lt RatQ.zero dc then ⟨dl, dc, h⟩ else ⟨dl, RatQ.one, by decide⟩
    let rem := mkQPos remP.1 remP.2
    let comp := compP.map (fun p => mkQPos p.1 p.2)
    let gWeights := greedyPack items rem
    let gVal := packVal items gWeights
    let cVal := packVal items comp
    let gCost := packCost items gWeights
    let gAtoms := activeAtomCount gWeights
    let domOk := RatQ.bleRat cVal gVal && RatQ.bleRat gCost rem && decide (gAtoms ≤ items.length + 1)
    let params := jObj [
      jField "dl" (jRatStrList (items.map (·.dl))),
      jField "dc" (jRatStrList (items.map (·.dc))),
      jField "rem" (jRatStr rem),
      jField "comp_xs" (jRatStrList comp)
    ]
    let out := jObj [
      jField "greedy_weights" (jRatStrList gWeights),
      jField "greedy_val" (jRatStr gVal),
      jField "comp_val" (jRatStr cVal),
      jField "greedy_cost" (jRatStr gCost),
      jField "active_atoms" (jNat gAtoms),
      jField "dominates_and_sparse" (jBool domOk)
    ]
    mkVec .f4GreedyCompression vid domOk params out

/-! ### Family 5 (18): `OT-5` Distributional Best-Response Duality Gap & `zeta`-Saddle -/
private def buildF5 : List String :=
  -- (id, T, f_xbar_Qstar, f_xstar_Qbar, f_xbar_Qbar, R_T, delta, zeta)
  let specs : List (String × Nat × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)) := [
    -- 9 accept
    ("F5_01", 2, (5, 4), (1, 1), (9, 8), (1, 2), (1, 10), (7, 20)),
    ("F5_02", 4, (11, 10), (1, 1), (21, 20), (2, 5), (1, 20), (3, 20)),
    ("F5_03", 5, (6, 5), (1, 1), (11, 10), (1, 1), (0, 1), (1, 5)),
    ("F5_04", 10, (11, 10), (1, 1), (1, 1), (1, 1), (1, 100), (11, 100)),
    ("F5_05", 3, (4, 3), (1, 1), (7, 6), (1, 1), (0, 1), (1, 3)),
    ("F5_06", 8, (9, 8), (1, 1), (17, 16), (1, 1), (1, 16), (3, 16)),
    ("F5_07", 2, (1, 1), (1, 1), (1, 1), (0, 1), (0, 1), (0, 1)),
    ("F5_08", 6, (7, 6), (1, 1), (13, 12), (1, 2), (1, 12), (1, 6)),
    ("F5_09", 4, (3, 2), (1, 1), (5, 4), (2, 1), (1, 8), (5, 8)),
    -- 9 reject
    ("F5_10", 2, (2, 1), (1, 1), (3, 2), (0, 1), (0, 1), (1, 2)),
    ("F5_11", 4, (2, 1), (1, 1), (3, 2), (1, 1), (1, 10), (1, 2)),
    ("F5_12", 5, (3, 2), (1, 1), (5, 4), (1, 1), (0, 1), (1, 5)),
    ("F5_13", 3, (5, 3), (1, 1), (4, 3), (1, 1), (1, 10), (1, 2)),
    ("F5_14", 2, (3, 2), (1, 1), (5, 4), (1, 2), (0, 1), (1, 4)),
    ("F5_15", 8, (3, 2), (1, 1), (5, 4), (1, 1), (1, 10), (1, 4)),
    ("F5_16", 4, (5, 4), (1, 1), (9, 8), (1, 2), (1, 20), (1, 10)),
    ("F5_17", 6, (2, 1), (1, 1), (3, 2), (2, 1), (1, 6), (1, 2)),
    ("F5_18", 2, (7, 4), (1, 1), (5, 4), (1, 1), (0, 1), (1, 2))
  ]
  specs.map fun (vid, T, fQ, fx, fb, rT, dl, zt) =>
    let tQ := RatQ.ofNat T
    let fQstar := mkQPos fQ.1 fQ.2
    let fxstar := mkQPos fx.1 fx.2
    let fbar := mkQPos fb.1 fb.2
    let reg := mkQPos rT.1 rT.2
    let delta := mkQPos dl.1 dl.2
    let zeta := mkQPos zt.1 zt.2
    let gap := RatQ.sub fQstar fxstar
    let bound := RatQ.add (emitterDivPos reg tQ) delta
    let gapScaledOk := RatQ.bleRat (RatQ.mul tQ gap) (RatQ.add reg (RatQ.mul tQ delta))
    let saddleOk := RatQ.bleRat (RatQ.sub fQstar zeta) fbar && RatQ.bleRat fbar (RatQ.add fxstar zeta)
    let ok := gapScaledOk && saddleOk
    let params := jObj [
      jField "T" (jNat T), jField "f_xbar_Qstar" (jRatStr fQstar),
      jField "f_xstar_Qbar" (jRatStr fxstar), jField "f_xbar_Qbar" (jRatStr fbar),
      jField "R_T" (jRatStr reg), jField "delta" (jRatStr delta), jField "zeta" (jRatStr zeta)
    ]
    let out := jObj [
      jField "gap" (jRatStr gap), jField "thm4_bound" (jRatStr bound),
      jField "gap_ok" (jBool gapScaledOk), jField "saddle_ok" (jBool saddleOk)
    ]
    mkVec .f5BestResponseGap vid ok params out

/-! ### Family 6 (18): `OT-6` Remark 3 Exploitable Best-Response-to-`x̄_T` Trap -/
private def buildF6 : List String :=
  -- (id, p, gap_tol)
  let specs : List (String × (Int × Nat) × (Int × Nat)) := [
    -- 9 accept: gap = |2p - 1| <= gap_tol
    ("F6_01", (1, 2), (0, 1)),
    ("F6_02", (1, 2), (1, 10)),
    ("F6_03", (11, 20), (1, 10)),
    ("F6_04", (9, 20), (1, 10)),
    ("F6_05", (3, 5), (1, 5)),
    ("F6_06", (2, 5), (1, 5)),
    ("F6_07", (51, 100), (1, 50)),
    ("F6_08", (49, 100), (1, 50)),
    ("F6_09", (5, 8), (1, 4)),
    -- 9 reject: exploitable bias |2p - 1| > gap_tol
    ("F6_10", (1, 1), (0, 1)),
    ("F6_11", (0, 1), (0, 1)),
    ("F6_12", (1, 1), (1, 2)),
    ("F6_13", (0, 1), (1, 2)),
    ("F6_14", (3, 4), (1, 4)),
    ("F6_15", (1, 4), (1, 4)),
    ("F6_16", (4, 5), (1, 2)),
    ("F6_17", (1, 5), (1, 2)),
    ("F6_18", (7, 10), (1, 5))
  ]
  specs.map fun (vid, pp, tp) =>
    let p := mkQPos pp.1 pp.2
    let tol := mkQPos tp.1 tp.2
    let xExp := remark3Exploiter p
    let fExp := remark3ExpectedLoss xExp p
    let gap := remark3Gap p
    let ok := RatQ.bleRat gap tol
    let params := jObj [jField "p" (jRatStr p), jField "gap_tol" (jRatStr tol)]
    let out := jObj [
      jField "exploiter_x" (jRatStr xExp),
      jField "f_exp" (jRatStr fExp),
      jField "gap" (jRatStr gap),
      jField "within_tol" (jBool ok)
    ]
    mkVec .f6Remark3Exploiter vid ok params out

/-! ### Family 7 (18): `OT-8` Exact-Rational Pythagorean Dual Support Tightness (`6 > 4` Atoms) -/
private def buildF7 : List String :=
  -- (id, q0, q1, q2, q3, obj_floor)
  let specs : List (String × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)) := [
    -- 9 accept: attains >= obj_floor with valid budget <= 1/6 (including exact 6-atom opt 91/120)
    ("F7_01", (1, 6), (1, 16), (5, 96), (5, 96), (91, 120)),
    ("F7_02", (1, 6), (1, 16), (5, 96), (5, 96), (3, 4)),
    ("F7_03", (1, 6), (1, 15), (1, 20), (1, 20), (3, 4)),
    ("F7_04", (1, 6), (1, 20), (7, 120), (7, 120), (3, 4)),
    ("F7_05", (1, 6), (1, 18), (1, 18), (1, 18), (3, 4)),
    ("F7_06", (1, 6), (7, 96), (3, 64), (3, 64), (3, 4)),
    ("F7_07", (1, 6), (1, 16), (1, 24), (1, 16), (3, 4)),
    ("F7_08", (1, 6), (1, 16), (1, 16), (1, 24), (3, 4)),
    ("F7_09", (1, 6), (5, 96), (11, 192), (11, 192), (3, 4)),
    -- 9 reject: <= 4-atom or missing-vertex supports strictly < 91/120
    ("F7_10", (1, 6), (1, 6), (0, 1), (0, 1), (91, 120)),
    ("F7_11", (1, 6), (0, 1), (1, 6), (0, 1), (91, 120)),
    ("F7_12", (1, 6), (0, 1), (0, 1), (1, 6), (91, 120)),
    ("F7_13", (1, 6), (0, 1), (1, 12), (1, 12), (91, 120)),
    ("F7_14", (1, 6), (1, 12), (1, 12), (0, 1), (91, 120)),
    ("F7_15", (1, 6), (1, 12), (0, 1), (1, 12), (91, 120)),
    ("F7_16", (1, 3), (0, 1), (0, 1), (0, 1), (91, 120)),
    ("F7_17", (1, 4), (1, 12), (0, 1), (0, 1), (91, 120)),
    ("F7_18", (1, 6), (1, 16), (5, 96), (0, 1), (91, 120))
  ]
  specs.map fun (vid, w0, w1, w2, w3, fl) =>
    let pw : PythagoreanWeights := ⟨mkQPos w0.1 w0.2, mkQPos w1.1 w1.2, mkQPos w2.1 w2.2, mkQPos w3.1 w3.2⟩
    let floorQ := mkQPos fl.1 fl.2
    let mx := pythagoreanMeanX pw
    let my := pythagoreanMeanY pw
    let obj := pythagoreanObj pw
    let gapOpt := RatQ.sub (RatQ.mkQ 91 120) obj
    let atoms := pythagoreanActiveAtoms pw
    let ok := RatQ.bleRat floorQ obj
    let params := jObj [
      jField "q0" (jRatStr pw.q0), jField "q1" (jRatStr pw.q1),
      jField "q2" (jRatStr pw.q2), jField "q3" (jRatStr pw.q3),
      jField "obj_floor" (jRatStr floorQ)
    ]
    let out := jObj [
      jField "mean_x" (jRatStr mx), jField "mean_y" (jRatStr my),
      jField "obj" (jRatStr obj), jField "gap_to_opt" (jRatStr gapOpt),
      jField "active_atoms" (jNat atoms), jField "meets_floor" (jBool ok)
    ]
    mkVec .f7PythagoreanTightness vid ok params out

/-! ### Family 8 (18): `OT-9` Corrected Piecewise Thm. 6 + Erratum & `OT-10` Diagnostic Gate -/
private def buildF8 : List String :=
  -- (id, nSamples, dimX, activeAtoms, rho, gap, gapTol, slack, kappa, D, zeta)
  let specs : List (String × Nat × Nat × Nat × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)) := [
    -- 9 accept: gate passes AND corrected piecewise Thm. 6 bound holds
    ("F8_01", 5, 2, 8, (1, 10), (1, 100), (1, 20), (0, 1), (1, 1), (1, 1), (1, 100)),
    ("F8_02", 10, 3, 14, (1, 5), (1, 20), (1, 10), (-1, 100), (2, 1), (1, 1), (1, 20)),
    ("F8_03", 6, 1, 8, (0, 1), (0, 1), (1, 50), (0, 1), (0, 1), (1, 1), (0, 1)),
    ("F8_04", 20, 4, 25, (1, 4), (1, 10), (1, 5), (0, 1), (1, 100), (1, 1), (1, 10)),
    ("F8_05", 8, 2, 10, (1, 10), (1, 1), (2, 1), (0, 1), (1, 100), (1, 1), (1, 1)),
    ("F8_06", 12, 2, 15, (3, 10), (1, 1), (2, 1), (0, 1), (0, 1), (1, 1), (1, 1)),
    ("F8_07", 5, 1, 7, (1, 20), (1, 50), (1, 25), (-1, 50), (4, 1), (1, 2), (1, 100)),
    ("F8_08", 15, 5, 21, (1, 2), (1, 8), (1, 4), (0, 1), (1, 2), (2, 1), (1, 16)),
    ("F8_09", 5, 2, 7, (1, 10), (1, 10), (1, 10), (0, 1), (1, 2), (1, 1), (1, 10)),
    -- 9 reject: gate fails (n<5, d<1, rho<0, gap<0, gap>tol, atoms>N+n+1, slack>0)
    ("F8_10", 5, 2, 9, (1, 10), (1, 100), (1, 20), (0, 1), (1, 1), (1, 1), (1, 100)),
    ("F8_11", 5, 2, 8, (1, 10), (1, 100), (1, 20), (1, 1000), (1, 1), (1, 1), (1, 100)),
    ("F8_12", 4, 2, 7, (1, 10), (1, 100), (1, 20), (0, 1), (1, 1), (1, 1), (1, 100)),
    ("F8_13", 5, 0, 6, (1, 10), (1, 100), (1, 20), (0, 1), (1, 1), (1, 1), (1, 100)),
    ("F8_14", 5, 2, 8, (-1, 10), (1, 100), (1, 20), (0, 1), (1, 1), (1, 1), (1, 100)),
    ("F8_15", 5, 2, 8, (1, 10), (1, 10), (1, 20), (0, 1), (1, 1), (1, 1), (1, 10)),
    ("F8_16", 5, 2, 8, (1, 10), (-1, 100), (1, 20), (0, 1), (1, 1), (1, 1), (1, 100)),
    ("F8_17", 10, 3, 15, (1, 5), (1, 20), (1, 10), (0, 1), (1, 1), (1, 1), (1, 20)),
    ("F8_18", 8, 2, 11, (1, 10), (1, 20), (1, 20), (1, 100), (1, 100), (1, 1), (1, 20))
  ]
  specs.map fun (vid, ns, dx, aa, rh, gp, gt, sl, kp, dp, zp) =>
    let g : DroGateInput := ⟨ns, dx, aa, mkQPos rh.1 rh.2, mkQPos gp.1 gp.2, mkQPos gt.1 gt.2, mkQPos sl.1 sl.2⟩
    let kappa := mkQPos kp.1 kp.2
    let D := mkQPos dp.1 dp.2
    let zeta := mkQPos zp.1 zp.2
    let kD2 := RatQ.mul kappa (RatQ.sq D)
    let addUb := RatQ.add zeta (RatQ.half kD2)
    let quadRhs := RatQ.mul (RatQ.ofNat 2) (RatQ.mul kD2 zeta)
    let smallRegime := RatQ.bleRat (RatQ.mul (RatQ.ofNat 2) zeta) kD2
    let litMinOk := checkThm6LiteralMinSq g.gap zeta kappa D
    let gateOk := checkDroGate g
    let params := jObj [
      jField "n_samples" (jNat ns), jField "dim_x" (jNat dx),
      jField "active_atoms" (jNat aa), jField "rho" (jRatStr g.rho),
      jField "gap" (jRatStr g.gap), jField "gap_tol" (jRatStr g.gapTol),
      jField "transport_slack" (jRatStr g.transportSlack),
      jField "kappa" (jRatStr kappa), jField "D" (jRatStr D), jField "zeta" (jRatStr zeta)
    ]
    let out := jObj [
      jField "additive_ub" (jRatStr addUb),
      jField "k_d2" (jRatStr kD2),
      jField "quad_rhs" (jRatStr quadRhs),
      jField "small_gap_regime" (jBool smallRegime),
      jField "literal_min_sq_holds" (jBool litMinOk),
      jField "gate_ok" (jBool gateOk)
    ]
    mkVec .f8TangentGate vid gateOk params out

private def allVectorRows : List String :=
  buildF1 ++ buildF2Clean ++ buildF3 ++ buildF4 ++ buildF5 ++ buildF6 ++ buildF7 ++ buildF8

private def renderGoldenJson : String :=
  let rows := allVectorRows
  let header := "{\n" ++
    "  \"schema_version\": \"drootcert.golden_vectors.v1\",\n" ++
    "  \"papers\": [\"arXiv:2608.03075\", \"arXiv:1505.05116\"],\n" ++
    "  \"total_vectors\": " ++ jNat rows.length ++ ",\n" ++
    "  \"families\": 8,\n" ++
    "  \"vectors\": [\n"
  let body := String.intercalate ",\n" (rows.map (fun r => "    " ++ r))
  header ++ body ++ "\n  ]\n}\n"

def main (args : List String) : IO Unit := do
  let json := renderGoldenJson
  if args.contains "--stdout" then
    IO.print json
  else
    IO.FS.writeFile "../artifacts/golden_vectors.json" json
    IO.println s!"Wrote {allVectorRows.length} exact-rational golden vectors to ../artifacts/golden_vectors.json"
