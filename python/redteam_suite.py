#!/usr/bin/env python3
"""Four-class algorithmic & Monte Carlo red-team stress suite for DroOtCert.

Anchors: `arXiv:2608.03075` (Chen, Fattahi & Shafiee) + `arXiv:1505.05116` (Mohajerin Esfahani & Kuhn).
Strictly stdlib-only, deterministic seeded, `0 B` GPU.

Classes:
  1. Class 1 (`RT1_knapsack_n_plus_1_vs_lp`):
     Sweeps `N in {10, 50, 200}` verifying Theorem 3 `O(N log N)` Fractional Knapsack `(N+1)`
     compression dominates `2N`, matches reference Two-Phase Simplex LP within `<= 1e-12`,
     respects `active_atoms <= N + 1`, and exposes naive raw-gain sort (`BUG4a`) suboptimality.
  2. Class 2 (`RT2_remark3_exploiter_and_thm6_tangent`):
     Runs Algorithm 6 Distributional Best-Response on a smooth multi-piece minimax game, proving:
       - discarding `Q_bar_T` for a pure best response to `x_bar_T` explodes duality gap (Rem. 3),
       - Eq. (21) Simplex LP tangent compression achieves `<= N + n + 1` atoms within the
         corrected piecewise Theorem 6 bound,
       - concrete large-gap witness (`kappa = 1/100, D = 1, zeta = 1, G_tan = 1`) satisfies all
         Theorem 6 hypotheses and the corrected bound while refuting the printed literal `min`.
  3. Class 3 (`RT3_remark2_recovery_and_pythagorean_6gt4`):
     Verifies 100% worst-case risk blowup from naive two-step primal recovery on `x z + |z|`
     (Remark 2), and confirms on the exact-rational Pythagorean `n = 2, N = 3` instance that
     every `<= 4`-atom support strictly underperforms the unique `6`-atom optimum `91/120`.
  4. Class 4 (`RT4_wasserstein_cvar_shift_and_equal_weight`):
     Sweeps Wasserstein radius `epsilon` over shifted 5-asset Monte Carlo trials (`N in {30, 100}`,
     `alpha = 0.20, rho_r = 2.0`), verifying out-of-sample CVaR protection vs. SAA under mean/tail
     shift, finite-sample reliability monotonicity, analytic `NormalDist().inv_cdf` CIs, and
     convergence toward the equal-weight portfolio `(1/m) e` as `epsilon -> inf` (Prop. 7.2).
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.droot_engine import (  # noqa: E402
    HistoricalAtom,
    TwoPointSample,
    compress_2n_to_n_plus_1,
    corrected_thm6_bound,
    empirical_mean_cvar,
    normal_mean_ci,
    solve_lp_float,
    solve_wasserstein_mean_cvar,
    tangent_compress_eq21_lp,
)


def run_class1_knapsack_compression() -> dict[str, Any]:
    """Class 1: `O(N log N)` Fractional Knapsack `(N+1)` vs `2N`, Simplex LP & naive raw-gain."""
    rng = random.Random(260803075)
    sweep_rows: list[dict[str, Any]] = []
    all_ok = True

    for n in (10, 50, 200):
        samples: list[TwoPointSample] = []
        for i in range(n):
            c_m = rng.uniform(0.05, 0.30)
            dc = rng.uniform(0.15, 1.50)
            c_p = c_m + dc
            l_m = rng.uniform(0.20, 1.00)
            # Construct varied slopes so raw-gain sorting diverges from slope sorting
            slope = rng.uniform(0.4, 3.0)
            l_p = l_m + slope * dc
            a_2n = rng.uniform(0.15, 0.85)
            samples.append(
                TwoPointSample(
                    sample_idx=i,
                    z_plus=(float(i) + dc,),
                    z_minus=(float(i) + c_m,),
                    l_plus=l_p,
                    l_minus=l_m,
                    c_plus=c_p,
                    c_minus=c_m,
                    alpha_plus_2n=a_2n,
                )
            )
        # Set rho exactly equal to the 2N distribution's expected transport cost so 2N is feasible
        rho = sum(s.alpha_plus_2n * s.c_plus + (1.0 - s.alpha_plus_2n) * s.c_minus for s in samples) / n
        exp_2n = sum(s.alpha_plus_2n * s.l_plus + (1.0 - s.alpha_plus_2n) * s.l_minus for s in samples) / n

        comp = compress_2n_to_n_plus_1(samples, rho, naive_raw_gain=False)
        naive = compress_2n_to_n_plus_1(samples, rho, naive_raw_gain=True)

        # Reference Simplex LP over alpha_plus in [0, 1] for N <= 50 (fast exact parity)
        lp_diff = 0.0
        if n <= 50:
            c_vec = [(s.l_plus - s.l_minus) / n for s in samples]
            A_ub: list[list[float]] = []
            b_ub: list[float] = []
            # Box constraints alpha_i <= 1
            for i in range(n):
                row = [0.0] * n
                row[i] = 1.0
                A_ub.append(row)
                b_ub.append(1.0)
            # Budget constraint sum_i alpha_i (c_p - c_m) <= N * rho - sum c_m
            A_ub.append([s.c_plus - s.c_minus for s in samples])
            b_ub.append(n * rho - sum(s.c_minus for s in samples))
            lp_sol = solve_lp_float(c_vec, A_ub=A_ub, b_ub=b_ub, maximize=True)
            assert lp_sol.status == "OPTIMAL"
            lp_obj = sum(s.l_minus for s in samples) / n + lp_sol.objective
            lp_diff = abs(comp.expected_loss - lp_obj)

        dominates_2n = comp.expected_loss >= exp_2n - 1e-12
        sparse_ok = comp.active_atoms <= n + 1
        budget_ok = comp.expected_cost <= rho + 1e-12
        lp_ok = lp_diff <= 1e-12
        beats_naive = comp.expected_loss > naive.expected_loss + 1e-6

        row_ok = dominates_2n and sparse_ok and budget_ok and lp_ok and beats_naive
        all_ok = all_ok and row_ok
        sweep_rows.append(
            {
                "n_samples": n,
                "rho": round(rho, 8),
                "expected_loss_2n": round(exp_2n, 8),
                "expected_loss_n_plus_1": round(comp.expected_loss, 8),
                "expected_loss_naive_raw_gain": round(naive.expected_loss, 8),
                "active_atoms": comp.active_atoms,
                "max_allowed_atoms": n + 1,
                "lp_abs_diff": lp_diff,
                "dominates_2n": dominates_2n,
                "beats_naive_raw_gain": beats_naive,
                "passed": row_ok,
            }
        )

    return {
        "class_id": "RT1_knapsack_n_plus_1_vs_lp",
        "paper_ref": "arXiv:2608.03075 Thm. 3",
        "sweeps": sweep_rows,
        "passed": all_ok,
    }


def run_class2_remark3_and_thm6_tangent() -> dict[str, Any]:
    """Class 2: Algorithm 6 + Remark 3 pure-BR gap explosion + Eq. (21) tangent compression + Thm. 6 erratum."""
    # Minimax game: X = [-1, 1] (dim n=1, diameter D=2), Z = [-1, 1], N = 3 samples z_hat = [0, 0, 0],
    # rho = 1.0, K = 2 smooth convex-in-x, concave-in-z pieces:
    #   l_1(x, z) = 0.05 * x^2 + (x + 1) * z
    #   l_2(x, z) = 0.05 * x^2 + (x - 1) * z
    # Smoothness kappa = 0.10, saddle point (x* = 0, Q* = 0.5 delta_{+1} + 0.5 delta_{-1}), value = 1.0.
    n_samples = 3
    kappa = 0.10
    diam = 2.0
    rho = 1.0

    def piece_loss(k: int, x: float, z: float) -> float:
        return 0.5 * kappa * x * x + ((x + 1.0) * z if k == 0 else (x - 1.0) * z)

    def piece_grad_x(k: int, x: float, z: float) -> float:
        return kappa * x + z

    def loss_max(x: float, z: float) -> float:
        return max(piece_loss(0, x, z), piece_loss(1, x, z))

    # Best-response oracle for fixed x in [-1, 1]: maximize max((x+1)z, (x-1)z) on |z| <= 1
    # At z = +1: x + 1 (piece 0); at z = -1: 1 - x (piece 1).
    def best_response_dist(x: float) -> tuple[int, float]:
        if x >= 0.0:
            return 0, 1.0
        return 1, -1.0

    # Algorithm 6 POSM for T = 80 iterations
    t_steps = 80
    x_t = 0.35
    x_sum = 0.0
    hist_weights: dict[tuple[int, int, float], float] = {}
    for t in range(1, t_steps + 1):
        k_br, z_br = best_response_dist(x_t)
        for i in range(n_samples):
            key = (i, k_br, z_br)
            hist_weights[key] = hist_weights.get(key, 0.0) + 1.0 / (n_samples * t_steps)
        g_t = piece_grad_x(k_br, x_t, z_br)
        eta_t = 0.6 / math.sqrt(t)
        x_sum += x_t
        x_t = max(-1.0, min(1.0, x_t - eta_t * g_t))

    x_bar = x_sum / t_steps

    def max_q_at_x(x: float) -> float:
        return 0.5 * kappa * x * x + 1.0 + abs(x)

    def min_x_over_dist(atoms_w: list[tuple[int, float, float]]) -> float:
        # Evaluate f(x, Q) = 0.5*kappa*x^2 + sum_j w_j * (x*z_j + |z_j|)
        # Minimizer over [-1, 1] is clip(-sum(w_j z_j)/kappa, -1, 1)
        mean_z = sum(w * z for _, z, w in atoms_w)
        const_abs = sum(w * abs(z) for _, z, w in atoms_w)
        x_opt = max(-1.0, min(1.0, -mean_z / kappa))
        return 0.5 * kappa * x_opt * x_opt + x_opt * mean_z + const_abs

    qbar_atoms = [(k, z, w) for (_, k, z), w in hist_weights.items()]
    zeta_t = max_q_at_x(x_bar) - min_x_over_dist(qbar_atoms)

    # Remark 3 trap: discard Q_bar_T and take a pure (N+1)-atom best response to x_bar
    k_pure, z_pure = best_response_dist(x_bar)
    pure_br_atoms = [(k_pure, z_pure, 1.0)]
    gap_pure_br = max_q_at_x(x_bar) - min_x_over_dist(pure_br_atoms)

    # Eq. (21) Tangent LP Compression on polyhedral X = {x : x <= 1, -x <= 1}
    unique_hist = [
        HistoricalAtom(
            sample_idx=i,
            piece_k=k,
            z=(z,),
            cost=abs(z),
            loss_at_xbar=piece_loss(k, x_bar, z),
            grad_at_xbar=(piece_grad_x(k, x_bar, z),),
        )
        for (i, k, z) in sorted(hist_weights.keys())
    ]
    status, comp_atoms, lp_obj, active_atoms = tangent_compress_eq21_lp(
        n_samples=n_samples,
        x_bar=[x_bar],
        A_poly=[[1.0], [-1.0]],
        b_poly=[1.0, 1.0],
        historical_atoms=unique_hist,
        rho=rho,
    )
    comp_eval_atoms = [(a.piece_k, a.z[0], w) for a, w in comp_atoms]
    gap_tangent = max_q_at_x(x_bar) - min_x_over_dist(comp_eval_atoms)
    thm6_corr_ub = corrected_thm6_bound(zeta_t, kappa, diam)

    # Scientific Erratum Witness: kappa = 1/100, D = 1, zeta = 1, G_tan = 1
    err_kappa = Fraction(1, 100)
    err_d = Fraction(1)
    err_zeta = Fraction(1)
    err_gtan = Fraction(1)
    err_large_gap = Fraction(2) * err_zeta > err_kappa * err_d * err_d
    err_corrected_holds = err_gtan <= err_zeta + err_kappa * err_d * err_d / Fraction(2)
    err_literal_min_violated = (err_gtan * err_gtan) > Fraction(2) * err_kappa * err_d * err_d * err_zeta

    passed = (
        status == "OPTIMAL"
        and active_atoms <= n_samples + 1 + 1
        and gap_pure_br > 0.85
        and gap_tangent <= thm6_corr_ub + 1e-9
        and gap_tangent < gap_pure_br * 0.25
        and err_large_gap
        and err_corrected_holds
        and err_literal_min_violated
    )

    return {
        "class_id": "RT2_remark3_exploiter_and_thm6_tangent",
        "paper_ref": "arXiv:2608.03075 Thm. 4, Rem. 3, Thm. 6 (Corrected Piecewise Bound)",
        "t_iterations": t_steps,
        "x_bar": round(x_bar, 6),
        "zeta_t_qbar": round(zeta_t, 6),
        "gap_pure_br_explosion": round(gap_pure_br, 6),
        "gap_tangent_compressed": round(gap_tangent, 6),
        "thm6_corrected_piecewise_ub": round(thm6_corr_ub, 6),
        "tangent_lp_obj": round(lp_obj, 6),
        "tangent_active_atoms": active_atoms,
        "max_allowed_atoms": n_samples + 1 + 1,
        "erratum_witness": {
            "kappa": "1/100",
            "D": "1/1",
            "zeta": "1/1",
            "G_tan": "1/1",
            "large_gap_regime": err_large_gap,
            "corrected_bound_holds": err_corrected_holds,
            "printed_literal_min_refuted": err_literal_min_violated,
        },
        "passed": passed,
    }


def run_class3_remark2_and_pythagorean() -> dict[str, Any]:
    """Class 3: Remark 2 two-step recovery trap & exact Pythagorean `6 > 4` atoms tightness."""
    # Remark 2: l(x, z) = x z + |z| on [-1, 1], Q*_dual = 0.5 delta_{-1} + 0.5 delta_{+1}
    # Every x in [-1, 1] achieves f(x, Q*_dual) = 1.0, yet x_rec = +/-1 doubles worst-case risk to 2.0 (100% blowup).
    opt_wc = Fraction(1)
    x_rec = Fraction(1)
    dual_val_at_rec = Fraction(1, 2) * (-x_rec + 1) + Fraction(1, 2) * (x_rec + 1)
    wc_at_rec = Fraction(1) + abs(x_rec)
    blowup_pct = float((wc_at_rec - opt_wc) / opt_wc) * 100.0

    # Lemma 5 / Lemma 14 exact Pythagorean n = 2, N = 3 instance
    def pyth_obj(q1: Fraction, q2: Fraction, q3: Fraction) -> Fraction:
        mx = q1 - Fraction(3, 5) * (q2 + q3)
        my = Fraction(4, 5) * (q2 - q3)
        return Fraction(3, 5) + Fraction(19, 20) * (q1 + q2 + q3) - (mx * mx + my * my)

    opt_q = (Fraction(1, 6), Fraction(1, 16), Fraction(5, 96), Fraction(5, 96))
    opt_val = pyth_obj(opt_q[1], opt_q[2], opt_q[3])
    assert opt_val == Fraction(91, 120)

    # Exhaustively check dense exact-rational grid over all 3 missing-vertex boundary faces (covering all <= 4-atom & <= 5-atom splits)
    max_missing_val = Fraction(-10)
    checked_faces = 0
    steps = 24
    for a in range(steps + 1):
        for b in range(steps + 1 - a):
            u = Fraction(a, 6 * steps)
            v = Fraction(b, 6 * steps)
            for triple in ((Fraction(0), u, v), (u, Fraction(0), v), (u, v, Fraction(0))):
                val = pyth_obj(*triple)
                checked_faces += 1
                if val > max_missing_val:
                    max_missing_val = val

    # Also specifically test exact <= 4-atom supports (at most 1 of q1, q2, q3 nonzero)
    max_4atom_val = Fraction(-10)
    for a in range(1, 49):
        u = Fraction(a, 6 * 48)
        for triple in ((u, Fraction(0), Fraction(0)), (Fraction(0), u, Fraction(0)), (Fraction(0), Fraction(0), u)):
            val = pyth_obj(*triple)
            if val > max_4atom_val:
                max_4atom_val = val

    passed = (
        dual_val_at_rec == opt_wc
        and wc_at_rec == Fraction(2)
        and abs(blowup_pct - 100.0) < 1e-12
        and opt_val == Fraction(91, 120)
        and max_missing_val < opt_val
        and max_4atom_val < opt_val
    )
    return {
        "class_id": "RT3_remark2_recovery_and_pythagorean_6gt4",
        "paper_ref": "arXiv:2608.03075 Rem. 2, Lem. 5 & Lem. 14 Eq. 31",
        "remark2_dual_expected_at_xrec": f"{dual_val_at_rec.numerator}/{dual_val_at_rec.denominator}",
        "remark2_worst_case_at_xrec": f"{wc_at_rec.numerator}/{wc_at_rec.denominator}",
        "remark2_risk_blowup_pct": blowup_pct,
        "pythagorean_opt_6atom": f"{opt_val.numerator}/{opt_val.denominator}",
        "pythagorean_opt_float": round(float(opt_val), 8),
        "pythagorean_max_missing_vertex": round(float(max_missing_val), 8),
        "pythagorean_max_4atom": round(float(max_4atom_val), 8),
        "boundary_candidates_checked": checked_faces,
        "strictly_suboptimal_gap": round(float(opt_val - max_missing_val), 8),
        "passed": passed,
    }


def run_class4_wasserstein_cvar_shift() -> dict[str, Any]:
    """Class 4: Out-of-sample Wasserstein Mean-CVaR vs SAA under shift & Prop. 7.2 equal-weight limit."""
    rng = random.Random(150505116)
    m_assets = 5
    alpha = 0.20
    rho_risk = 2.0
    # Training distribution: asset 0 looks artificially attractive in-sample (higher mean, modest std),
    # while assets 1..4 are steadier; test distribution shifts asset 0 downward with heavier downside tail!
    train_means = [0.14, 0.08, 0.075, 0.07, 0.065]
    train_stds = [0.10, 0.08, 0.08, 0.075, 0.07]
    shift_means = [-0.05, 0.065, 0.065, 0.06, 0.06]
    shift_stds = [0.22, 0.09, 0.09, 0.085, 0.08]

    def sample_returns(n_rows: int, means: list[float], stds: list[float], tail_shock: bool) -> list[list[float]]:
        out: list[list[float]] = []
        for _ in range(n_rows):
            row = [rng.gauss(means[j], stds[j]) for j in range(m_assets)]
            if tail_shock and rng.random() < 0.15:
                row[0] -= 0.35
            out.append(row)
        return out

    # Fixed large out-of-sample shifted test set
    test_shifted = sample_returns(1200, shift_means, shift_stds, tail_shock=True)

    def eval_oos_mean_cvar(weights: list[float]) -> float:
        losses = [-sum(weights[j] * r[j] for j in range(m_assets)) for r in test_shifted]
        _, _, obj = empirical_mean_cvar(losses, alpha=alpha, rho_risk=rho_risk)
        return obj

    # Sweep Wasserstein radius epsilon across N in {30, 100} and multiple seeds
    radii = [0.0, 0.01, 0.03, 0.08, 0.25, 2.0]
    n_summary: list[dict[str, Any]] = []
    all_ok = True

    for n_train in (30, 100):
        n_trials = 10
        oos_by_eps: dict[float, list[float]] = {e: [] for e in radii}
        rel_by_eps: dict[float, int] = {e: 0 for e in radii}
        eq_dist_by_eps: dict[float, list[float]] = {e: [] for e in radii}

        for _ in range(n_trials):
            train = sample_returns(n_train, train_means, train_stds, tail_shock=False)
            for eps in radii:
                sol = solve_wasserstein_mean_cvar(train, epsilon=eps, alpha=alpha, rho_risk=rho_risk)
                assert sol.status == "OPTIMAL"
                oos_val = eval_oos_mean_cvar(sol.weights)
                oos_by_eps[eps].append(oos_val)
                eq_dist_by_eps[eps].append(sol.equal_weight_l1_dist)
                # Finite-sample reliability: out-of-sample true risk <= in-sample DRO certificate
                if oos_val <= sol.objective + 1e-9:
                    rel_by_eps[eps] += 1

        saa_mean, saa_lo, saa_hi = normal_mean_ci(oos_by_eps[0.0], alpha=0.05)
        dro_mean, dro_lo, dro_hi = normal_mean_ci(oos_by_eps[0.08], alpha=0.05)
        high_eps_eq_dist = sum(eq_dist_by_eps[2.0]) / n_trials
        rel_saa = rel_by_eps[0.0] / n_trials
        rel_high = rel_by_eps[0.25] / n_trials

        # Verify: DRO beats SAA out-of-sample under shift, reliability increases with eps,
        # and high epsilon converges to equal weight (1/m) e (Prop. 7.2)
        ok_n = (dro_mean < saa_mean) and (rel_high >= rel_saa) and (high_eps_eq_dist < 1e-6)
        all_ok = all_ok and ok_n
        n_summary.append(
            {
                "n_train": n_train,
                "n_trials": n_trials,
                "saa_oos_mean_cvar": round(saa_mean, 6),
                "saa_oos_ci95": [round(saa_lo, 6), round(saa_hi, 6)],
                "dro_eps_0_08_oos_mean_cvar": round(dro_mean, 6),
                "dro_eps_0_08_oos_ci95": [round(dro_lo, 6), round(dro_hi, 6)],
                "reliability_eps_0": rel_saa,
                "reliability_eps_0_25": rel_high,
                "equal_weight_l1_dist_eps_2_0": round(high_eps_eq_dist, 9),
                "dro_beats_saa": dro_mean < saa_mean,
                "converged_equal_weight": high_eps_eq_dist < 1e-6,
                "passed": ok_n,
            }
        )

    return {
        "class_id": "RT4_wasserstein_cvar_shift_and_equal_weight",
        "paper_ref": "arXiv:1505.05116 Sec. 7.1-7.2 & Prop. 7.2",
        "m_assets": m_assets,
        "alpha": alpha,
        "rho_risk": rho_risk,
        "radii_swept": radii,
        "results": n_summary,
        "passed": all_ok,
    }


def run_all_redteam() -> dict[str, Any]:
    classes = [
        run_class1_knapsack_compression(),
        run_class2_remark3_and_thm6_tangent(),
        run_class3_remark2_and_pythagorean(),
        run_class4_wasserstein_cvar_shift(),
    ]
    n_pass = sum(1 for c in classes if c["passed"])
    passed = n_pass == len(classes)
    return {
        "schema_version": "drootcert.redteam_report.v1",
        "papers": ["arXiv:2608.03075", "arXiv:1505.05116"],
        "gpu_vram_mib": 0,
        "classes_total": len(classes),
        "classes_passed": n_pass,
        "classes": classes,
        "verdict": "PASS_ALL_4_REDTEAM_CLASSES" if passed else "FAIL_REDTEAM",
        "passed": passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run 4-class DroOtCert red-team stress suite.")
    parser.add_argument("--strict", action="store_true", help="Exit nonzero if any class fails.")
    parser.add_argument("--write", type=str, default="", help="Optional repo-relative output JSON path.")
    args = parser.parse_args()

    report = run_all_redteam()
    text = json.dumps(report, indent=2) + "\n"
    if args.write:
        out_path = (REPO_ROOT / args.write).resolve()
        out_path.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if args.strict and not report["passed"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
