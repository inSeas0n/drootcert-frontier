#!/usr/bin/env python3
"""Zero-dependency pure-Python OT-DRO & Wasserstein Mean-CVaR reference engine for DroOtCert.

Anchors:
  - Primary: Chen, Fattahi & Shafiee, "Oracle-Based Distributionally Robust Optimization
    under Optimal Transport Ambiguity Sets" (arXiv:2608.03075, 2026).
  - Companion: Mohajerin Esfahani & Kuhn, "Data-driven Distributionally Robust Optimization
    Using the Wasserstein Metric: Performance Guarantees and Tractable Reformulations"
    (arXiv:1505.05116, 2015 / Mathematical Programming 2018).

Strictly Python standard library only (`0` external dependencies, `0 B` GPU).
Implements:
  1. Fail-closed finiteness guards, `inf * 0`-safe `_quantile`, analytic `NormalDist().inv_cdf`,
     and exact `Fraction` `"p/q"` wire codecs with safe `2^53 - 1` JSON numeric guards.
  2. Exact-rational evaluators mirroring all 8 Lean golden-vector families (`OT-1..OT-10`).
  3. Two-Phase Simplex LP solver (exact `Fraction` Bland's rule + scale-relative `float64`
     pivot guard) powering Theorem 6 Eq. (21) tangent compression and Eq. (50) Mean-CVaR LP.
  4. Algorithms 1–5 (`PairEval`, `InnerSolver`, `LocalEval`, `BudgetEval`, `MasterEval`) with
     nested golden-section search, outer Lagrangian bisection, and Everett epsilon certification.
  5. Theorem 3 `O(N log N)` Fractional Knapsack `(N + 1)`-atom worst-case compressor.
  6. Algorithm 6 Distributional Best-Response (POSM + time-averaged `(x_bar_T, Q_bar_T)`) and
     Theorem 6 Eq. (21) direct tangent-based `(N + n + 1)`-atom LP compressor.
  7. Classical `l_1`-Wasserstein Mean-CVaR portfolio optimizer (`1505.05116` §7.1 Eq. 50 & Prop. 7.2).
"""

from __future__ import annotations

import math
import statistics
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Sequence

MAX_SAFE_JSON_INT = (1 << 53) - 1
PHI_GOLDEN = (math.sqrt(5.0) - 1.0) / 2.0


# ============================================================================
# 1. Fail-Closed Numerical Hygiene, Exact `"p/q"` Codecs & Safe Quantiles
# ============================================================================

def require_finite(value: float, name: str = "value") -> float:
    """Fail-closed gate rejecting `bool`, `NaN`, and `+/-inf`."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(f"{name} must be a finite real number, got {type(value).__name__}")
    fval = float(value)
    if not math.isfinite(fval):
        raise ValueError(f"{name} must be finite, got {value!r}")
    return fval


def parse_rat(token: str | int | Fraction) -> Fraction:
    """Parse canonical `"p/q"` exact-rational string into `fractions.Fraction`."""
    if isinstance(token, Fraction):
        return token
    if isinstance(token, bool):
        raise ValueError("Boolean is not a valid rational token")
    if isinstance(token, int):
        return Fraction(token, 1)
    if not isinstance(token, str):
        raise ValueError(f"Expected rational string 'p/q', got {type(token).__name__}")
    s = token.strip()
    if "/" not in s:
        return Fraction(int(s), 1)
    parts = s.split("/")
    if len(parts) != 2:
        raise ValueError(f"Invalid rational token: {token!r}")
    num = int(parts[0])
    den = int(parts[1])
    if den <= 0:
        raise ValueError(f"Denominator must be strictly positive, got {den}")
    return Fraction(num, den)


def format_rat(val: Fraction) -> str:
    """Serialize reduced `Fraction` as canonical `"p/q"` string."""
    return f"{val.numerator}/{val.denominator}"


def check_safe_json_int(n: int) -> bool:
    """Verify exact integer lies within IEEE-754 float64 exact integer range `|n| <= 2^53 - 1`."""
    return not isinstance(n, bool) and abs(n) <= MAX_SAFE_JSON_INT


def _quantile(values: Sequence[float], q: float) -> float:
    """`inf * 0.0`-safe linear-interpolated empirical quantile.

    Never computes `0.0 * inf` (which yields `NaN` in IEEE-754) at exact endpoints or
    integer indices (`lo == hi`, `frac == 0.0`, `frac == 1.0`). Rejects empty inputs,
    `NaN` entries, and out-of-range `q`.
    """
    if isinstance(q, bool) or not isinstance(q, (int, float)) or not math.isfinite(float(q)):
        raise ValueError(f"q must be finite in [0, 1], got {q!r}")
    qf = float(q)
    if qf < 0.0 or qf > 1.0:
        raise ValueError(f"q must be in [0, 1], got {qf}")
    if not values:
        raise ValueError("Cannot compute quantile of an empty sequence")
    clean: list[float] = []
    for v in values:
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            raise ValueError(f"Non-numeric entry in _quantile: {v!r}")
        fv = float(v)
        if math.isnan(fv):
            raise ValueError("NaN entry forbidden in _quantile")
        clean.append(fv)
    s = sorted(clean)
    n = len(s)
    if n == 1:
        return s[0]
    pos = qf * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    frac = pos - lo
    if lo == hi or frac == 0.0:
        return s[lo]
    if frac == 1.0:
        return s[hi]
    # Both endpoints strictly weighted; if opposite infinities appear, fail closed
    if math.isinf(s[lo]) and math.isinf(s[hi]) and s[lo] != s[hi]:
        raise ValueError("Cannot linearly interpolate between -inf and +inf")
    if math.isinf(s[lo]):
        return s[lo]
    if math.isinf(s[hi]):
        return s[hi]
    return s[lo] * (1.0 - frac) + s[hi] * frac


def normal_two_sided_z(alpha: float) -> float:
    """Exact analytic standard-normal two-sided quantile via `statistics.NormalDist().inv_cdf`."""
    af = require_finite(alpha, "alpha")
    if af <= 0.0 or af >= 1.0:
        raise ValueError(f"alpha must lie in (0, 1), got {af}")
    return statistics.NormalDist(0.0, 1.0).inv_cdf(1.0 - af / 2.0)


def normal_mean_ci(values: Sequence[float], alpha: float = 0.05) -> tuple[float, float, float]:
    """Return `(mean, ci_lo, ci_hi)` using exact `NormalDist().inv_cdf(1 - alpha / 2)`."""
    if not values:
        raise ValueError("Cannot compute confidence interval of empty sequence")
    xs = [require_finite(v, "sample") for v in values]
    n = len(xs)
    mu = sum(xs) / n
    if n == 1:
        return (mu, mu, mu)
    var = sum((x - mu) ** 2 for x in xs) / (n - 1)
    se = math.sqrt(var / n)
    z = normal_two_sided_z(alpha)
    return (mu, mu - z * se, mu + z * se)


def exact_pearson_r(xs: Sequence[Fraction], ys: Sequence[Fraction]) -> float:
    """Compute Pearson correlation with exact-pair `Fraction` short-circuit (`r == 1.0`)."""
    if len(xs) != len(ys) or not xs:
        raise ValueError("exact_pearson_r requires equal non-empty sequences")
    if all(x == y for x, y in zip(xs, ys)):
        return 1.0
    n = len(xs)
    fx = [float(x) for x in xs]
    fy = [float(y) for y in ys]
    mx = sum(fx) / n
    my = sum(fy) / n
    num = sum((a - mx) * (b - my) for a, b in zip(fx, fy))
    dx = math.sqrt(sum((a - mx) ** 2 for a in fx))
    dy = math.sqrt(sum((b - my) ** 2 for b in fy))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return max(-1.0, min(1.0, num / (dx * dy)))


# ============================================================================
# 2. Exact-Rational Evaluators Mirroring Lean Pillars (`OT-1..OT-10`)
# ============================================================================

def eval_f1_kantorovich_everett(params: dict[str, Any]) -> dict[str, Any]:
    """`OT-1`: Kantorovich weak duality & Everett epsilon-optimality."""
    p_loss = parse_rat(params["primal_loss"])
    lam = parse_rat(params["lam"])
    rho = parse_rat(params["rho"])
    n_samples = int(params["n_samples"])
    sum_s = parse_rat(params["sum_s"])
    v_bar = parse_rat(params["v_bar"])
    v_opt = parse_rat(params["v_opt"])
    eps = parse_rat(params["eps"])
    dual_ub = lam * (Fraction(n_samples) * rho) + sum_s
    everett_rhs = v_opt - eps
    duality_ok = (lam >= 0) and (p_loss <= dual_ub)
    everett_ok = everett_rhs <= v_bar
    return {
        "expected_ok": duality_ok and everett_ok,
        "dual_ub": format_rat(dual_ub),
        "everett_rhs": format_rat(everett_rhs),
        "duality_ok": duality_ok,
        "everett_ok": everett_ok,
    }


def eval_f2_mean_cvar_holder(params: dict[str, Any]) -> dict[str, Any]:
    """`OT-2`: Cleared-denominator Mean-CVaR Eq. (50) & Holder `l_inf / l_1` simplex floor."""
    alpha = parse_rat(params["alpha"])
    rho_r = parse_rat(params["rho_r"])
    ret = parse_rat(params["ret"])
    tau = parse_rat(params["tau"])
    a1 = parse_rat(params["a1"])
    a2 = parse_rat(params["a2"])
    b1 = parse_rat(params["b1"])
    b2 = parse_rat(params["b2"])
    x = [parse_rat(v) for v in params["x"]]
    x_inf = parse_rat(params["x_inf"])
    dz = [parse_rat(v) for v in params["dz"]]

    p1 = a1 * ret + b1 * tau
    p2 = a2 * ret + b2 * tau
    lhs_scaled = alpha * max(p1, p2)
    loss = -ret
    ru_scaled = alpha * loss + rho_r * (alpha * tau + max(loss - tau, Fraction(0)))
    eq50_ok = lhs_scaled == ru_scaled

    dot_val = sum((xi * dzi for xi, dzi in zip(x, dz)), Fraction(0))
    d_l1 = sum((abs(dzi) for dzi in dz), Fraction(0))
    holder_ub = x_inf * d_l1
    x_inf_ok = all(xi <= x_inf for xi in x)
    floor_ok = Fraction(1) <= Fraction(len(x)) * x_inf
    holder_ok = x_inf_ok and floor_ok and (dot_val <= holder_ub)
    return {
        "expected_ok": eq50_ok and holder_ok,
        "lhs_scaled": format_rat(lhs_scaled),
        "ru_scaled": format_rat(ru_scaled),
        "dot_val": format_rat(dot_val),
        "holder_ub": format_rat(holder_ub),
        "eq50_ok": eq50_ok,
        "holder_ok": holder_ok,
    }


def eval_f3_knapsack_elimination(params: dict[str, Any]) -> dict[str, Any]:
    """`OT-3`: Exact `2N`-to-Fractional-Knapsack elimination."""
    a_plus = parse_rat(params["a_plus"])
    a_minus = parse_rat(params["a_minus"])
    l_plus = parse_rat(params["l_plus"])
    l_minus = parse_rat(params["l_minus"])
    c_plus = parse_rat(params["c_plus"])
    c_minus = parse_rat(params["c_minus"])
    rho = parse_rat(params["rho"])

    orig_obj = a_plus * l_plus + a_minus * l_minus
    knap_obj = l_minus + a_plus * (l_plus - l_minus)
    knap_cost = a_plus * (c_plus - c_minus)
    rho_tilde = rho - c_minus
    elim_ok = (a_plus + a_minus == Fraction(1)) and (orig_obj == knap_obj) and (knap_cost <= rho_tilde)
    return {
        "expected_ok": elim_ok,
        "orig_obj": format_rat(orig_obj),
        "knap_obj": format_rat(knap_obj),
        "knap_cost": format_rat(knap_cost),
        "rho_tilde": format_rat(rho_tilde),
        "elim_ok": elim_ok,
    }


def greedy_pack_exact_in_order(
    dl: Sequence[Fraction],
    dc: Sequence[Fraction],
    rem: Fraction,
) -> list[Fraction]:
    """Exact rational greedy pack in the given item order (mirrors Lean `greedyPack`)."""
    if len(dl) != len(dc):
        raise ValueError("dl and dc must have equal length")
    weights: list[Fraction] = []
    cur_rem = rem
    for dci in dc:
        if dci <= 0:
            raise ValueError(f"dc must be strictly positive, got {dci}")
        if cur_rem <= 0:
            weights.append(Fraction(0))
            cur_rem = Fraction(0)
        elif dci <= cur_rem:
            weights.append(Fraction(1))
            cur_rem = cur_rem - dci
        else:
            weights.append(cur_rem / dci)
            cur_rem = Fraction(0)
    return weights


def active_atom_count_exact(weights: Sequence[Fraction]) -> int:
    """Count active atoms (`2` for strictly fractional `0 < g < 1`, `1` otherwise)."""
    return sum(2 if (0 < g < 1) else 1 for g in weights)


def eval_f4_greedy_compression(params: dict[str, Any]) -> dict[str, Any]:
    """`OT-4`: Constructive greedy Fractional Knapsack evaluation."""
    dl = [parse_rat(v) for v in params["dl"]]
    dc = [parse_rat(v) for v in params["dc"]]
    rem = parse_rat(params["rem"])
    comp_xs = [parse_rat(v) for v in params["comp_xs"]]

    g_weights = greedy_pack_exact_in_order(dl, dc, rem)
    g_val = sum((w * li for w, li in zip(g_weights, dl)), Fraction(0))
    c_val = sum((w * li for w, li in zip(comp_xs, dl)), Fraction(0))
    g_cost = sum((w * c for w, c in zip(g_weights, dc)), Fraction(0))
    atoms = active_atom_count_exact(g_weights)
    dom_ok = (c_val <= g_val) and (g_cost <= rem) and (atoms <= len(dl) + 1)
    return {
        "expected_ok": dom_ok,
        "greedy_weights": [format_rat(w) for w in g_weights],
        "greedy_val": format_rat(g_val),
        "comp_val": format_rat(c_val),
        "greedy_cost": format_rat(g_cost),
        "active_atoms": atoms,
        "dominates_and_sparse": dom_ok,
    }


def eval_f5_best_response_gap(params: dict[str, Any]) -> dict[str, Any]:
    """`OT-5`: Theorem 4 Distributional Best-Response duality gap & `zeta`-saddle check."""
    t_steps = int(params["T"])
    if t_steps <= 0:
        raise ValueError("T must be strictly positive")
    f_qstar = parse_rat(params["f_xbar_Qstar"])
    f_xstar = parse_rat(params["f_xstar_Qbar"])
    f_bar = parse_rat(params["f_xbar_Qbar"])
    regret = parse_rat(params["R_T"])
    delta = parse_rat(params["delta"])
    zeta = parse_rat(params["zeta"])
    gap = f_qstar - f_xstar
    bound = regret / Fraction(t_steps) + delta
    gap_ok = Fraction(t_steps) * gap <= regret + Fraction(t_steps) * delta
    saddle_ok = (f_qstar - zeta <= f_bar) and (f_bar <= f_xstar + zeta)
    return {
        "expected_ok": gap_ok and saddle_ok,
        "gap": format_rat(gap),
        "thm4_bound": format_rat(bound),
        "gap_ok": gap_ok,
        "saddle_ok": saddle_ok,
    }


def eval_f6_remark3_exploiter(params: dict[str, Any]) -> dict[str, Any]:
    """`OT-6`: Remark 3 exploitable best-response trap `Q_p = p delta_{+1} + (1-p) delta_{-1}`."""
    p = parse_rat(params["p"])
    tol = parse_rat(params["gap_tol"])
    bias = Fraction(2) * p - Fraction(1)
    x_exp = Fraction(-1) if Fraction(1) <= Fraction(2) * p else Fraction(1)
    f_exp = x_exp * bias + Fraction(1)
    gap = Fraction(1) - f_exp
    within_tol = gap <= tol
    return {
        "expected_ok": within_tol,
        "exploiter_x": format_rat(x_exp),
        "f_exp": format_rat(f_exp),
        "gap": format_rat(gap),
        "within_tol": within_tol,
    }


def eval_f7_pythagorean_tightness(params: dict[str, Any]) -> dict[str, Any]:
    """`OT-8`: Exact-rational Pythagorean `n = 2, N = 3` (`6 > 4` atoms) dual support tightness."""
    q0 = parse_rat(params["q0"])
    q1 = parse_rat(params["q1"])
    q2 = parse_rat(params["q2"])
    q3 = parse_rat(params["q3"])
    obj_floor = parse_rat(params["obj_floor"])

    mean_x = q1 - Fraction(3, 5) * (q2 + q3)
    mean_y = Fraction(4, 5) * (q2 - q3)
    obj = Fraction(3, 5) + Fraction(19, 20) * (q1 + q2 + q3) - (mean_x * mean_x + mean_y * mean_y)
    gap_to_opt = Fraction(91, 120) - obj
    atoms = sum(1 for w in (q0, q1, q2, q3) if w > 0) + 2
    meets_floor = obj_floor <= obj
    return {
        "expected_ok": meets_floor,
        "mean_x": format_rat(mean_x),
        "mean_y": format_rat(mean_y),
        "obj": format_rat(obj),
        "gap_to_opt": format_rat(gap_to_opt),
        "active_atoms": atoms,
        "meets_floor": meets_floor,
    }


def eval_f8_tangent_gate(params: dict[str, Any]) -> dict[str, Any]:
    """`OT-9` & `OT-10`: Corrected piecewise Theorem 6 bound + fail-closed DRO diagnostic gate."""
    n_samples = int(params["n_samples"])
    dim_x = int(params["dim_x"])
    active_atoms = int(params["active_atoms"])
    rho = parse_rat(params["rho"])
    gap = parse_rat(params["gap"])
    gap_tol = parse_rat(params["gap_tol"])
    slack = parse_rat(params["transport_slack"])
    kappa = parse_rat(params["kappa"])
    diam = parse_rat(params["D"])
    zeta = parse_rat(params["zeta"])

    k_d2 = kappa * diam * diam
    add_ub = zeta + k_d2 / Fraction(2)
    quad_rhs = Fraction(2) * k_d2 * zeta
    small_regime = Fraction(2) * zeta <= k_d2
    lit_min_ok = (gap * gap) <= quad_rhs
    gate_ok = (
        n_samples >= 5
        and dim_x >= 1
        and rho >= 0
        and gap >= 0
        and gap_tol >= 0
        and gap <= gap_tol
        and active_atoms <= n_samples + dim_x + 1
        and slack <= 0
    )
    return {
        "expected_ok": gate_ok,
        "additive_ub": format_rat(add_ub),
        "k_d2": format_rat(k_d2),
        "quad_rhs": format_rat(quad_rhs),
        "small_gap_regime": small_regime,
        "literal_min_sq_holds": lit_min_ok,
        "gate_ok": gate_ok,
    }


def check_dro_gate_float(
    *,
    n_samples: int,
    dim_x: int,
    active_atoms: int,
    rho: float,
    gap: float,
    gap_tol: float,
    transport_slack: float,
) -> bool:
    """Fail-closed float64 DRO diagnostic gate rejecting NaN/inf/bool inputs."""
    if any(isinstance(x, bool) for x in (n_samples, dim_x, active_atoms, rho, gap, gap_tol, transport_slack)):
        return False
    for v in (rho, gap, gap_tol, transport_slack):
        if not isinstance(v, (int, float)) or not math.isfinite(float(v)):
            return False
    return (
        n_samples >= 5
        and dim_x >= 1
        and rho >= 0.0
        and gap >= 0.0
        and gap_tol >= 0.0
        and gap <= gap_tol
        and active_atoms <= n_samples + dim_x + 1
        and transport_slack <= 0.0
    )


def corrected_thm6_bound(zeta: float, kappa: float, diameter: float) -> float:
    """Corrected piecewise Theorem 6 bound (`arXiv:2608.03075` Thm. 6 & Rem. 5):
      - `D * sqrt(2 * kappa * zeta)` if `2 * zeta <= kappa * D^2`
      - `zeta + kappa * D^2 / 2`     if `2 * zeta > kappa * D^2`
    """
    z = require_finite(zeta, "zeta")
    k = require_finite(kappa, "kappa")
    d = require_finite(diameter, "diameter")
    if z < 0.0 or k < 0.0 or d < 0.0:
        raise ValueError("zeta, kappa, and diameter must be nonnegative")
    kd2 = k * d * d
    if 2.0 * z <= kd2:
        return d * math.sqrt(2.0 * k * z)
    return z + 0.5 * kd2


# ============================================================================
# 3. Pure-Python Two-Phase Simplex LP Solver (Exact Fraction & Scale-Relative Float64)
# ============================================================================

@dataclass(frozen=True)
class LPSolution:
    status: str  # "OPTIMAL" | "INFEASIBLE" | "UNBOUNDED" | "NUMERICAL_FAIL"
    x: list[float]
    objective: float
    basic_indices: list[int]
    active_nonzero: int


def _pivot_tableau_float(tab: list[list[float]], row: int, col: int) -> None:
    piv = tab[row][col]
    inv = 1.0 / piv
    r_p = tab[row]
    width = len(r_p)
    nz_cols: list[int] = []
    for j in range(width):
        v = r_p[j]
        if v != 0.0:
            v *= inv
            r_p[j] = v
            nz_cols.append(j)
    r_p[col] = 1.0
    for i, r_i in enumerate(tab):
        if i == row:
            continue
        factor = r_i[col]
        if factor != 0.0:
            for j in nz_cols:
                r_i[j] -= factor * r_p[j]
            r_i[col] = 0.0


def solve_lp_float(
    c: Sequence[float],
    A_ub: Sequence[Sequence[float]] = (),
    b_ub: Sequence[float] = (),
    A_eq: Sequence[Sequence[float]] = (),
    b_eq: Sequence[float] = (),
    maximize: bool = True,
    max_iter: int = 20000,
) -> LPSolution:
    """Two-Phase Bland's-rule Simplex LP solver over `x >= 0` with scale-relative pivot guards.

    Solves:
      max (or min) c^T x  subject to  A_ub x <= b_ub,  A_eq x == b_eq,  x >= 0.
    Row-normalizes each constraint and the objective to O(1) with fail-closed `MAX_ITER`
    detection so arbitrarily scaled problems (`1e-12` to `1e+12`) stay numerically invariant.
    """
    if max_iter < 1:
        raise ValueError(f"max_iter must be >= 1, got {max_iter}")
    n_vars = len(c)
    if n_vars == 0:
        raise ValueError("LP must have at least 1 variable")
    c_vec = [require_finite(v, "c") for v in c]
    if not maximize:
        c_vec = [-v for v in c_vec]

    # Collect rows as standard equalities A x = b with b >= 0, introducing slacks/surpluses/artificials
    rows: list[tuple[list[float], float, str]] = []
    c_scale = max((abs(v) for v in c_vec), default=0.0)
    c_norm = c_scale if c_scale > 0.0 else 1.0
    c_scaled = [v / c_norm for v in c_vec]

    def _add_row(raw_a: Sequence[float], raw_b: float, kind: str, label_a: str, label_b: str) -> bool:
        ra = [require_finite(v, label_a) for v in raw_a]
        rb = require_finite(raw_b, label_b)
        if len(ra) != n_vars:
            raise ValueError(f"Row length mismatch in {label_a}")
        row_norm = max(max((abs(v) for v in ra), default=0.0), abs(rb))
        if row_norm == 0.0:
            return True  # 0 <= 0 or 0 = 0 is trivially satisfied
        ra_n = [v / row_norm for v in ra]
        rb_n = rb / row_norm
        if kind == "<=":
            if rb_n >= 0.0:
                rows.append((ra_n, rb_n, "<="))
            else:
                rows.append(([-v for v in ra_n], -rb_n, ">="))
        else:
            if rb_n >= 0.0:
                rows.append((ra_n, rb_n, "="))
            else:
                rows.append(([-v for v in ra_n], -rb_n, "="))
        return True

    for row_a, rhs in zip(A_ub, b_ub):
        _add_row(row_a, rhs, "<=", "A_ub", "b_ub")

    for row_a, rhs in zip(A_eq, b_eq):
        _add_row(row_a, rhs, "=", "A_eq", "b_eq")

    m = len(rows)
    if m == 0:
        # Unconstrained maximization over x >= 0
        if any(v > 0.0 for v in c_vec):
            return LPSolution("UNBOUNDED", [], math.inf, [], 0)
        return LPSolution("OPTIMAL", [0.0] * n_vars, 0.0, [], 0)

    # All constraint rows and objective are now O(1)-normalized; separate feasibility scale from RHS
    max_rhs_norm = max((abs(rb) for _, rb, _ in rows), default=1.0)
    rhs_scale = max_rhs_norm if max_rhs_norm > 0.0 else 1.0
    tol = 1e-11
    piv_tol = 1e-12
    zero_tol = 1e-10 * rhs_scale

    n_slack = sum(1 for _, _, kind in rows if kind in ("<=", ">="))
    n_art = sum(1 for _, _, kind in rows if kind in (">=", "="))
    total_cols = n_vars + n_slack + n_art

    # Build Phase-1 tableau: m constraint rows + 1 objective row (minimize sum of artificials)
    tab: list[list[float]] = [[0.0] * (total_cols + 1) for _ in range(m + 1)]
    basis: list[int] = [-1] * m
    art_cols: set[int] = set()
    slack_idx = n_vars
    art_idx = n_vars + n_slack

    for i, (ra, rb, kind) in enumerate(rows):
        for j in range(n_vars):
            tab[i][j] = ra[j]
        tab[i][total_cols] = rb
        if kind == "<=":
            tab[i][slack_idx] = 1.0
            basis[i] = slack_idx
            slack_idx += 1
        elif kind == ">=":
            tab[i][slack_idx] = -1.0
            slack_idx += 1
            tab[i][art_idx] = 1.0
            basis[i] = art_idx
            art_cols.add(art_idx)
            art_idx += 1
        else:
            tab[i][art_idx] = 1.0
            basis[i] = art_idx
            art_cols.add(art_idx)
            art_idx += 1

    # Phase 1: maximize -sum(artificial) <=> minimize sum(artificial)
    if art_cols:
        for ac in art_cols:
            tab[m][ac] = 1.0  # reduced cost row stores -c_B^T B^-1 A + c_j; we minimize so enter < -tol
        for i in range(m):
            if basis[i] in art_cols:
                for j in range(total_cols + 1):
                    tab[m][j] -= tab[i][j]

        p1_converged = False
        for _ in range(max_iter):
            # Bland's rule: smallest index column with reduced cost < -tol
            enter = -1
            for j in range(total_cols):
                if tab[m][j] < -tol:
                    enter = j
                    break
            if enter == -1:
                p1_converged = True
                break
            leave = -1
            best_ratio = math.inf
            for i in range(m):
                a_ie = tab[i][enter]
                if a_ie > piv_tol:
                    ratio = max(0.0, tab[i][total_cols]) / a_ie
                    if leave == -1:
                        best_ratio = ratio
                        leave = i
                    else:
                        rtol = 1e-13 * max(1.0, abs(best_ratio))
                        if ratio < best_ratio - rtol:
                            best_ratio = ratio
                            leave = i
                        elif abs(ratio - best_ratio) <= rtol and basis[i] < basis[leave]:
                            leave = i
            if leave == -1:
                return LPSolution("NUMERICAL_FAIL", [], math.nan, [], 0)
            _pivot_tableau_float(tab, leave, enter)
            basis[leave] = enter

        if not p1_converged:
            return LPSolution("MAX_ITER", [], math.nan, [], 0)

        # Phase 1 objective value is -tab[m][total_cols]
        phase1_val = -tab[m][total_cols]
        if phase1_val > zero_tol:
            return LPSolution("INFEASIBLE", [], math.nan, [], 0)

        # Pivot out any degenerate artificials remaining in basis
        non_art_cols = n_vars + n_slack
        for i in range(m):
            if basis[i] in art_cols:
                piv_col = -1
                best_abs = piv_tol
                for j in range(non_art_cols):
                    if abs(tab[i][j]) > best_abs:
                        best_abs = abs(tab[i][j])
                        piv_col = j
                if piv_col != -1:
                    _pivot_tableau_float(tab, i, piv_col)
                    basis[i] = piv_col

    # Drop artificial columns and run Phase 2 on original objective (maximize c_vec^T x <=> min -c_vec^T x)
    p2_cols = n_vars + n_slack
    p2_tab: list[list[float]] = []
    p2_basis: list[int] = []
    for i in range(m):
        if basis[i] in art_cols:
            # Redundant zero row after Phase 1
            if abs(tab[i][total_cols]) > zero_tol:
                return LPSolution("INFEASIBLE", [], math.nan, [], 0)
            continue
        p2_tab.append(tab[i][:p2_cols] + [tab[i][total_cols]])
        p2_basis.append(basis[i])

    m2 = len(p2_tab)
    obj_row = [0.0] * (p2_cols + 1)
    for j in range(n_vars):
        obj_row[j] = -c_scaled[j]
    p2_tab.append(obj_row)

    # Price out basic variables
    for i in range(m2):
        bi = p2_basis[i]
        coeff = p2_tab[m2][bi]
        if coeff != 0.0:
            for j in range(p2_cols + 1):
                p2_tab[m2][j] -= coeff * p2_tab[i][j]

    p2_converged = False
    for _ in range(max_iter):
        enter = -1
        for j in range(p2_cols):
            if p2_tab[m2][j] < -tol:
                enter = j
                break
        if enter == -1:
            p2_converged = True
            break
        leave = -1
        best_ratio = math.inf
        for i in range(m2):
            a_ie = p2_tab[i][enter]
            if a_ie > piv_tol:
                ratio = max(0.0, p2_tab[i][p2_cols]) / a_ie
                if leave == -1:
                    best_ratio = ratio
                    leave = i
                else:
                    rtol = 1e-13 * max(1.0, abs(best_ratio))
                    if ratio < best_ratio - rtol:
                        best_ratio = ratio
                        leave = i
                    elif abs(ratio - best_ratio) <= rtol and p2_basis[i] < p2_basis[leave]:
                        leave = i
        if leave == -1:
            return LPSolution("UNBOUNDED", [], math.inf if maximize else -math.inf, [], 0)
        _pivot_tableau_float(p2_tab, leave, enter)
        p2_basis[leave] = enter

    if not p2_converged:
        return LPSolution("MAX_ITER", [], math.nan, [], 0)

    raw_x = [0.0] * n_vars
    for i in range(m2):
        bi = p2_basis[i]
        if 0 <= bi < n_vars:
            raw_x[bi] = p2_tab[i][p2_cols]
    x_scale = max((abs(v) for v in raw_x), default=0.0)
    x_zero_tol = 1e-14 * (x_scale if x_scale > 0.0 else 1.0)
    x_sol = [0.0 if abs(v) <= x_zero_tol else max(0.0, v) for v in raw_x]
    obj_val = sum(ci * xi for ci, xi in zip(c, x_sol))
    nz_tol = 1e-12 * (x_scale if x_scale > 0.0 else 1.0)
    active_nz = sum(1 for xi in x_sol if xi > nz_tol)
    return LPSolution(
        status="OPTIMAL",
        x=x_sol,
        objective=obj_val,
        basic_indices=[b for b in p2_basis if b < n_vars],
        active_nonzero=active_nz,
    )


def solve_lp_exact(
    c: Sequence[Fraction],
    A_ub: Sequence[Sequence[Fraction]] = (),
    b_ub: Sequence[Fraction] = (),
    A_eq: Sequence[Sequence[Fraction]] = (),
    b_eq: Sequence[Fraction] = (),
    maximize: bool = True,
    max_iter: int = 10000,
) -> tuple[str, list[Fraction], Fraction]:
    """Exact `fractions.Fraction` Two-Phase Bland's-rule Simplex LP solver over `x >= 0`."""
    if max_iter < 1:
        raise ValueError(f"max_iter must be >= 1, got {max_iter}")
    n_vars = len(c)
    c_vec = list(c) if maximize else [-v for v in c]
    rows: list[tuple[list[Fraction], Fraction, str]] = []
    for ra, rb in zip(A_ub, b_ub):
        if rb >= 0:
            rows.append((list(ra), rb, "<="))
        else:
            rows.append(([-v for v in ra], -rb, ">="))
    for ra, rb in zip(A_eq, b_eq):
        if rb >= 0:
            rows.append((list(ra), rb, "="))
        else:
            rows.append(([-v for v in ra], -rb, "="))

    m = len(rows)
    n_slack = sum(1 for _, _, k in rows if k in ("<=", ">="))
    n_art = sum(1 for _, _, k in rows if k in (">=", "="))
    total_cols = n_vars + n_slack + n_art
    tab: list[list[Fraction]] = [[Fraction(0)] * (total_cols + 1) for _ in range(m + 1)]
    basis: list[int] = [-1] * m
    art_cols: set[int] = set()
    si, ai = n_vars, n_vars + n_slack

    for i, (ra, rb, kind) in enumerate(rows):
        for j in range(n_vars):
            tab[i][j] = ra[j]
        tab[i][total_cols] = rb
        if kind == "<=":
            tab[i][si] = Fraction(1)
            basis[i] = si
            si += 1
        elif kind == ">=":
            tab[i][si] = Fraction(-1)
            si += 1
            tab[i][ai] = Fraction(1)
            basis[i] = ai
            art_cols.add(ai)
            ai += 1
        else:
            tab[i][ai] = Fraction(1)
            basis[i] = ai
            art_cols.add(ai)
            ai += 1

    def piv(tbl: list[list[Fraction]], r: int, col: int) -> None:
        pv = tbl[r][col]
        w = len(tbl[r])
        for j in range(w):
            tbl[r][j] /= pv
        for i in range(len(tbl)):
            if i == r:
                continue
            f = tbl[i][col]
            if f != 0:
                for j in range(w):
                    tbl[i][j] -= f * tbl[r][j]

    if art_cols:
        for ac in art_cols:
            tab[m][ac] = Fraction(1)
        for i in range(m):
            if basis[i] in art_cols:
                for j in range(total_cols + 1):
                    tab[m][j] -= tab[i][j]
        p1_converged = False
        for _ in range(max_iter):
            enter = next((j for j in range(total_cols) if tab[m][j] < 0), -1)
            if enter == -1:
                p1_converged = True
                break
            leave = -1
            best_ratio: Fraction | None = None
            for i in range(m):
                a_ie = tab[i][enter]
                if a_ie > 0:
                    ratio = tab[i][total_cols] / a_ie
                    if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                return ("NUMERICAL_FAIL", [], Fraction(0))
            piv(tab, leave, enter)
            basis[leave] = enter
        if not p1_converged:
            return ("MAX_ITER", [], Fraction(0))
        if -tab[m][total_cols] > 0:
            return ("INFEASIBLE", [], Fraction(0))
        non_art = n_vars + n_slack
        for i in range(m):
            if basis[i] in art_cols:
                pc = next((j for j in range(non_art) if tab[i][j] != 0), -1)
                if pc != -1:
                    piv(tab, i, pc)
                    basis[i] = pc

    p2_cols = n_vars + n_slack
    p2_tab: list[list[Fraction]] = []
    p2_basis: list[int] = []
    for i in range(m):
        if basis[i] in art_cols:
            if tab[i][total_cols] != 0:
                return ("INFEASIBLE", [], Fraction(0))
            continue
        p2_tab.append(tab[i][:p2_cols] + [tab[i][total_cols]])
        p2_basis.append(basis[i])
    m2 = len(p2_tab)
    obj_row = [Fraction(0)] * (p2_cols + 1)
    for j in range(n_vars):
        obj_row[j] = -c_vec[j]
    p2_tab.append(obj_row)
    for i in range(m2):
        bi = p2_basis[i]
        coeff = p2_tab[m2][bi]
        if coeff != 0:
            for j in range(p2_cols + 1):
                p2_tab[m2][j] -= coeff * p2_tab[i][j]
    p2_converged = False
    for _ in range(max_iter):
        enter = next((j for j in range(p2_cols) if p2_tab[m2][j] < 0), -1)
        if enter == -1:
            p2_converged = True
            break
        leave = -1
        best_ratio = None
        for i in range(m2):
            a_ie = p2_tab[i][enter]
            if a_ie > 0:
                ratio = p2_tab[i][p2_cols] / a_ie
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and p2_basis[i] < p2_basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            return ("UNBOUNDED", [], Fraction(0))
        piv(p2_tab, leave, enter)
        p2_basis[leave] = enter

    if not p2_converged:
        return ("MAX_ITER", [], Fraction(0))

    x_sol = [Fraction(0)] * n_vars
    for i in range(m2):
        bi = p2_basis[i]
        if 0 <= bi < n_vars:
            x_sol[bi] = p2_tab[i][p2_cols]
    obj = sum((ci * xi for ci, xi in zip(c, x_sol)), Fraction(0))
    return ("OPTIMAL", x_sol, obj)


# ============================================================================
# 4. Theorem 3 O(N log N) Fractional Knapsack (N+1)-Atom Compressor
# ============================================================================

@dataclass(frozen=True)
class TwoPointSample:
    """Algorithm 5 two-point worst-case split for empirical sample `i`."""
    sample_idx: int
    z_plus: tuple[float, ...]
    z_minus: tuple[float, ...]
    l_plus: float
    l_minus: float
    c_plus: float
    c_minus: float
    alpha_plus_2n: float
    k_plus: int = 0
    k_minus: int = 1


@dataclass(frozen=True)
class CompressedDistribution:
    atoms: list[tuple[int, int, tuple[float, ...], float, float, float]]
    # (sample_idx, piece_k, z_point, weight_prob, loss_val, transport_cost)
    expected_loss: float
    expected_cost: float
    active_atoms: int
    n_samples: int


def compress_2n_to_n_plus_1(
    samples: Sequence[TwoPointSample],
    rho: float,
    *,
    naive_raw_gain: bool = False,
) -> CompressedDistribution:
    """`arXiv:2608.03075` Theorem 3 `O(N log N)` Fractional Knapsack `(N + 1)`-atom compressor.

    Given `N` two-point sample splits from Algorithm 5 with `c_i^+ >= c_i^-`, eliminates
    `alpha_i^- = 1 - alpha_i^+`, forms residual capacity `rho_tilde = N * rho - sum c_i^-`,
    packs items in descending bang-per-buck slope `(l_i^+ - l_i^-) / (c_i^+ - c_i^-)` order,
    and returns an exact feasible `(N + 1)`-atom distribution dominating the `2N` input.
    """
    n = len(samples)
    if n == 0:
        raise ValueError("Need at least 1 empirical sample")
    rho_f = require_finite(rho, "rho")
    if rho_f < 0.0:
        raise ValueError(f"rho must be nonnegative, got {rho_f}")

    # Normalize orientation so c_plus >= c_minus per sample
    norm: list[TwoPointSample] = []
    for s in samples:
        if s.c_plus >= s.c_minus:
            norm.append(s)
        else:
            norm.append(
                TwoPointSample(
                    sample_idx=s.sample_idx,
                    z_plus=s.z_minus,
                    z_minus=s.z_plus,
                    l_plus=s.l_minus,
                    l_minus=s.l_plus,
                    c_plus=s.c_minus,
                    c_minus=s.c_plus,
                    alpha_plus_2n=1.0 - s.alpha_plus_2n,
                    k_plus=s.k_minus,
                    k_minus=s.k_plus,
                )
            )

    base_cost = sum(s.c_minus for s in norm)
    cap_tol = 1e-12 * max(1.0, n * rho_f, abs(base_cost))
    if base_cost > n * rho_f + cap_tol:
        raise ValueError(f"Infeasible baseline transport cost {base_cost} exceeds N*rho={n * rho_f}")
    rem = max(0.0, n * rho_f - base_cost)
    alphas = [0.0] * n
    positive_items: list[tuple[float, float, int]] = []

    for idx, s in enumerate(norm):
        dl = s.l_plus - s.l_minus
        dc = s.c_plus - s.c_minus
        if dl <= 0.0:
            alphas[idx] = 0.0
        elif dc <= 0.0:
            alphas[idx] = 1.0
        else:
            key = dl if naive_raw_gain else (dl / dc)
            positive_items.append((key, dl, idx))

    # Descending sort by slope (or raw gain when naive_raw_gain=True for BUG4a testing)
    positive_items.sort(key=lambda t: (t[0], t[1]), reverse=True)

    for _, _, idx in positive_items:
        dc = norm[idx].c_plus - norm[idx].c_minus
        if rem <= 0.0:
            alphas[idx] = 0.0
        elif dc <= rem:
            alphas[idx] = 1.0
            rem -= dc
        else:
            alphas[idx] = rem / dc
            rem = 0.0

    atoms: list[tuple[int, int, tuple[float, ...], float, float, float]] = []
    exp_loss = 0.0
    exp_cost = 0.0
    for idx, s in enumerate(norm):
        ap = alphas[idx]
        am = 1.0 - ap
        if ap > 1e-14:
            w = ap / n
            atoms.append((s.sample_idx, s.k_plus, s.z_plus, w, s.l_plus, s.c_plus))
            exp_loss += w * s.l_plus
            exp_cost += w * s.c_plus
        if am > 1e-14:
            w = am / n
            atoms.append((s.sample_idx, s.k_minus, s.z_minus, w, s.l_minus, s.c_minus))
            exp_loss += w * s.l_minus
            exp_cost += w * s.c_minus

    return CompressedDistribution(
        atoms=atoms,
        expected_loss=exp_loss,
        expected_cost=exp_cost,
        active_atoms=len(atoms),
        n_samples=n,
    )


# ============================================================================
# 5. Algorithms 1–5 (`PairEval` .. `MasterEval`) with Local Worst-Case Oracle
# ============================================================================

LocalOracleFn = Callable[[int, int, float], tuple[float, tuple[float, ...], float]]
# (sample_idx, piece_k, radius_u) -> (loss_val, z_perturbed, actual_transport_cost)


def inner_solver_alg2(
    sample_idx: int,
    k1: int,
    k2: int,
    b_i: float,
    alpha1: float,
    oracle: LocalOracleFn,
    eta: float = 1e-4,
) -> tuple[float, tuple[float, float, float, float, tuple[float, ...], tuple[float, ...], float, float]]:
    """`arXiv:2608.03075` Algorithm 2 (`InnerSolver`): golden-section search over budget split `beta1`."""
    alpha2 = 1.0 - alpha1
    lo, hi = 0.0, max(0.0, b_i)

    def eval_beta(beta1: float) -> tuple[float, tuple[float, float, float, float, tuple[float, ...], tuple[float, ...], float, float]]:
        b1 = max(0.0, min(b_i, beta1))
        b2 = max(0.0, b_i - b1)
        l1, z1, c1 = oracle(sample_idx, k1, b1 / alpha1)
        l2, z2, c2 = oracle(sample_idx, k2, b2 / alpha2)
        val = alpha1 * l1 + alpha2 * l2
        return val, (alpha1, alpha2, l1, l2, z1, z2, c1, c2)

    if hi - lo <= eta:
        return eval_beta(0.5 * (lo + hi))

    beta1 = hi - PHI_GOLDEN * (hi - lo)
    beta2 = lo + PHI_GOLDEN * (hi - lo)
    v1, s1 = eval_beta(beta1)
    v2, s2 = eval_beta(beta2)
    while hi - lo > eta:
        if v1 < v2:
            lo = beta1
            beta1, v1, s1 = beta2, v2, s2
            beta2 = lo + PHI_GOLDEN * (hi - lo)
            v2, s2 = eval_beta(beta2)
        else:
            hi = beta2
            beta2, v2, s2 = beta1, v1, s1
            beta1 = hi - PHI_GOLDEN * (hi - lo)
            v1, s1 = eval_beta(beta1)
    return (v1, s1) if v1 >= v2 else (v2, s2)


def pair_eval_alg1(
    sample_idx: int,
    k1: int,
    k2: int,
    b_i: float,
    oracle: LocalOracleFn,
    eta: float = 1e-3,
) -> tuple[float, TwoPointSample]:
    """`arXiv:2608.03075` Algorithm 1 (`PairEval`): golden-section over mass split `alpha1 in (0, 1)`."""
    # Also evaluate pure endpoints alpha1 in {0, 1} so single-piece optima are never missed
    l_k1, z_k1, c_k1 = oracle(sample_idx, k1, b_i)
    l_k2, z_k2, c_k2 = oracle(sample_idx, k2, b_i)
    best_v = l_k1
    best_sample = TwoPointSample(sample_idx, z_k1, z_k1, l_k1, l_k1, c_k1, c_k1, 1.0, k1, k1)
    if l_k2 > best_v:
        best_v = l_k2
        best_sample = TwoPointSample(sample_idx, z_k2, z_k2, l_k2, l_k2, c_k2, c_k2, 1.0, k2, k2)

    if b_i <= 0.0:
        return best_v, best_sample

    lo, hi = 0.0, 1.0
    a1 = hi - PHI_GOLDEN * (hi - lo)
    a2 = lo + PHI_GOLDEN * (hi - lo)
    v1, s1 = inner_solver_alg2(sample_idx, k1, k2, b_i, a1, oracle, eta=eta)
    v2, s2 = inner_solver_alg2(sample_idx, k1, k2, b_i, a2, oracle, eta=eta)
    while hi - lo > eta:
        if v1 < v2:
            lo = a1
            a1, v1, s1 = a2, v2, s2
            a2 = lo + PHI_GOLDEN * (hi - lo)
            v2, s2 = inner_solver_alg2(sample_idx, k1, k2, b_i, a2, oracle, eta=eta)
        else:
            hi = a2
            a2, v2, s2 = a1, v1, s1
            a1 = hi - PHI_GOLDEN * (hi - lo)
            v1, s1 = inner_solver_alg2(sample_idx, k1, k2, b_i, a1, oracle, eta=eta)
    v_opt, s_opt = (v1, s1) if v1 >= v2 else (v2, s2)
    if v_opt > best_v:
        alpha1, _, l1, l2, z1, z2, c1, c2 = s_opt
        best_v = v_opt
        best_sample = TwoPointSample(sample_idx, z1, z2, l1, l2, c1, c2, alpha1, k1, k2)
    return best_v, best_sample


def local_eval_alg3(
    sample_idx: int,
    n_pieces: int,
    b_i: float,
    oracle: LocalOracleFn,
    eta: float = 1e-3,
) -> tuple[float, TwoPointSample]:
    """`arXiv:2608.03075` Algorithm 3 (`LocalEval`): best pairwise local utility `V_i(b_i)`."""
    if n_pieces == 1:
        l0, z0, c0 = oracle(sample_idx, 0, b_i)
        return l0, TwoPointSample(sample_idx, z0, z0, l0, l0, c0, c0, 1.0, 0, 0)
    best_v = -math.inf
    best_s: TwoPointSample | None = None
    for k1 in range(n_pieces):
        for k2 in range(k1 + 1, n_pieces):
            v, s = pair_eval_alg1(sample_idx, k1, k2, b_i, oracle, eta=eta)
            if v > best_v:
                best_v = v
                best_s = s
    assert best_s is not None
    return best_v, best_s


def budget_eval_alg4(
    sample_idx: int,
    n_pieces: int,
    lam: float,
    max_b: float,
    oracle: LocalOracleFn,
    eta: float = 1e-3,
) -> tuple[float, float, TwoPointSample]:
    """`arXiv:2608.03075` Algorithm 4 (`BudgetEval`): maximize `V_i(b_i) - lam * b_i` over `[0, max_b]`."""
    lo, hi = 0.0, max(0.0, max_b)
    if hi - lo <= eta:
        v, s = local_eval_alg3(sample_idx, n_pieces, lo, oracle, eta=eta)
        return lo, v, s
    b1 = hi - PHI_GOLDEN * (hi - lo)
    b2 = lo + PHI_GOLDEN * (hi - lo)
    v1, _ = local_eval_alg3(sample_idx, n_pieces, b1, oracle, eta=eta)
    v2, _ = local_eval_alg3(sample_idx, n_pieces, b2, oracle, eta=eta)
    while hi - lo > eta:
        if v1 - lam * b1 < v2 - lam * b2:
            lo = b1
            b1, v1 = b2, v2
            b2 = lo + PHI_GOLDEN * (hi - lo)
            v2, _ = local_eval_alg3(sample_idx, n_pieces, b2, oracle, eta=eta)
        else:
            hi = b2
            b2, v2 = b1, v1
            b1 = hi - PHI_GOLDEN * (hi - lo)
            v1, _ = local_eval_alg3(sample_idx, n_pieces, b1, oracle, eta=eta)
    # Check endpoints 0 and max_b as well as shrunken bracket endpoints lo, hi
    candidates = [0.0, lo, hi, max(0.0, max_b)]
    best_b = lo
    best_lag = -math.inf
    best_v = -math.inf
    best_s: TwoPointSample | None = None
    for bc in candidates:
        vc, sc = local_eval_alg3(sample_idx, n_pieces, bc, oracle, eta=eta)
        lag = vc - lam * bc
        if lag > best_lag:
            best_lag = lag
            best_b = bc
            best_v = vc
            best_s = sc
    assert best_s is not None
    return best_b, best_v, best_s


def master_eval_alg5(
    n_samples: int,
    n_pieces: int,
    rho: float,
    oracle: LocalOracleFn,
    u_lam: float = 20.0,
    eta: float = 2e-3,
) -> tuple[float, list[TwoPointSample], float, CompressedDistribution]:
    """`arXiv:2608.03075` Algorithm 5 (`MasterEval`) + Theorem 3 `(N+1)`-atom compression.

    Returns `(lam_star, samples_2n, expected_loss_2n, compressed_n_plus_1)`.
    """
    rho_f = require_finite(rho, "rho")
    total_budget = n_samples * rho_f
    lam_lo, lam_hi = 0.0, require_finite(u_lam, "u_lam")

    def solve_for_lam(lv: float) -> list[float]:
        return [budget_eval_alg4(i, n_pieces, lv, total_budget, oracle, eta=eta)[0] for i in range(n_samples)]

    b_lo = solve_for_lam(lam_lo)
    if sum(b_lo) <= total_budget + 1e-9:
        # Unconstrained budget optimum already feasible at lambda = 0
        samples_2n = [local_eval_alg3(i, n_pieces, b_lo[i], oracle, eta=eta)[1] for i in range(n_samples)]
        exp_2n = sum(s.alpha_plus_2n * s.l_plus + (1.0 - s.alpha_plus_2n) * s.l_minus for s in samples_2n) / n_samples
        comp = compress_2n_to_n_plus_1(samples_2n, rho_f)
        return 0.0, samples_2n, exp_2n, comp

    b_hi = solve_for_lam(lam_hi)
    for _ in range(20):
        if sum(b_hi) <= total_budget + 1e-9:
            break
        lam_hi = max(1.0, lam_hi * 2.0)
        b_hi = solve_for_lam(lam_hi)
    while lam_hi - lam_lo > eta:
        mid = 0.5 * (lam_lo + lam_hi)
        b_mid = solve_for_lam(mid)
        if sum(b_mid) > total_budget:
            lam_lo, b_lo = mid, b_mid
        else:
            lam_hi, b_hi = mid, b_mid

    sum_lo, sum_hi = sum(b_lo), sum(b_hi)
    if abs(sum_lo - sum_hi) <= 1e-12:
        theta = 0.5
    else:
        theta = max(0.0, min(1.0, (total_budget - sum_hi) / (sum_lo - sum_hi)))
    b_bar = [theta * b_lo[i] + (1.0 - theta) * b_hi[i] for i in range(n_samples)]
    samples_2n = [local_eval_alg3(i, n_pieces, b_bar[i], oracle, eta=eta)[1] for i in range(n_samples)]
    exp_2n = sum(s.alpha_plus_2n * s.l_plus + (1.0 - s.alpha_plus_2n) * s.l_minus for s in samples_2n) / n_samples
    comp = compress_2n_to_n_plus_1(samples_2n, rho_f)
    return 0.5 * (lam_lo + lam_hi), samples_2n, exp_2n, comp


# ============================================================================
# 6. Algorithm 6 Distributional Best-Response & Theorem 6 Eq. (21) LP Compressor
# ============================================================================

@dataclass(frozen=True)
class HistoricalAtom:
    sample_idx: int
    piece_k: int
    z: tuple[float, ...]
    cost: float
    loss_at_xbar: float
    grad_at_xbar: tuple[float, ...]


def tangent_compress_eq21_lp(
    *,
    n_samples: int,
    x_bar: Sequence[float],
    A_poly: Sequence[Sequence[float]],
    b_poly: Sequence[float],
    historical_atoms: Sequence[HistoricalAtom],
    rho: float,
) -> tuple[str, list[tuple[HistoricalAtom, float]], float, int]:
    """`arXiv:2608.03075` Theorem 6 Eq. (21) Direct Tangent-Based Simplex LP Compressor.

    On polyhedral `X = {x : A_poly x <= b_poly}`, substitutes `sigma_X(theta) = min_{mu >= 0: A^T mu = theta} b^T mu`,
    reducing Eq. (21) to the pure LP:
      max_{alpha >= 0, mu >= 0}
        (1/N) sum_{j} alpha_j * l_k(x_bar, z_j) - mu^T (b_poly - A_poly x_bar)
      s.t.
        (1/N) sum_j alpha_j * grad_x l_k(x_bar, z_j) + A_poly^T mu = 0   (n equilibrium rows)
        (1/N) sum_j alpha_j * c(z_j, z_hat_{i(j)}) <= rho                 (1 budget row)
        sum_{j: i(j) = i} alpha_j = 1  for i = 0..N-1                     (N marginal rows)

    Returns `(status, [(atom, prob_weight)], lp_obj, active_atom_count)`.
    """
    dim_x = len(x_bar)
    n_atoms = len(historical_atoms)
    n_ineq = len(b_poly)
    if n_atoms == 0 or n_samples <= 0 or dim_x <= 0:
        raise ValueError("Invalid dimensions for tangent_compress_eq21_lp")

    # Variables: [alpha_0 .. alpha_{n_atoms-1}, mu_0 .. mu_{n_ineq-1}] >= 0
    slack_xbar = [
        b_poly[r] - sum(A_poly[r][d] * x_bar[d] for d in range(dim_x))
        for r in range(n_ineq)
    ]
    c_obj = [a.loss_at_xbar / n_samples for a in historical_atoms] + [-s for s in slack_xbar]

    # Equality rows: N marginals + dim_x stationarity
    A_eq: list[list[float]] = []
    b_eq: list[float] = []
    for i in range(n_samples):
        row = [0.0] * (n_atoms + n_ineq)
        for j, a in enumerate(historical_atoms):
            if a.sample_idx == i:
                row[j] = 1.0
        A_eq.append(row)
        b_eq.append(1.0)

    for d in range(dim_x):
        row = [0.0] * (n_atoms + n_ineq)
        for j, a in enumerate(historical_atoms):
            row[j] = a.grad_at_xbar[d] / n_samples
        for r in range(n_ineq):
            row[n_atoms + r] = A_poly[r][d]
        A_eq.append(row)
        b_eq.append(0.0)

    # Inequality row: 1 aggregate OT budget constraint
    bud_row = [a.cost / n_samples for a in historical_atoms] + [0.0] * n_ineq
    sol = solve_lp_float(c_obj, A_ub=[bud_row], b_ub=[rho], A_eq=A_eq, b_eq=b_eq, maximize=True)
    if sol.status != "OPTIMAL":
        return sol.status, [], math.nan, 0

    compressed: list[tuple[HistoricalAtom, float]] = []
    for j, a in enumerate(historical_atoms):
        w = sol.x[j] / n_samples
        if w > 1e-11:
            compressed.append((a, w))
    return "OPTIMAL", compressed, sol.objective, len(compressed)


# ============================================================================
# 7. Classical l_1-Wasserstein Mean-CVaR Portfolio Solver (1505.05116 §7.1 Eq. 50)
# ============================================================================

@dataclass(frozen=True)
class MeanCVaRSolution:
    status: str
    weights: list[float]
    tau: float
    lam: float
    objective: float
    x_inf: float
    equal_weight_l1_dist: float


def solve_wasserstein_mean_cvar(
    returns: Sequence[Sequence[float]],
    epsilon: float,
    alpha: float = 0.20,
    rho_risk: float = 2.0,
) -> MeanCVaRSolution:
    """`arXiv:1505.05116` §7.1 Eq. (50) & Corollary 5.1 `l_1`-Wasserstein Mean-CVaR portfolio LP.

    Solves (with `Xi = R^m`, `c(xi, xi_hat) = ||xi - xi_hat||_1`, dual norm `||.||_* = ||.||_inf`):
      min_{x in Delta_m, tau in R, lam >= 0, s_i in R}
          lam * epsilon + (1 / N) sum_{i=1}^N s_i
      s.t.
          b_k * tau + a_k * <x, xi_hat_i> <= s_i      (i = 1..N, k = 1, 2)
          |a_k| * x_j <= lam                          (j = 1..m, k = 1, 2)
    where `a_1 = -1`, `a_2 = -1 - rho_risk / alpha`, `b_1 = rho_risk`, `b_2 = rho_risk * (1 - 1 / alpha)`.
    Notice `max_k |a_k| = 1 + rho_risk / alpha`, so `lam >= (1 + rho_risk / alpha) * ||x||_inf`.
    """
    n = len(returns)
    if n == 0:
        raise ValueError("returns must be non-empty")
    m = len(returns[0])
    if m == 0:
        raise ValueError("asset dimension m must be >= 1")
    eps = require_finite(epsilon, "epsilon")
    al = require_finite(alpha, "alpha")
    rr = require_finite(rho_risk, "rho_risk")
    if eps < 0.0 or al <= 0.0 or al > 1.0 or rr < 0.0:
        raise ValueError("Invalid parameters for solve_wasserstein_mean_cvar")

    a1 = -1.0
    a2 = -1.0 - rr / al
    b1 = rr
    b2 = rr * (1.0 - 1.0 / al)
    lip_scale = abs(a2)

    # Shift tau = tau_shift + min_loss so tau_shift >= 0 is a single bounded nonnegative variable
    # (eliminating free-variable tau_pos - tau_neg nullspace rays completely).
    # For any x in Delta_m, every sample loss -<x, xi_i> >= min_loss = min_{i,j}(-returns[i][j]),
    # so the optimal CVaR quantile tau* always satisfies tau* >= min_loss => tau_shift >= 0!
    flat_losses = [-require_finite(returns[i][j], f"returns[{i}][{j}]") for i in range(n) for j in range(m)]
    min_loss = min(flat_losses)

    # Variables (>= 0): [x_0..x_{m-1}, tau_shift, lam, u_0..u_{n-1}]
    # Total vars = m + 2 + n.
    # Objective: rr*min_loss + sum_j (-mean_ret[j]) x_j + rr*tau_shift + eps*lam + (rr/(al*n))*sum_i u_i
    mean_ret = [sum(returns[i][j] for i in range(n)) / n for j in range(m)]
    n_vars = m + 2 + n
    c_min = (
        [-mean_ret[j] for j in range(m)]
        + [rr, eps]
        + [rr / (al * n)] * n
    )
    # Constraints:
    # 1. sum_j x_j == 1
    A_eq = [[1.0] * m + [0.0] * (2 + n)]
    b_eq = [1.0]
    # 2. -<x, xi_i> - tau_shift - u_i <= min_loss   (i = 0..n-1)
    # 3. lip_scale * x_j - lam <= 0                 (j = 0..m-1)
    A_ub: list[list[float]] = []
    b_ub: list[float] = []
    for i in range(n):
        row = [0.0] * n_vars
        for j in range(m):
            row[j] = -float(returns[i][j])
        row[m] = -1.0          # -tau_shift
        row[m + 2 + i] = -1.0  # -u_i
        A_ub.append(row)
        b_ub.append(min_loss)
    for j in range(m):
        row = [0.0] * n_vars
        row[j] = lip_scale
        row[m + 1] = -1.0      # -lam
        A_ub.append(row)
        b_ub.append(0.0)

    sol = solve_lp_float(c_min, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, maximize=False)
    if sol.status != "OPTIMAL":
        return MeanCVaRSolution(sol.status, [], math.nan, math.nan, math.nan, math.nan, math.nan)

    w = sol.x[:m]
    tau = sol.x[m] + min_loss
    lam = sol.x[m + 1]
    x_inf = max(w)
    eq_dist = sum(abs(wi - 1.0 / m) for wi in w)
    # Cross-check exact piecewise Eq. (50) objective directly
    emp_obj = sum(
        max(a1 * sum(w[j] * returns[i][j] for j in range(m)) + b1 * tau,
            a2 * sum(w[j] * returns[i][j] for j in range(m)) + b2 * tau)
        for i in range(n)
    ) / n
    obj_val = lam * eps + emp_obj
    return MeanCVaRSolution(
        status="OPTIMAL",
        weights=w,
        tau=tau,
        lam=lam,
        objective=obj_val,
        x_inf=x_inf,
        equal_weight_l1_dist=eq_dist,
    )


def empirical_mean_cvar(
    losses: Sequence[float],
    alpha: float = 0.20,
    rho_risk: float = 2.0,
) -> tuple[float, float, float]:
    """Compute exact `(mean_loss, cvar_alpha, mean + rho_risk * cvar_alpha)` on scalar losses."""
    if not losses:
        raise ValueError("losses must be non-empty")
    al = require_finite(alpha, "alpha")
    rr = require_finite(rho_risk, "rho_risk")
    if al <= 0.0 or al > 1.0 or rr < 0.0:
        raise ValueError("Invalid alpha or rho_risk")
    xs = [require_finite(v, "loss") for v in losses]
    mean_l = sum(xs) / len(xs)
    # Rockafellar-Uryasev discrete CVaR_alpha = min_tau (tau + (1/(alpha*N)) sum max(loss - tau, 0))
    # Minimum is attained at one of the sample values
    best_cvar = min(
        t + sum(max(x - t, 0.0) for x in xs) / (al * len(xs))
        for t in xs
    )
    return mean_l, best_cvar, mean_l + rr * best_cvar


def scalar_wasserstein_mean_cvar(
    losses: Sequence[float],
    rho: float,
    alpha: float = 0.20,
    rho_risk: float = 2.0,
) -> tuple[float, float, float]:
    """Exact 1-Wasserstein Mean-CVaR worst-case risk for scalar loss samples (`1505.05116` Cor. 5.1).

    For `l(z) = max(z + rr*tau, (1 + rr/al)*z + rr*(1 - 1/al)*tau)`, Lipschitz constant is
    `L = 1 + rr/al`, so worst-case risk under 1-Wasserstein ball of radius `rho` is
    `empirical_mean_cvar(losses) + (1 + rho_risk / alpha) * rho`.
    """
    r = require_finite(rho, "rho")
    if r < 0.0:
        raise ValueError(f"rho must be nonnegative, got {r}")
    mean_l, cvar_l, saa_obj = empirical_mean_cvar(losses, alpha=alpha, rho_risk=rho_risk)
    lip = 1.0 + rho_risk / alpha
    return mean_l, cvar_l, saa_obj + lip * r
