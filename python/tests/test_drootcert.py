#!/usr/bin/env python3
"""Comprehensive positive, hard-negative, numerical-hygiene, parity, red-team, Channel-1,
dynamic Lean sorry/axiom rejection, and docs/REPORT.md & README.md identifier guard tests
for DroOtCert (`arXiv:2608.03075` + `arXiv:1505.05116`).
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import sqlite3
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.channel1_connectome_audit import (  # noqa: E402
    _snapshot_ev_brier_losses,
    run_channel1_audit,
)
from python.droot_engine import (  # noqa: E402
    _quantile,
    check_dro_gate_float,
    corrected_thm6_bound,
    exact_pearson_r,
    master_eval_alg5,
    normal_mean_ci,
    normal_two_sided_z,
    parse_rat,
    require_finite,
    solve_lp_exact,
    solve_lp_float,
    solve_wasserstein_mean_cvar,
)
from python.redteam_suite import run_all_redteam  # noqa: E402
from python.verify_parity import verify_golden_parity  # noqa: E402
from scripts.build_comparator import collect_file_sha256, compute_comparator_hash  # noqa: E402
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary  # noqa: E402

EXPECTED_CORE_SHA256 = "9b57124608f46be2f360ac83cadcaab0e515cf2583e1e3532508c29244c13db1"


# ============================================================================
# 1. Fail-Closed Numerical Hygiene, Safe Quantile, NormalDist & Scale-Relative LP
# ============================================================================

def test_fail_closed_finiteness_and_gate() -> None:
    for bad in (math.nan, math.inf, -math.inf, True, False):
        with pytest.raises(ValueError):
            require_finite(bad, "x")
        assert not check_dro_gate_float(
            n_samples=10,
            dim_x=2,
            active_atoms=10,
            rho=0.1,
            gap=bad if isinstance(bad, float) else 0.01,
            gap_tol=0.1,
            transport_slack=bad if isinstance(bad, bool) else 0.0,
        )
    # Valid boundary passes
    assert check_dro_gate_float(
        n_samples=5, dim_x=2, active_atoms=8, rho=0.0, gap=0.0, gap_tol=0.0, transport_slack=0.0
    )
    # Excess support atoms fail closed
    assert not check_dro_gate_float(
        n_samples=5, dim_x=2, active_atoms=9, rho=0.1, gap=0.01, gap_tol=0.05, transport_slack=0.0
    )
    # Positive transport slack fails closed
    assert not check_dro_gate_float(
        n_samples=5, dim_x=2, active_atoms=8, rho=0.1, gap=0.01, gap_tol=0.05, transport_slack=1e-9
    )


def test_inf_zero_safe_quantile() -> None:
    # Exact endpoints with +/-inf must NOT trigger IEEE-754 `0.0 * inf = NaN`
    q0 = _quantile([0.0, math.inf], 0.0)
    assert q0 == 0.0 and math.isfinite(q0)
    q1 = _quantile([-math.inf, 1.0], 1.0)
    assert q1 == 1.0 and math.isfinite(q1)
    assert _quantile([1.0, 2.0, math.inf], 0.5) == 2.0
    assert _quantile([1.0, 3.0, 5.0], 0.25) == 2.0
    # Interpolating between -inf and +inf fails closed
    with pytest.raises(ValueError):
        _quantile([-math.inf, math.inf], 0.5)
    # NaN fails closed
    with pytest.raises(ValueError):
        _quantile([0.0, math.nan, 1.0], 0.5)
    with pytest.raises(ValueError):
        _quantile([], 0.5)


def test_normal_dist_inv_cdf_and_ci() -> None:
    z95 = normal_two_sided_z(0.05)
    assert abs(z95 - 1.959963984540054) < 1e-12
    mu, lo, hi = normal_mean_ci([1.0, 2.0, 3.0, 4.0], alpha=0.05)
    assert abs(mu - 2.5) < 1e-12
    assert lo < mu < hi
    with pytest.raises(ValueError):
        normal_two_sided_z(0.0)
    with pytest.raises(ValueError):
        normal_two_sided_z(1.0)


def test_scale_relative_simplex_lp_invariance_and_exact_fraction() -> None:
    # Solve max 3*x0 + 2*x1 s.t. x0 + x1 <= 4, 2*x0 + x1 <= 5, x >= 0 => x=(1, 3), obj=9
    base = solve_lp_float([3.0, 2.0], A_ub=[[1.0, 1.0], [2.0, 1.0]], b_ub=[4.0, 5.0], maximize=True)
    assert base.status == "OPTIMAL"
    assert abs(base.objective - 9.0) < 1e-11
    for scale in (1e-12, 1e-7, 1e7, 1e12):
        res = solve_lp_float(
            [3.0 * scale, 2.0 * scale],
            A_ub=[[1.0 * scale, 1.0 * scale], [2.0 * scale, 1.0 * scale]],
            b_ub=[4.0 * scale, 5.0 * scale],
            maximize=True,
        )
        assert res.status == "OPTIMAL"
        assert abs(res.x[0] - 1.0) < 1e-9
        assert abs(res.x[1] - 3.0) < 1e-9
        assert abs(res.objective / scale - 9.0) < 1e-9

    # Fail-closed max_iter exhaustion in both float and exact solvers (must never return OPTIMAL)
    res_it = solve_lp_float([3.0, 2.0], A_ub=[[1.0, 1.0], [2.0, 1.0]], b_ub=[4.0, 5.0], maximize=True, max_iter=1)
    assert res_it.status == "MAX_ITER"
    st_it, _, _ = solve_lp_exact(
        [Fraction(3), Fraction(2)],
        A_ub=[[Fraction(1), Fraction(1)], [Fraction(2), Fraction(1)]],
        b_ub=[Fraction(4), Fraction(5)],
        maximize=True,
        max_iter=1,
    )
    assert st_it == "MAX_ITER"

    status, x_ex, obj_ex = solve_lp_exact(
        [Fraction(3), Fraction(2)],
        A_ub=[[Fraction(1), Fraction(1)], [Fraction(2), Fraction(1)]],
        b_ub=[Fraction(4), Fraction(5)],
        maximize=True,
    )
    assert status == "OPTIMAL"
    assert x_ex == [Fraction(1), Fraction(3)]
    assert obj_ex == Fraction(9)


def test_algorithm5_master_eval_and_compression() -> None:
    # N = 3 samples, K = 2 concave local pieces l_0(z) = 1 + 2*sqrt(u), l_1(z) = 0.5 + 3*sqrt(u)
    # under Euclidean cost u = |z - z_hat|^2 (strictly concave in budget u!)
    scales = [(1.2, 0.8), (0.9, 1.5), (1.1, 1.0)]

    def oracle(i: int, k: int, u: float) -> tuple[float, tuple[float, ...], float]:
        s = scales[i][k]
        u_pos = max(0.0, u)
        loss = (0.5 if k == 0 else 0.3) + s * math.sqrt(u_pos)
        return loss, (float(i) + math.sqrt(u_pos),), u_pos

    lam, samples_2n, exp_2n, comp = master_eval_alg5(
        n_samples=3, n_pieces=2, rho=0.5, oracle=oracle, u_lam=10.0, eta=1e-2
    )
    assert lam >= 0.0
    assert len(samples_2n) == 3
    assert comp.active_atoms <= 4
    assert comp.expected_cost <= 0.5 + 1e-6
    assert comp.expected_loss >= exp_2n - 1e-6


def test_corrected_thm6_piecewise_bound_and_erratum() -> None:
    # Small-gap regime (2*zeta <= kappa*D^2): sqrt branch
    assert abs(corrected_thm6_bound(0.05, 1.0, 1.0) - math.sqrt(0.1)) < 1e-12
    # Large-gap regime (2*zeta > kappa*D^2): additive branch, strictly > printed literal min!
    val = corrected_thm6_bound(1.0, 0.01, 1.0)
    assert abs(val - 1.005) < 1e-12
    assert val > math.sqrt(0.02)
    # Remark 5 exactness at kappa = 0
    assert corrected_thm6_bound(1.0, 0.0, 1.0) == 1.0


def test_wasserstein_mean_cvar_equal_weight_limit() -> None:
    returns = [
        [0.15, 0.05, 0.02],
        [-0.20, 0.04, 0.06],
        [0.10, -0.05, 0.03],
        [0.08, 0.07, -0.04],
        [0.12, 0.02, 0.05],
    ]
    sol = solve_wasserstein_mean_cvar(returns, epsilon=5.0, alpha=0.20, rho_risk=2.0)
    assert sol.status == "OPTIMAL"
    assert sol.equal_weight_l1_dist < 1e-9
    assert abs(sum(sol.weights) - 1.0) < 1e-9


# ============================================================================
# 2. Golden Parity (>= 120 Vectors, r == 1.0), Hard-Negative Mutation & Red-Team
# ============================================================================

def test_golden_parity_exact_and_mutation_caught(tmp_path: Path) -> None:
    receipt = verify_golden_parity(REPO_ROOT)
    assert receipt["passed"] is True
    assert receipt["total_vectors"] >= 120
    assert receipt["matched_vectors"] == receipt["total_vectors"]
    assert receipt["pearson_r"] == 1.0
    assert receipt["max_abs_drift"] == 0.0
    assert exact_pearson_r([Fraction(1, 3), Fraction(2, 3)], [Fraction(1, 3), Fraction(2, 3)]) == 1.0
    assert parse_rat("-5/96") == Fraction(-5, 96)

    # Hard-negative mutation: corrupting one expected output MUST fail parity
    mut_art = tmp_path / "artifacts"
    mut_art.mkdir()
    gv = json.loads((REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    gv["vectors"][0]["expected_output"]["dual_ub"] = "999/1"
    (mut_art / "golden_vectors.json").write_text(json.dumps(gv), encoding="utf-8")
    mut_rec = verify_golden_parity(tmp_path)
    assert mut_rec["passed"] is False
    assert len(mut_rec["mismatches"]) == 1


def test_redteam_all_4_classes_pass() -> None:
    rep = run_all_redteam()
    assert rep["passed"] is True
    assert rep["classes_passed"] == 4
    assert rep["classes_total"] == 4


def test_channel1_snapshot_immutability_and_fallback(tmp_path: Path) -> None:
    # Build a synthetic WAL-mode SQLite DB in tmp_path and assert pre/post SHA-256 invariance
    db_path = tmp_path / "ev_calibration.sqlite"
    con = sqlite3.connect(db_path)
    con.execute("PRAGMA journal_mode = WAL")
    con.execute(
        "CREATE TABLE ev_predictions ("
        "prediction_id TEXT PRIMARY KEY, created_utc TEXT, predicted_p REAL, realized_outcome INTEGER)"
    )
    for i in range(10):
        con.execute(
            "INSERT INTO ev_predictions VALUES (?, ?, ?, ?)",
            (f"p{i}", f"2026-12-01T00:00:0{i}Z", 0.75, 1 if i % 2 == 0 else 0),
        )
    con.commit()
    con.close()

    pre = hashlib.sha256(db_path.read_bytes()).hexdigest()
    losses, meta = _snapshot_ev_brier_losses(db_path)
    post = hashlib.sha256(db_path.read_bytes()).hexdigest()
    assert pre == post
    assert meta["host_sha256_invariant"] is True
    assert meta["uri_flags"] == "mode=ro&immutable=1"
    assert len(losses) == 10

    fb = run_channel1_audit(use_fallback=True)
    assert fb["passed"] is True
    assert fb["external_writes"] == 0
    assert fb["host_sha256_invariant"] is True


# ============================================================================
# 3. Transitive Tier-1 TCB <= 5.0%, Core Pin, Comparator & Dynamic Lean Rejections
# ============================================================================

def test_transitive_tcb_self_tests_and_core_pin() -> None:
    tcb = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert tcb["passed"] is True
    assert tcb["strata_4_project_owned"]["tier1_ratio"] <= 0.05
    assert tcb["lean_holes_count"] == 0
    assert tcb["python_violations_count"] == 0

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_cases"] == st["total_cases"]

    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    vendor_sha = hashlib.sha256(vendor.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    assert vendor_sha == EXPECTED_CORE_SHA256
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["sha256"] == EXPECTED_CORE_SHA256


def test_comparator_parity_and_verify_axioms_clean() -> None:
    comp_root = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    comp_mirror = json.loads((REPO_ROOT / "comparator" / "drootcert.json").read_text(encoding="utf-8"))
    assert comp_root == comp_mirror
    assert comp_root["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert comp_root["file_sha256"] == collect_file_sha256(REPO_ROOT)
    assert comp_root["permitted_axioms"] == ["propext"]

    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    guard_lines = [ln for ln in va_txt.splitlines() if ln.strip().startswith("/-- info:")]
    assert len(guard_lines) >= 130
    for ln in guard_lines:
        assert "Classical.choice" not in ln
        assert "Quot.sound" not in ln
        assert "sorryAx" not in ln
        assert "ofReduceBool" not in ln
        assert "trustCompiler" not in ln

    # NTFS case-safe lowercase neg_*.lean verification
    neg_dir = REPO_ROOT / "lean" / "neg"
    assert [p.name for p in neg_dir.glob("*.lean") if p.name.startswith("Neg")] == []
    assert len(list(neg_dir.glob("neg_*.lean"))) >= 14


def test_dynamic_lean_sorry_and_axiom_rejection(tmp_path: Path) -> None:
    lean_dir = REPO_ROOT / "lean"
    env = os.environ.copy()
    env.update({"CUDA_VISIBLE_DEVICES": "-1", "ELAN_NO_UPDATE": "1"})

    # 1. Dynamic `sorry` rejection under `-D warningAsError=true -D warn.sorry=true`
    sorry_file = tmp_path / "probe_sorry.lean"
    sorry_file.write_text("import DroOtCert\ntheorem p_sorry : False := sorry\n", encoding="utf-8")
    r1 = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(sorry_file)],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )
    assert r1.returncode != 0
    assert "sorry" in (r1.stdout + r1.stderr).lower()

    # 2. Dynamic custom `axiom` rejection via `#guard_msgs`
    ax_file = tmp_path / "probe_axiom.lean"
    ax_file.write_text(
        "import DroOtCert\n"
        "axiom bad_ax : False\n"
        "theorem p_ax : False := bad_ax\n"
        "/-- info: 'p_ax' depends on axioms: [propext] -/\n"
        "#guard_msgs (whitespace := lax) in #print axioms p_ax\n",
        encoding="utf-8",
    )
    r2 = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(ax_file)],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )
    assert r2.returncode != 0
    assert "bad_ax" in (r2.stdout + r2.stderr)


# ============================================================================
# 4. Automated `docs/REPORT.md` & `README.md` Lean Identifier Guard + Leak Scan
# ============================================================================

def _collect_lean_declared_identifiers(lean_pkg_dir: Path, lean_root_file: Path) -> set[str]:
    """Collect every Lean declaration name (short & fully qualified) in `lean/DroOtCert/` + root."""
    decls: set[str] = set()
    files = [lean_root_file] + sorted(lean_pkg_dir.rglob("*.lean"))
    decl_re = re.compile(
        r"^(?:private\s+)?(?:theorem|def|structure|inductive|abbrev)\s+([A-Za-z0-9_.']+)"
    )
    for f in files:
        ns = ""
        for line in f.read_text(encoding="utf-8").splitlines():
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
            if m_ns:
                ns = m_ns.group(1)
            m_d = decl_re.match(line)
            if m_d:
                short = m_d.group(1)
                decls.add(short)
                if ns:
                    decls.add(f"{ns}.{short}")
    return decls


def test_docs_report_and_readme_lean_identifiers_exist_verbatim() -> None:
    """Assert 100% of backticked Lean theorem/def identifiers in `docs/REPORT.md` and `README.md`
    exist verbatim in `lean/DroOtCert/` (or `lean/DroOtCert.lean`).
    """
    lean_decls = _collect_lean_declared_identifiers(
        REPO_ROOT / "lean" / "DroOtCert", REPO_ROOT / "lean" / "DroOtCert.lean"
    )
    # Match backticked `DroOtCert.<...>` FQNs and backticked theorem/def names referencing Lean decls
    fqn_pat = re.compile(r"`(DroOtCert(?:\.[A-Za-z0-9_']+)+)`")
    # Also scan explicit backticked snake_case/camelCase identifiers inside Lean theorem tables
    lean_symbol_pat = re.compile(
        r"`((?:kantorovich_|everett_|mean_cvar_|holder_|equal_weight_|knapsack_|greedyPack|"
        r"activeAtomCount|isSlopeSorted|boxFeasible|criticalSlope|thm4_|thm5_|thm6_|remark2_|"
        r"remark3_|rem2|fenchel_|pythagorean|checkKantorovich|checkMeanCVaR|checkSplitObj|"
        r"checkGapWithout|checkThm6Literal|checkDroGate|bug_ot|bugcert_|droOtBugSlots|"
        r"drootcert_|sumFinQ|KantorovichWeakDualitySpec|EverettEpsOptSpec|MeanCVaRReformulationSpec|"
        r"HolderSimplexSpec|KnapsackEliminationSpec|GreedyKnapsackOptSpec|BestResponseGapSpec|"
        r"FenchelDualSpec|TangentPiecewiseBoundSpec|DroGateSpec|DroGateInput|KnapsackItem|"
        r"SortedSlopeItem|PythagoreanWeights|TangentParams|VectorCat|DroGoldenRow|mkDroGoldenRow)"
        r"[A-Za-z0-9_']*)`"
    )

    known_module_leaves = {
        "Types",
        "CoreSpec",
        "VectorSchema",
        "RatQBridge",
        "OTDualityAndCVaR",
        "KnapsackCompression",
        "BestResponseGap",
        "DualSupportTightness",
        "TangentCompressionAndGate",
        "Compositional",
        "Spec",
    }

    checked_count = 0
    for doc_rel in ("docs/REPORT.md", "README.md"):
        doc_path = REPO_ROOT / doc_rel
        assert doc_path.is_file(), f"Missing {doc_rel}"
        txt = doc_path.read_text(encoding="utf-8")

        for m in fqn_pat.finditer(txt):
            token = m.group(1)
            leaf = token.rsplit(".", 1)[-1]
            if leaf == "lean" or leaf in known_module_leaves:
                continue
            assert token in lean_decls, f"Stale/missing Lean FQN `{token}` in {doc_rel}"
            checked_count += 1

        for m in lean_symbol_pat.finditer(txt):
            sym = m.group(1)
            assert sym in lean_decls, f"Stale/missing Lean identifier `{sym}` in {doc_rel}"
            checked_count += 1

    assert checked_count >= 25, f"Expected >= 25 verified Lean identifiers in docs, got {checked_count}"


def test_zero_workstation_path_leaks() -> None:
    leak_re = re.compile(
        r"(?:[A-Za-z]:[/\\]+(?:Us" + r"ers|Anti" + r"gravity)|App" + r"Data[/\\]+Local[/\\]+Temp)"
    )
    # Self-test that our regex catches JSON-escaped double backslashes
    assert leak_re.search(json.dumps({"p": "C:\\Us" + "ers\\demo\\file"})) is not None

    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(REPO_ROOT)
        if any(part in {".git", ".lake", "__pycache__", ".pytest_cache"} for part in rel.parts):
            continue
        if p.suffix in {".md", ".json", ".yaml", ".yml", ".cff", ".txt", ".svg", ".toml", ".lean", ".py"}:
            txt = p.read_text(encoding="utf-8")
            m = leak_re.search(txt)
            assert m is None, f"Workstation path leak in {rel.as_posix()}: {m.group(0)}"
