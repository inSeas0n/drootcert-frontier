#!/usr/bin/env python3
"""Strictly read-only Snapshot-Only Channel-1 Connectome OT-DRO Audit (`0` writes, `0 B` GPU).

Mechanical Guardrail Protocol (§3.3):
  1. Records pre-read SHA-256 hashes of `%LOCALAPPDATA%\\connectome\\ev_calibration.sqlite`
     (plus `-wal` / `-shm` sidecars if present) and `%LOCALAPPDATA%\\connectome\\reflex_ab_evidence.json`.
  2. Copies `.sqlite`, `-wal`, and `-shm` into a disposable `TemporaryDirectory()` and opens the
     snapshot strictly via SQLite URI `file:...?mode=ro&immutable=1` (`PRAGMA query_only = ON`).
  3. Evaluates empirical Brier/calibration shortfalls and reflex A/B reward residuals under:
       - `1`-Wasserstein Mean-CVaR (`arXiv:1505.05116` §7.1 Eq. 50 & Cor. 5.1)
       - `O(N log N)` `(N + 1)`-atom Fractional Knapsack worst-case OT compression (`arXiv:2608.03075` Thm. 3)
     across ambiguity radii `rho in {0.0, 0.01, 0.05, 0.10, 0.25}`.
  4. Records post-read SHA-256 hashes of every live host file and ASSERTS exact pre == post
     equality (`0` host mutations, `0` external writes, zero host paths/usernames in receipts).
  5. Provides a deterministic offline CI fallback fixture (`--fallback` or when live stores are absent).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sqlite3
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.droot_engine import (  # noqa: E402
    TwoPointSample,
    check_dro_gate_float,
    compress_2n_to_n_plus_1,
    empirical_mean_cvar,
    scalar_wasserstein_mean_cvar,
)

RADII_SWEEP: tuple[float, ...] = (0.0, 0.01, 0.05, 0.10, 0.25)

# Deterministic offline CI fallback streams (zero host path/file dependencies)
CI_FALLBACK_EV_BRIER: tuple[float, ...] = (
    0.0225, 0.0400, 0.0625, 0.0900, 0.0900, 0.0900, 0.0100, 0.0400,
    0.0625, 0.0900, 0.1225, 0.1600, 0.0225, 0.0400, 0.0900, 0.0900,
    0.2500, 0.3600, 0.0400, 0.0625, 0.0900, 0.0100, 0.0225, 0.0900,
)
CI_FALLBACK_REFLEX_RESIDUALS: tuple[float, ...] = (
    0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
    0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.1, 0.0, 0.0, 0.0, 0.0, 0.2,
)


def _sha256_file_if_exists(path: Path) -> str | None:
    if not path.is_file():
        return None
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _snapshot_ev_brier_losses(db_path: Path) -> tuple[list[float], dict[str, Any]]:
    """Copy SQLite + WAL/SHM into a `TemporaryDirectory` and read via `?mode=ro&immutable=1`."""
    if not db_path.is_file():
        losses = list(CI_FALLBACK_EV_BRIER)
        return losses, {
            "source_mode": "ci_fallback_fixture",
            "uri_flags": "mode=ro&immutable=1",
            "rows_resolved": len(losses),
            "pre_sha256": None,
            "post_sha256": None,
            "host_sha256_invariant": True,
            "stream_sha256": hashlib.sha256(json.dumps(losses).encode("utf-8")).hexdigest(),
        }

    sidecars = [db_path.parent / (db_path.name + suf) for suf in ("-wal", "-shm")]
    pre_main = _sha256_file_if_exists(db_path)
    pre_side = [_sha256_file_if_exists(sc) for sc in sidecars]

    with tempfile.TemporaryDirectory() as td:
        tmp_dir = Path(td)
        tmp_db = tmp_dir / db_path.name
        shutil.copy2(db_path, tmp_db)
        for sc in sidecars:
            if sc.is_file():
                shutil.copy2(sc, tmp_dir / sc.name)

        # Open strictly read-only immutable snapshot
        uri = f"file:{tmp_db.as_posix()}?mode=ro&immutable=1"
        con = sqlite3.connect(uri, uri=True)
        try:
            con.execute("PRAGMA query_only = ON")
            rows = con.execute(
                "SELECT predicted_p, realized_outcome FROM ev_predictions "
                "WHERE realized_outcome IS NOT NULL "
                "ORDER BY created_utc ASC, prediction_id ASC"
            ).fetchall()
        finally:
            con.close()

    post_main = _sha256_file_if_exists(db_path)
    post_side = [_sha256_file_if_exists(sc) for sc in sidecars]
    invariant = (pre_main == post_main) and (pre_side == post_side)
    if not invariant:
        raise RuntimeError("Channel-1 snapshot invariant violated: live ev_calibration.sqlite hash changed!")

    losses = [round((float(p) - float(y)) ** 2, 10) for p, y in rows]
    if len(losses) < 5:
        losses = list(CI_FALLBACK_EV_BRIER)
        mode = "ci_fallback_small_db"
    else:
        mode = "live_snapshot_ro_immutable"

    return losses, {
        "source_mode": mode,
        "uri_flags": "mode=ro&immutable=1",
        "rows_resolved": len(losses),
        "pre_sha256": pre_main,
        "post_sha256": post_main,
        "host_sha256_invariant": invariant,
        "stream_sha256": hashlib.sha256(json.dumps(losses).encode("utf-8")).hexdigest(),
    }


def _read_reflex_residuals(json_path: Path) -> tuple[list[float], dict[str, Any]]:
    """Read `reflex_ab_evidence.json` strictly read-only and assert pre/post SHA-256 equality."""
    if not json_path.is_file():
        residuals = list(CI_FALLBACK_REFLEX_RESIDUALS)
        return residuals, {
            "source_mode": "ci_fallback_fixture",
            "proposals_scanned": 0,
            "tasks_scanned": len(residuals),
            "pre_sha256": None,
            "post_sha256": None,
            "host_sha256_invariant": True,
            "stream_sha256": hashlib.sha256(json.dumps(residuals).encode("utf-8")).hexdigest(),
        }

    pre_sha = _sha256_file_if_exists(json_path)
    raw = json_path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    post_sha = _sha256_file_if_exists(json_path)
    invariant = pre_sha == post_sha
    if not invariant:
        raise RuntimeError("Channel-1 snapshot invariant violated: reflex_ab_evidence.json hash changed!")

    proposals = data.get("proposals", {})
    residuals: list[float] = []
    prop_count = 0
    if isinstance(proposals, dict):
        for key in sorted(proposals.keys()):
            prop = proposals[key]
            if not isinstance(prop, dict):
                continue
            prop_count += 1
            tasks = prop.get("tasks", [])
            if isinstance(tasks, list):
                for t in tasks:
                    if isinstance(t, dict) and isinstance(t.get("baseline"), (int, float)) and isinstance(t.get("candidate"), (int, float)):
                        # Loss residual = max(0, baseline - candidate): positive iff candidate regresses vs baseline
                        residuals.append(round(max(0.0, float(t["baseline"]) - float(t["candidate"])), 10))

    if len(residuals) < 5:
        residuals = list(CI_FALLBACK_REFLEX_RESIDUALS)
        mode = "ci_fallback_empty_tasks"
    else:
        mode = "live_read_only"

    return residuals, {
        "source_mode": mode,
        "proposals_scanned": prop_count,
        "tasks_scanned": len(residuals),
        "pre_sha256": pre_sha,
        "post_sha256": post_sha,
        "host_sha256_invariant": invariant,
        "stream_sha256": hashlib.sha256(json.dumps(residuals).encode("utf-8")).hexdigest(),
    }


def _audit_stream_ot_dro(
    stream_name: str,
    losses: list[float],
    alpha: float = 0.20,
    rho_risk: float = 2.0,
) -> dict[str, Any]:
    """Run 1-Wasserstein Mean-CVaR (`1505.05116` §7.1) and Theorem 3 `(N+1)` OT compression across radii."""
    n = len(losses)
    saa_mean, saa_cvar, saa_obj = empirical_mean_cvar(losses, alpha=alpha, rho_risk=rho_risk)
    lip = 1.0 + rho_risk / alpha

    # Construct 2N worst-case sample splits for Theorem 3 compression:
    # each sample i can stay at z_i (cost 0, loss l_i) or shift up by step_cost = 0.50,
    # with loss boosted by lip * step_cost * (0.8 + 0.1 * (i % 5))
    sweep: list[dict[str, Any]] = []
    monotone_ok = True
    prev_wc = -1.0
    prev_ot = -1.0
    all_gates_ok = True

    for rho in RADII_SWEEP:
        _, _, w_cvar = scalar_wasserstein_mean_cvar(losses, rho=rho, alpha=alpha, rho_risk=rho_risk)
        # Build feasible 2N splits respecting budget rho (uniform split alpha_plus = min(1, rho / 0.5))
        step_cost = 0.50
        a_2n = min(1.0, rho / step_cost)
        samples_2n = [
            TwoPointSample(
                sample_idx=i,
                z_plus=(losses[i] + step_cost,),
                z_minus=(losses[i],),
                l_plus=losses[i] + lip * step_cost * (0.8 + 0.1 * (i % 5)),
                l_minus=losses[i],
                c_plus=step_cost,
                c_minus=0.0,
                alpha_plus_2n=a_2n,
            )
            for i in range(n)
        ]
        exp_2n = sum(s.alpha_plus_2n * s.l_plus + (1.0 - s.alpha_plus_2n) * s.l_minus for s in samples_2n) / n
        comp = compress_2n_to_n_plus_1(samples_2n, rho=rho)

        raw_slack = comp.expected_cost - rho
        # Clamp sub-picounit float rounding only when within machine rounding of rho; positive slacks fail closed
        slack_val = 0.0 if raw_slack <= 1e-12 * max(1.0, rho) else raw_slack
        gate_ok = check_dro_gate_float(
            n_samples=n,
            dim_x=1,
            active_atoms=comp.active_atoms,
            rho=rho,
            gap=0.0,
            gap_tol=1e-6,
            transport_slack=slack_val,
        )
        if comp.expected_loss < exp_2n - 1e-12 or comp.active_atoms > n + 1 or not gate_ok:
            all_gates_ok = False
        if prev_wc > w_cvar + 1e-12 or prev_ot > comp.expected_loss + 1e-12:
            monotone_ok = False
        prev_wc = w_cvar
        prev_ot = comp.expected_loss

        sweep.append(
            {
                "rho": rho,
                "saa_mean_cvar": round(saa_obj, 8),
                "wasserstein_mean_cvar": round(w_cvar, 8),
                "ot_2n_expected_loss": round(exp_2n, 8),
                "ot_n_plus_1_expected_loss": round(comp.expected_loss, 8),
                "ot_n_plus_1_active_atoms": comp.active_atoms,
                "max_allowed_atoms": n + 1,
                "transport_cost": round(comp.expected_cost, 8),
                "gate_ok": gate_ok,
            }
        )

    return {
        "stream": stream_name,
        "n_samples": n,
        "alpha": alpha,
        "rho_risk": rho_risk,
        "saa_mean_loss": round(saa_mean, 8),
        "saa_cvar": round(saa_cvar, 8),
        "saa_mean_cvar_obj": round(saa_obj, 8),
        "monotone_in_rho": monotone_ok,
        "all_gates_ok": all_gates_ok,
        "radii_sweep": sweep,
    }


def run_channel1_audit(use_fallback: bool = False) -> dict[str, Any]:
    local_app = os.environ.get("LOCALAPPDATA", "")
    if local_app and not use_fallback:
        ev_db = Path(local_app) / "connectome" / "ev_calibration.sqlite"
        reflex_json = Path(local_app) / "connectome" / "reflex_ab_evidence.json"
    else:
        ev_db = Path("__offline_fallback_ev__.sqlite")
        reflex_json = Path("__offline_fallback_reflex__.json")

    ev_losses, ev_meta = _snapshot_ev_brier_losses(ev_db)
    reflex_losses, reflex_meta = _read_reflex_residuals(reflex_json)

    ev_audit = _audit_stream_ot_dro("ev_calibration_brier", ev_losses)
    reflex_audit = _audit_stream_ot_dro("reflex_ab_reward_residuals", reflex_losses)

    hashes_invariant = bool(ev_meta["host_sha256_invariant"] and reflex_meta["host_sha256_invariant"])
    passed = (
        hashes_invariant
        and ev_audit["monotone_in_rho"]
        and ev_audit["all_gates_ok"]
        and reflex_audit["monotone_in_rho"]
        and reflex_audit["all_gates_ok"]
    )

    return {
        "schema_version": "drootcert.channel1_connectome_audit.v1",
        "papers": ["arXiv:2608.03075", "arXiv:1505.05116"],
        "snapshot_only_ro": True,
        "external_writes": 0,
        "host_sha256_invariant": hashes_invariant,
        "gpu_vram_mib": 0,
        "ev_stream_meta": ev_meta,
        "reflex_stream_meta": reflex_meta,
        "ev_ot_dro_audit": ev_audit,
        "reflex_ot_dro_audit": reflex_audit,
        "verdict": "PASS_CHANNEL1_SNAPSHOT_AUDIT" if passed else "FAIL_CHANNEL1_AUDIT",
        "passed": passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Snapshot-only read-only Channel-1 Connectome OT-DRO audit.")
    parser.add_argument("--read-only", action="store_true", help="Assert strictly read-only execution.")
    parser.add_argument("--fallback", action="store_true", help="Force deterministic offline CI fixture.")
    parser.add_argument("--write", type=str, default="", help="Optional repo-relative output JSON path.")
    args = parser.parse_args()

    receipt = run_channel1_audit(use_fallback=args.fallback)
    text = json.dumps(receipt, indent=2) + "\n"
    if args.write:
        out_path = (REPO_ROOT / args.write).resolve()
        out_path.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if receipt["passed"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
