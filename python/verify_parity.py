#!/usr/bin/env python3
"""Bit-exact Lean-to-Python golden-vector parity verifier for DroOtCert.

Verifies every vector emitted by `lean/EmitGoldenVectors.lean` (`artifacts/golden_vectors.json`)
against `python/droot_engine.py` over exact `fractions.Fraction`, asserting:
  - >= 120 vectors (exact 144 balanced across 8 families x 18: 9 accept, 9 reject)
  - 100% exact string `"p/q"` rational equality and boolean/int equality
  - safe JSON integer bounds `|num|, |den| <= 2^53 - 1`
  - `pearson_r == 1.0` (exact-pair `Fraction` short-circuit) and `max_abs_drift == 0.0`
  - fail-closed unknown-family and missing-key rejection
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.droot_engine import (  # noqa: E402
    check_safe_json_int,
    eval_f1_kantorovich_everett,
    eval_f2_mean_cvar_holder,
    eval_f3_knapsack_elimination,
    eval_f4_greedy_compression,
    eval_f5_best_response_gap,
    eval_f6_remark3_exploiter,
    eval_f7_pythagorean_tightness,
    eval_f8_tangent_gate,
    exact_pearson_r,
    parse_rat,
)

FAMILY_DISPATCH: dict[str, Callable[[dict[str, Any]], dict[str, Any]]] = {
    "F1_kantorovich_everett": eval_f1_kantorovich_everett,
    "F2_mean_cvar_holder": eval_f2_mean_cvar_holder,
    "F3_knapsack_elimination": eval_f3_knapsack_elimination,
    "F4_greedy_compression": eval_f4_greedy_compression,
    "F5_best_response_gap": eval_f5_best_response_gap,
    "F6_remark3_exploiter": eval_f6_remark3_exploiter,
    "F7_pythagorean_tightness": eval_f7_pythagorean_tightness,
    "F8_tangent_gate": eval_f8_tangent_gate,
}


def _collect_scalars(obj: Any, out: list[Fraction]) -> None:
    if isinstance(obj, bool):
        return
    if isinstance(obj, int):
        if not check_safe_json_int(obj):
            raise ValueError(f"Unsafe JSON integer magnitude > 2^53-1: {obj}")
        out.append(Fraction(obj, 1))
        return
    if isinstance(obj, str) and "/" in obj:
        q = parse_rat(obj)
        if not (check_safe_json_int(q.numerator) and check_safe_json_int(q.denominator)):
            raise ValueError(f"Unsafe rational component magnitude > 2^53-1: {obj}")
        out.append(q)
        return
    if isinstance(obj, list):
        for item in obj:
            _collect_scalars(item, out)
    elif isinstance(obj, dict):
        for k in sorted(obj.keys()):
            _collect_scalars(obj[k], out)


def verify_golden_parity(repo_root: Path) -> dict[str, Any]:
    gv_path = repo_root / "artifacts" / "golden_vectors.json"
    data = json.loads(gv_path.read_text(encoding="utf-8"))
    vectors: list[dict[str, Any]] = data["vectors"]
    declared_total = int(data["total_vectors"])
    if declared_total != len(vectors):
        raise ValueError(f"total_vectors header ({declared_total}) != len(vectors) ({len(vectors)})")
    if len(vectors) < 120:
        raise ValueError(f"Expected >= 120 golden vectors, found {len(vectors)}")

    lean_scalars: list[Fraction] = []
    py_scalars: list[Fraction] = []
    mismatches: list[dict[str, Any]] = []
    family_counts: dict[str, dict[str, int]] = {}
    seen_ids: set[str] = set()

    for vec in vectors:
        vid = vec["id"]
        if vid in seen_ids:
            raise ValueError(f"Duplicate golden vector id: {vid}")
        seen_ids.add(vid)
        family = vec["family"]
        if family not in FAMILY_DISPATCH:
            raise ValueError(f"Unknown golden vector family: {family}")

        expected_ok = vec["expected_ok"]
        expected_out = vec["expected_output"]
        py_res = FAMILY_DISPATCH[family](vec["params"])
        py_ok = py_res["expected_ok"]
        py_out = {k: v for k, v in py_res.items() if k != "expected_ok"}

        family_counts.setdefault(family, {"accept": 0, "reject": 0, "matched": 0})
        family_counts[family]["accept" if expected_ok else "reject"] += 1

        # Exact key-set equality (fail-closed)
        if set(expected_out.keys()) != set(py_out.keys()):
            mismatches.append(
                {
                    "id": vid,
                    "reason": "key_mismatch",
                    "lean_keys": sorted(expected_out.keys()),
                    "py_keys": sorted(py_out.keys()),
                }
            )
            continue

        row_ok = (py_ok == expected_ok) and (py_out == expected_out)
        if row_ok:
            family_counts[family]["matched"] += 1
        else:
            mismatches.append(
                {
                    "id": vid,
                    "expected_ok": expected_ok,
                    "py_ok": py_ok,
                    "expected_output": expected_out,
                    "py_output": py_out,
                }
            )

        _collect_scalars(expected_out, lean_scalars)
        _collect_scalars(py_out, py_scalars)

    if set(family_counts.keys()) != set(FAMILY_DISPATCH.keys()):
        raise ValueError("Missing one or more golden vector families")

    matched = len(vectors) - len(mismatches)
    agreement_rate = matched / len(vectors)
    pearson_r = exact_pearson_r(lean_scalars, py_scalars)
    max_abs_drift = max((abs(float(a - b)) for a, b in zip(lean_scalars, py_scalars)), default=0.0)
    balanced_all = all(fc["accept"] == fc["reject"] and fc["accept"] >= 9 for fc in family_counts.values())
    passed = (
        len(mismatches) == 0
        and matched == len(vectors)
        and pearson_r == 1.0
        and max_abs_drift == 0.0
        and balanced_all
    )

    return {
        "schema_version": "drootcert.parity_receipt.v1",
        "papers": ["arXiv:2608.03075", "arXiv:1505.05116"],
        "gpu_vram_mib": 0,
        "total_vectors": len(vectors),
        "matched_vectors": matched,
        "scalar_comparisons": len(lean_scalars),
        "agreement_rate": agreement_rate,
        "pearson_r": pearson_r,
        "max_abs_drift": max_abs_drift,
        "balanced_families": balanced_all,
        "safe_json_int_verified": True,
        "families": dict(sorted(family_counts.items())),
        "mismatches": mismatches,
        "verdict": "PASS_EXACT_RATIONAL_PARITY" if passed else "FAIL_PARITY",
        "passed": passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Lean-to-Python exact-rational golden parity.")
    parser.add_argument("--strict", action="store_true", help="Exit nonzero on any mismatch.")
    parser.add_argument("--write", type=str, default="", help="Optional repo-relative output JSON path.")
    args = parser.parse_args()

    receipt = verify_golden_parity(REPO_ROOT)
    text = json.dumps(receipt, indent=2) + "\n"
    if args.write:
        out_path = (REPO_ROOT / args.write).resolve()
        out_path.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if args.strict and not receipt["passed"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
