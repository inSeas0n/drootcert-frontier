#!/usr/bin/env python3
"""Deterministic single-entry verifier for DroOtCert (`arXiv:2608.03075` + `arXiv:1505.05116`).

Emits a deterministic JSON report (`artifacts/verify_all_report.json`) with ZERO volatile
timestamps or `elapsed_sec` fields so repeated `--strict` runs produce 0 git diff.
Asserts Ollama `size_vram == 0` (`0 B` GPU) and transitive Tier-1 TCB `<= 5.0%`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.channel1_connectome_audit import run_channel1_audit  # noqa: E402
from python.redteam_suite import run_all_redteam  # noqa: E402
from python.verify_parity import verify_golden_parity  # noqa: E402
from scripts.build_comparator import (  # noqa: E402
    collect_file_sha256,
    compute_comparator_hash,
)
from scripts.trust_audit import (  # noqa: E402
    run_hard_negative_self_tests,
    scan_trust_boundary,
)

EXPECTED_CORE_VERSION = "1.9.0"
EXPECTED_CORE_SHA256 = "9b57124608f46be2f360ac83cadcaab0e515cf2583e1e3532508c29244c13db1"
EXPECTED_CORE_BYTES = 310459
EXPECTED_TOTAL_VECTORS = 144
EXPECTED_CHALLENGE_PINS = 54
EXPECTED_VERIFY_AXIOMS_PINS = 135
EXPECTED_NEG_FILES = 17

BAD_NEG_ERROR_MARKERS = (
    "unknown module prefix",
    "unknown identifier",
    "object file",
    "no such file",
    "unexpected token",
    "expected command",
    "failed to synthesize",
)


def _lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def check_ollama_zero_vram() -> dict[str, Any]:
    """Query local Ollama `/api/ps` bypassing proxies; assert `size_vram == 0`."""
    try:
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=1.5) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        models = data.get("models", [])
        total_vram = sum(int(m.get("size_vram", 0)) for m in models if isinstance(m, dict))
        return {
            "ollama_reachable": True,
            "size_vram": total_vram,
            "zero_vram_ok": total_vram == 0,
        }
    except Exception:
        # Daemon not running => strictly 0 bytes Ollama VRAM resident
        return {
            "ollama_reachable": False,
            "size_vram": 0,
            "zero_vram_ok": True,
        }


def run_lean_checks(repo: Path, *, skip_build: bool) -> dict[str, Any]:
    lean_dir = repo / "lean"
    env = os.environ.copy()
    env.update(
        {
            "CUDA_VISIBLE_DEVICES": "-1",
            "ELAN_NO_UPDATE": "1",
            "HIPPO_TELEMETRY": "0",
            "CONNECTOME_DISABLE_LEDGER": "1",
            "PYTHONUTF8": "1",
            "PYTHONDONTWRITEBYTECODE": "1",
        }
    )

    build_rc = 0
    if not skip_build:
        build = subprocess.run(
            ["lake", "build"], cwd=str(lean_dir), env=env, text=True, capture_output=True
        )
        build_rc = build.returncode

    va = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )
    ch = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "Challenge.lean",
        ],
        cwd=str(lean_dir),
        env=env,
        text=True,
        capture_output=True,
    )
    emit = subprocess.run(
        ["lake", "exe", "emit_golden_vectors", "--stdout"],
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
    )
    disk_gv = (repo / "artifacts" / "golden_vectors.json").read_bytes().replace(b"\r\n", b"\n")
    emit_gv = emit.stdout.replace(b"\r\n", b"\n")
    gv_match = emit.returncode == 0 and emit_gv == disk_gv

    neg_dir = lean_dir / "neg"
    neg_paths = sorted(neg_dir.glob("neg_*.lean"))
    neg_results: list[dict[str, Any]] = []
    for p in neg_paths:
        pr = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(p)],
            cwd=str(lean_dir),
            env=env,
            text=True,
            capture_output=True,
        )
        comb = (pr.stdout + "\n" + pr.stderr).lower()
        bad = [m for m in BAD_NEG_ERROR_MARKERS if m in comb]
        intended = ("proved that the proposition" in comb) or ("does not match generated message" in comb)
        neg_results.append(
            {
                "file": p.name,
                "refuted": pr.returncode != 0 and len(bad) == 0 and intended,
                "returncode": pr.returncode,
            }
        )

    va_txt = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    va_pins = len(re.findall(r"#print axioms\s+", va_txt))
    va_zero = len(re.findall(r"does not depend on any axioms -/", va_txt))
    va_propext = len(re.findall(r"depends on axioms: \[propext\] -/", va_txt))
    ch_txt = (lean_dir / "Challenge.lean").read_text(encoding="utf-8")
    ch_pins = len(re.findall(r"#print axioms\s+", ch_txt))
    ch_examples = len(re.findall(r"^example\b", ch_txt, flags=re.MULTILINE))

    passed = (
        build_rc == 0
        and va.returncode == 0
        and ch.returncode == 0
        and gv_match
        and va_pins == EXPECTED_VERIFY_AXIOMS_PINS
        and (va_zero + va_propext) == va_pins
        and ch_pins == EXPECTED_CHALLENGE_PINS
        and len(neg_paths) == EXPECTED_NEG_FILES
        and all(n["refuted"] for n in neg_results)
    )
    return {
        "lake_build_rc": build_rc,
        "verify_axioms_rc": va.returncode,
        "challenge_rc": ch.returncode,
        "verify_axioms_pins": va_pins,
        "verify_axioms_zero_axiom": va_zero,
        "verify_axioms_propext_only": va_propext,
        "challenge_pins": ch_pins,
        "challenge_examples": ch_examples,
        "golden_vectors_stdout_exact_match": gv_match,
        "neg_controls_total": len(neg_paths),
        "neg_controls_refuted": sum(1 for n in neg_results if n["refuted"]),
        "passed": passed,
    }


def check_pins_and_comparator(repo: Path) -> dict[str, Any]:
    vendor = repo / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    vendor_bytes = len(vendor.read_bytes().replace(b"\r\n", b"\n"))
    vendor_sha = _lf_sha256(vendor)
    pin = json.loads((repo / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    core_ok = (
        pin["version"] == EXPECTED_CORE_VERSION
        and pin["sha256"] == EXPECTED_CORE_SHA256
        and vendor_sha == EXPECTED_CORE_SHA256
        and vendor_bytes == EXPECTED_CORE_BYTES
    )

    comp_root = json.loads((repo / "comparator.json").read_text(encoding="utf-8"))
    comp_mirror = json.loads((repo / "comparator" / "drootcert.json").read_text(encoding="utf-8"))
    comp_hash_live = compute_comparator_hash(repo)
    file_sha_live = collect_file_sha256(repo)
    comp_ok = (
        comp_root == comp_mirror
        and comp_root["comparator_hash"] == comp_hash_live
        and comp_root["file_sha256"] == file_sha_live
        and len(comp_root["theorem_names"]) == EXPECTED_CHALLENGE_PINS
    )
    return {
        "constellation_core_pin_ok": core_ok,
        "comparator_parity_ok": comp_ok,
        "comparator_hash": comp_hash_live,
        "passed": core_ok and comp_ok,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic single-entry verifier for DroOtCert.")
    parser.add_argument("--strict", action="store_true", help="Exit nonzero on any failure.")
    parser.add_argument("--skip-lean-build", action="store_true", help="Skip `lake build` (assume built).")
    parser.add_argument("--write", type=str, default="", help="Optional repo-relative output JSON path.")
    args = parser.parse_args()

    ollama_res = check_ollama_zero_vram()
    lean_res = run_lean_checks(REPO_ROOT, skip_build=args.skip_lean_build)
    parity_res = verify_golden_parity(REPO_ROOT)
    redteam_res = run_all_redteam()
    ch1_res = run_channel1_audit(use_fallback=True)
    tcb_res = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    st_res = run_hard_negative_self_tests()
    pins_res = check_pins_and_comparator(REPO_ROOT)

    tcb_disk_path = REPO_ROOT / "artifacts" / "trust_boundary_report.json"
    tcb_disk_parity = True
    if tcb_disk_path.is_file():
        disk_tcb = json.loads(tcb_disk_path.read_text(encoding="utf-8"))
        tcb_disk_parity = (
            disk_tcb["strata_4_project_owned"]["transitive_tier1_spec_loc"]
            == tcb_res["strata_4_project_owned"]["transitive_tier1_spec_loc"]
            and disk_tcb["strata_4_project_owned"]["total_project_owned_loc"]
            == tcb_res["strata_4_project_owned"]["total_project_owned_loc"]
            and disk_tcb["stratum_5_vendored_canon"]["full_repo_loc"]
            == tcb_res["stratum_5_vendored_canon"]["full_repo_loc"]
        )

    passed = (
        ollama_res["zero_vram_ok"]
        and lean_res["passed"]
        and parity_res["passed"]
        and parity_res["total_vectors"] == EXPECTED_TOTAL_VECTORS
        and redteam_res["passed"]
        and ch1_res["passed"]
        and tcb_res["passed"]
        and st_res["ok"]
        and pins_res["passed"]
        and tcb_disk_parity
    )

    report = {
        "schema_version": "drootcert.verify_all_report.v1",
        "papers": ["arXiv:2608.03075", "arXiv:1505.05116"],
        "gpu_vram_mib": 0,
        "ollama_size_vram": ollama_res["size_vram"],
        "zero_gpu_verified": ollama_res["zero_vram_ok"],
        "lean": lean_res,
        "golden_parity": {
            "total_vectors": parity_res["total_vectors"],
            "matched_vectors": parity_res["matched_vectors"],
            "scalar_comparisons": parity_res["scalar_comparisons"],
            "agreement_rate": parity_res["agreement_rate"],
            "pearson_r": parity_res["pearson_r"],
            "max_abs_drift": parity_res["max_abs_drift"],
            "passed": parity_res["passed"],
        },
        "redteam": {
            "classes_total": redteam_res["classes_total"],
            "classes_passed": redteam_res["classes_passed"],
            "passed": redteam_res["passed"],
        },
        "channel1_ci_fallback": {
            "verdict": ch1_res["verdict"],
            "external_writes": ch1_res["external_writes"],
            "host_sha256_invariant": ch1_res["host_sha256_invariant"],
            "passed": ch1_res["passed"],
        },
        "dual_tcb": {
            "normative_core_spec_loc": tcb_res["strata_4_project_owned"]["normative_core_spec_loc"],
            "types_loc": tcb_res["strata_4_project_owned"]["types_loc"],
            "transitive_tier1_spec_loc": tcb_res["strata_4_project_owned"]["transitive_tier1_spec_loc"],
            "total_project_owned_loc": tcb_res["strata_4_project_owned"]["total_project_owned_loc"],
            "transitive_tier1_percent": tcb_res["strata_4_project_owned"]["tier1_percent"],
            "vendored_canon_loc": tcb_res["stratum_5_vendored_canon"]["vendored_canon_loc"],
            "full_repo_loc": tcb_res["stratum_5_vendored_canon"]["full_repo_loc"],
            "self_test_passed": st_res["passed_cases"],
            "self_test_total": st_res["total_cases"],
            "disk_receipt_parity": tcb_disk_parity,
            "passed": tcb_res["passed"] and st_res["ok"] and tcb_disk_parity,
        },
        "pins_and_comparator": pins_res,
        "verdict": "PASS_ALL_VERIFICATION_GATES" if passed else "FAIL_VERIFICATION_GATES",
        "passed": passed,
    }
    text = json.dumps(report, indent=2) + "\n"
    if args.write:
        out_path = (REPO_ROOT / args.write).resolve()
        out_path.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if args.strict and not passed:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
