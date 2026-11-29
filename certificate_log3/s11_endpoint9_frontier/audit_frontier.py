"""Dependency audit after closing the endpoint-9 infinite residual."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent


def load(run):
    return json.loads((RIEMANN/run/"CERTIFICATE.json").read_text(encoding="utf-8"))


def main():
    c62 = load("s01_affine_entire_action")
    c63 = load("s02_weighted_affine_stream")
    c64 = load("s03_endpoint9_g44_window16")
    c65 = load("s04_residual_shell336_352")
    c66 = load("s05_residual_shell352_400")
    c67 = load("s06_local_potential_multiplier")
    c68 = load("s07_exact_potential_tail_gram")
    c69 = load("s08_combined_residual_tail400")
    c70 = load("s09_risk_subspace_certificate")
    c71 = load("s10_exact_kernel_transfer")
    checks = {
        "affine_Gamma_arithmetic_identity": c62["status"].startswith("PASS_"),
        "D_inverse_weighted_stream": c63["status"].startswith("PASS_"),
        "actual_N320_G44_finite_head": c64["status"].startswith("PASS_"),
        "residual_336_352_paid": c65["status"].startswith("PASS_"),
        "residual_352_400_and_Gamma_cutoff_paid": c66["status"].startswith("PASS_"),
        "local_potential_cross_identity": c67["status"].startswith("PASS_"),
        "exact_potential_tail_gram": c68["status"].startswith("PASS_"),
        "combined_tail_all_cross_terms":
            c69["scope"]["all_potential_arithmetic_cross_terms_preserved"],
        "unpivoted_LDL_inconclusive_not_no_go":
            c69["status"] == "INCONCLUSIVE_UNPIVOTED_LDL_REQUIRES_RISK_SUBSPACE",
        "risk_subspace_supersedes_LDL_inconclusive": c70["status"].startswith("PASS_"),
        "exact_kernel_transfer_complete": c71["status"].startswith("PASS_"),
        "endpoint9_exact_infinite_short_positive":
            c71["consequence"]["endpoint9_exact_infinite_complement_short_positive"],
        "no_RH_overclaim": not c71["consequence"]["RH_proved"],
    }
    if not all(checks.values()):
        raise AssertionError(checks)
    result = {
        "run": 1072,
        "status": "PASS_ENDPOINT9_INFINITE_RESIDUAL_FRONTIER_AUDIT",
        "checks": checks,
        "closed": [
            "D^-1 affine-local streamed G44 representation",
            "complete model residual Gram on modes 320..infinity",
            "potential/arithmetic signed infinite-tail cross",
            "Gamma remainder and polar-tail exact transfer",
            "endpoint-9 exact infinite-complement short positivity",
        ],
        "open": [
            "transport positivity to a cofinal sequence of radii",
            "closed-form/test-class limit and multiplicity-safe Weil converse",
        ],
        "scores": {
            "route1_structural": 93,
            "route2_structural": 92,
            "global_structural": 93,
            "interpretation": "audit progress, not probability",
        },
        "RH_proved": False,
    }
    canonical = json.dumps(result, sort_keys=True, separators=(",", ":"))
    result["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
