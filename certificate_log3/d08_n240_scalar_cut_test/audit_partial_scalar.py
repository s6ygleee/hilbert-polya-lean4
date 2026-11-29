"""Falsify the N=240 scalar Schur sufficient condition with 20 tail rows."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
VENDORED = RIEMANN/"python312"/"Lib"/"site-packages"
SCRIPTS = (RIEMANN / "lib_scripts")
for path in (VENDORED, SCRIPTS):
    sys.path.insert(0, str(path))

import numpy as np  # noqa: E402
from flint import arb, arb_mat, ctx  # noqa: E402
from audit_finite_schur import load_symmetric  # noqa: E402


def rayleigh_witness(matrix):
    size = matrix.nrows()
    midpoint = np.array([
        [float(matrix[i, j].mid()) for j in range(size)]
        for i in range(size)
    ], dtype=np.float64)
    values, vectors = np.linalg.eigh(midpoint)
    # The vector is only a candidate.  Its decimal entries are converted to
    # exact point balls and the final quotient is evaluated by Arb.
    vector = [arb(format(vectors[i, 0], ".17g")) for i in range(size)]
    column = arb_mat(size, 1, vector)
    norm2 = (column.transpose()*column)[0, 0]
    value = (column.transpose()*matrix*column)[0, 0]/norm2
    return format(values[0], ".17g"), value, [str(v) for v in vector]


def main():
    ctx.prec = 1536
    head_path = (RIEMANN/"d03_centered_head_producer"/
                 "N240_O120_p1536_affine"/"head.txt")
    head = load_symmetric(head_path)
    gram_paths = sorted(HERE.glob("rows*_*/finite_tail_gram.txt"))
    if not gram_paths:
        raise FileNotFoundError("no partial tail Gram blocks")
    gram = load_symmetric(gram_paths[0])
    for path in gram_paths[1:]:
        gram += load_symmetric(path)
    c1046 = json.loads((RIEMANN/"c1046_affine_shell_schur"/
                          "CERTIFICATE.json").read_text(encoding="utf-8"))
    d07 = json.loads((RIEMANN/"d07_k9_partitioned_tail"/
                          "CERTIFICATE.json").read_text(encoding="utf-8"))
    error = arb(c1046["transfer_error_upper"]).upper()
    beta = arb(d07["N240_tail_lower"]).lower()
    for i in range(head.nrows()):
        head[i, i] -= error
    partial_scalar = head-gram/beta
    midpoint_min, rayleigh, vector = rayleigh_witness(partial_scalar)
    checks = {
        "partial_tail_rows_only": True,
        "tail_lower_positive": beta > 0,
        "certified_negative_rayleigh": rayleigh < 0,
    }
    if not all(checks.values()):
        raise AssertionError({"checks": checks, "rayleigh": str(rayleigh)})
    witness_path = HERE/"negative_witness.txt"
    witness_path.write_text("\n".join(vector)+"\n", encoding="ascii")
    report = {
        "run": 1054,
        "status": "PASS_N240_SCALAR_SUFFICIENT_CONDITION_NO_GO",
        "head_dimension": 240,
        "tail_rows_used": [240, 280],
        "tail_lower": str(beta),
        "midpoint_min_eigenvalue": midpoint_min,
        "interval_rayleigh": str(rayleigh),
        "checks": checks,
        "scope": {
            "scalar_bound_head_minus_BstarB_over_beta_rejected": True,
            "actual_correlated_Schur_rejected": False,
            "actual_Weil_form_negative": False,
            "RH_proved": False,
        },
        "next": "Use the block-Krylov/correlated residual Feshbach certificate of C1050.",
        "hashes": {
            "head": hashlib.sha256(head_path.read_bytes()).hexdigest(),
            "partial_grams": {
                str(path.relative_to(HERE)): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in gram_paths
            },
            "witness": hashlib.sha256(witness_path.read_bytes()).hexdigest(),
        },
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
