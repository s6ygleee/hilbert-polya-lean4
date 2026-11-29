"""Rigorous risk-subspace Schur certificate for the ill-conditioned head."""

from __future__ import annotations

import hashlib
import json
import re
import sys
import time
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
SCRIPTS = (RIEMANN / "lib_scripts")
for path in (RIEMANN / "python312" / "Lib" / "site-packages", SCRIPTS):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from audit_finite_schur import positive_ldl  # noqa: E402


def load_rectangular(path):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        tokens = re.findall(r"\[([^\[\]]+)\]", line)
        if tokens:
            rows.append([arb(token) for token in tokens])
    return arb_mat(rows)


def block(matrix, r0, r1, c0, c1):
    return arb_mat([[matrix[i, j] for j in range(c0, c1)]
                    for i in range(r0, r1)])


def save(path, matrix):
    path.write_text(str(matrix)+"\n", encoding="ascii")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ctx.prec = 1536
    began = time.time()
    risk = 8
    source = (RIEMANN/"s08_combined_residual_tail400"
              /"effective_after_combined_tail400.txt")
    H = load_rectangular(source)
    n = H.nrows()

    # Complete the model residual by paying the trial-window rows 320..335.
    s03 = RIEMANN/"s03_endpoint9_g44_window16"
    B0 = load_rectangular(s03/"B320_336_by_320.txt")
    C0 = load_rectangular(s03/"C0_320_336.txt")
    Z0 = load_rectangular(s03/"Z44_window16.txt")
    alpha = arb(
        "0.811279528902097318881502289838957277233519597456826764442978207054894807343362213722126649863425090740508292233985205922154915491907909354893841828726"
    )
    window_residual = B0-C0*Z0
    window_gram = window_residual.transpose()*window_residual
    H -= window_gram/alpha
    complete_path = HERE/"complete_model_effective_head.txt"
    window_path = HERE/"residual_gram320_336.txt"
    save(complete_path, H)
    save(window_path, window_gram)

    # Approximation is used only to select a basis.  Every sign below is
    # recomputed with interval congruence and interval Schur algebra.
    midpoint = np.array([[float(H[i, j].mid()) for j in range(n)]
                         for i in range(n)])
    _eigenvalues, vectors = np.linalg.eigh((midpoint+midpoint.T)/2)
    Q = arb_mat(n, n)
    max_imaginary = arb(0)
    for new_column in range(n):
        for row in range(n):
            # The decimal is an exact point used only as a congruence basis.
            Q[row, new_column] = arb(repr(float(vectors[row, new_column])))

    qgram = Q.transpose()*Q
    q_pivot = positive_ldl(qgram)
    transformed = Q.transpose()*H*Q
    transformed = (transformed+transformed.transpose())/2
    A = block(transformed, 0, risk, 0, risk)
    B = block(transformed, 0, risk, risk, n)
    C = block(transformed, risk, n, risk, n)
    c_pivot = positive_ldl(C)
    schur = A-B*C.inv()*B.transpose()
    schur = (schur+schur.transpose())/2
    schur_pivot = positive_ldl(schur)

    q_path = HERE/"risk_basis_Q.txt"
    transformed_path = HERE/"transformed_head.txt"
    schur_path = HERE/"risk_schur8.txt"
    save(q_path, Q)
    save(transformed_path, transformed)
    save(schur_path, schur)
    checks = {
        "Q_invertible_by_positive_gram": q_pivot > 0,
        "safe_312_block_positive": c_pivot > 0,
        "risk_8_schur_positive": schur_pivot > 0,
        "congruence_dimension_complete": Q.nrows() == n and Q.ncols() == n,
    }
    if not all(checks.values()):
        raise AssertionError(checks)
    report = {
        "run": 1070,
        "status": "PASS_RISK_SUBSPACE_COMBINED_TAIL_HEAD_POSITIVE",
        "precision_bits": ctx.prec,
        "dimension": n,
        "risk_dimension": risk,
        "trial_window_residual_paid": [320, 336],
        "elapsed_seconds": time.time()-began,
        "max_approximate_eigenvector_imaginary_part": str(max_imaginary),
        "Q_gram_LDL_min_pivot": str(q_pivot),
        "safe_block_LDL_min_pivot": str(c_pivot),
        "risk_schur_LDL_min_pivot": str(schur_pivot),
        "checks": checks,
        "proof": (
            "Q is invertible; Q^T H Q has positive safe block and positive "
            "risk Schur complement; hence H is positive by congruence"
        ),
        "scope": {
            "polar_tail_added": False,
            "fixed_radius_complete": False,
            "RH_proved": False,
        },
        "hashes": {
            "source": sha(source), "Q": sha(q_path),
            "window_residual_gram": sha(window_path),
            "complete_model_head": sha(complete_path),
            "transformed": sha(transformed_path), "schur": sha(schur_path)},
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
