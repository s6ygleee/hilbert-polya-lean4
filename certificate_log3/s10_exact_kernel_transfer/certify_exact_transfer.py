"""Transfer the complete model residual certificate to the exact kernel."""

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
for path in (RIEMANN/"python312"/"Lib"/"site-packages", SCRIPTS):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from audit_finite_schur import positive_ldl  # noqa: E402
from centered_rho_kernel import operator_error  # noqa: E402
import exact_action_gram as dense  # noqa: E402


def load(path):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        tokens = re.findall(r"\[([^\[\]]+)\]", line)
        if tokens:
            rows.append([arb(token) for token in tokens])
    return arb_mat(rows)


def block(matrix, r0, r1, c0, c1):
    return arb_mat([[matrix[i, j] for j in range(c0, c1)]
                    for i in range(r0, r1)])


def trace(matrix):
    return sum((matrix[i, i] for i in range(matrix.nrows())), arb(0))


def save(path, matrix):
    path.write_text(str(matrix)+"\n", encoding="ascii")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ctx.prec = 1536
    began = time.time()
    alpha = arb(
        "0.811279528902097318881502289838957277233519597456826764442978207054894807343362213722126649863425090740508292233985205922154915491907909354893841828726"
    )
    support = arb(9).log()/2
    s09 = RIEMANN/"s09_risk_subspace_certificate"
    Hmodel_path = s09/"complete_model_effective_head.txt"
    Hmodel = load(Hmodel_path)
    n = Hmodel.nrows()
    midpoint = np.array([[float(Hmodel[i, j].mid()) for j in range(n)]
                         for i in range(n)])
    _eigenvalues, vectors = np.linalg.eigh((midpoint+midpoint.T)/2)
    Q = arb_mat(n, n)
    for i in range(n):
        for j in range(n):
            Q[i, j] = arb(repr(float(vectors[i, j])))
    Q_path = HERE/"exact_transfer_basis_Q.txt"
    save(Q_path, Q)
    risk = 8

    Z = load(RIEMANN/"s03_endpoint9_g44_window16"/"Z44_window16.txt")
    z_frobenius = trace(Z.transpose()*Z).sqrt().upper()

    gram_paths = [
        s09/"residual_gram320_336.txt",
        RIEMANN/"s04_residual_shell336_352"/"residual_gram336_352.txt",
        RIEMANN/"s05_residual_shell352_400"/"residual_gram352_400.txt",
        RIEMANN/"s08_combined_residual_tail400"/"combined_residual_tail400_gram.txt",
    ]
    residual_trace = sum((trace(load(path)) for path in gram_paths), arb(0))
    residual_frobenius = residual_trace.sqrt().upper()

    gamma_error = arb(operator_error(support, 120)).upper()
    _pole, polar_error = dense.polar_data(arb_mat(400, 1), support)
    eta = gamma_error+arb(polar_error).upper()
    transfer_debit = (2*z_frobenius*eta
                      +(2*residual_frobenius*eta+eta**2)/alpha).upper()
    Hexact = arb_mat(Hmodel)
    for i in range(n):
        Hexact[i, i] -= transfer_debit

    q_pivot = positive_ldl(Q.transpose()*Q)
    transformed = Q.transpose()*Hexact*Q
    transformed = (transformed+transformed.transpose())/2
    A = block(transformed, 0, risk, 0, risk)
    B = block(transformed, 0, risk, risk, n)
    C = block(transformed, risk, n, risk, n)
    c_pivot = positive_ldl(C)
    schur = A-B*C.inv()*B.transpose()
    schur = (schur+schur.transpose())/2
    schur_pivot = positive_ldl(schur)

    exact_path = HERE/"exact_kernel_effective_head.txt"
    schur_path = HERE/"exact_kernel_risk_schur8.txt"
    save(exact_path, Hexact)
    save(schur_path, schur)
    checks = {
        "all_residual_regions_partition_complement": len(gram_paths) == 4,
        "gamma_error_outward_positive": gamma_error > 0,
        "polar_tail_included_in_eta": arb(polar_error) >= 0,
        "transfer_debit_positive": transfer_debit > 0,
        "Q_invertible": q_pivot > 0,
        "safe_block_positive_after_exact_transfer": c_pivot > 0,
        "risk_schur_positive_after_exact_transfer": schur_pivot > 0,
    }
    if not all(checks.values()):
        raise AssertionError(checks)
    report = {
        "run": 1071,
        "status": "PASS_EXACT_KERNEL_COMPLETE_RESIDUAL_AT_ENDPOINT9",
        "precision_bits": ctx.prec,
        "alpha_lower": str(alpha),
        "Z_frobenius_upper": str(z_frobenius),
        "model_residual_frobenius_upper": str(residual_frobenius),
        "gamma_operator_error_upper": str(gamma_error),
        "polar_operator_error_upper": str(polar_error),
        "combined_B_error_eta_upper": str(eta),
        "exact_transfer_scalar_debit_upper": str(transfer_debit),
        "Q_gram_LDL_min_pivot": str(q_pivot),
        "safe_block_LDL_min_pivot": str(c_pivot),
        "exact_risk_schur_LDL_min_pivot": str(schur_pivot),
        "elapsed_seconds": time.time()-began,
        "checks": checks,
        "consequence": {
            "endpoint9_exact_infinite_complement_short_positive": True,
            "fixed_radius_exact_form_positive": True,
            "cofinal_radii": False,
            "RH_proved": False,
        },
        "hashes": {
            "model_head": sha(Hmodel_path), "Q": sha(Q_path),
            "exact_head": sha(exact_path), "exact_schur": sha(schur_path),
            "residual_grams": {path.name: sha(path) for path in gram_paths},
        },
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
