"""Certify the exact finite correlated shell 240..279 over the N=240 head."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
VENDORED = RIEMANN/"python312"/"Lib"/"site-packages"
D04 = RIEMANN/"d04_rectangular_tail_coupling"
SCRIPTS = (RIEMANN / "lib_scripts")
for path in (VENDORED, D04, SCRIPTS):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from audit_finite_schur import load_symmetric, positive_ldl  # noqa: E402
from produce_tail_coupling import (  # noqa: E402
    BRANCHES, affine_selected, centered_coefficients, centered_gamma_column,
    columns_to_matrix, dense, operator_error, potential_entry,
)


def selected_block(start, stop, order, support):
    modes = list(range(start, stop))
    degrees = [2*j+1 for j in modes]
    maximum = max(degrees)
    block = arb_mat(len(modes), len(modes))
    for i, m in enumerate(degrees):
        for j, n in enumerate(degrees):
            block[i, j] = potential_entry(m, n)

    centered = centered_coefficients(support, order)
    for j, n in enumerate(degrees):
        basis = [arb(0) for _ in range(n+1)]
        basis[n] = arb(1)
        image = centered_gamma_column(basis, support, centered)
        for i, m in enumerate(degrees):
            if m < len(image):
                block[i, j] += image[m]

    for number, prime in BRANCHES:
        shift = arb(number).log()/(2*support)
        weight = arb(prime).log()/arb(number).sqrt()
        scale = 1-shift
        minus = columns_to_matrix(
            affine_selected(degrees, scale, -shift), maximum+1)
        plus = columns_to_matrix(
            affine_selected(degrees, scale, shift), maximum+1)
        block -= weight*scale*(minus.transpose()*plus+plus.transpose()*minus)

    dummy = arb_mat(stop, 1)
    pole, polar_error = dense.polar_data(dummy, support)
    for i, mode_i in enumerate(modes):
        for j, mode_j in enumerate(modes):
            block[i, j] -= 2*support*pole[mode_i, 0]*pole[mode_j, 0]
    constant = -support.log()-(2*arb.pi()).log()-arb.const_euler()
    for i, degree in enumerate(degrees):
        block[i, i] += dense.ball(dense.harmonic(degree))+constant
    return (block+block.transpose())/2, polar_error


def main():
    ctx.prec = 1536
    support = arb(9).log()/2
    head_path = (RIEMANN/"d03_centered_head_producer"/
                 "N240_O120_p1536_affine"/"head.txt")
    b1_path = (RIEMANN/"d08_n240_scalar_cut_test"/"rows240_260"/"coupling.txt")
    b2_path = (RIEMANN/"d08_n240_scalar_cut_test"/"rows260_280"/"coupling.txt")
    A = load_symmetric(head_path)
    # coupling.txt is rectangular, so use the producer function's parser-free
    # row extraction from the stored Arb syntax.
    import re
    def load_rectangular(path):
        rows = []
        for line in path.read_text(encoding="ascii").splitlines():
            tokens = re.findall(r"\[([^\[\]]+)\]", line)
            if tokens:
                rows.append([arb(token) for token in tokens])
        return rows
    B = arb_mat(load_rectangular(b1_path)+load_rectangular(b2_path))
    C, polar_error = selected_block(240, 280, 120, support)
    error = operator_error(support, 120).upper()+polar_error.upper()
    for i in range(A.nrows()):
        A[i, i] -= error
    for i in range(C.nrows()):
        C[i, i] -= error
    c_pivot = positive_ldl(C)
    schur = A-B.transpose()*C.inv()*B
    schur_pivot = positive_ldl(schur)

    HERE.mkdir(parents=True, exist_ok=True)
    c_path, s_path = HERE/"C240_280.txt", HERE/"schur240_from280.txt"
    c_path.write_text(str(C)+"\n", encoding="ascii")
    s_path.write_text(str(schur)+"\n", encoding="ascii")
    checks = {
        "shell_C_positive": c_pivot > 0,
        "correlated_Schur_positive": schur_pivot > 0,
        "same_cut_coupling_dimensions": B.nrows() == 40 and B.ncols() == 240,
    }
    if not all(checks.values()):
        raise AssertionError(checks)
    report = {
        "run": 1055,
        "status": "PASS_CORRELATED_SHELL_240_280",
        "checks": checks,
        "head_dimension": 240,
        "shell_dimension": 40,
        "C_LDL_min_pivot": str(c_pivot),
        "Schur_LDL_min_pivot": str(schur_pivot),
        "operator_error_debit": str(error),
        "scope": {
            "finite_N280_correlated_short_positive": True,
            "infinite_complement_short_positive": False,
            "cofinal_radii": False,
            "RH_proved": False,
        },
        "hashes": {
            "C": hashlib.sha256(c_path.read_bytes()).hexdigest(),
            "Schur": hashlib.sha256(s_path.read_bytes()).hexdigest(),
        },
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
