"""Extend the correlated finite proof island from N=280 to N=320."""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
for path in (RIEMANN/"python312"/"Lib"/"site-packages",
             RIEMANN/"d09_correlated_shell_240_280",
             RIEMANN / "lib_scripts"):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from audit_finite_schur import load_symmetric, positive_ldl  # noqa: E402
from audit_correlated_shell import selected_block  # noqa: E402


def load_rectangular(path):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        tokens = re.findall(r"\[([^\[\]]+)\]", line)
        if tokens:
            rows.append([arb(token) for token in tokens])
    return rows


def assemble(top, coupling, bottom):
    n, m = top.nrows(), bottom.nrows()
    result = arb_mat(n+m, n+m)
    for i in range(n):
        for j in range(n):
            result[i, j] = top[i, j]
    for i in range(m):
        for j in range(n):
            result[n+i, j] = coupling[i, j]
            result[j, n+i] = coupling[i, j]
        for j in range(m):
            result[n+i, n+j] = bottom[i, j]
    return result


def main():
    ctx.prec = 1536
    support = arb(9).log()/2
    head_path = (RIEMANN/"d03_centered_head_producer"/
                 "N240_O120_p1536_affine"/"head.txt")
    A240 = load_symmetric(head_path)
    cert1055 = json.loads((RIEMANN/"d09_correlated_shell_240_280"/
                           "CERTIFICATE.json").read_text(encoding="utf-8"))
    error = arb(cert1055["operator_error_debit"]).upper()
    for i in range(240):
        A240[i, i] -= error
    old_B = arb_mat(
        load_rectangular(RIEMANN/"d08_n240_scalar_cut_test"/
                         "rows240_260"/"coupling.txt")+
        load_rectangular(RIEMANN/"d08_n240_scalar_cut_test"/
                         "rows260_280"/"coupling.txt")
    )
    old_C = load_symmetric(RIEMANN/"d09_correlated_shell_240_280"/
                           "C240_280.txt")
    A280 = assemble(A240, old_B, old_C)

    B = arb_mat(
        load_rectangular(HERE/"rows280_300"/"coupling.txt")+
        load_rectangular(HERE/"rows300_320"/"coupling.txt")
    )
    C, _polar_error = selected_block(280, 320, 120, support)
    for i in range(40):
        C[i, i] -= error
    c_pivot = positive_ldl(C)
    schur = A280-B.transpose()*C.inv()*B
    schur_pivot = positive_ldl(schur)
    full320 = assemble(A280, B, C)

    c_path, s_path, f_path = (HERE/"C280_320.txt",
                              HERE/"schur280_from320.txt",
                              HERE/"full320_lower.txt")
    c_path.write_text(str(C)+"\n", encoding="ascii")
    s_path.write_text(str(schur)+"\n", encoding="ascii")
    f_path.write_text(str(full320)+"\n", encoding="ascii")
    checks = {
        "shell_C_positive": c_pivot > 0,
        "correlated_Schur_positive": schur_pivot > 0,
        "same_cut_coupling_dimensions": B.nrows() == 40 and B.ncols() == 280,
    }
    if not all(checks.values()):
        raise AssertionError(checks)
    report = {
        "run": 1056,
        "status": "PASS_CORRELATED_SHELL_280_320",
        "checks": checks,
        "head_dimension": 280,
        "shell_dimension": 40,
        "C_LDL_min_pivot": str(c_pivot),
        "Schur_LDL_min_pivot": str(schur_pivot),
        "operator_error_debit": str(error),
        "scope": {
            "finite_N320_correlated_short_positive": True,
            "infinite_complement_short_positive": False,
            "cofinal_radii": False,
            "RH_proved": False,
        },
        "hashes": {
            "C": hashlib.sha256(c_path.read_bytes()).hexdigest(),
            "Schur": hashlib.sha256(s_path.read_bytes()).hexdigest(),
            "full320": hashlib.sha256(f_path.read_bytes()).hexdigest(),
        },
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
