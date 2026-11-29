"""Close every remaining row on which the order-120 Gamma polynomial acts."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import time
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
SCRIPTS = (RIEMANN / "lib_scripts")
for path in (RIEMANN / "python312" / "Lib" / "site-packages",
             RIEMANN / "d04_rectangular_tail_coupling", SCRIPTS):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from audit_finite_schur import load_symmetric, positive_ldl  # noqa: E402
from produce_tail_coupling import build_coupling, potential_entry  # noqa: E402


def load_rectangular(path):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        tokens = re.findall(r"\[([^\[\]]+)\]", line)
        if tokens:
            rows.append([arb(token) for token in tokens])
    return arb_mat(rows)


def submatrix(matrix, r0, r1, c0, c1):
    return arb_mat([[matrix[i, j] for j in range(c0, c1)]
                    for i in range(r0, r1)])


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--reuse-selected", action="store_true")
    args = parser.parse_args()
    ctx.prec = 1536
    support = arb(9).log() / 2
    head, trial_start, trial_width = 320, 320, 16
    row_start, row_end, order = 352, 400, 120
    began = time.time()
    selected_path = HERE / "selected_rows352_400_cols0_336.txt"
    if args.reuse_selected:
        selected = load_rectangular(selected_path)
    else:
        selected, _polar_error = build_coupling(
            head + trial_width, row_start, row_end, order, support)
        selected_path.write_text(str(selected) + "\n", encoding="ascii")

    B = submatrix(selected, 0, row_end-row_start, 0, head)
    Ccross = submatrix(selected, 0, row_end-row_start,
                       head, head+trial_width)
    for i, row_index in enumerate(range(row_start, row_end)):
        for j, column_index in enumerate(range(trial_start,
                                                trial_start+trial_width)):
            Ccross[i, j] -= potential_entry(
                2*row_index+1, 2*column_index+1)

    z_path = (RIEMANN / "s03_endpoint9_g44_window16"
              / "Z44_window16.txt")
    effective_path = (RIEMANN / "s04_residual_shell336_352"
                      / "effective_after_shell336_352.txt")
    Z = load_rectangular(z_path)
    effective = load_symmetric(effective_path)
    residual = B - Ccross * Z
    gram = residual.transpose() * residual
    gram = (gram + gram.transpose()) / 2
    alpha = arb(
        "0.811279528902097318881502289838957277233519597456826764442978207054894807343362213722126649863425090740508292233985205922154915491907909354893841828726"
    )
    after_shell = effective - gram / alpha
    try:
        pivot = positive_ldl(after_shell)
        after_positive = True
        diagnostic = str(pivot)
    except ValueError as error:
        after_positive = False
        diagnostic = str(error)

    residual_path = HERE / "R352_400.txt"
    gram_path = HERE / "residual_gram352_400.txt"
    after_path = HERE / "effective_after_shell352_400.txt"
    residual_path.write_text(str(residual) + "\n", encoding="ascii")
    gram_path.write_text(str(gram) + "\n", encoding="ascii")
    after_path.write_text(str(after_shell) + "\n", encoding="ascii")
    checks = {
        "selected_shape": selected.nrows() == row_end-row_start
            and selected.ncols() == head+trial_width,
        "all_intervals_finite": all(
            selected[i, j].is_finite()
            for i in range(selected.nrows()) for j in range(selected.ncols())),
        "Gamma_polynomial_zero_beyond_row_395":
            2*(trial_start+trial_width-1)+1+order+1 < 2*396+1,
        "effective_positive_after_all_remaining_Gamma_rows": after_positive,
    }
    if not checks["selected_shape"] or not checks["all_intervals_finite"]:
        raise AssertionError(checks)
    report = {
        "run": 1066,
        "status": ("PASS_ALL_REMAINING_GAMMA_RESIDUAL_ROWS"
                   if after_positive else "NO_GO_WINDOW16_BEFORE_GAMMA_CUTOFF"),
        "precision_bits": ctx.prec,
        "trial_window": [trial_start, trial_start+trial_width],
        "residual_shell": [row_start, row_end],
        "Gamma_last_possible_output_degree":
            2*(trial_start+trial_width-1)+1+order+1,
        "Gamma_first_identically_zero_odd_mode": 396,
        "alpha_lower": str(alpha),
        "selected_source": "saved_interval_replay" if args.reuse_selected
            else "fresh_producer",
        "elapsed_seconds": time.time()-began,
        "checks": checks,
        "after_shell_pivot_diagnostic": diagnostic,
        "scope": {
            "residual_rows_320_through_399_paid": True,
            "remaining_residual_components_after_400":
                ["potential", "arithmetic translations", "polar"],
            "complete_infinite_residual": False,
            "RH_proved": False,
        },
        "hashes": {
            "selected": sha(selected_path), "Z": sha(z_path),
            "effective_before": sha(effective_path),
            "residual": sha(residual_path), "gram": sha(gram_path),
            "effective_after": sha(after_path),
        },
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE / "CERTIFICATE.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
