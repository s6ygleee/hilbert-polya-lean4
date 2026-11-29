"""Endpoint-9 N=320 finite-support streamed G44 certificate attempt."""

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
             RIEMANN / "d04_rectangular_tail_coupling",
             RIEMANN / "s02_weighted_affine_stream", SCRIPTS):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from audit_finite_schur import load_symmetric, positive_ldl  # noqa: E402
from centered_rho_kernel import operator_error  # noqa: E402
from produce_tail_coupling import build_coupling, dense, potential_entry  # noqa: E402
from weighted_affine_stream import (  # noqa: E402
    diagonal, streamed_chebyshev_trial, submatrix,
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_rectangular(path):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        tokens = re.findall(r"\[([^\[\]]+)\]", line)
        if tokens:
            rows.append([arb(token) for token in tokens])
    return arb_mat(rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--reuse-selected", action="store_true")
    args = parser.parse_args()
    # Degree-120 centered Gamma at odd degrees above 640 needs the same
    # precision regime as the certified N=320 shell producer.  At 768 bits
    # the first C0 pivot is inconclusive because interval dependency has not
    # yet contracted; 1536 bits is the archived shell precision.
    ctx.prec = 1536
    support = arb(9).log() / 2
    head, start, width, order = 320, 320, 16, 120
    began = time.time()

    # One selected producer call supplies the actual head-to-window coupling
    # and the window-to-window block in precisely the same coordinates.
    selected_path = HERE / "selected_rows320_336_cols0_336.txt"
    if args.reuse_selected:
        selected = load_rectangular(selected_path)
        _pole, polar_error = dense.polar_data(arb_mat(head + width, 1), support)
    else:
        selected, polar_error = build_coupling(
            head + width, start, start + width, order, support)
        selected_path.write_text(str(selected) + "\n", encoding="ascii")
    B = submatrix(selected, 0, width, 0, head)
    selected_window = submatrix(selected, 0, width, head, head + width)

    # C0 omits the nonnegative logarithmic multiplication potential.  The
    # polynomial-Gamma and finite polar errors are debited on the diagonal.
    C0 = arb_mat(selected_window)
    indices = list(range(start, start + width))
    dvalues = diagonal(indices, support)
    transfer_error = arb(operator_error(support, order)).upper() + arb(polar_error).upper()
    for i, row_index in enumerate(indices):
        for j, column_index in enumerate(indices):
            C0[i, j] -= potential_entry(2*row_index+1, 2*column_index+1)
        C0[i, i] += dvalues[i] - transfer_error
    C0 = (C0 + C0.transpose()) / 2

    kappa = arb("0.8209840635")
    Z, G44, residual, streaming = streamed_chebyshev_trial(
        B, C0, dvalues, kappa, degree=44, block=16)

    A_path = RIEMANN / "d10_correlated_shell_280_320" / "full320_lower.txt"
    A = load_symmetric(A_path)
    effective = A - G44
    c0_pivot = positive_ldl(C0)
    effective_pivot = positive_ldl(effective)

    paths = {
        "B": HERE / "B320_336_by_320.txt",
        "C0": HERE / "C0_320_336.txt",
        "Z44": HERE / "Z44_window16.txt",
        "G44": HERE / "G44_window16.txt",
        "effective": HERE / "effective320_window16.txt",
        "selected": selected_path,
    }
    for key, matrix in (("B", B), ("C0", C0), ("Z44", Z),
                        ("G44", G44), ("effective", effective)):
        paths[key].write_text(str(matrix) + "\n", encoding="ascii")

    checks = {
        "selected_input_shape": selected.nrows() == width
            and selected.ncols() == head + width,
        "all_selected_intervals_finite": all(
            selected[i, j].is_finite()
            for i in range(selected.nrows()) for j in range(selected.ncols())),
        "C0_positive": c0_pivot > 0,
        "degree_44_streamed": streaming["degree"] == 44,
        "no_krylov_history_retained": not streaming["retained_krylov_history"],
        "finite_window_effective_head_positive": effective_pivot > 0,
    }
    # A negative effective pivot is valuable falsification information, not a
    # producer failure.  Only construction/shape/C0 checks are hard failures.
    required = [checks[key] for key in (
        "selected_input_shape", "all_selected_intervals_finite",
        "C0_positive", "degree_44_streamed", "no_krylov_history_retained")]
    if not all(required):
        raise AssertionError(checks)

    report = {
        "run": 1064,
        "status": ("PASS_FINITE_WINDOW16_G44_HEAD_POSITIVE"
                   if checks["finite_window_effective_head_positive"]
                   else "NO_GO_FINITE_WINDOW16_G44_HEAD_NEGATIVE"),
        "precision_bits": ctx.prec,
        "head_dimension": head,
        "tail_window": [start, start + width],
        "gamma_order": order,
        "selected_source": "saved_interval_replay" if args.reuse_selected
            else "fresh_producer",
        "elapsed_seconds": time.time() - began,
        "gamma_plus_polar_transfer_error_upper": str(transfer_error),
        "C0_LDL_min_pivot": str(c0_pivot),
        "effective_head_LDL_min_pivot": str(effective_pivot),
        "checks": checks,
        "streaming": streaming,
        "scope": {
            "actual_N320_coordinates": True,
            "finite_support_G44_window16": True,
            "infinite_residual_certified_for_this_trial": False,
            "cofinal_radii": False,
            "RH_proved": False,
        },
        "hashes": {key: sha(path) for key, path in paths.items()} | {
            "A320_source": sha(A_path)},
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE / "CERTIFICATE.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
