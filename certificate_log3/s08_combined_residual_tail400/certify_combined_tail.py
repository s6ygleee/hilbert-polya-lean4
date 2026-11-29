"""Combined potential/arithmetic infinite residual Gram from odd mode 400."""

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
             RIEMANN / "d03_centered_head_producer",
             RIEMANN / "d04_rectangular_tail_coupling",
             RIEMANN / "s01_affine_entire_action",
             RIEMANN / "s06_local_potential_multiplier", SCRIPTS):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from affine_entire_action import affine_entire, unique_sorted  # noqa: E402
from audit_finite_schur import load_symmetric, positive_ldl  # noqa: E402
from local_potential_multiplier import potential_multiplier  # noqa: E402
from produce_centered_head import BRANCHES, potential_entry  # noqa: E402
from produce_tail_coupling import affine_selected, columns_to_matrix  # noqa: E402


def load_rectangular(path):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        tokens = re.findall(r"\[([^\[\]]+)\]", line)
        if tokens:
            rows.append([arb(token) for token in tokens])
    return arb_mat(rows)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, matrix):
    path.write_text(str(matrix)+"\n", encoding="ascii")


def common_cells(support):
    points = [arb(0), arb(1)]
    branches = []
    for number, prime in BRANCHES:
        shift = arb(number).log()/(2*support)
        weight = arb(prime).log()/arb(number).sqrt()
        branches.append((number, shift, weight))
        points.extend((shift, 1-shift))
    return unique_sorted(points), branches


def arithmetic_image(degrees, left, right, branches, height):
    h = right-left
    center_t = left+right-1
    midpoint = (left+right)/2
    image = arb_mat(height, len(degrees))
    for _number, shift, weight in branches:
        if midpoint < 1-shift:
            image -= weight*columns_to_matrix(
                affine_selected(degrees, h, center_t+2*shift), height)
        if midpoint > shift:
            image -= weight*columns_to_matrix(
                affine_selected(degrees, h, center_t-2*shift), height)
    return image


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--reuse", action="store_true")
    args = parser.parse_args()
    ctx.prec = 1536
    began = time.time()
    support = arb(9).log()/2
    head, trial_start, trial_width, tail_start = 320, 320, 16, 400
    combined = head+trial_width
    head_degrees = [2*j+1 for j in range(head)]
    combined_degrees = [2*j+1 for j in range(combined)]
    output_degrees = [2*j+1 for j in range(tail_start)]
    height = max(combined_degrees)+1

    z_path = RIEMANN/"s03_endpoint9_g44_window16"/"Z44_window16.txt"
    Z = load_rectangular(z_path)
    U = arb_mat(combined, head)
    for i in range(head):
        U[i, i] = 1
    for i in range(trial_width):
        for j in range(head):
            U[head+i, j] = -Z[i, j]

    arithmetic_gram_path = HERE/"arithmetic_entire_gram336_p1536.txt"
    arithmetic_projection_path = HERE/"arithmetic_projection0_400_by336_p1536.txt"
    if args.reuse and arithmetic_gram_path.exists() and arithmetic_projection_path.exists():
        arithmetic_gram = load_symmetric(arithmetic_gram_path)
        arithmetic_projection = load_rectangular(arithmetic_projection_path)
    else:
        arithmetic_gram, arithmetic_projection, _ = affine_entire(
            combined_degrees, output_degrees, support, gamma_order=None)
        save(arithmetic_gram_path, arithmetic_gram)
        save(arithmetic_projection_path, arithmetic_projection)
    arithmetic_tail_base = (arithmetic_gram
                            - arithmetic_projection.transpose()*arithmetic_projection)
    arithmetic_tail = U.transpose()*arithmetic_tail_base*U
    arithmetic_output = arithmetic_projection*U

    # Exact potential projections below 400 and exact infinite tail Gram.
    potential_projection = arb_mat(tail_start, head)
    for i in range(tail_start):
        for j in range(head):
            potential_projection[i, j] = potential_entry(2*i+1, 2*j+1)
    potential_tail_path = (RIEMANN/"s07_exact_potential_tail_gram"
                           /"potential_tail_gram_N320_J400.txt")
    potential_tail = load_symmetric(potential_tail_path)

    points, branches = common_cells(support)
    cross_whole = arb_mat(head, head)
    cell_hashes = {}
    for cell, (left, right) in enumerate(zip(points, points[1:])):
        cache = HERE/f"cross_cell_{cell:02d}.txt"
        # The 1024-bit cell cross intervals are already narrow (<3e-17).
        # Reuse them independently of the arithmetic-projection precision;
        # only the latter exhibited interval blow-up.
        if cache.exists():
            contribution = load_rectangular(cache)
        else:
            h = right-left
            center_t = left+right-1
            head_local = columns_to_matrix(
                affine_selected(head_degrees, h, center_t), height)
            image = arithmetic_image(
                combined_degrees, left, right, branches, height)*U
            multiplier = potential_multiplier(left, right, height, height)
            contribution = h*head_local.transpose()*multiplier*image
            save(cache, contribution)
        cross_whole += contribution
        cell_hashes[str(cell)] = sha(cache)
        print(json.dumps({"cell_complete": cell,
                          "elapsed_seconds": time.time()-began}), flush=True)

    cross_below = potential_projection.transpose()*arithmetic_output
    cross_tail = cross_whole-cross_below
    residual_tail = (potential_tail+arithmetic_tail
                     + cross_tail+cross_tail.transpose())
    residual_tail = (residual_tail+residual_tail.transpose())/2

    effective_path = (RIEMANN/"s05_residual_shell352_400"
                      /"effective_after_shell352_400.txt")
    effective = load_symmetric(effective_path)
    alpha = arb(
        "0.811279528902097318881502289838957277233519597456826764442978207054894807343362213722126649863425090740508292233985205922154915491907909354893841828726"
    )
    after_tail = effective-residual_tail/alpha
    try:
        pivot = positive_ldl(after_tail)
        positive = True
        diagnostic = str(pivot)
    except ValueError as error:
        positive = False
        diagnostic = str(error)

    residual_path = HERE/"combined_residual_tail400_gram.txt"
    after_path = HERE/"effective_after_combined_tail400.txt"
    save(residual_path, residual_tail)
    save(after_path, after_tail)
    checks = {
        "arithmetic_entire_and_projection_finite": all(
            arithmetic_gram[i, j].is_finite()
            for i in range(combined) for j in range(combined)),
        "all_twelve_cell_cross_terms_present": len(cell_hashes) == 12,
        "combined_tail_gram_finite": all(
            residual_tail[i, j].is_finite()
            for i in range(head) for j in range(head)),
        "effective_positive_after_combined_tail": positive,
    }
    if not all(checks[key] for key in (
            "arithmetic_entire_and_projection_finite",
            "all_twelve_cell_cross_terms_present", "combined_tail_gram_finite")):
        raise AssertionError(checks)
    report = {
        "run": 1069,
        "status": ("PASS_COMBINED_RESIDUAL_TAIL400_EXCEPT_POLAR"
                   if positive else
                   "INCONCLUSIVE_UNPIVOTED_LDL_REQUIRES_RISK_SUBSPACE"),
        "precision_bits": ctx.prec,
        "tail_start": tail_start,
        "elapsed_seconds": time.time()-began,
        "checks": checks,
        "after_tail_pivot_diagnostic": diagnostic,
        "representation": (
            "exact potential digamma Gram + exact affine arithmetic Gram + "
            "cellwise Jacobi potential/arithmetic cross"
        ),
        "scope": {
            "all_potential_arithmetic_cross_terms_preserved": True,
            "Gamma_tail_zero": True,
            "polar_tail_added": False,
            "RH_proved": False,
        },
        "hashes": {
            "arithmetic_gram": sha(arithmetic_gram_path),
            "arithmetic_projection": sha(arithmetic_projection_path),
            "potential_tail": sha(potential_tail_path),
            "residual_tail": sha(residual_path),
            "effective_after": sha(after_path),
            "cells": cell_hashes,
        },
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
