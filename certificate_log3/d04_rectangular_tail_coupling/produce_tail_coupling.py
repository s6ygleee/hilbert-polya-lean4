"""Generate rectangular Legendre-tail coupling to the fixed 200-mode head."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
SOURCE_DIR = RIEMANN / "lib_source"
SCRIPTS = (
    RIEMANN / "lib_scripts"
)
D01 = RIEMANN / "d01_centered_legendre_recurrence"
D02 = RIEMANN / "d02_legendre_translation_segment"
D03 = RIEMANN / "d03_centered_head_producer"
VENDORED_SITE = RIEMANN / "python312" / "Lib" / "site-packages"
for path in (VENDORED_SITE, SOURCE_DIR, SCRIPTS, D01, D02, D03):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
import exact_action_gram as dense  # noqa: E402
from centered_rho_kernel import centered_coefficients, operator_error  # noqa: E402
from verify_centered_recurrence import centered_gamma_column  # noqa: E402
from verify_translation_segment import add, multiply_t  # noqa: E402
from produce_centered_head import BRANCHES, potential_entry  # noqa: E402


def affine_selected(degrees, scale_t, offset_t):
    """Generate only selected affine-pullback columns in one recurrence sweep."""
    wanted = set(degrees)
    maximum = max(wanted)
    result = {}
    p0 = [arb(2).sqrt()]
    if 0 in wanted:
        result[0] = [value/arb(2).sqrt() for value in p0]
    if maximum:
        p1 = [offset_t*arb(2).sqrt(), scale_t*(arb(2)/3).sqrt()]
        if 1 in wanted:
            result[1] = [(arb(3)/2).sqrt()*value for value in p1]
        previous, current = p0, p1
        for n in range(1, maximum):
            affine_current = add(
                [scale_t*value for value in multiply_t(current)], current, offset_t)
            following = add(
                [arb(2*n+1)*value/(n+1) for value in affine_current],
                previous, -arb(n)/(n+1))
            degree = n+1
            if degree in wanted:
                norm = (arb(2*degree+1)/2).sqrt()
                result[degree] = [norm*value for value in following]
            previous, current = current, following
    return [result[degree] for degree in degrees]


def columns_to_matrix(columns, height):
    matrix = arb_mat(height, len(columns))
    for j, column in enumerate(columns):
        for i, value in enumerate(column):
            matrix[i, j] = value
    return matrix


def build_coupling(head_dimension, row_start, row_end, order, support):
    input_degrees = [2*j+1 for j in range(head_dimension)]
    row_degrees = [2*j+1 for j in range(row_start, row_end)]
    maximum_degree = max(row_degrees+input_degrees)
    coupling = arb_mat(len(row_degrees), head_dimension)

    # Potential entries.
    for i, m in enumerate(row_degrees):
        for j, n in enumerate(input_degrees):
            coupling[i, j] = potential_entry(m, n)

    # Centered polynomial Gamma action.  The coefficient is exactly zero once
    # the requested degree exceeds input_degree+order+1.
    centered = centered_coefficients(support, order)
    for j, n in enumerate(input_degrees):
        basis = [arb(0) for _ in range(n+1)]
        basis[n] = arb(1)
        image = centered_gamma_column(basis, support, centered)
        for i, m in enumerate(row_degrees):
            if m < len(image):
                coupling[i, j] += image[m]

    # Arithmetic branches in bounded affine local coordinates.
    union_degrees = sorted(set(input_degrees+row_degrees))
    location = {degree: i for i, degree in enumerate(union_degrees)}
    input_positions = [location[d] for d in input_degrees]
    row_positions = [location[d] for d in row_degrees]
    for number, prime in BRANCHES:
        shift = arb(number).log()/(2*support)
        weight = arb(prime).log()/arb(number).sqrt()
        scale = 1-shift
        minus_all = affine_selected(union_degrees, scale, -shift)
        plus_all = affine_selected(union_degrees, scale, shift)
        height = maximum_degree+1
        minus_rows = columns_to_matrix([minus_all[i] for i in row_positions], height)
        plus_rows = columns_to_matrix([plus_all[i] for i in row_positions], height)
        minus_head = columns_to_matrix([minus_all[i] for i in input_positions], height)
        plus_head = columns_to_matrix([plus_all[i] for i in input_positions], height)
        coupling -= weight*scale*(
            minus_rows.transpose()*plus_head + plus_rows.transpose()*minus_head)

    # Pole rank-one block.
    dummy = arb_mat(row_end, 1)
    pole, polar_error = dense.polar_data(dummy, support)
    for i, row_index in enumerate(range(row_start, row_end)):
        for j in range(head_dimension):
            coupling[i, j] -= 2*support*pole[row_index, 0]*pole[j, 0]
    return coupling, polar_error


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--head", type=int, default=200)
    parser.add_argument("--row-start", type=int, default=240)
    parser.add_argument("--row-end", type=int, default=400)
    parser.add_argument("--order", type=int, default=120)
    parser.add_argument("--precision", type=int, default=1024)
    parser.add_argument("--block", type=int, default=20)
    args = parser.parse_args()
    if not 0 < args.head <= args.row_start < args.row_end:
        raise ValueError("Require 0<head<=row-start<row-end")
    ctx.prec = args.precision
    started = time.time()
    support = arb(9).log()/2
    coupling, polar_error = build_coupling(
        args.head, args.row_start, args.row_end, args.order, support)
    args.output.mkdir(parents=True, exist_ok=True)
    matrix_path = args.output/"coupling.txt"
    matrix_path.write_text(str(coupling)+"\n", encoding="ascii")

    blocks = []
    for start in range(args.row_start, args.row_end, args.block):
        stop = min(start+args.block, args.row_end)
        local0, local1 = start-args.row_start, stop-args.row_start
        frobenius_squared = sum(
            (coupling[i, j]**2 for i in range(local0, local1)
             for j in range(args.head)), arb(0))
        max_row_squared = max(
            sum((coupling[i, j]**2 for j in range(args.head)), arb(0)).upper()
            for i in range(local0, local1))
        blocks.append({
            "start": start, "stop": stop,
            "frobenius_squared": str(frobenius_squared),
            "max_row_norm_squared_upper": str(max_row_squared),
        })
    gram = coupling.transpose()*coupling
    gram_path = args.output/"finite_tail_gram.txt"
    gram_path.write_text(str(gram)+"\n", encoding="ascii")
    report = {
        "run": 1047,
        "status": "PASS_RECTANGULAR_CENTERED_TAIL_COUPLING",
        "head_dimension": args.head,
        "row_start": args.row_start,
        "row_end": args.row_end,
        "order": args.order,
        "precision_bits": ctx.prec,
        "blocks": blocks,
        "gamma_polynomial_zero_for_row_indices_at_least": (2*args.head+args.order+2)//2,
        "gamma_operator_error": str(operator_error(support, args.order)),
        "polar_operator_error": str(polar_error),
        "elapsed_seconds": time.time()-started,
        "hashes": {
            "coupling": hashlib.sha256(matrix_path.read_bytes()).hexdigest(),
            "finite_tail_gram": hashlib.sha256(gram_path.read_bytes()).hexdigest(),
        },
        "infinite_tail_bound_proved": False,
        "effective_infinite_head_positive": False,
        "RH_proved": False,
    }
    (args.output/"report.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
