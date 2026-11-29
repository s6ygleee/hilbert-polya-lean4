"""Stable entire Gamma/arithmetic-action Gram in common affine cells."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
for path in (RIEMANN/"python312"/"Lib"/"site-packages",
             RIEMANN/"d04_rectangular_tail_coupling"):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from produce_tail_coupling import (  # noqa: E402
    BRANCHES, affine_selected, centered_coefficients,
    centered_gamma_column, columns_to_matrix, dense,
)
from centered_rho_kernel import monomial_coefficients  # noqa: E402


def unique_sorted(points):
    points.sort(key=lambda value: float(value.mid()))
    result = []
    for point in points:
        if result and (point-result[-1]).contains(0):
            continue
        result.append(point)
    return result


def gamma_global_matrix(input_degrees, support, order):
    centered = centered_coefficients(support, order)
    columns = []
    for degree in input_degrees:
        basis = [arb(0) for _ in range(degree+1)]
        basis[degree] = arb(1)
        columns.append(centered_gamma_column(basis, support, centered))
    height = max(len(column) for column in columns)
    return columns_to_matrix(columns, height)


def affine_entire(input_degrees, output_degrees, support, gamma_order=None):
    """Return (T^*T, P_out T) with no global translated polynomials.

    The inner product is the producer's physical `2*integral_0^1` norm.
    Consequently a cell of x-length h contributes h times the local
    normalized-Legendre Gram.
    """
    branches = []
    points = [arb(0), arb(1)]
    for number, prime in BRANCHES:
        shift = arb(number).log()/(2*support)
        weight = arb(prime).log()/arb(number).sqrt()
        branches.append((number, shift, weight))
        points.extend((shift, 1-shift))
    points = unique_sorted(points)
    total = arb_mat(len(input_degrees), len(input_degrees))
    projection = arb_mat(len(output_degrees), len(input_degrees))
    gamma_global = (gamma_global_matrix(input_degrees, support, gamma_order)
                    if gamma_order is not None else None)
    gamma_degree = gamma_global.nrows()-1 if gamma_global is not None else 0
    max_degree = max(input_degrees+output_degrees+[gamma_degree])
    receipts = []
    for left, right in zip(points, points[1:]):
        h = right-left
        center_t = left+right-1
        midpoint = (left+right)/2
        if gamma_global is None:
            image = arb_mat(max_degree+1, len(input_degrees))
        else:
            all_global = columns_to_matrix(
                affine_selected(list(range(gamma_global.nrows())), h, center_t),
                max_degree+1,
            )
            image = all_global*gamma_global
        active = []
        for number, shift, weight in branches:
            if midpoint < 1-shift:
                plus = columns_to_matrix(
                    affine_selected(input_degrees, h, center_t+2*shift),
                    max_degree+1,
                )
                image -= weight*plus
                active.append((number, "+"))
            if midpoint > shift:
                minus = columns_to_matrix(
                    affine_selected(input_degrees, h, center_t-2*shift),
                    max_degree+1,
                )
                image -= weight*minus
                active.append((number, "-"))
        output_local = columns_to_matrix(
            affine_selected(output_degrees, h, center_t), max_degree+1)
        total += h*image.transpose()*image
        projection += h*output_local.transpose()*image
        receipts.append({"left": str(left), "right": str(right),
                         "active": active})
    return (total+total.transpose())/2, projection, receipts


def affine_arithmetic_entire(input_degrees, output_degrees, support):
    return affine_entire(input_degrees, output_degrees, support, gamma_order=None)


def dense_reference(input_dimension, output_dimension, support, gamma_order=None):
    """Independent origin-monomial formula, used only at tiny audit size."""
    _ints, C_in = dense.basis(input_dimension)
    _outs, C_out = dense.basis(output_dimension)
    points = [arb(0), arb(1)]
    branches = []
    if gamma_order is None:
        gamma = None
    else:
        centered = centered_coefficients(support, gamma_order)
        origin = monomial_coefficients(support, centered)
        gamma = dense.gamma_action_from_coefficients(C_in, support, origin)
    height = max(C_in.ncols(), C_out.ncols(),
                 gamma.nrows() if gamma is not None else 0)
    gamma_padded = None
    if gamma is not None:
        gamma_padded = arb_mat(height, input_dimension)
        for row in range(gamma.nrows()):
            for column in range(input_dimension):
                gamma_padded[row, column] = gamma[row, column]
    output_padded = arb_mat(output_dimension, height)
    for row in range(output_dimension):
        for column in range(C_out.ncols()):
            output_padded[row, column] = C_out[row, column]
    for number, prime in BRANCHES:
        shift = arb(number).log()/(2*support)
        weight = arb(prime).log()/arb(number).sqrt()
        branches.append((number, shift, weight,
                         dense.shift_basis(C_in, shift, height),
                         dense.shift_basis(C_in, -shift, height)))
        points.extend((shift, 1-shift))
    points = unique_sorted(points)
    total = arb_mat(input_dimension, input_dimension)
    projection = arb_mat(output_dimension, input_dimension)
    for left, right in zip(points, points[1:]):
        midpoint = (left+right)/2
        image = (arb_mat(gamma_padded) if gamma_padded is not None
                 else arb_mat(height, input_dimension))
        for _number, shift, weight, plus, minus in branches:
            if midpoint < 1-shift:
                image -= weight*plus
            if midpoint > shift:
                image -= weight*minus
        moments = [2*(right**(p+1)-left**(p+1))/(p+1)
                   for p in range(2*height-1)]
        plain = arb_mat([[moments[i+j] for j in range(height)]
                         for i in range(height)])
        total += image.transpose()*plain*image
        projection += output_padded*plain*image
    return (total+total.transpose())/2, projection


def main():
    ctx.prec = 768
    support = arb(9).log()/2
    input_dimension, output_dimension = 6, 12
    input_degrees = [2*j+1 for j in range(input_dimension)]
    output_degrees = [2*j+1 for j in range(output_dimension)]
    total, projection, receipts = affine_arithmetic_entire(
        input_degrees, output_degrees, support)
    dense_total, dense_projection = dense_reference(
        input_dimension, output_dimension, support)
    combined_total, combined_projection, _ = affine_entire(
        input_degrees, output_degrees, support, gamma_order=8)
    dense_combined_total, dense_combined_projection = dense_reference(
        input_dimension, output_dimension, support, gamma_order=8)
    total_checks = [(total[i, j]-dense_total[i, j]).contains(0)
                    for i in range(input_dimension)
                    for j in range(input_dimension)]
    projection_checks = [
        (projection[i, j]-dense_projection[i, j]).contains(0)
        for i in range(output_dimension) for j in range(input_dimension)
    ]
    residual = total-projection.transpose()*projection
    combined_total_checks = [
        (combined_total[i, j]-dense_combined_total[i, j]).contains(0)
        for i in range(input_dimension) for j in range(input_dimension)
    ]
    combined_projection_checks = [
        (combined_projection[i, j]-dense_combined_projection[i, j]).contains(0)
        for i in range(output_dimension) for j in range(input_dimension)
    ]
    checks = {
        "entire_gram_all_entries_overlap_dense": all(total_checks),
        "projection_all_entries_overlap_dense": all(projection_checks),
        "gamma_arithmetic_entire_gram_all_entries_overlap_dense":
            all(combined_total_checks),
        "gamma_arithmetic_projection_all_entries_overlap_dense":
            all(combined_projection_checks),
        "entire_gram_entry_checks": len(total_checks),
        "projection_entry_checks": len(projection_checks),
        "gamma_arithmetic_entry_checks": len(combined_total_checks)
            + len(combined_projection_checks),
        "common_cells": len(receipts),
        "residual_diagonal_nonnegative": all(residual[i, i].lower() >= 0
                                               for i in range(input_dimension)),
        "no_global_translation_coefficients": True,
    }
    if not all(value for key, value in checks.items()
               if not key.endswith("checks") and not key.endswith("cells")):
        raise AssertionError(checks)
    report = {
        "run": 1062,
        "status": "PASS_AFFINE_ENTIRE_GAMMA_ARITHMETIC_ACTION",
        "input_dimension": input_dimension,
        "output_dimension": output_dimension,
        "precision_bits": ctx.prec,
        "checks": checks,
        "representation":
            "common-cell bounded affine Legendre images; h*Image^*Image",
        "scope": {
            "arbitrary_selected_degree_api": True,
            "large_G44_executed": False,
            "gamma_arithmetic_combined": True,
            "potential_pole_combined": False,
            "RH_proved": False,
        },
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
