"""Revalidate a finite interval matrix without assuming a spectral gap."""

import argparse
import hashlib
import json
import re
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx


def load_symmetric(path):
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        tokens = re.findall(r"\[([^\[\]]+)\]", line)
        if tokens:
            rows.append([arb(token) for token in tokens])
    size = len(rows)
    if not size or any(len(row) != size for row in rows):
        raise ValueError("Expected square matrix of interval entries")
    if any(not value.is_finite() for row in rows for value in row):
        raise ValueError("Nonfinite matrix entry")
    matrix = arb_mat(size, size)
    for row in range(size):
        for column in range(row, size):
            if not rows[row][column].overlaps(rows[column][row]):
                raise ValueError("Transpose enclosures are disjoint")
            value = rows[row][column].union(rows[column][row])
            matrix[row, column] = value
            matrix[column, row] = value
    return matrix


def positive_ldl(matrix):
    size = matrix.nrows()
    lower = arb_mat(size, size)
    pivots = []
    for column in range(size):
        pivot = matrix[column, column] - sum(
            (lower[column, index] ** 2 * pivots[index] for index in range(column)),
            arb(0),
        )
        if not pivot.is_finite() or not pivot > 0:
            raise ValueError(f"LDL inconclusive at pivot {column}: {pivot}")
        pivots.append(pivot)
        for row in range(column + 1, size):
            lower[row, column] = (matrix[row, column] - sum(
                (lower[row, index] * lower[column, index] * pivots[index]
                 for index in range(column)), arb(0),
            )) / pivot
    return min(value.lower() for value in pivots)


def identity(size):
    return arb_mat([[int(row == column) for column in range(size)]
                    for row in range(size)])


def negative_ldl_witness(matrix):
    size = matrix.nrows()
    lower = arb_mat(size, size)
    pivots = []
    for column in range(size):
        pivot = matrix[column, column] - sum(
            (lower[column, index]**2 * pivots[index] for index in range(column)), arb(0))
        if pivot < 0:
            values = [arb(0) for _ in range(size)]
            values[column] = arb(1)
            for row in range(column - 1, -1, -1):
                values[row] = -sum((lower[index, row] * values[index]
                                   for index in range(row + 1, column + 1)), arb(0))
            entries = [value.mid().str(180, radius=False) for value in values]
            direction = arb_mat(size, 1, [arb(value) for value in entries])
            rayleigh = (direction.transpose() * matrix * direction)[0, 0]
            if rayleigh < 0:
                return entries, rayleigh, column
            raise ValueError('Negative pivot did not yield an enclosed negative witness')
        if not pivot > 0:
            raise ValueError('LDL cannot decide a pivot sign')
        pivots.append(pivot)
        for row in range(column + 1, size):
            lower[row, column] = (matrix[row, column] - sum(
                (lower[row, index] * lower[column, index] * pivots[index]
                 for index in range(column)), arb(0))) / pivot
    raise ValueError('All pivots certified positive; no negative witness')


def congruence_certificate(matrix):
    size = matrix.nrows()
    midpoint = mp.matrix([[mp.mpf(matrix[row, column].mid().str(145, radius=False))
                           for column in range(size)] for row in range(size)])
    _, vectors = mp.eigsy(midpoint)
    transform = arb_mat([[arb(str(vectors[row, column])) for column in range(size)]
                         for row in range(size)])
    gram_error = transform.transpose() * transform - identity(size)
    frame_error = max(sum((abs(gram_error[row, column]).upper()
                           for column in range(size)), arb(0)).upper()
                      for row in range(size))
    if not frame_error.is_finite() or not frame_error < 1:
        raise ValueError("Candidate basis not certified invertible")
    congruence = transform.transpose() * matrix * transform
    margin = min((congruence[row, row] - sum(
        (abs(congruence[row, column]).upper() for column in range(size)
         if column != row), arb(0))).lower() for row in range(size))
    if not margin.is_finite() or not margin > 0:
        raise ValueError(f"Congruence not certified positive: {margin}")
    return margin, frame_error, (margin / (1 + frame_error)).lower()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("matrix", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cutoff", type=int, default=60)
    args = parser.parse_args()
    ctx.prec = 512
    mp.mp.dps = 140
    matrix = load_symmetric(args.matrix)
    size = matrix.nrows()
    cutoff = args.cutoff
    if not 0 < cutoff < size:
        raise ValueError("Invalid cutoff")
    head = arb_mat([[matrix[row, column] for column in range(cutoff)]
                    for row in range(cutoff)])
    coupling = arb_mat([[matrix[row, column] for column in range(cutoff)]
                        for row in range(cutoff, size)])
    tail = arb_mat([[matrix[row, column] for column in range(cutoff, size)]
                    for row in range(cutoff, size)])
    gamma = arb(227) / 100
    pivot = positive_ldl(tail - gamma * identity(size - cutoff))
    print("D - 2.27 I: interval LDL PASS", flush=True)
    gram = coupling.transpose() * coupling
    schur = head - gram / gamma
    margin, frame_error, eigen_lower = congruence_certificate(schur)
    print("Schur congruence and basis invertibility: PASS", flush=True)
    epsilon_squared = sum((abs(coupling[row, column]).upper() ** 2
                           for row in range(size - cutoff)
                           for column in range(cutoff)), arb(0)).upper()
    inverse_coupling_bound = epsilon_squared.sqrt() / gamma
    triangular_factor_bound = arb(1) + inverse_coupling_bound
    full_lower = (min(eigen_lower, gamma.lower()) / triangular_factor_bound**2).lower()
    result = {
        "scope": "All real symmetric matrices within the symmetric interval hull; no analytic kernel or infinite tail identification",
        "matrix_sha256": hashlib.sha256(args.matrix.read_bytes()).hexdigest(),
        "dimension": size,
        "cutoff": cutoff,
        "gamma_exact": "227/100",
        "D_minus_gamma_LDL_min_pivot": str(pivot),
        "congruence_gershgorin_margin": str(margin),
        "basis_gram_error_upper": str(frame_error),
        "schur_eigenvalue_lower": str(eigen_lower),
        "finite_A_eigenvalue_lower": str(full_lower),
        "PASS_finite_schur": True,
        "PASS_actual_Weil_bridge": False,
        "PASS_infinite_tail": False,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
