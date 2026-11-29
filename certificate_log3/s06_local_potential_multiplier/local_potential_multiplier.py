"""Stable affine-cell multiplication by -log(2*sqrt(x*(1-x)))."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
for path in (RIEMANN / "python312" / "Lib" / "site-packages",
             RIEMANN / "d04_rectangular_tail_coupling"):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
from produce_tail_coupling import affine_selected, columns_to_matrix, dense  # noqa: E402


def q_second_kind(n, z):
    """Q_n(z), z>1, by a noncancelling hypergeometric formula."""
    a = arb(n + 1) / 2
    b = arb(n + 2) / 2
    c = arb(n) + arb(3) / 2
    return (arb.pi().sqrt() * arb(n + 1).gamma()
            / (c.gamma() * (2 * z) ** (n + 1))
            * (1 / z**2).hypgeom_2f1(a, b, c))


def log_plus_moment(n, z):
    """Integral P_n(s) log(z+s) ds over [-1,1], z>=1."""
    if z.contains(1):
        if n == 0:
            return 2 * arb(2).log() - 2
        return arb(2) * ((-1) ** (n + 1)) / (n * (n + 1))
    if n == 0:
        return ((z + 1) * (z + 1).log()
                - (z - 1) * (z - 1).log() - 2)
    return (arb(2) * ((-1) ** n) / (2*n + 1)
            * (q_second_kind(n + 1, z) - q_second_kind(n - 1, z)))


def q_sequence(z, maximum):
    """Q_0,...,Q_maximum from two hypergeometric seeds and backward recurrence."""
    if z.contains(1):
        raise ValueError("Q_n(1) is singular; use the explicit log endpoint moments")
    result = [arb(0) for _ in range(maximum + 2)]
    result[maximum] = q_second_kind(maximum, z)
    result[maximum + 1] = q_second_kind(maximum + 1, z)
    for n in range(maximum, 0, -1):
        result[n-1] = ((2*n+1)*z*result[n]-(n+1)*result[n+1])/n
    return result[:maximum+1]


def log_plus_moments(maximum, z):
    if z.contains(1):
        return [log_plus_moment(n, z) for n in range(maximum+1)]
    qvalues = q_sequence(z, maximum+1)
    result = [log_plus_moment(0, z)]
    for n in range(1, maximum+1):
        result.append(arb(2)*((-1)**n)/(2*n+1)
                      * (qvalues[n+1]-qvalues[n-1]))
    return result


def potential_legendre_coefficients(left, right, maximum):
    """Coefficients <psi_n,V> on one affine cell, psi orthonormal in ds."""
    h = right - left
    midpoint = (left + right) / 2
    zleft = 2 * midpoint / h
    zright = 2 * (1 - midpoint) / h
    left_moments = log_plus_moments(maximum, zleft)
    right_moments = log_plus_moments(maximum, zright)
    result = []
    for n in range(maximum + 1):
        integral = (-arb(2) * h.log() if n == 0 else arb(0))
        integral -= (left_moments[n]
                     + ((-1) ** n) * right_moments[n]) / 2
        result.append((arb(2*n + 1) / 2).sqrt() * integral)
    return result


def multiply_coordinate(coefficients):
    """Jacobi action for multiplication by the local coordinate s."""
    out = [arb(0) for _ in range(len(coefficients))]
    for n, value in enumerate(coefficients):
        if n + 1 < len(coefficients):
            out[n + 1] += (arb(n + 1)
                           / arb((2*n+1)*(2*n+3)).sqrt()) * value
        if n:
            out[n - 1] += (arb(n)
                           / arb((2*n-1)*(2*n+1)).sqrt()) * value
    return out


def potential_multiplier(left, right, rows, columns):
    """Matrix <psi_m,V psi_n>, m<rows, n<columns, in O((r+c)c)."""
    length = rows + columns + 2
    v = potential_legendre_coefficients(left, right, length - 1)
    previous = [arb(0) for _ in range(length)]
    current = [value / arb(2).sqrt() for value in v]  # V psi_0
    result = arb_mat(rows, columns)
    for n in range(columns):
        for m in range(rows):
            result[m, n] = current[m]
        if n + 1 == columns:
            break
        a_up = arb(n + 1) / arb((2*n+1)*(2*n+3)).sqrt()
        a_down = (arb(n) / arb((2*n-1)*(2*n+1)).sqrt()
                  if n else arb(0))
        following = multiply_coordinate(current)
        for m in range(length):
            following[m] = (following[m] - a_down * previous[m]) / a_up
        previous, current = current, following
    return result


def direct_global_segment(left, right, dimension):
    """Independent low-degree origin-monomial potential matrix."""
    _integers, C = dense.basis(dimension)
    length = C.ncols()
    rp = dense.log_moment_primitives(right, 2*length-1)
    lp = dense.log_moment_primitives(left, 2*length-1)
    moments = [2*(a-b) for a, b in zip(rp, lp)]
    return C * arb_mat([[moments[i+j] for j in range(length)]
                        for i in range(length)]) * C.transpose()


def main():
    ctx.prec = 768
    dimension = 9
    points = [arb(0), arb(2).log()/arb(9).log(),
              arb(5).log()/arb(9).log(), arb(1)]
    checks = []
    symmetry = []
    for left, right in zip(points, points[1:]):
        h = right-left
        center_t = left+right-1
        local = potential_multiplier(left, right, 2*dimension, 2*dimension)
        degrees = [2*j+1 for j in range(dimension)]
        pullback = columns_to_matrix(
            affine_selected(degrees, h, center_t), 2*dimension)
        stable = h * pullback.transpose() * local * pullback
        direct = direct_global_segment(left, right, dimension)
        checks.extend((stable[i, j]-direct[i, j]).contains(0)
                      for i in range(dimension) for j in range(dimension))
        symmetry.extend(local[i, j].overlaps(local[j, i])
                        for i in range(2*dimension)
                        for j in range(2*dimension))
    result = {
        "run": 1067,
        "status": "PASS_AFFINE_LOCAL_POTENTIAL_MULTIPLIER",
        "precision_bits": ctx.prec,
        "audit_dimension": dimension,
        "checks": {
            "all_segment_entries_overlap_origin_moments": all(checks),
            "entry_checks": len(checks),
            "local_multiplier_symmetric": all(symmetry),
            "uses_hypergeometric_Q_closed_form": True,
            "uses_tridiagonal_Jacobi_recurrence": True,
            "no_global_high_degree_monomials": True,
        },
        "scope": {
            "actual_320_by_320_residual_gram_executed": False,
            "RH_proved": False,
        },
    }
    if not all(value for key, value in result["checks"].items()
               if not key.endswith("checks")):
        raise AssertionError(result["checks"])
    canonical = json.dumps(result, sort_keys=True, separators=(",", ":"))
    result["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE / "CERTIFICATE.json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
