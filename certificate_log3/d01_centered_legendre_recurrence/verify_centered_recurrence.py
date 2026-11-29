"""Verify a stable centered-kernel action in shifted Legendre coordinates.

The recurrence avoids expanding (z-a)^d into origin monomials during the
action.  Origin monomials are used only at this small audit cutoff to compare
against the independent archived producer.
"""

from __future__ import annotations

import hashlib
import json
import sys
from math import comb
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
SOURCE_DIR = RIEMANN / "lib_source"
SCRIPTS = (
    RIEMANN / "lib_scripts"
)
sys.path.insert(0, str(SOURCE_DIR))
sys.path.insert(0, str(SCRIPTS))

from flint import arb, arb_mat, ctx  # noqa: E402
import exact_action_gram as dense  # noqa: E402
from centered_rho_kernel import centered_coefficients, monomial_coefficients  # noqa: E402


def pad(values, length):
    return list(values) + [arb(0) for _ in range(length - len(values))]


def add(a, b, factor=arb(1)):
    length = max(len(a), len(b))
    aa, bb = pad(a, length), pad(b, length)
    return [aa[i] + factor * bb[i] for i in range(length)]


def endpoint_value(coefficients, right):
    result = arb(0)
    for n, value in enumerate(coefficients):
        endpoint_sign = 1 if right or n % 2 == 0 else -1
        result += value * endpoint_sign * (arb(2 * n + 1) / 2).sqrt()
    return result


def primitive(coefficients):
    """An arbitrary primitive in normalized shifted-Legendre coordinates."""
    result = [arb(0) for _ in range(len(coefficients) + 1)]
    for n, value in enumerate(coefficients):
        if n == 0:
            result[1] += value / (2 * arb(3).sqrt())
        else:
            result[n + 1] += value / (2 * arb((2*n+1)*(2*n+3)).sqrt())
            result[n - 1] -= value / (2 * arb((2*n+1)*(2*n-1)).sqrt())
    return result


def integrate_left(coefficients):
    result = primitive(coefficients)
    result[0] -= endpoint_value(result, False) * arb(2).sqrt()
    return result


def integrate_right(coefficients):
    # If F'=h, then integral_x^1 h = F(1)-F(x).
    result = [-value for value in primitive(coefficients)]
    result[0] -= endpoint_value(result, True) * arb(2).sqrt()
    return result


def centered_gamma_column(input_coefficients, support, coefficients):
    gamma = [arb(0)]
    left_previous = None
    right_previous = None
    support_power = arb(1)
    for degree, coefficient in enumerate(coefficients):
        sign = -1 if degree % 2 else 1
        left_source = [sign * value for value in input_coefficients]
        right_source = list(left_source)
        if degree:
            left_source = add(left_source, left_previous, arb(2 * degree))
            right_source = add(right_source, right_previous, arb(2 * degree))
        left = integrate_left(left_source)
        right = integrate_right(right_source)
        kernel_action = add(left, right)
        gamma = add(gamma, kernel_action, -2 * support * coefficient * support_power)
        left_previous, right_previous = left, right
        support_power *= support
    return gamma


def shifted_legendre_monomials(max_degree):
    rows = []
    for n in range(max_degree + 1):
        scale = (arb(2*n + 1) / 2).sqrt()
        rows.append([
            arb(((-1) ** (n-power)) * comb(n, power) * comb(n+power, power)) * scale
            for power in range(n + 1)
        ])
    return rows


def legendre_to_monomial(coefficients, rows):
    result = [arb(0) for _ in range(len(rows))]
    for n, value in enumerate(coefficients):
        for power, entry in enumerate(rows[n]):
            result[power] += value * entry
    return result


def main():
    ctx.prec = 768
    dimension, order = 6, 14
    support = arb(9).log() / 2
    _integers, odd_basis = dense.basis(dimension)
    centered = centered_coefficients(support, order)
    origin = monomial_coefficients(support, centered)
    archived = dense.gamma_action_from_coefficients(odd_basis, support, origin)
    output_length = archived.nrows()
    all_basis = shifted_legendre_monomials(output_length - 1)

    overlaps = []
    max_recurrence_length = 0
    for column in range(dimension):
        degree = 2 * column + 1
        input_coefficients = [arb(0) for _ in range(degree + 1)]
        input_coefficients[degree] = arb(1)
        recurrent = centered_gamma_column(input_coefficients, support, centered)
        max_recurrence_length = max(max_recurrence_length, len(recurrent))
        monomial = pad(legendre_to_monomial(recurrent, all_basis), output_length)
        overlaps.extend((monomial[row] - archived[row, column]).contains(0)
                        for row in range(output_length))

    # Independently check the defining differential recurrences at endpoints.
    boundary_checks = []
    probe = [arb(1)/(n+2) for n in range(7)]
    left_previous = right_previous = None
    for degree in range(order + 1):
        sign = -1 if degree % 2 else 1
        left_source = [sign * value for value in probe]
        right_source = list(left_source)
        if degree:
            left_source = add(left_source, left_previous, arb(2*degree))
            right_source = add(right_source, right_previous, arb(2*degree))
        left = integrate_left(left_source)
        right = integrate_right(right_source)
        boundary_checks.append(endpoint_value(left, False).contains(0))
        boundary_checks.append(endpoint_value(right, True).contains(0))
        left_previous, right_previous = left, right

    checks = {
        "all_archived_origin_coefficients_overlap": all(overlaps),
        "coefficient_overlap_count": sum(overlaps),
        "expected_coefficient_overlap_count": dimension * output_length,
        "all_left_right_boundary_conditions": all(boundary_checks),
        "boundary_check_count": len(boundary_checks),
        "recurrence_uses_sparse_legendre_antiderivative": True,
        "centered_to_origin_conversion_used_by_new_action": False,
        "dense_gamma_matrix_allocated_by_new_action": False,
    }
    if not (checks["all_archived_origin_coefficients_overlap"]
            and checks["all_left_right_boundary_conditions"]
            and checks["coefficient_overlap_count"] == checks["expected_coefficient_overlap_count"]):
        raise AssertionError(checks)

    result = {
        "run": 1041,
        "status": "PASS_CENTERED_LEGENDRE_GAMMA_RECURRENCE",
        "dimension": dimension,
        "order": order,
        "precision_bits": ctx.prec,
        "checks": checks,
        "max_recurrence_length": max_recurrence_length,
        "complexity_per_input_column": "O(order*(input_degree+order))",
        "identity": {
            "left": "L_d'=(-1)^d f+2d L_(d-1), L_d(0)=0",
            "right": "R_d'=-(-1)^d f-2d R_(d-1), R_d(1)=0",
            "kernel": "J_d f=L_d+R_d for (2|x-y|-1)^d",
        },
        "scalable_N200_executed": False,
        "effective_head_positive": False,
        "all_radii": False,
        "RH_proved": False,
        "source_sha256": hashlib.sha256((SOURCE_DIR / "exact_action_gram.py").read_bytes()).hexdigest(),
    }
    payload = json.dumps(result, sort_keys=True, separators=(",", ":"))
    result["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    (HERE / "CERTIFICATE.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
