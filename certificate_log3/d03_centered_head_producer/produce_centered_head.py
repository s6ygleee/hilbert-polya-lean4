"""Produce the k=9 odd head directly in centered Legendre coordinates."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
SOURCE_DIR = RIEMANN / "lib_source"
SCRIPTS = (
    RIEMANN / "lib_scripts"
)
D01 = RIEMANN / "d01_centered_legendre_recurrence"
D02 = RIEMANN / "d02_legendre_translation_segment"
for path in (SOURCE_DIR, SCRIPTS, D01, D02):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
import exact_action_gram as dense  # noqa: E402
from centered_rho_kernel import centered_coefficients, operator_error  # noqa: E402
from verify_centered_recurrence import centered_gamma_column  # noqa: E402
from verify_translation_segment import (  # noqa: E402
    add,
    gaunt_coefficient,
    legendre_values,
    multiply_t,
    p_integrals,
    scaled_wronskian,
    shifted_normalized_legendre,
)


BRANCHES = [(2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2)]


def potential_entry(m, n):
    if m == n:
        correction = sum((Fraction(1, (2*j-1)*2*j*(2*j+1))
                          for j in range(1, m+1)), Fraction(0))
        raw = Fraction(2, 2*m+1) * (1 + 2*correction)
    else:
        raw = Fraction(2, abs(m-n)*(m+n+1))
    value = (arb((2*m+1)*(2*n+1))/4).sqrt() * dense.ball(raw)
    # log_moment_primitives(1) contains the constant -log(2).  In an
    # orthonormal basis this subtracts log(2) exactly on the diagonal.
    if m == n:
        value -= arb(2).log()
    return value


def interval_data(left_x, right_x, input_degrees, output_degree):
    left, right = 2*left_x-1, 2*right_x-1
    max_value_degree = max(max(input_degrees), output_degree)
    lv = legendre_values(left, max_value_degree)
    rv = legendre_values(right, max_value_degree)
    diagonal_integrals = p_integrals(left, right, 2*max(input_degrees))
    return left, right, lv, rv, diagonal_integrals


def mass_entry(m, n, data):
    left, right, lv, rv, diagonal_integrals = data
    scale = (arb((2*m+1)*(2*n+1))/4).sqrt()
    if m != n:
        delta_w = (scaled_wronskian(m, n, right, rv)
                   - scaled_wronskian(m, n, left, lv))
        return scale * (-delta_w / (m*(m+1)-n*(n+1)))
    total = arb(0)
    for ell in range(0, 2*m+1, 2):
        total += dense.ball(gaunt_coefficient(m, n, ell)) * diagonal_integrals[ell]
    return scale * total


def segment_mass_matrix(left, right, input_degrees, output_degree):
    data = interval_data(left, right, input_degrees, output_degree)
    return arb_mat([[mass_entry(m, n, data) for n in range(output_degree+1)]
                    for m in input_degrees])


def columns_to_matrix(columns, height):
    width = len(columns)
    result = arb_mat(height, width)
    for j, column in enumerate(columns):
        for i, value in enumerate(column):
            result[i, j] = value
    return result


def shifted_columns(input_degrees, shift):
    """Generate all requested translated columns in one three-term sweep."""
    maximum = max(input_degrees)
    delta = 2*shift
    p0 = [arb(2).sqrt()]
    normalized = {0: [value/arb(2).sqrt() for value in p0]}
    if maximum:
        p1 = [delta*arb(2).sqrt(), (arb(2)/3).sqrt()]
        normalized[1] = [(arb(3)/2).sqrt()*value for value in p1]
        previous, current = p0, p1
        for n in range(1, maximum):
            z_current = add(multiply_t(current), current, delta)
            following = add([arb(2*n+1)*value/(n+1) for value in z_current],
                            previous, -arb(n)/(n+1))
            scale = (arb(2*(n+1)+1)/2).sqrt()
            normalized[n+1] = [scale*value for value in following]
            previous, current = current, following
    return [normalized[degree] for degree in input_degrees]


def affine_columns(input_degrees, scale_t, offset_t):
    """phi_n under t -> scale_t*t+offset_t, in the local phi basis."""
    maximum = max(input_degrees)
    p0 = [arb(2).sqrt()]
    normalized = {0: [value/arb(2).sqrt() for value in p0]}
    if maximum:
        p1 = [offset_t*arb(2).sqrt(), scale_t*(arb(2)/3).sqrt()]
        normalized[1] = [(arb(3)/2).sqrt()*value for value in p1]
        previous, current = p0, p1
        for n in range(1, maximum):
            affine_current = add(
                [scale_t*value for value in multiply_t(current)],
                current,
                offset_t,
            )
            following = add(
                [arb(2*n+1)*value/(n+1) for value in affine_current],
                previous,
                -arb(n)/(n+1),
            )
            degree = n+1
            norm = (arb(2*degree+1)/2).sqrt()
            normalized[degree] = [norm*value for value in following]
            previous, current = current, following
    return [normalized[degree] for degree in input_degrees]


def build_head(dimension, order, support):
    input_degrees = [2*j+1 for j in range(dimension)]
    output_degree = input_degrees[-1] + order + 1
    centered = centered_coefficients(support, order)

    gamma_columns = []
    for degree in input_degrees:
        basis_vector = [arb(0) for _ in range(degree+1)]
        basis_vector[degree] = arb(1)
        gamma_columns.append(centered_gamma_column(basis_vector, support, centered))
    gamma = columns_to_matrix(gamma_columns, output_degree+1)

    low = arb_mat(dimension, dimension)
    for i, degree in enumerate(input_degrees):
        for j in range(dimension):
            low[i, j] = potential_entry(degree, input_degrees[j]) + gamma[degree, j]

    branch_receipts = []
    for number, prime in BRANCHES:
        shift = arb(number).log()/(2*support)
        weight = arb(prime).log()/arb(number).sqrt()
        local_scale = 1-shift
        # On x=local_scale*u, the unshifted test function has t-offset
        # -shift and the translated image has t-offset +shift.  Both affine
        # arguments remain in [-1,1], so no exponentially large global
        # translation coefficients are formed.
        local_minus = columns_to_matrix(
            affine_columns(input_degrees, local_scale, -shift),
            max(input_degrees)+1,
        )
        local_plus = columns_to_matrix(
            affine_columns(input_degrees, local_scale, shift),
            max(input_degrees)+1,
        )
        arithmetic = local_scale * (
            local_minus.transpose()*local_plus
            + local_plus.transpose()*local_minus
        )
        low -= weight * arithmetic
        branch_receipts.append({"number": number, "prime": prime,
                                "shift": str(shift), "weight": str(weight),
                                "translation_representation": "bounded affine local pullback"})

    low = (low+low.transpose())/2
    # polar_data depends on the degree labels, not on monomial arithmetic.
    _integers, archived_basis = dense.basis(dimension)
    pole, polar_error = dense.polar_data(archived_basis, support)
    head = low - 2*support*pole*pole.transpose()
    constant = -support.log()-(2*arb.pi()).log()-arb.const_euler()
    for i, degree in enumerate(input_degrees):
        head[i, i] += dense.ball(dense.harmonic(degree))+constant
    return head, polar_error, output_degree, branch_receipts


def dense_reference(dimension, order, support):
    """Independent archived-monomial head, used only at small audit cutoff."""
    from centered_rho_kernel import monomial_coefficients
    _integers, C = dense.basis(dimension)
    centered = centered_coefficients(support, order)
    origin = monomial_coefficients(support, centered)
    gamma = dense.gamma_action_from_coefficients(C, support, origin)
    height, length = gamma.nrows(), C.ncols()
    low = arb_mat(dimension, dimension)
    breaks = [arb(0), arb(1)]
    branches = []
    for number, prime in BRANCHES:
        shift = arb(number).log()/(2*support)
        weight = arb(prime).log()/arb(number).sqrt()
        branches.append((shift, weight, dense.shift_basis(C, shift, height),
                         dense.shift_basis(C, -shift, height)))
        breaks.extend([shift, 1-shift])
    breaks.sort(key=lambda x: float(x.mid()))
    for left, right in zip(breaks, breaks[1:]):
        midpoint = (left+right)/2
        image = arb_mat(gamma)
        for shift, weight, plus, minus in branches:
            if midpoint < 1-shift:
                image -= weight*plus
            if midpoint > shift:
                image -= weight*minus
        moments = [2*(right**(p+1)-left**(p+1))/(p+1) for p in range(length+height-1)]
        low += C*arb_mat([[moments[i+j] for j in range(height)] for i in range(length)])*image
    potential = [2*x for x in dense.log_moment_primitives(arb(1), 2*length-1)]
    low += C*arb_mat([[potential[i+j] for j in range(length)] for i in range(length)])*C.transpose()
    low = (low+low.transpose())/2
    pole, _ = dense.polar_data(C, support)
    head = low-2*support*pole*pole.transpose()
    constant = -support.log()-(2*arb.pi()).log()-arb.const_euler()
    for i in range(dimension):
        head[i, i] += dense.ball(dense.harmonic(2*i+1))+constant
    return head


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--dimension", type=int, default=8)
    parser.add_argument("--order", type=int, default=14)
    parser.add_argument("--precision", type=int, default=768)
    parser.add_argument("--audit-dense", action="store_true")
    args = parser.parse_args()
    ctx.prec = args.precision
    started = time.time()
    support = arb(9).log()/2
    head, polar_error, output_degree, branches = build_head(args.dimension, args.order, support)
    args.output.mkdir(parents=True, exist_ok=True)
    head_path = args.output/"head.txt"
    head_path.write_text(str(head)+"\n", encoding="ascii")
    checks = {"centered_remainder_formula_finite": operator_error(support, args.order).is_finite()}
    if args.audit_dense:
        reference = dense_reference(args.dimension, args.order, support)
        overlaps = [(head[i, j]-reference[i, j]).contains(0)
                    for i in range(args.dimension) for j in range(args.dimension)]
        checks.update(dense_reference_all_entries_overlap=all(overlaps),
                      dense_reference_entry_checks=len(overlaps))
    if not all(value for key, value in checks.items() if not key.endswith("checks")):
        raise AssertionError(checks)
    report = {
        "run": 1043,
        "status": "PASS_CENTERED_HEAD_PRODUCER" if args.audit_dense else "CENTERED_HEAD_GENERATED",
        "dimension": args.dimension,
        "order": args.order,
        "precision_bits": ctx.prec,
        "radius": "log(9)/2",
        "output_degree": output_degree,
        "branches": branches,
        "checks": checks,
        "arithmetic_representation": "bounded affine local pullback Gram",
        "gamma_operator_error": str(operator_error(support, args.order)),
        "polar_operator_error": str(polar_error),
        "head_sha256": hashlib.sha256(head_path.read_bytes()).hexdigest(),
        "elapsed_seconds": time.time()-started,
        "effective_head_positive": False,
        "all_radii": False,
        "RH_proved": False,
    }
    (args.output/"report.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
