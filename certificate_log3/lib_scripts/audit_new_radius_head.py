"""Independent double-moment audit plus interval positivity of a new-radius head."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import identity, load_symmetric
from certify_nested_residual import triangular_test
from exact_action_gram import active_prime_powers, ball, basis, harmonic, polar_data, rho_coefficients
from centered_rho_kernel import centered_coefficients, monomial_coefficients


def independent_head(support, dimension, order, polynomial=None, polar_dimension=None):
    length = 2 * dimension
    _, coefficients = basis(dimension)
    norms = [(arb(4 * index + 3) / 2).sqrt() for index in range(dimension)]
    potential = arb_mat(dimension, dimension)
    for row in range(dimension):
        degree = 2 * row + 1
        for column in range(dimension):
            other = 2 * column + 1
            if row == column:
                potential[row, column] = 1 - arb(2).log() + 2 * sum(
                    (arb(1) / ((2 * index - 1) * 2 * index * (2 * index + 1))
                     for index in range(1, degree + 1)), arb(0))
            else:
                potential[row, column] = 2 * norms[row] * norms[column] / (abs(degree - other) * (degree + other + 1))
    kernel = arb_mat(length, length)
    polynomial = [ball(value) for value in rho_coefficients(order)] if polynomial is None else polynomial
    for degree, coefficient in enumerate(polynomial):
        moments = [Fraction(1, degree + 1)]
        for power in range(length - 1):
            moments.append(moments[-1] * Fraction(power + 1, power + degree + 2))
        scale = -4 * support * coefficient * (2 * support)**degree
        for row in range(length):
            for column in range(length):
                kernel[row, column] += scale * ball((moments[row] + moments[column]) / (row + column + degree + 2))
    result = potential + coefficients * kernel * coefficients.transpose()
    for number, prime in active_prime_powers(support):
        shift = arb(number).log() / (2 * support)
        endpoint = 1 - shift
        translated = arb_mat(dimension, length)
        for row in range(dimension):
            for power in range(2 * row + 2):
                translated[row, power] = sum((coefficients[row, source] * comb(source, power) * shift**(source - power)
                                             for source in range(power, 2 * row + 2)), arb(0))
        moments = arb_mat([[2 * endpoint**(row + column + 1) / (row + column + 1)
                           for column in range(length)] for row in range(length)])
        translated_matrix = coefficients * moments * translated.transpose()
        result -= arb(prime).log() / arb(number).sqrt() * (translated_matrix + translated_matrix.transpose())
    vector, _ = polar_data(coefficients, support)
    if polar_dimension is not None:
        for index in range(polar_dimension, dimension):
            vector[index, 0] = 0
    result -= 2 * support * vector * vector.transpose()
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    for index in range(dimension):
        result[index, index] += ball(harmonic(2 * index + 1)) + constant
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--audit-size', type=int, default=12)
    parser.add_argument('--consistency-tolerance', default='1e-60')
    args = parser.parse_args()
    mp.mp.dps = 130
    report = json.loads((args.directory / 'report.json').read_text(encoding='utf-8'))
    ctx.prec = max(768, report['precision'])
    tolerance = arb(args.consistency_tolerance)
    if not tolerance.is_finite() or not tolerance > 0:
        raise ValueError('Positive finite consistency tolerance required')
    support = arb(report['radius_specification'])
    head = load_symmetric(args.directory / 'head.txt')
    kernel_model = report.get('kernel_model', 'origin')
    if kernel_model not in ('origin', 'centered'):
        raise ValueError('Unknown kernel model')
    polynomial = (monomial_coefficients(support, centered_coefficients(support, report['rho_order']))
                  if kernel_model == 'centered' else None)
    if not 0 < args.audit_size <= head.nrows():
        raise ValueError('Audit size must fit in the produced head')
    audit = independent_head(support, args.audit_size, report['rho_order'], polynomial,
                             report.get('polar_projection_dimension', head.nrows()))
    discrepancy = max(sum((abs(head[row, column] - audit[row, column]).upper()
                           for column in range(args.audit_size)), arb(0)).upper()
                      for row in range(args.audit_size))
    overlaps = sum(head[row, column].overlaps(audit[row, column])
                   for row in range(args.audit_size) for column in range(args.audit_size))
    error = arb(report['total_operator_error']).upper()
    result, transform = triangular_test(head - error * identity(head.nrows()))
    result.update(scope='Finite analytic compression only; independent audit restricted to the stated principal block',
                  radius=report['radius_specification'], dimension=head.nrows(),
                  precision=ctx.prec,
                  independently_audited_entries=args.audit_size**2, interval_overlaps=overlaps,
                  independent_numerical_consistency=('PASS' if overlaps == args.audit_size**2
                                                      and discrepancy < tolerance else 'INCONCLUSIVE'),
                  consistency_tolerance=str(tolerance),
                  overlap_proves_symbolic_identity=False,
                  independent_block_norm_difference=str(discrepancy), model_error=str(error),
                  head_sha256=hashlib.sha256((args.directory / 'head.txt').read_bytes()).hexdigest(),
                  full_infinite_positivity=False, all_radii=False)
    if transform is not None:
        args.output.with_suffix('.transform.json').write_text(json.dumps(transform) + '\n', encoding='utf-8')
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
