"""Replay saved witnesses and finite inequalities without an eigensolver."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_finite_schur import identity, load_symmetric, positive_ldl
from audit_new_radius_head import independent_head
from centered_rho_kernel import centered_coefficients, monomial_coefficients
from certify_nested_residual import block, triangular_test
from exact_action_gram import ball, harmonic


def vector(entries):
    return arb_mat(len(entries), 1, [arb(value) for value in entries])


def quadratic(matrix, direction):
    return (direction.transpose() * matrix * direction)[0, 0]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    record = json.loads(args.certificate.read_text(encoding='utf-8'))
    report = json.loads((args.directory / 'report.json').read_text(encoding='utf-8'))
    ctx.prec = max(1024, report['precision'])
    for name, field in (('head', 'head_sha256'), ('infinite_gram', 'gram_sha256')):
        if hashlib.sha256((args.directory / f'{name}.txt').read_bytes()).hexdigest() != record[field]:
            raise ValueError('Certificate input hash mismatch')
    dimension, cutoff = record['dimension'], record['head_size']
    support = arb(report['radius_specification'])
    error = arb(report['total_operator_error']).upper()
    head = load_symmetric(args.directory / 'head.txt') - error * identity(dimension)
    gram = load_symmetric(args.directory / 'infinite_gram.txt')
    tail = block(head, cutoff, dimension, cutoff, dimension)
    tail_gram = block(gram, cutoff, dimension, cutoff, dimension)
    positive_ldl(tail)
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    reference = arb_mat(dimension - cutoff, dimension - cutoff)
    for index in range(dimension - cutoff):
        reference[index, index] = ball(harmonic(2 * (cutoff + index) + 1)) + constant
    direction = vector(record['necessary_diagonal_weight_upper']['entries'])
    ratio = (quadratic(tail, direction) + 2 * error * quadratic(identity(dimension - cutoff), direction))
    ratio /= quadratic(reference, direction)
    if not ratio < arb('1.579e-12'):
        raise AssertionError('Diagonal-weight obstruction did not replay')
    polynomial = monomial_coefficients(support, centered_coefficients(support, report['rho_order']))
    boundary = independent_head(support, dimension + 1, report['rho_order'], polynomial,
                                report['polar_projection_dimension'])[dimension, dimension] + error
    checks = 0
    for trial in record['weighted_records']:
        weight = ball(Fraction(trial['weight']))
        chosen = reference if trial['reference'] == 'diagonal' else tail
        margin = tail - weight * chosen
        if trial['finite_weighted_test']['status'] == 'NEGATIVE_SURROGATE':
            direction = vector(trial['actual_weighted_inequality_obstruction']['entries'])
            if not quadratic(margin + 2 * error * identity(dimension - cutoff), direction) < 0:
                raise AssertionError('Actual weighted obstruction failed')
        else:
            beta = arb(trial['conditional_beta_numerator']) / trial['conditional_beta_denominator']
            positive_ldl(margin - tail_gram / beta)
            direction = vector(trial['necessary_beta_witness'])
            denominator = quadratic(margin, direction)
            if not denominator > 0:
                raise AssertionError('Nonpositive necessary-beta denominator')
            floor = quadratic(tail_gram, direction) / denominator
            ceiling = boundary - weight * (ball(harmonic(2 * dimension + 1)) + constant)
            if not floor > ceiling:
                raise AssertionError('Scalar outer comparison not excluded')
        checks += 1
    direction = vector(record['scalar_outer_comparison_obstruction']['entries'])
    floor = quadratic(tail_gram, direction) / quadratic(tail, direction)
    if not floor > boundary:
        raise AssertionError('General nonnegative-debit no-go failed')
    coupling = block(head, cutoff, dimension, 0, cutoff)
    schur = block(head, 0, cutoff, 0, cutoff) - coupling.transpose() * tail.inv() * coupling
    if record['finite_schur_test']['status'] == 'PASS':
        saved = json.loads(args.certificate.with_suffix('.finite_schur_transform.json').read_text(encoding='utf-8'))
        result, _ = triangular_test(schur, saved)
        if result['status'] != 'PASS':
            raise AssertionError('Finite Schur positivity replay failed')
    else:
        direction = vector(record['finite_schur_test']['replayable_witness']['entries'])
        if not quadratic(schur, direction) < 0:
            raise AssertionError('Negative model Schur witness failed')
    result = {'status': 'PASS', 'finite_weighted_cases': checks,
              'scope': 'Witnesses, finite bridge inequalities and scoped scalar no-go only',
              'independent_boundary_recomputed': True, 'numerical_eigensolver_used': False,
              'all_radii_positive': False,
              'certificate_sha256': hashlib.sha256(args.certificate.read_bytes()).hexdigest()}
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
