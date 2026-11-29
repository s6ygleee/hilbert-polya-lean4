"""Finite weighted bridge with the whole outer Gram; outer hypothesis stays explicit."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_finite_schur import identity, load_symmetric, positive_ldl
from certify_nested_residual import block, triangular_test
from exact_action_gram import ball, harmonic
from audit_new_radius_head import independent_head
from centered_rho_kernel import centered_coefficients, monomial_coefficients


def weighted_bridge(tail, reference, gram, weight, beta):
    if not 0 < weight < 1 or not beta > 0:
        raise ValueError('Need 0 < weight < 1 and beta > 0')
    return tail - weight * reference - gram / beta


def propose_beta(matrix, gram):
    dimension = matrix.nrows()
    midpoint = mp.matrix([[mp.mpf(matrix[row, column].mid().str(140, radius=False))
                           for column in range(dimension)] for row in range(dimension)])
    gram_midpoint = mp.matrix([[mp.mpf(gram[row, column].mid().str(140, radius=False))
                                for column in range(dimension)] for row in range(dimension)])
    inverse = mp.inverse(mp.cholesky(midpoint))
    relative = inverse * gram_midpoint * inverse.T
    values, vectors = mp.eigsy((relative + relative.T) / 2)
    largest = values[dimension - 1]
    witness = inverse.T * vectors[:, dimension - 1]
    entries = [mp.nstr(witness[row], 110) for row in range(dimension)]
    direction = arb_mat(dimension, 1, [arb(value) for value in entries])
    denominator = (direction.transpose() * matrix * direction)[0, 0]
    if not denominator > 0:
        raise ValueError('Uncertified generalized witness denominator')
    necessary = ((direction.transpose() * gram * direction)[0, 0] / denominator).lower()
    numerator = max(1, int(mp.ceil(100 * largest)) + 1)
    for _ in range(12):
        beta = arb(numerator) / 100
        try:
            pivot = positive_ldl(matrix - gram / beta)
        except ValueError:
            numerator *= 2
        else:
            return numerator, str(pivot), necessary, entries
    raise ValueError('No interval bridge certificate found')


def upper_witness(matrix, correction=arb(0), reference=None):
    dimension = matrix.nrows()
    midpoint = mp.matrix([[mp.mpf(matrix[row, column].mid().str(140, radius=False))
                           for column in range(dimension)] for row in range(dimension)])
    if reference is None:
        scaling = [mp.mpf(1) for _ in range(dimension)]
    else:
        scaling = [1 / mp.sqrt(mp.mpf(reference[index, index].mid().str(140, radius=False)))
                   for index in range(dimension)]
    weighted = mp.matrix([[midpoint[row, column] * scaling[row] * scaling[column]
                           for column in range(dimension)] for row in range(dimension)])
    _, vectors = mp.eigsy((weighted + weighted.T) / 2)
    entries = [mp.nstr(vectors[row, 0] * scaling[row], 110) for row in range(dimension)]
    direction = arb_mat(dimension, 1, [arb(value) for value in entries])
    norm = (direction.transpose() * direction)[0, 0]
    value = (direction.transpose() * matrix * direction)[0, 0]
    upper = (value + correction * norm).upper()
    result = {'entries': entries, 'quadratic_interval': str(value),
              'norm_squared': str(norm), 'upper_after_correction': str(upper),
              'negative_after_correction': bool(upper < 0)}
    if reference is not None:
        denominator = (direction.transpose() * reference * direction)[0, 0]
        if not denominator > 0:
            raise ValueError('Uncertified reference denominator')
        result['weighted_rayleigh_upper'] = str((upper / denominator).upper())
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--head-size', type=int, default=12)
    parser.add_argument('--envelopes', type=Path, required=True)
    args = parser.parse_args()
    report = json.loads((args.directory / 'report.json').read_text(encoding='utf-8'))
    envelope = json.loads(args.envelopes.read_text(encoding='utf-8'))
    ctx.prec = max(1024, report['precision'])
    mp.mp.dps = 140
    for name in ('head', 'infinite_gram'):
        path = args.directory / f'{name}.txt'
        if hashlib.sha256(path.read_bytes()).hexdigest() != report['sha256'][name]:
            raise ValueError('Input hash mismatch')
    if (report['radius_specification'] != envelope['radius_specification']
            or report['kernel_model'] != envelope['kernel_model']):
        raise ValueError('Envelope radius or kernel differs')
    head = load_symmetric(args.directory / 'head.txt')
    gram = load_symmetric(args.directory / 'infinite_gram.txt')
    dimension, cutoff = head.nrows(), args.head_size
    if not 0 < cutoff < dimension or report['polar_projection_dimension'] > dimension:
        raise ValueError('Polar model must be contained in the full finite section')
    support = arb(report['radius_specification'])
    error = arb(report['total_operator_error']).upper()
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    shifted = head - error * identity(dimension)
    tail = block(shifted, cutoff, dimension, cutoff, dimension)
    coupling = block(shifted, cutoff, dimension, 0, cutoff)
    low = block(shifted, 0, cutoff, 0, cutoff)
    tail_gram = block(gram, cutoff, dimension, cutoff, dimension)
    reference = arb_mat(dimension - cutoff, dimension - cutoff)
    for index in range(dimension - cutoff):
        value = ball(harmonic(2 * (cutoff + index) + 1)) + constant
        if not value > 0:
            raise ValueError('Reference weight not positive')
        reference[index, index] = value
    tail_result, _ = triangular_test(tail)
    finite_schur_result = {'status': 'NOT_TESTED'}
    if tail_result['status'] == 'PASS':
        finite_schur = low - coupling.transpose() * tail.inv() * coupling
        finite_schur_result, transform = triangular_test(finite_schur)
        if transform is not None:
            args.output.with_suffix('.finite_schur_transform.json').write_text(
                json.dumps(transform) + '\n', encoding='utf-8')
        if finite_schur_result['status'] == 'NEGATIVE_SURROGATE':
            finite_schur_result['replayable_witness'] = upper_witness(finite_schur)
    records = []
    polynomial = monomial_coefficients(support, centered_coefficients(support, report['rho_order']))
    boundary_head = independent_head(support, dimension + 1, report['rho_order'], polynomial,
                                     report['polar_projection_dimension'])
    boundary_upper = (boundary_head[dimension, dimension] + error).upper()
    boundary_weight = ball(harmonic(2 * dimension + 1)) + constant
    _, _, scalar_floor, scalar_witness = propose_beta(tail, tail_gram)
    trials = [('diagonal', '1/4', arb(1) / 4, reference),
              ('diagonal', '1/2', arb(1) / 2, reference),
              ('diagonal', '3/4', arb(3) / 4, reference),
              ('diagonal', '1/100000000000000', arb(1) / 10**14, reference),
              ('full_finite_tail', '1/2', arb(1) / 2, tail)]
    for kind, label, weight, chosen_reference in trials:
        margin = tail - weight * chosen_reference
        finite_test, _ = triangular_test(margin)
        record = {'reference': kind, 'weight': label, 'finite_weighted_test': finite_test}
        if finite_test['status'] == 'NEGATIVE_SURROGATE':
            record['actual_weighted_inequality_obstruction'] = upper_witness(margin, 2 * error)
        if finite_test['status'] == 'PASS':
            beta_numerator, pivot, necessary_beta, beta_witness = propose_beta(margin, tail_gram)
            beta = arb(beta_numerator) / 100
            known_lower = ((1 - weight) * (ball(harmonic(2 * dimension + 1)) + constant)
                           - arb(envelope['gamma_odd_norm_upper'])
                           - arb(envelope['arithmetic_degree_upper']) - 2 * error).lower()
            record.update(conditional_beta_numerator=beta_numerator,
                          conditional_beta_denominator=100,
                          bridge_LDL_min_pivot=pivot,
                          known_outer_shifted_lower=str(known_lower),
                          missing_outer_improvement=str((beta - known_lower).upper()),
                          whole_outer_hypothesis_certified=bool(known_lower >= beta),
                          necessary_beta_lower=str(necessary_beta),
                          necessary_beta_witness=beta_witness,
                          boundary_outer_beta_upper=str((boundary_upper - weight * boundary_weight).upper()),
                          no_scalar_beta_possible=bool(necessary_beta > boundary_upper - weight * boundary_weight),
                          bridge_status='PASS_CONDITIONAL_ONLY')
        records.append(record)
    result = {
        'scope': 'Actual polynomial model, entire outer Gram, conditional weighted tail only',
        'radius': report['radius_specification'], 'dimension': dimension, 'head_size': cutoff,
        'finite_tail_test': tail_result, 'finite_schur_test': finite_schur_result,
        'weighted_records': records, 'head_sha256': report['sha256']['head'],
        'gram_sha256': report['sha256']['infinite_gram'],
        'envelope_sha256': hashlib.sha256(args.envelopes.read_bytes()).hexdigest(),
        'model_error': str(error), 'infinite_tail_certified': False,
        'actual_boundary_diagonal_upper': str(boundary_upper),
        'scalar_outer_comparison_obstruction': {
            'necessary_beta_lower_without_weight_debit': str(scalar_floor),
            'entries': scalar_witness,
            'allowed_beta_upper': str(boundary_upper),
            'no_nonnegative_reference_debit_can_fix': bool(scalar_floor > boundary_upper),
            'scope': 'This model and 12/32 split; replacing the entire outer block by beta I only',
        },
        'necessary_diagonal_weight_upper': upper_witness(tail, 2 * error, reference),
        'all_radii_positive': False, 'score_increased': False,
    }
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
