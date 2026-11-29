"""Bound all remaining Schur losses using one entire outer Gram."""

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
from schur_increment import finite_schur


def symmetric(matrix):
    return (matrix + matrix.transpose()) / 2


def woodbury_remaining(shifted_head, gram, beta, head_size):
    dimension = shifted_head.nrows()
    coupling = block(shifted_head, head_size, dimension, 0, head_size)
    tail = block(shifted_head, head_size, dimension, head_size, dimension)
    gram_head = block(gram, 0, head_size, 0, head_size)
    gram_cross = block(gram, head_size, dimension, 0, head_size)
    gram_tail = block(gram, head_size, dimension, head_size, dimension)
    positive_ldl(tail)
    candidate = tail.inv() * coupling
    corrected_tail = tail - gram_tail / beta
    positive_ldl(corrected_tail)
    residual_gram = (gram_head - gram_cross.transpose() * candidate
                     - candidate.transpose() * gram_cross
                     + candidate.transpose() * gram_tail * candidate)
    residual_cross = gram_cross - gram_tail * candidate
    return symmetric(residual_gram / beta + residual_cross.transpose()
                     * corrected_tail.inv() * residual_cross / beta**2)


def relative_bound(metric, loss, transform, proposal=None):
    transformed_metric = symmetric(transform.transpose() * metric * transform)
    transformed_loss = symmetric(transform.transpose() * loss * transform)
    dimension = metric.nrows()
    margin = min((transformed_metric[row, row] - sum(
        (abs(transformed_metric[row, column]).upper() for column in range(dimension) if column != row),
        arb(0))).lower() for row in range(dimension))
    if not margin > 0:
        raise ValueError('Reference transform has no positive metric margin')
    if proposal is None:
        midpoint = mp.matrix([[mp.mpf(transformed_loss[row, column].mid().str(140, radius=False))
                               for column in range(dimension)] for row in range(dimension)])
        eigenvalues = mp.eigsy(midpoint, eigvals_only=True)
        estimate = max(mp.mpf(0), eigenvalues[dimension - 1]) / mp.mpf(margin.mid().str(140, radius=False))
        for digits in (70, 50, 30, 15):
            candidate = mp.nstr(estimate + mp.mpf(10)**(-digits), 110)
            try:
                pivot = positive_ldl(arb(candidate) * transformed_metric - transformed_loss)
                return candidate, pivot
            except ValueError:
                continue
        raise ValueError('No verified relative budget from the numerical proposal')
    bound = arb(proposal)
    if not bound >= 0 or not bound.is_finite():
        raise ValueError('Invalid saved relative budget')
    return proposal, positive_ldl(bound * transformed_metric - transformed_loss)


def remaining_envelopes(shifted_head, gram, beta, model_error, head_size, start):
    dimension = shifted_head.nrows()
    if (not 0 < head_size < start < dimension or not beta.is_finite()
            or not model_error.is_finite() or not beta > 0 or not model_error >= 0):
        raise ValueError('Invalid decomposition or tail/model-error bound')
    corrected = shifted_head - gram / beta
    lower_infinite = symmetric(finite_schur(corrected, head_size, dimension))
    reference = symmetric(finite_schur(shifted_head, head_size, start))
    final_model = symmetric(finite_schur(shifted_head, head_size, dimension))
    upper_head = shifted_head + 2 * model_error * identity(dimension)
    upper_start = symmetric(finite_schur(upper_head, head_size, start))
    upper_final = symmetric(finite_schur(upper_head, head_size, dimension))
    losses = {
        'model_remaining_after_outer': symmetric(final_model - lower_infinite),
        'model_total_after_start': symmetric(reference - lower_infinite),
        'actual_remaining_after_outer': symmetric(upper_final - lower_infinite),
        'actual_total_after_start': symmetric(upper_start - lower_infinite),
    }
    return reference, lower_infinite, losses


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--head-size', type=int, default=60)
    parser.add_argument('--start', type=int, default=100)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    ctx.prec = 768
    mp.mp.dps = 130
    certificate_path = args.directory / 'schur_certificate.json'
    certificate = json.loads(certificate_path.read_text(encoding='utf-8'))
    certificate_hash = hashlib.sha256(certificate_path.read_bytes()).hexdigest()
    for filename, field in [('head.txt', 'head_sha256'), ('infinite_gram.txt', 'gram_sha256')]:
        if hashlib.sha256((args.directory / filename).read_bytes()).hexdigest() != certificate[field]:
            raise ValueError('Input hash mismatch')
    head = load_symmetric(args.directory / 'head.txt')
    gram = load_symmetric(args.directory / 'infinite_gram.txt')
    error = arb(certificate['whole_operator_error']).upper()
    beta = arb(certificate['beta_shifted_model']).lower()
    shifted = head - error * identity(head.nrows())
    reference, lower, losses = remaining_envelopes(shifted, gram, beta, error, args.head_size, args.start)
    saved = json.loads(args.output.read_text(encoding='utf-8')) if args.replay else None
    if saved and saved['parent_certificate_sha256'] != certificate_hash:
        raise ValueError('Parent tail certificate changed')
    woodbury = woodbury_remaining(shifted, gram, beta, args.head_size)
    remainder = losses['model_remaining_after_outer']
    overlap = sum(woodbury[row, column].overlaps(remainder[row, column])
                  for row in range(args.head_size) for column in range(args.head_size))
    if overlap != args.head_size**2:
        raise AssertionError('Independent Woodbury and Schur differences disagree')
    discrepancy = max(sum((abs(woodbury[row, column] - remainder[row, column]).upper()
                           for column in range(args.head_size)), arb(0)).upper()
                      for row in range(args.head_size))
    transform_path = args.output.with_suffix('.transform.json')
    entries = json.loads(transform_path.read_text(encoding='utf-8')) if args.replay else None
    reference_certificate, entries = triangular_test(reference, entries)
    if reference_certificate['status'] != 'PASS':
        raise ValueError('Reference head not certified positive')
    if not args.replay:
        transform_path.write_text(json.dumps(entries) + '\n', encoding='utf-8')
    transform = arb_mat([[arb(value) for value in row] for row in entries])
    results = {}
    for name, loss in losses.items():
        proposal = saved['budgets'][name]['relative_upper'] if saved else None
        bound, pivot = relative_bound(reference, loss, transform, proposal)
        results[name] = {'relative_upper': bound, 'interval_LDL_pivot': str(pivot),
                         'less_than_one': bool(arb(bound) < 1)}
    lower_certificate, _ = triangular_test(lower, entries)
    result = {
        'scope': 'ALL remaining blocks at the recorded radius; not all radii',
        'parent_certificate_sha256': certificate_hash,
        'radius': certificate['radius_specification'], 'head_size': args.head_size,
        'start': args.start, 'outer_dimension': head.nrows(), 'budgets': results,
        'reference': 'Schur at start of the fixed lower model B=Ahat-eta I',
        'beta': str(beta), 'model_error': str(error),
        'all_remaining_blocks': True, 'all_radii': False,
        'reference_certificate': reference_certificate,
        'infinite_lower_in_reference_coordinates': lower_certificate,
        'replay_without_numerical_solver': args.replay,
        'head_sha256': certificate['head_sha256'], 'gram_sha256': certificate['gram_sha256'],
        'transform_sha256': hashlib.sha256(transform_path.read_bytes()).hexdigest(),
        'actual_transfer': 'B <= A <= B+2eta I; monotonicity of finite and infinite form infima',
        'correlations': 'All head/tail and Gram off-diagonal blocks retained',
        'woodbury_identity_overlaps': overlap, 'woodbury_discrepancy_norm_upper': str(discrepancy),
    }
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
