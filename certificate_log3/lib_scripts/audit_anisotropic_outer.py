"""Test a matrix outer block, then retain its cross terms by exact elimination."""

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
from certify_weighted_tail_bridge import propose_beta, upper_witness


def quadratic(matrix, direction):
    return (direction.transpose() * matrix * direction)[0, 0]


def quotient_record(matrix, gram, saved=None):
    if saved is None:
        numerator, _, _, entries = propose_beta(matrix, gram)
    else:
        numerator, entries = saved['sufficient_numerator'], saved['entries']
    positive_ldl(matrix - gram / (arb(numerator) / 100))
    direction = arb_mat(len(entries), 1, [arb(value) for value in entries])
    denominator = quadratic(matrix, direction)
    if not denominator > 0:
        raise ValueError('Uncertified quotient denominator')
    lower = (quadratic(gram, direction) / denominator).lower()
    return {'entries': entries, 'necessary_lower': str(lower),
            'sufficient_numerator': numerator, 'sufficient_denominator': 100}, lower


def discrepancy(matrix):
    return max(sum((abs(matrix[row, column]).upper() for column in range(matrix.ncols())),
                   arb(0)).upper() for row in range(matrix.nrows()))


def residual_gram(inner, cross, outer, candidate):
    return (inner - cross * candidate - candidate.transpose() * cross.transpose()
            + candidate.transpose() * outer * candidate)


def separator_matrix(inner, outer, coupling, next_coupling, next_diagonal):
    if not next_diagonal > 0:
        raise ValueError('Positive next diagonal required')
    return (outer - next_coupling * next_coupling.transpose() / next_diagonal
            - coupling * inner.inv() * coupling.transpose())


def authenticate(directory, extended=False):
    report_path = directory / 'report.json'
    report = json.loads(report_path.read_text(encoding='utf-8'))
    fields = {'head': report['head_sha256']} if extended else report['sha256']
    for name, digest in fields.items():
        if hashlib.sha256((directory / f'{name}.txt').read_bytes()).hexdigest() != digest:
            raise ValueError('Matrix input hash mismatch')
    return report, hashlib.sha256(report_path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('original', type=Path)
    parser.add_argument('expanded', type=Path)
    parser.add_argument('boundary', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    original, original_hash = authenticate(args.original)
    expanded, expanded_hash = authenticate(args.expanded)
    boundary, boundary_hash = authenticate(args.boundary, True)
    for field in ('radius_specification', 'rho_order', 'kernel_model', 'polar_projection_dimension'):
        if not original[field] == expanded[field] == boundary[field]:
            raise ValueError('Not the same analytic model')
    if (original['dimension'], expanded['dimension'], boundary['dimension']) != (32, 40, 41):
        raise ValueError('This audit requires the stated 12/32/40 split and next basis vector')
    ctx.prec = max(original['precision'], expanded['precision'], boundary['precision'])
    mp.mp.dps = 140
    saved = json.loads(args.output.read_text(encoding='utf-8')) if args.replay else None
    hashes = {'original': original_hash, 'expanded': expanded_hash, 'boundary': boundary_hash}
    if saved and saved['report_hashes'] != hashes:
        raise ValueError('Replay input report changed')
    error = max(arb(original['total_operator_error']).upper(), arb(expanded['total_operator_error']).upper())
    head = load_symmetric(args.expanded / 'head.txt') - error * identity(40)
    boundary_head = load_symmetric(args.boundary / 'head.txt') - error * identity(41)
    old_head = load_symmetric(args.original / 'head.txt') - error * identity(32)
    gram = load_symmetric(args.expanded / 'infinite_gram.txt')
    old_gram = load_symmetric(args.original / 'infinite_gram.txt')
    next_rows = block(head, 32, 40, 0, 32)
    gram_split_error = discrepancy(old_gram - next_rows.transpose() * next_rows - block(gram, 0, 32, 0, 32))
    head_error = max(discrepancy(block(head, 0, 32, 0, 32) - old_head),
                     discrepancy(head - block(boundary_head, 0, 40, 0, 40)))
    if not gram_split_error < arb('1e-100') or not head_error < arb('1e-100'):
        raise AssertionError('Same-model split or independent-head check failed')
    inner = block(head, 12, 32, 12, 32)
    outer = block(head, 32, 40, 32, 40)
    coupling = block(head, 32, 40, 12, 32)
    next_coupling = block(boundary_head, 32, 40, 40, 41)
    next_diagonal = boundary_head[40, 40]
    positive_ldl(inner)
    positive_ldl(outer)
    inverse = outer.inv()
    debit = coupling.transpose() * inverse * coupling
    fraction_record, fraction_lower = quotient_record(inner, debit,
        saved['block_diagonal_family']['fraction_necessary'] if saved else None)
    next_debit = (next_coupling.transpose() * inverse * next_coupling)[0, 0]
    if not next_diagonal > 0:
        raise ValueError('Positive next diagonal required for the boundary budget')
    fraction_upper = (1 - next_debit / next_diagonal).upper()
    separator = separator_matrix(inner, outer, coupling, next_coupling, next_diagonal)
    separator_witness = (saved['general_block_diagonal_family']['witness'] if saved
                         else upper_witness(separator))
    separator_direction = arb_mat(8, 1, [arb(value) for value in separator_witness['entries']])
    separator_value = quadratic(separator, separator_direction)
    masked = arb_mat(29, 29)
    for row in range(20):
        for column in range(20):
            masked[row, column] = inner[row, column]
    for row in range(8):
        for column in range(8):
            masked[20 + row, 20 + column] = outer[row, column]
        for column in range(20):
            masked[20 + row, column] = masked[column, 20 + row] = coupling[row, column]
        masked[20 + row, 28] = masked[28, 20 + row] = next_coupling[row, 0]
    masked[28, 28] = next_diagonal
    if saved:
        lifted_entries = saved['general_block_diagonal_family']['actual_witness_entries']
    else:
        left = -inner.inv() * coupling.transpose() * separator_direction
        last = -(next_coupling.transpose() * separator_direction)[0, 0] / next_diagonal
        lifted_entries = [left[row, 0].mid().str(110, radius=False) for row in range(20)]
        lifted_entries += separator_witness['entries']
        lifted_entries += [last.mid().str(110, radius=False)]
    lifted = arb_mat(29, 1, [arb(value) for value in lifted_entries])
    actual_masked_upper = (quadratic(masked, lifted) + 4 * error * quadratic(identity(29), lifted)).upper()
    candidate = inverse * coupling
    short = inner - debit
    positive_ldl(short)
    gram_inner = block(gram, 12, 32, 12, 32)
    gram_cross = block(gram, 12, 32, 32, 40)
    gram_outer = block(gram, 32, 40, 32, 40)
    residual = residual_gram(gram_inner, gram_cross, gram_outer, candidate)
    embedding = arb_mat(40, 20)
    for index in range(20):
        embedding[12 + index, index] = 1
    for row in range(8):
        for column in range(20):
            embedding[32 + row, column] = -candidate[row, column]
    residual_error = discrepancy(residual - embedding.transpose() * gram * embedding)
    if not residual_error < arb('1e-100'):
        raise AssertionError('Cross-term residual identity failed')
    residual_record, residual_floor = quotient_record(short, residual,
        saved['cross_preserving_short']['beta_necessary'] if saved else None)
    next_short_upper = (next_diagonal - next_debit).upper()
    all_tail = block(head, 12, 40, 12, 40)
    head_coupling = block(head, 12, 40, 0, 12)
    positive_ldl(all_tail)
    schur = block(head, 0, 12, 0, 12) - head_coupling.transpose() * all_tail.inv() * head_coupling
    transform_path = args.output.with_suffix('.schur_transform.json')
    transform = json.loads(transform_path.read_text(encoding='utf-8')) if saved else None
    schur_test, transform = triangular_test(schur, transform)
    if transform is not None and not saved:
        transform_path.write_text(json.dumps(transform) + '\n', encoding='utf-8')
    result = {'scope': 'Same a=2 model; finite matrix outer block and whole remaining action Gram',
              'report_hashes': hashes, 'model_error': str(error),
              'head_consistency_norm_upper': str(head_error),
              'entire_gram_split_norm_upper': str(gram_split_error),
              'block_diagonal_family': {
                  'comparison': 'theta D_(32:40) direct_sum beta I on Q40',
                  'fraction_necessary': fraction_record,
                  'fraction_allowed_upper': str(fraction_upper),
                  'no_theta_beta_possible': bool(fraction_lower > fraction_upper)},
              'general_block_diagonal_family': {
                  'comparison': 'ANY positive X direct_sum Y on (32:40) plus Q40',
                  'witness': separator_witness, 'separator_quadratic': str(separator_value),
                  'no_positive_block_diagonal_comparison': bool(separator_value < 0),
                  'actual_witness_entries': lifted_entries,
                  'actual_masked_quadratic_upper': str(actual_masked_upper),
                  'actual_form_block_diagonal_no_go': bool(actual_masked_upper < 0),
                  'actual_form_counterexample': False},
              'cross_preserving_short': {
                  'residual_identity_norm_upper': str(residual_error),
                  'beta_necessary': residual_record,
                  'beta_allowed_upper': str(next_short_upper),
                  'no_scalar_beta_after_exact_short': bool(residual_floor > next_short_upper)},
              'finite_schur_40': schur_test,
              'infinite_positivity': False, 'all_radii_positive': False,
              'replay_without_numerical_solver': args.replay}
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: value for key, value in result.items() if key not in ('block_diagonal_family', 'cross_preserving_short', 'general_block_diagonal_family')}, indent=2), flush=True)
    print('Block diagonal no-go:', fraction_lower > fraction_upper, flush=True)
    print('Arbitrary block diagonal no-go:', separator_value < 0, flush=True)
    print('Exact-short scalar no-go:', residual_floor > next_short_upper, flush=True)


if __name__ == '__main__':
    main()
