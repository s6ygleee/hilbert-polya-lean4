"""Authenticate a nonzero finite inverse candidate using the ENTIRE residual Gram."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import identity, load_symmetric, negative_ldl_witness, positive_ldl


def block(matrix, row_start, row_stop, column_start, column_stop):
    return arb_mat([[matrix[row, column] for column in range(column_start, column_stop)]
                    for row in range(row_start, row_stop)])


def full_residual_gram(gram, coupling, complement, candidate):
    head_size = coupling.ncols()
    tail_size = coupling.nrows()
    embedding = arb_mat(head_size + tail_size, head_size)
    for row in range(head_size):
        embedding[row, row] = 1
    for row in range(tail_size):
        for column in range(head_size):
            embedding[head_size + row, column] = -candidate[row, column]
    finite_residual = coupling - complement * candidate
    return (finite_residual.transpose() * finite_residual
            + embedding.transpose() * gram * embedding)


def triangular_test(matrix, saved=None):
    dimension = matrix.nrows()
    if saved is None:
        midpoint = mp.matrix([[mp.mpf(matrix[row, column].mid().str(140, radius=False))
                               for column in range(dimension)] for row in range(dimension)])
        try:
            inverse = mp.inverse(mp.cholesky(midpoint).T)
        except ValueError:
            values, vectors = mp.eigsy(midpoint)
            direction = arb_mat(dimension, 1, [arb(mp.nstr(vectors[row, 0], 100))
                                              for row in range(dimension)])
            witness = (direction.transpose() * matrix * direction)[0, 0]
            return {'status': 'NEGATIVE_SURROGATE' if witness < 0 else 'INCONCLUSIVE',
                    'quadratic_witness': str(witness), 'actual_operator_counterexample': False}, None
        saved = [[mp.nstr(inverse[row, column], 100) if row <= column else '0'
                  for column in range(dimension)] for row in range(dimension)]
    if len(saved) != dimension or any(len(row) != dimension for row in saved):
        raise ValueError('Invalid congruence dimensions')
    transform = arb_mat([[arb(value) for value in row] for row in saved])
    if not all(transform[row, column] == 0 for row in range(dimension) for column in range(row)):
        raise ValueError('Nontriangular transform')
    if not all(transform[index, index] > 0 for index in range(dimension)):
        raise ValueError('Uncertified transform diagonal')
    transformed = transform.transpose() * matrix * transform
    margin = min((transformed[row, row] - sum((abs(transformed[row, column]).upper()
                  for column in range(dimension) if column != row), arb(0))).lower()
                 for row in range(dimension))
    norm_squared = sum((abs(transform[row, column]).upper()**2
                        for row in range(dimension) for column in range(dimension)), arb(0)).upper()
    result = {'status': 'PASS' if margin > 0 else 'INCONCLUSIVE',
              'congruence_margin': str(margin),
              'lower_bound': str((margin / norm_squared).lower()) if margin > 0 else None}
    negatives = [index for index in range(dimension) if transformed[index, index] < 0]
    if negatives:
        index = negatives[0]
        result.update(status='NEGATIVE_SURROGATE', witness_column=index,
                      quadratic_witness=str(transformed[index, index]), actual_operator_counterexample=False)
    return result, saved


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--head-size', type=int, default=60)
    parser.add_argument('--tail-lower', default='0.25')
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    ctx.prec = 768
    mp.mp.dps = 130
    certificate = json.loads((args.directory / 'schur_certificate.json').read_text(encoding='utf-8'))
    for name, field in (('head.txt', 'head_sha256'), ('infinite_gram.txt', 'gram_sha256')):
        if hashlib.sha256((args.directory / name).read_bytes()).hexdigest() != certificate[field]:
            raise ValueError('Input hash differs from the tail certificate')
    head = load_symmetric(args.directory / 'head.txt')
    gram = load_symmetric(args.directory / 'infinite_gram.txt')
    dimension = head.nrows()
    cutoff = args.head_size
    if not 0 < cutoff < dimension:
        raise ValueError('Need a proper finite head split')
    error = arb(certificate['whole_operator_error']).upper()
    beta = arb(certificate['beta_shifted_model']).lower()
    gamma = arb(args.tail_lower)
    if not 0 < gamma < beta:
        raise ValueError('Inner tail lower bound must lie strictly between zero and the outer bound')
    shifted = head - error * identity(dimension)
    complement = block(shifted, cutoff, dimension, cutoff, dimension)
    tail_gram = block(gram, cutoff, dimension, cutoff, dimension)
    tail_test = complement - gamma * identity(dimension - cutoff) - tail_gram / (beta - gamma)
    try:
        pivot = positive_ldl(tail_test)
    except ValueError as failure:
        record = {'status': 'INNER_TAIL_COMPARISON_INCONCLUSIVE',
                  'scope': 'This chosen inner-tail lower bound only, not actual positivity',
                  'head_size': cutoff, 'inner_tail_lower': str(gamma), 'outer_tail_lower': str(beta),
                  'actual_operator_counterexample': False, 'failure': str(failure),
                  'head_sha256': certificate['head_sha256'], 'gram_sha256': certificate['gram_sha256']}
        try:
            entries, value, index = negative_ldl_witness(tail_test)
            record.update(certified_negative_comparison=True, witness_entries=entries,
                          negative_pivot=index, quadratic_interval=str(value))
        except ValueError:
            record['certified_negative_comparison'] = False
        args.output.write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8')
        print(json.dumps({name: value for name, value in record.items() if name not in ('witness_entries', 'failure')}, indent=2))
        return
    print('Actual infinite inner-tail lower: interval LDL PASS', flush=True)
    coupling = block(shifted, cutoff, dimension, 0, cutoff)
    low = block(shifted, 0, cutoff, 0, cutoff)
    saved_path = args.output.with_suffix('.candidate.json')
    if args.replay:
        saved = json.loads(saved_path.read_text(encoding='utf-8'))
        if 'transform' not in saved:
            raise ValueError('No saved positive congruence is available for solver-free replay')
        entries = saved['candidate']
    else:
        proposal = complement.inv() * coupling
        entries = [[proposal[row, column].mid().str(180, radius=False) for column in range(cutoff)]
                   for row in range(dimension - cutoff)]
        saved = {'candidate': entries}
    candidate = arb_mat([[arb(value) for value in row] for row in entries])
    if candidate.nrows() != dimension - cutoff or candidate.ncols() != cutoff:
        raise ValueError('Invalid inverse-candidate dimensions')
    residual = full_residual_gram(gram, coupling, complement, candidate)
    embedding = arb_mat(dimension, cutoff)
    for index in range(cutoff):
        embedding[index, index] = 1
    for row in range(dimension - cutoff):
        for column in range(cutoff):
            embedding[cutoff + row, column] = -candidate[row, column]
    head_action = block(shifted, 0, cutoff, 0, dimension)
    alternate = embedding.transpose() * (shifted * shifted + gram - head_action.transpose() * head_action) * embedding
    residual_identity_difference = max(sum((abs(residual[row, column] - alternate[row, column]).upper()
                                            for column in range(cutoff)), arb(0)).upper()
                                       for row in range(cutoff))
    residual_identity_overlaps = sum(residual[row, column].overlaps(alternate[row, column])
                                     for row in range(cutoff) for column in range(cutoff))
    if residual_identity_overlaps != cutoff**2:
        raise AssertionError('Independent whole-action residual identities disagree')
    cross = coupling.transpose() * candidate
    effective = low - cross - cross.transpose() + candidate.transpose() * complement * candidate - residual / gamma
    effective = (effective + effective.transpose()) / 2
    result, transform = triangular_test(effective, saved.get('transform') if args.replay else None)
    result.update(scope='Residual certificate for the full shifted analytic model at the input radius only',
                  radius_specification=certificate.get('radius_specification', 'log(7)/2'),
                  head_size=cutoff, available_columns=dimension,
                  inner_tail_lower=str(gamma), outer_tail_lower=str(beta),
                  tail_LDL_min_pivot=str(pivot), whole_operator_error=str(error),
                  residual_trace=str(sum((residual[index, index] for index in range(cutoff)), arb(0))),
                  independent_residual_identity_overlaps=residual_identity_overlaps,
                  independent_residual_norm_difference=str(residual_identity_difference),
                  nonzero_inverse_candidate=True, uses_entire_external_gram=True,
                  replay_without_numerical_solver=bool(args.replay and saved.get('transform')),
                  actual_operator_counterexample=False, all_radii=False,
                  head_sha256=certificate['head_sha256'], gram_sha256=certificate['gram_sha256'])
    if not args.replay:
        if transform is not None:
            saved['transform'] = transform
        saved_path.write_text(json.dumps(saved) + '\n', encoding='utf-8')
    result['candidate_sha256'] = hashlib.sha256(saved_path.read_bytes()).hexdigest()
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
