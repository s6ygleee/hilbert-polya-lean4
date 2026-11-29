"""Certify a genuinely uniform, but possibly tiny, right-radius extension."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import load_symmetric
from certify_action_schur import odd_gamma_bound


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--delta', default='1e-60')
    parser.add_argument('--replay-transform', type=Path)
    args = parser.parse_args()
    ctx.prec = 768
    mp.mp.dps = 120
    delta = arb(args.delta)
    support = arb(7).log() / 2
    if not delta > 0 or not support + delta < 1 or not support > arb('0.9'):
        raise ValueError('Radius must stay in [a7,1]')
    head = load_symmetric(args.directory / 'head.txt')
    gram = load_symmetric(args.directory / 'infinite_gram.txt')
    dimension = head.nrows()
    if dimension != 165:
        raise ValueError('Constants in this certificate are for N=165')
    report = json.loads((args.directory / 'report.json').read_text(encoding='utf-8'))
    model_error = arb(report['total_operator_error']).upper()
    weights = {number: arb(2 if number == 4 else number).log() / arb(number).sqrt()
               for number in (2, 3, 4, 5, 7)}
    total_weight = sum(weights.values(), arb(0))
    if not total_weight < 3 or not total_weight > 2 * weights[2] + weights[3]:
        raise AssertionError('Arithmetic degree bound failed')
    if not arb(3).log() > 1 or not arb(8).log() > 2 or not arb(7).log() < 2:
        raise AssertionError('Uniform branch geometry failed')
    gamma_norm, rho_lower, rho_upper = odd_gamma_bound(arb(1))
    uniform_tail = (sum((arb(1) / index for index in range(1, 332)), arb(0))
                    - (2 * arb.pi()).log() - arb.const_euler() - gamma_norm
                    - total_weight - 2 * (arb(1).sinh() - 1)).lower()
    beta = arb(1) / 2
    if not uniform_tail > beta:
        raise AssertionError('Uniform tail insufficient')
    circle = arb(14) / 5
    cauchy = (circle / 2).exp() / (2 * circle.sin()) + 1 / (2 * circle)
    derivative = (cauchy / circle / (1 - 2 / circle)**2).upper()
    if not derivative < 32 or not rho_lower > 0 or not rho_upper < arb(1) / 2:
        raise AssertionError('Kernel derivative bound failed')
    if not arb(1).sinh() - 1 < arb(1) / 4 or not (arb(1) / 2).cosh()**2 < arb(3) / 2:
        raise AssertionError('Polar derivative bound failed')
    basis_sup = (arb(dimension * (2 * dimension + 1)) / 2).sqrt()
    basis_derivative = basis_sup * (2 * dimension)**2 / 2
    if not basis_sup < 166 or not basis_derivative < 9100000:
        raise AssertionError('Restricted-basis constants failed')
    variation = arb(300000000) * delta + 3000 * delta.sqrt()
    error = (model_error + variation).upper()
    coupling = sum((gram[index, index] for index in range(dimension)), arb(0)).sqrt().upper()
    debit = (error + (2 * coupling * error + error**2) / beta).upper()
    effective = head - gram / beta
    for index in range(dimension):
        effective[index, index] -= debit
    midpoint = None if args.replay_transform else mp.matrix([
        [mp.mpf(effective[row, column].mid().str(135, radius=False))
         for column in range(dimension)] for row in range(dimension)])
    result = {'scope': 'Every radius a in [log(7)/2,log(7)/2+delta], not all radii',
              'delta': args.delta, 'uniform_tail_on_a7_to_1': str(uniform_tail),
              'gamma_derivative_upper': str(derivative), 'finite_column_variation_bound': str(variation),
              'model_error': str(model_error), 'Schur_debit': str(debit),
              'head_sha256': hashlib.sha256((args.directory / 'head.txt').read_bytes()).hexdigest(),
              'gram_sha256': hashlib.sha256((args.directory / 'infinite_gram.txt').read_bytes()).hexdigest(),
              'all_radii': False, 'replay_without_numerical_solver': bool(args.replay_transform)}
    try:
        factor = None if args.replay_transform else mp.cholesky(midpoint)
    except ValueError:
        values, vectors = mp.eigsy(midpoint)
        direction = arb_mat(dimension, 1, [arb(str(vectors[row, 0])) for row in range(dimension)])
        rayleigh = (direction.transpose() * effective * direction)[0, 0]
        result.update(status='SUFFICIENT_TEST_INCONCLUSIVE', surrogate_rayleigh=str(rayleigh),
                      midpoint_least_eigenvalue=str(values[0]), counterexample_to_actual_form=False)
    else:
        if args.replay_transform:
            entries = json.loads(args.replay_transform.read_text(encoding='utf-8'))
            if len(entries) != dimension or any(len(row) != dimension for row in entries):
                raise ValueError('Invalid transform dimensions')
        else:
            inverse = mp.inverse(factor.T)
            entries = [[mp.nstr(inverse[row, column], 95) if row <= column else '0'
                        for column in range(dimension)] for row in range(dimension)]
        transform = arb_mat([[arb(value) for value in row] for row in entries])
        if not all(transform[row, column] == 0 for row in range(dimension) for column in range(row)):
            raise AssertionError('Transform must be upper triangular')
        if not all(transform[index, index] > 0 for index in range(dimension)):
            raise AssertionError('Uncertified transform invertibility')
        transformed = transform.transpose() * effective * transform
        margin = min((transformed[row, row] - sum((abs(transformed[row, column]).upper()
                      for column in range(dimension) if column != row), arb(0))).lower()
                     for row in range(dimension))
        norm_squared = sum((abs(transform[row, column]).upper()**2 for row in range(dimension)
                            for column in range(dimension)), arb(0)).upper()
        lower = (margin / norm_squared).lower()
        result.update(status='PASS' if margin > 0 else 'INTERVAL_INCONCLUSIVE',
                      congruence_margin=str(margin), uniform_Schur_lower=str(lower) if margin > 0 else None)
        negatives = [index for index in range(dimension) if transformed[index, index] < 0]
        if negatives:
            index = negatives[0]
            result.update(status='SUFFICIENT_SURROGATE_NEGATIVE', witness_column=index,
                          witness_quadratic_interval=str(transformed[index, index]),
                          counterexample_to_actual_form=False)
        transform_path = args.replay_transform or args.output.with_suffix('.transform.json')
        if not args.replay_transform:
            transform_path.write_text(json.dumps(entries) + '\n', encoding='utf-8')
        result['transform_sha256'] = hashlib.sha256(transform_path.read_bytes()).hexdigest()
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
