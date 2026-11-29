"""A rigorously enclosed, small-head test of a different positive-potential relaxation."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import identity, load_symmetric
from exact_action_gram import basis, log_moment_primitives


def polynomial_values(argument):
    return [(arb(3) / 2).sqrt() * argument,
            (arb(7) / 2).sqrt() * (5 * argument**3 - 3 * argument) / 2,
            (arb(11) / 2).sqrt() * (63 * argument**5 - 70 * argument**3 + 15 * argument) / 8]


def inverse_weight(point, shift):
    if point == 1:
        return arb(0)
    return 1 / (shift - (1 - point**2).log() / 2)


def enclose_weighted_gram(shift, cells):
    gram = arb_mat(3, 3)
    polynomials = [[arb(0), arb(1)],
                   [arb(0), -arb(3) / 2, arb(0), arb(5) / 2],
                   [arb(0), arb(15) / 8, arb(0), -arb(70) / 8, arb(0), arb(63) / 8]]
    for index in range(3):
        scale = (arb(4 * index + 3) / 2).sqrt()
        polynomials[index] = [scale * value for value in polynomials[index]]
    products = {}
    for row in range(3):
        for column in range(row, 3):
            coefficients = [arb(0) for _ in range(11)]
            for left_degree, left_value in enumerate(polynomials[row]):
                for right_degree, right_value in enumerate(polynomials[column]):
                    coefficients[left_degree + right_degree] += left_value * right_value
            products[row, column] = coefficients
    previous = inverse_weight(arb(0), shift)
    for index in range(cells):
        left = arb(index) / cells
        right = arb(index + 1) / cells
        following = inverse_weight(right, shift)
        weight_center = (previous + following) / 2
        weight_radius = ((previous - following) / 2).upper()
        values = polynomial_values(left.union(right))
        moments = [(right**(power + 1) - left**(power + 1)) / (power + 1) for power in range(11)]
        for row in range(3):
            for column in range(row, 3):
                product = values[row]**2 if row == column else values[row] * values[column]
                integral = sum((coefficient * moment for coefficient, moment in zip(products[row, column], moments)), arb(0))
                remainder = (weight_radius * abs(product).upper() / cells).upper()
                gram[row, column] += 2 * (weight_center * integral + arb(0, remainder))
        previous = following
    for row in range(3):
        for column in range(row):
            gram[row, column] = gram[column, row]
    return gram


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--cells', type=int, default=32768)
    args = parser.parse_args()
    if args.cells < 1:
        raise ValueError('Positive cell count required')
    ctx.prec = 256
    mp.mp.dps = 70
    shift = arb(1) / 2
    source = load_symmetric(args.directory / 'head.txt')
    report = json.loads((args.directory / 'report.json').read_text(encoding='utf-8'))
    error = arb(report['total_operator_error']).upper()
    head = arb_mat([[source[row, column] for column in range(3)] for row in range(3)])
    _, coefficients = basis(3)
    moments = [2 * value for value in log_moment_primitives(arb(1), 11)]
    potential = coefficients * arb_mat([[moments[row + column] for column in range(6)]
                                       for row in range(6)]) * coefficients.transpose()
    gram = enclose_weighted_gram(shift, args.cells)
    relaxed = head - potential - shift * identity(3) + gram.inv()
    midpoint = mp.matrix([[mp.mpf(relaxed[row, column].mid().str(75, radius=False))
                           for column in range(3)] for row in range(3)])
    _, vectors = mp.eigsy(midpoint)
    entries = [mp.nstr(vectors[row, 0], 65) for row in range(3)]
    direction = arb_mat(3, 1, [arb(value) for value in entries])
    upper_witness = (direction.transpose() * (relaxed + error * identity(3)) * direction)[0, 0]
    result = {'scope': 'P3, shift=1/2 positive-potential short relaxation, NOT the original form',
              'radius': report['radius_specification'], 'cells': args.cells,
              'quadrature': 'exact polynomial cell moments with monotone-weight interval remainder, including both endpoints',
              'status': 'CERTIFIED_NEGATIVE_RELAXATION' if upper_witness < 0 else 'INCONCLUSIVE',
              'upper_quadratic_interval_including_model_error': str(upper_witness),
              'witness_entries': entries, 'weighted_gram': str(gram),
              'actual_operator_counterexample': False,
              'head_sha256': hashlib.sha256((args.directory / 'head.txt').read_bytes()).hexdigest()}
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({name: value for name, value in result.items() if name not in ('weighted_gram', 'witness_entries')}, indent=2))


if __name__ == '__main__':
    main()
