"""Independent moment head extension with the SAME kernel and polar model."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_finite_schur import load_symmetric
from audit_new_radius_head import independent_head
from centered_rho_kernel import centered_coefficients, monomial_coefficients


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--dimension', type=int, default=41)
    args = parser.parse_args()
    report_path = args.source / 'report.json'
    report = json.loads(report_path.read_text(encoding='utf-8'))
    if report['kernel_model'] != 'centered' or args.dimension <= report['dimension']:
        raise ValueError('Need a larger centered-model head')
    ctx.prec = max(4096, report['precision'])
    support = arb(report['radius_specification'])
    polynomial = monomial_coefficients(support, centered_coefficients(support, report['rho_order']))
    head = independent_head(support, args.dimension, report['rho_order'], polynomial,
                            report['polar_projection_dimension'])
    original = load_symmetric(args.source / 'head.txt')
    if hashlib.sha256((args.source / 'head.txt').read_bytes()).hexdigest() != report['sha256']['head']:
        raise ValueError('Parent hash mismatch')
    dimension = original.nrows()
    overlap = sum(head[row, column].overlaps(original[row, column])
                  for row in range(dimension) for column in range(dimension))
    difference = max(sum((abs(head[row, column] - original[row, column]).upper()
                         for column in range(dimension)), arb(0)).upper() for row in range(dimension))
    if overlap != dimension**2 or not difference < arb('1e-100'):
        raise ValueError('Independent principal-block consistency failed')
    args.output.mkdir(parents=True, exist_ok=True)
    path = args.output / 'head.txt'
    path.write_text(str(head) + '\n', encoding='ascii')
    result = {'dimension': args.dimension, 'precision': ctx.prec,
              'radius_specification': report['radius_specification'],
              'rho_order': report['rho_order'], 'kernel_model': report['kernel_model'],
              'polar_projection_dimension': report['polar_projection_dimension'],
              'total_operator_error': report['total_operator_error'],
              'parent_report_sha256': hashlib.sha256(report_path.read_bytes()).hexdigest(),
              'parent_head_sha256': report['sha256']['head'],
              'parent_gram_sha256': report['sha256']['infinite_gram'],
              'head_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
              'principal_entry_overlaps': overlap,
              'principal_difference_norm_upper': str(difference),
              'same_model_identity': 'Same exact centered polynomial and fixed P32 polar vector; overlaps are a check only',
              'infinite_positivity': False}
    (args.output / 'report.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
