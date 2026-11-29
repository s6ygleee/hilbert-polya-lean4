"""Transfer a hashed finite certificate through regeneration and analytic errors."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import load_symmetric
from exact_action_gram import basis, polar_data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('reference', type=Path)
    parser.add_argument('regenerated', type=Path)
    parser.add_argument('certificate', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    ctx.prec = 1024
    certificate = json.loads(args.certificate.read_text(encoding='utf-8'))
    digest = hashlib.sha256(args.reference.read_bytes()).hexdigest()
    if digest != certificate['matrix_sha256'] or not certificate['PASS_finite_schur']:
        raise ValueError('Finite-certificate provenance mismatch')
    reference = load_symmetric(args.reference)
    regenerated = load_symmetric(args.regenerated)
    dimension = reference.nrows()
    if dimension != regenerated.nrows():
        raise ValueError('Dimension mismatch')
    discrepancy = max(sum((abs(reference[row, column] - regenerated[row, column]).upper()
                           for column in range(dimension)), arb(0)).upper()
                      for row in range(dimension))
    overlaps = sum(reference[row, column].overlaps(regenerated[row, column])
                   for row in range(dimension) for column in range(dimension))
    support = arb(7).log() / 2
    radius = arb(14) / 5
    ratio = 2 * support / radius
    cauchy = (radius / 2).exp() / (2 * radius.sin()) + 1 / (2 * radius)
    gamma_error = (2 * support * cauchy * ratio**211 / (1 - ratio)).upper()
    _, coefficients = basis(dimension)
    _, polar_error = polar_data(coefficients, support)
    lower = (arb(certificate['finite_A_eigenvalue_lower']) - discrepancy - gamma_error - polar_error).lower()
    result = {'scope': 'P165 compression of the explicit coefficient-2 analytic form at a=log(7)/2, conditional only on the documented formula dictionary and hashed finite certificate',
              'reference_sha256': digest,
              'regenerated_sha256': hashlib.sha256(args.regenerated.read_bytes()).hexdigest(),
              'certificate_sha256': hashlib.sha256(args.certificate.read_bytes()).hexdigest(),
              'rho_order': 210, 'polar_updates': 100,
              'interval_pair_overlaps': overlaps, 'entry_count': dimension**2,
              'norm_difference_upper': str(discrepancy),
              'gamma_error_upper': str(gamma_error), 'polar_error_upper': str(polar_error),
              'analytic_compression_lower': str(lower),
              'PASS_analytic_compression_positive': bool(lower > 0),
              'claim_exact_operator_inside_original_intervals': False,
              'PASS_full_infinite_form': False, 'PASS_Weil_pullback': False}
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
