"""Bound the cutoff required by a fixed scalar envelope, not the actual spectrum."""

import argparse
import hashlib
import json
from pathlib import Path

from flint import arb, ctx


def harmonic_beta_bounds(dimension, threshold):
    if dimension < 1:
        raise ValueError('Positive tail cutoff required')
    degree = arb(2 * dimension + 1)
    return (degree.log() - threshold).lower(), (degree.log() + 1 / degree - threshold).upper()


def cutoff_bracket(threshold, minimum=1):
    threshold = arb(threshold)
    if not threshold.is_finite() or minimum < 1:
        raise ValueError('Finite threshold and positive minimum required')
    exponential = threshold.exp() / 2
    lower = max(minimum, int(exponential.lower().floor().unique_fmpz()) - 2)
    upper = max(minimum, int(exponential.upper().ceil().unique_fmpz()) + 1)
    while not harmonic_beta_bounds(upper, threshold)[0] > 0:
        upper += 1
    while lower > minimum and not harmonic_beta_bounds(lower, threshold)[1] < 0:
        lower -= 1
    excludes_lower = bool(harmonic_beta_bounds(lower, threshold)[1] < 0)
    return lower if excludes_lower else None, upper


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    ctx.prec = 768
    path = args.directory / 'schur_certificate.json'
    certificate = json.loads(path.read_text(encoding='utf-8'))
    model = json.loads((args.directory / 'report.json').read_text(encoding='utf-8'))
    support = arb(model['radius_specification'])
    threshold = (support.log() + (2 * arb.pi()).log()
                 + arb(certificate['gamma_odd_norm_upper'])
                 + arb(certificate['arithmetic_degree_upper'])
                 + 2 * arb(certificate['whole_operator_error']))
    minimum = model['polar_projection_dimension']
    lower, upper = cutoff_bracket(threshold, minimum)
    result = {
        'status': 'SCALAR_ENVELOPE_CUTOFF_BRACKET',
        'scope': 'Fixed model, fixed norm envelopes; not the minimal actual positive-tail cutoff',
        'radius': model['radius_specification'],
        'polar_projection_dimension': minimum,
        'threshold': str(threshold),
        'no_positive_scalar_bound_through_dimension': lower,
        'positive_scalar_bound_at_dimension': upper,
        'beta_upper_at_excluded_dimension': str(harmonic_beta_bounds(lower, threshold)[1]) if lower else None,
        'beta_lower_at_sufficient_dimension': str(harmonic_beta_bounds(upper, threshold)[0]),
        'dense_head_entries_at_sufficient_dimension': upper**2,
        'certificate_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
        'matrix_at_planned_cutoff_generated': False,
        'effective_head_positive': False,
        'all_radii_positive': False,
    }
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
