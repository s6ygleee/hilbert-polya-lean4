"""Reuse an actual tail Rayleigh witness to bound shifted inverse conditioning."""

import argparse
import hashlib
import json
from pathlib import Path

from flint import arb, ctx


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('witness_certificate', type=Path)
    parser.add_argument('inverse_certificate', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    ctx.prec = 768
    witness_record = json.loads(args.witness_certificate.read_text(encoding='utf-8'))
    inverse_record = json.loads(args.inverse_certificate.read_text(encoding='utf-8'))
    if (witness_record['radius'] != inverse_record['radius']
            or witness_record['head_size'] != inverse_record['head_size']):
        raise ValueError('The actual tails differ')
    witness = witness_record['necessary_diagonal_weight_upper']
    norm_squared = arb(witness['norm_squared'])
    if not norm_squared > 0:
        raise ValueError('Nonpositive witness norm')
    tail_rayleigh_upper = (arb(witness['upper_after_correction']) / norm_squared).upper()
    records = []
    for record in inverse_record['records']:
        shift = record['shift']
        if shift <= 0 or record['status'] != 'PASS_SHIFTED_INFINITE_RESOLVENT':
            continue
        if not shift + tail_rayleigh_upper > 0:
            raise ValueError('Incompatible shifted positivity and witness')
        contraction_lower = (shift / (shift + tail_rayleigh_upper)).lower()
        records.append({'shift': shift, 'neumann_norm_lower': str(contraction_lower),
                        'possible_contraction_margin_upper': str((1 - contraction_lower).upper()),
                        'upper_below_one_certified': False})
    result = {'scope': 'Necessary conditioning bound for full-tail scalar-shift Neumann continuation',
              'radius': inverse_record['radius'], 'head_size': inverse_record['head_size'],
              'actual_tail_rayleigh_upper': str(tail_rayleigh_upper), 'records': records,
              'witness_sha256': hashlib.sha256(args.witness_certificate.read_bytes()).hexdigest(),
              'inverse_certificate_sha256': hashlib.sha256(args.inverse_certificate.read_bytes()).hexdigest(),
              'unshifted_tail_positive_proved': False, 'neumann_divergence_proved': False}
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
