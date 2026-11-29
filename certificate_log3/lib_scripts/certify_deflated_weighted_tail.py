"""Finite deflated weighted-tail certificate; infinite claims stay explicit."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))

from audit_finite_schur import identity, load_symmetric
from certify_nested_residual import block, triangular_test
from exact_action_gram import ball, harmonic


def householder_complement(entries):
    values = [mp.mpf(value) for value in entries]
    norm = mp.sqrt(sum(value * value for value in values))
    unit = [value / norm for value in values]
    e0 = [mp.mpf(1)] + [mp.mpf(0)] * (len(unit) - 1)
    delta = [e0[index] - unit[index] for index in range(len(unit))]
    denominator = sum(value * value for value in delta)
    if denominator == 0:
        return arb_mat(len(unit), len(unit), [arb(1 if row == column else 0)
                                               for row in range(len(unit))
                                               for column in range(len(unit))])
    householder = [[(1 if row == column else 0)
                    - 2 * delta[row] * delta[column] / denominator
                    for column in range(len(unit))]
                   for row in range(len(unit))]
    return arb_mat(len(unit), len(unit),
                   [arb(mp.nstr(householder[row][column], 150))
                    for row in range(len(unit))
                    for column in range(len(unit))])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('bridge', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--weight', type=str, default='1/2')
    parser.add_argument('--head-size', type=int, default=12)
    args = parser.parse_args()

    report = json.loads((args.directory / 'report.json').read_text(encoding='utf-8'))
    bridge = json.loads(args.bridge.read_text(encoding='utf-8'))
    ctx.prec = max(1024, report['precision'])
    mp.mp.dps = 160
    for name in ('head', 'infinite_gram'):
        path = args.directory / f'{name}.txt'
        if hashlib.sha256(path.read_bytes()).hexdigest() != report['sha256'][name]:
            raise ValueError('Input hash mismatch')
    records = [record for record in bridge['weighted_records']
               if record['reference'] == 'diagonal' and record['weight'] == args.weight]
    if len(records) != 1 or 'actual_weighted_inequality_obstruction' not in records[0]:
        raise ValueError('Requested negative diagonal witness is unavailable')
    witness = records[0]['actual_weighted_inequality_obstruction']['entries']
    head = load_symmetric(args.directory / 'head.txt') - arb(report['total_operator_error']).upper() * identity(report['dimension'])
    dimension, cutoff = report['dimension'], args.head_size
    tail = block(head, cutoff, dimension, cutoff, dimension)
    support = arb(report['radius_specification'])
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    reference = arb_mat(dimension - cutoff, dimension - cutoff)
    for index in range(dimension - cutoff):
        reference[index, index] = ball(harmonic(2 * (cutoff + index) + 1)) + constant
    weighted = tail - arb(args.weight) * reference
    direction = arb_mat(dimension - cutoff, 1, [arb(value) for value in witness])
    witness_value = (direction.transpose() * weighted * direction)[0, 0]
    if not witness_value < 0:
        raise AssertionError('Stored negative witness did not replay')
    householder = householder_complement(witness)
    transformed = householder.transpose() * weighted * householder
    complement = block(transformed, 1, dimension - cutoff, 1, dimension - cutoff)
    check, _ = triangular_test(complement)
    result = {
        'scope': 'finite deflated weighted tail only',
        'radius': report['radius_specification'], 'dimension': dimension,
        'head_size': cutoff, 'weight': args.weight,
        'parent_sha256': report['sha256']['head'],
        'bridge_sha256': hashlib.sha256(args.bridge.read_bytes()).hexdigest(),
        'full_weighted_witness': str(witness_value),
        'deflated_complement_test': check,
        'infinite_tail_certified': False,
        'zero_shift_certified': False,
    }
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
