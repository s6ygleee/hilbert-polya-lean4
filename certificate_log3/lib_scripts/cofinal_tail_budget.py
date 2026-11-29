"""Explicit all-radius tail cutoffs; no head or RH positivity claim."""

import argparse
import json
from pathlib import Path

from flint import arb, ctx


def tail_debit(radius):
    radius = arb(radius)
    if not radius > 0:
        raise ValueError('A strictly positive radius is required')
    return (radius.log() + (2 * arb.pi()).log() + arb.const_euler()
            + radius + 8 * radius * radius.exp() + 2 * (radius.sinh() - radius))


def cutoff_certificate(radius):
    debit = tail_debit(radius)
    exponent = max(0, int(((debit + 1) / arb(2).log()).upper().ceil().unique_fmpz()))
    margin = arb(exponent) * arb(2).log() - debit
    if not margin > 1:
        exponent += 1
        margin = arb(exponent) * arb(2).log() - debit
    if not margin > 1:
        exponent = 2 * max(1, exponent)
        margin = arb(exponent) * arb(2).log() - debit
    if not margin > 1:
        raise ArithmeticError('Insufficient precision for a certified cutoff')
    return {'radius': str(radius), 'cutoff_N': f'2^{exponent}',
            'cutoff_exponent': str(exponent), 'tail_lower_bound': str(margin),
            'tail_greater_than_one': bool(margin > 1),
            'head_generated': False, 'full_form_positive': None}


def residual_lower_expression(head, cross, energy, residual_gram, beta):
    beta = arb(beta)
    if not beta > 0:
        raise ValueError('Positive certified tail lower bound required')
    dimension = head.nrows()
    for matrix in (head, cross, energy, residual_gram):
        if matrix.nrows() != dimension or matrix.ncols() != dimension:
            raise ValueError('All finite input matrices must have the same square shape')
    return head - cross - cross.transpose() + energy - residual_gram / beta


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--radii', nargs='+', default=['1', '2', '3', '10', '100'])
    args = parser.parse_args()
    ctx.prec = 384
    result = {'scope': 'Explicit sufficient tail cutoffs, not full-form positivity',
              'rho_range': '[-1/4,3/4]', 'odd_gamma_norm_bound': 'a',
              'arithmetic_norm_bound': '8*a*exp(a)',
              'records': [cutoff_certificate(radius) for radius in args.radii],
              'all_radius_positivity_proved': False}
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
