"""Probe improved tail cutoffs without claiming any full head positivity."""

import argparse
import json
import sys
from pathlib import Path

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_action_schur import arithmetic_degree_bound, odd_gamma_bound
from exact_action_gram import active_prime_powers, ball, basis, harmonic, polar_data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    ctx.prec = 512
    records = []
    for text in ('1', '1.05', '1.1', '1.2', '1.3'):
        support = arb(text)
        powers = active_prime_powers(support)
        degree = arithmetic_degree_bound(support, powers)
        gamma, _, _ = odd_gamma_bound(support, order=230)
        constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
        dimension = 165
        _, coefficients = basis(dimension)
        _, polar_error = polar_data(coefficients, support)
        circle = arb(14) / 5
        ratio = 2 * support / circle
        cauchy = (circle / 2).exp() / (2 * circle.sin()) + 1 / (2 * circle)
        error = (2 * support * cauchy * ratio**231 / (1 - ratio) + polar_error).upper()
        beta = ball(harmonic(2 * dimension + 1)) + constant - gamma - degree - 2 * error
        trial = dimension
        running_harmonic = ball(harmonic(2 * trial + 1))
        while not running_harmonic + constant - gamma - degree - 2 * error > arb('0.1'):
            trial += 1
            running_harmonic += arb(1) / (2 * trial) + arb(1) / (2 * trial + 1)
        records.append({'radius': text, 'active_prime_powers': powers,
                        'model_rho_order': 230, 'dimension': dimension,
                        'beta_projected_model': str(beta), 'target_tail_gap': '0.1',
                        'sufficient_dimension_at_least_165': trial,
                        'full_positivity_tested': False})
    result = {'scope': 'Tail budgets only, no new full matrices or head signs', 'records': records}
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
