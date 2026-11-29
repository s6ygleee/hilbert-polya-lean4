"""Certified hybrid rho kernel on every finite interval, not a positivity test."""

import argparse
import json
import sys
from functools import lru_cache
from pathlib import Path

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact_action_gram import ball, rho_coefficients


@lru_cache(maxsize=None)
def rational_coefficients(order):
    return tuple(rho_coefficients(order))


def error_bounds(order, terms, split=arb(1)):
    if order < 0 or terms < 1 or not split > 0:
        raise ValueError('Nonnegative Taylor order, positive term count and split required')
    circle = arb(14) / 5
    if not split < circle:
        raise ValueError('Taylor split must be below the Cauchy circle')
    majorant = (circle / 2).exp() / (2 * circle.sin()) + 1 / (2 * circle)
    ratio = split / circle
    near_error = (majorant * ratio**(order + 1) / (1 - ratio)).upper()
    far_error = ((-(2 * terms + arb(1) / 2) * split).exp()
                 / (1 - (-2 * split).exp())).upper()
    return near_error, far_error


def enclosure(argument, order=80, terms=48, split=arb(1)):
    argument = arb(argument)
    if not argument >= 0:
        raise ValueError('Only certified nonnegative arguments are accepted')
    error_bounds(order, terms, split)
    if argument <= split:
        return taylor_enclosure(argument, order)
    if argument >= split:
        return exponential_enclosure(argument, terms)
    left = argument.lower().union(split)
    right = split.union(argument.upper())
    return taylor_enclosure(left, order).union(exponential_enclosure(right, terms))


def taylor_enclosure(argument, order):
    magnitude = abs(argument).upper()
    near_error = error_bounds(order, 1, magnitude)[0] if magnitude > 0 else arb(0)
    value = arb(0)
    for coefficient in reversed(rational_coefficients(order)):
        value = value * argument + ball(coefficient)
    return value + arb(0, near_error)


def exponential_enclosure(argument, terms):
    lower = argument.lower()
    if not lower > 0:
        raise ValueError('Positive far-interval lower bound required; increase precision or subdivide')
    far_error = ((-(2 * terms + arb(1) / 2) * lower).exp()
                 / (1 - (-2 * lower).exp())).upper()
    value = sum(((-(2 * index + arb(1) / 2) * argument).exp()
                 for index in range(terms)), arb(0)) - 1 / (2 * argument)
    return value + arb(0).union(far_error)


def choose_orders(radius, tolerance):
    radius, tolerance = arb(radius), arb(tolerance)
    if not radius > 0 or not tolerance > 0:
        raise ValueError('Positive radius and tolerance required')
    order, terms = 16, 8
    while True:
        near_error, far_error = error_bounds(order, terms)
        if 2 * radius * near_error < tolerance and 2 * radius * far_error < tolerance:
            return order, terms, (2 * radius * max(near_error, far_error)).upper()
        if not 2 * radius * near_error < tolerance:
            order += 16
        if not 2 * radius * far_error < tolerance:
            terms += 8


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--radii', nargs='+', default=['1', '2', '10', '100', '1000000'])
    parser.add_argument('--tolerance', default='1e-50')
    args = parser.parse_args()
    ctx.prec = 512
    records = []
    for radius in args.radii:
        order, terms, bound = choose_orders(radius, args.tolerance)
        records.append({'radius': radius, 'Taylor_order': order, 'exponential_terms': terms,
                        'kernel_operator_error_upper': str(bound),
                        'below_requested_tolerance': bool(bound < arb(args.tolerance))})
    result = {'scope': 'Analytic representation error for Gamma, not matrix or form positivity',
              'split': '1', 'Cauchy_circle': '14/5', 'tolerance': args.tolerance,
              'all_radius_positivity_proved': False, 'records': records}
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
