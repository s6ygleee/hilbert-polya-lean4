"""Exact entire-action moments with global Gamma and cellwise arithmetic."""

import argparse
import hashlib
import json
import sys
import time
from pathlib import Path

from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))

from exact_action_gram import (
    active_prime_powers, ball, basis, certify_endpoint, gamma_action, gamma_action_from_coefficients,
    harmonic, log_moment_primitives, polar_data, shift_basis,
    square_potential_moment,
)
from centered_rho_kernel import centered_coefficients, monomial_coefficients, operator_error as centered_error


def active_prime_powers_below_exact_endpoint(endpoint):
    """Prime powers n<endpoint; n=endpoint has zero translation overlap."""
    if endpoint < 2:
        raise ValueError('Endpoint must be at least 2')
    primes = []
    for number in range(2, endpoint):
        if all(number % prime for prime in primes if prime * prime <= number):
            primes.append(number)
    branches = []
    for prime in primes:
        number = prime
        while number < endpoint:
            branches.append((number, prime))
            number *= prime
    return sorted(branches)


def hankel(values, rows, columns):
    return arb_mat([[values[row + column] for column in range(columns)]
                    for row in range(rows)])


def plain_moments(left, right, count):
    left_power, right_power = arb(1), arb(1)
    result = []
    for index in range(1, count + 1):
        left_power *= left
        right_power *= right
        result.append(2 * (right_power - left_power) / index)
    return result


def fixed_polar_data(coefficients, support, projection_dimension):
    dimension = coefficients.nrows()
    if not 0 < projection_dimension <= dimension:
        raise ValueError('Polar projection must fit inside the finite head')
    projected_basis = arb_mat([[coefficients[row, column] for column in range(coefficients.ncols())]
                               for row in range(projection_dimension)])
    projected, error = polar_data(projected_basis, support)
    vector = arb_mat(dimension, 1)
    for index in range(projection_dimension):
        vector[index, 0] = projected[index, 0]
    return vector, error


def split_moments(coefficients, gamma, support, prime_powers, progress=None,
                  exact_endpoint=None):
    dimension, length = coefficients.nrows(), coefficients.ncols()
    height = gamma.nrows()
    if gamma.ncols() != dimension or height < length:
        raise ValueError('Incompatible action and basis dimensions')
    coefficient_adjoint = coefficients.transpose()
    gamma_adjoint = gamma.transpose()
    full_plain = plain_moments(arb(0), arb(1), 2 * height - 1)
    full_log = [2 * value for value in log_moment_primitives(arb(1), length + height - 1)]
    square = [2 * square_potential_moment(power) for power in range(2 * length - 1)]
    total = coefficients * hankel(square, length, length) * coefficient_adjoint
    total += gamma_adjoint * hankel(full_plain, height, height) * gamma
    cross = coefficients * hankel(full_log, length, height) * gamma
    total += cross + cross.transpose()
    low = coefficients * hankel(full_log, length, length) * coefficient_adjoint
    low += coefficients * hankel(full_plain, length, height) * gamma
    if progress:
        progress('Global V/Gamma moments complete')
    breakpoints = {('zero', 0): arb(0), ('one', 1): arb(1)}
    branches = []
    for number, prime in prime_powers:
        shift = (arb(number).log() / arb(exact_endpoint).log()
                 if exact_endpoint is not None else arb(number).log() / (2 * support))
        if not 0 < shift < 1:
            raise ValueError('Branch must be strictly active')
        weight = arb(prime).log() / arb(number).sqrt()
        branches.append((shift, weight, shift_basis(coefficients, shift, length),
                         shift_basis(coefficients, -shift, length)))
        if exact_endpoint is None:
            breakpoints[('shift', number)] = shift
            breakpoints[('complement', number)] = 1 - shift
        else:
            breakpoints[('ratio', number)] = shift
            if exact_endpoint % number == 0:
                quotient = exact_endpoint // number
                breakpoints[('ratio', quotient)] = arb(quotient).log() / arb(exact_endpoint).log()
            else:
                breakpoints[('complement', number)] = 1 - shift
    breaks = list(breakpoints.values())
    breaks.sort(key=lambda point: float(point.mid()))
    if not all(left < right for left, right in zip(breaks, breaks[1:])):
        raise ValueError('Uncertified branch ordering')
    degrees = []
    for segment, (left, right) in enumerate(zip(breaks, breaks[1:])):
        midpoint = (left + right) / 2
        arithmetic = arb_mat(length, dimension)
        degree = arb(0)
        for shift, weight, plus, minus in branches:
            if midpoint < 1 - shift:
                arithmetic -= weight * plus
                degree += weight
            elif not midpoint > 1 - shift:
                raise ValueError('Ambiguous plus branch')
            if midpoint > shift:
                arithmetic -= weight * minus
                degree += weight
            elif not midpoint < shift:
                raise ValueError('Ambiguous minus branch')
        degrees.append(degree.upper())
        moments = plain_moments(left, right, length + height - 1)
        logarithmic = [2 * (right_value - left_value) for right_value, left_value in zip(
            log_moment_primitives(right, 2 * length - 1),
            log_moment_primitives(left, 2 * length - 1))]
        plain = hankel(moments, length, length)
        total += arithmetic.transpose() * plain * arithmetic
        cross = gamma_adjoint * hankel(moments, height, length) * arithmetic
        cross += coefficients * hankel(logarithmic, length, length) * arithmetic
        total += cross + cross.transpose()
        low += coefficients * plain * arithmetic
        if progress:
            progress(f'Arithmetic cell {segment + 1}/{len(breaks) - 1}')
    return low, total, max(degrees)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--radius', default='1.05')
    parser.add_argument('--endpoint', type=int,
                        help='Exact endpoint K=exp(2a); excludes the zero-overlap n=K branch')
    parser.add_argument('--dimension', type=int, default=200)
    parser.add_argument('--order', type=int, default=260)
    parser.add_argument('--precision', type=int, default=3072)
    parser.add_argument('--polar-dimension', type=int)
    parser.add_argument('--kernel', choices=['origin', 'centered'], default='origin')
    parser.add_argument('--max-prime-power', type=int, default=100000)
    args = parser.parse_args()
    if args.dimension < 1 or args.order < 0 or args.precision < 128:
        raise ValueError('Invalid dimension, order or precision')
    projection_dimension = args.dimension if args.polar_dimension is None else args.polar_dimension
    if not 0 < projection_dimension <= args.dimension:
        raise ValueError('Polar projection must fit inside the finite head')
    ctx.prec = args.precision
    started = time.perf_counter()
    if args.endpoint is not None:
        if args.radius != '1.05':
            raise ValueError('Use either --radius or --endpoint, not both')
        support = arb(args.endpoint).log() / 2
        radius_specification = f'log({args.endpoint})/2'
    else:
        support = arb(args.radius)
        radius_specification = args.radius
    if not support.is_finite() or not support > 0:
        raise ValueError('Positive finite radius required')
    if args.kernel == 'origin' and not 2 * support < arb(14) / 5:
        raise ValueError('Taylor producer requires 0 < 2a < 14/5')
    if not (2 * support).exp() < args.max_prime_power:
        raise ValueError('Prime enumeration resource cap exceeded; increase --max-prime-power explicitly')
    branches = (active_prime_powers_below_exact_endpoint(args.endpoint)
                if args.endpoint is not None else active_prime_powers(support))
    integers, coefficients = basis(args.dimension)
    checked = certify_endpoint(integers)
    print(f'Exact basis/endpoint: {checked} PASS', flush=True)
    if args.kernel == 'centered':
        polynomial = monomial_coefficients(support, centered_coefficients(support, args.order))
        gamma = gamma_action_from_coefficients(coefficients, support, polynomial)
    else:
        gamma = gamma_action(coefficients, support, args.order)
    print('Gamma action complete', flush=True)
    low, total, degree = split_moments(coefficients, gamma, support, branches,
                                      lambda message: print(message, flush=True),
                                      exact_endpoint=args.endpoint)
    low = (low + low.transpose()) / 2
    gram = (total + total.transpose()) / 2 - low.transpose() * low
    vector, polar_error = fixed_polar_data(coefficients, support, projection_dimension)
    head = low - 2 * support * vector * vector.transpose()
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    for index in range(args.dimension):
        head[index, index] += ball(harmonic(2 * index + 1)) + constant
    circle = arb(14) / 5
    ratio = 2 * support / circle
    cauchy = (circle / 2).exp() / (2 * circle.sin()) + 1 / (2 * circle)
    gamma_error = (centered_error(support, args.order) if args.kernel == 'centered' else
                   (2 * support * cauchy * ratio**(args.order + 1) / (1 - ratio)).upper())
    operator_error = (gamma_error + polar_error).upper()
    args.output.mkdir(parents=True, exist_ok=True)
    hashes = {}
    for name, matrix in [('head', head), ('infinite_gram', gram)]:
        path = args.output / f'{name}.txt'
        path.write_text(str(matrix) + '\n', encoding='ascii')
        hashes[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    report = {
        'dimension': args.dimension, 'rho_order': args.order, 'precision': ctx.prec,
        'polar_projection_dimension': projection_dimension,
        'kernel_model': args.kernel,
        'engine': 'global Gamma plus exact cellwise arithmetic, all cross terms',
        'exact_basis_and_endpoint_checks': checked,
        'radius_specification': radius_specification, 'radius_interval': str(support),
        'exact_endpoint': args.endpoint,
        'active_prime_powers': branches, 'arithmetic_degree_upper': str(degree),
        'gamma_operator_error': str(gamma_error), 'polar_operator_error': str(polar_error),
        'total_operator_error': str(operator_error), 'sha256': hashes,
        'scope': 'Whole outer action Gram of the analytic polynomial/projected-polar model',
        'effective_positivity': 'NOT_YET_TESTED', 'Weil_bridge': False,
        'elapsed_seconds': time.perf_counter() - started,
    }
    (args.output / 'report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report, indent=2), flush=True)


if __name__ == '__main__':
    main()
