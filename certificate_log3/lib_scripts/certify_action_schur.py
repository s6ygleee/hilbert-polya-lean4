"""Independently construct and certify the error-shifted infinite Schur head."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import mpmath as mp
from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import load_symmetric, negative_ldl_witness
from exact_action_gram import active_prime_powers, ball, basis, harmonic, polar_data, rho_coefficients
from centered_rho_kernel import operator_error as centered_error, odd_gamma_bound as centered_gamma_bound


def active_prime_powers_below_exact_endpoint(endpoint):
    if not isinstance(endpoint, int) or endpoint < 2:
        raise ValueError('Exact endpoint must be an integer at least 2')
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


def odd_gamma_bound(support, order=210, subdivisions=4096):
    if not support > 0 or not 2 * support < arb(14) / 5:
        raise ValueError('Odd gamma bound requires 0 < 2a < 14/5')
    coefficients = [ball(value) for value in rho_coefficients(order)]
    target = 2 * support
    radius = arb(14) / 5
    ratio = target / radius
    cauchy = (radius / 2).exp() / (2 * radius.sin()) + 1 / (2 * radius)
    remainder = (cauchy * ratio**(order + 1) / (1 - ratio)).upper()
    lowers, uppers = [], []
    for index in range(subdivisions):
        argument = (target * index / subdivisions).union(target * (index + 1) / subdivisions)
        value = coefficients[-1]
        for coefficient in reversed(coefficients[:-1]):
            value = value * argument + coefficient
        lowers.append(value.lower())
        uppers.append(value.upper())
    lower = (min(lowers) - remainder).lower()
    upper = (max(uppers) + remainder).upper()
    return (support * (upper - lower)).upper(), lower, upper


def arithmetic_degree_bound(support, prime_powers, exact_endpoint=None):
    shifts = [((arb(1) if exact_endpoint is not None and number * number == exact_endpoint
                else arb(number).log() / support),
               arb(prime).log() / arb(number).sqrt())
              for number, prime in prime_powers]
    endpoints = [arb(-1), arb(1)]
    for shift, _ in shifts:
        endpoints.extend([1 - shift, -1 + shift])
    endpoints.sort(key=lambda point: float(point.mid()))
    degree_bounds = []
    for left, right in zip(endpoints, endpoints[1:]):
        if left == right:
            continue
        if not left < right:
            raise AssertionError('Uncertified arithmetic partition')
        point = (left + right) / 2
        degree = arb(0)
        for shift, weight in shifts:
            for displacement in (1 - shift - point, point + 1 - shift):
                if displacement > 0:
                    degree += weight
                elif not displacement < 0:
                    raise AssertionError('Ambiguous arithmetic branch')
        degree_bounds.append(degree.upper())
    return max(degree_bounds)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    ctx.prec = 768
    mp.mp.dps = 120
    report = json.loads((args.directory / 'report.json').read_text(encoding='utf-8'))
    head = load_symmetric(args.directory / 'head.txt')
    gram = load_symmetric(args.directory / 'infinite_gram.txt')
    dimension = head.nrows()
    radius_specification = report.get('radius_specification', 'log(7)/2')
    exact_endpoint = report.get('exact_endpoint')
    if exact_endpoint is not None:
        support = arb(exact_endpoint).log() / 2
        prime_powers = active_prime_powers_below_exact_endpoint(exact_endpoint)
    else:
        support = arb(7).log() / 2 if radius_specification == 'log(7)/2' else arb(radius_specification)
        prime_powers = ([(2, 2), (3, 3), (4, 2), (5, 5)] if radius_specification == 'log(7)/2'
                        else active_prime_powers(support))
    circle = arb(14) / 5
    kernel_model = report.get('kernel_model', 'origin')
    if kernel_model not in ('origin', 'centered'):
        raise ValueError('Unknown kernel model')
    if not support > 0 or (kernel_model == 'origin' and not 2 * support < circle):
        raise ValueError('Unsupported Taylor-disk radius')
    ratio = 2 * support / circle
    cauchy = (circle / 2).exp() / (2 * circle.sin()) + 1 / (2 * circle)
    gamma_error = (centered_error(support, report['rho_order']) if kernel_model == 'centered' else
                   2 * support * cauchy * ratio**(report['rho_order'] + 1) / (1 - ratio))
    projection_dimension = report.get('polar_projection_dimension', dimension)
    if not isinstance(projection_dimension, int) or not 0 < projection_dimension <= dimension:
        raise ValueError('Polar projection is not contained in the certified head')
    _, coefficients = basis(projection_dimension)
    _, polar_error = polar_data(coefficients, support)
    error = max(arb(report['total_operator_error']).upper(), (gamma_error + polar_error).upper())
    shift_sum = arithmetic_degree_bound(support, prime_powers, exact_endpoint)
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    gamma_norm, rho_lower, rho_upper = (centered_gamma_bound(support, report['rho_order'])
        if kernel_model == 'centered' else odd_gamma_bound(support, order=report['rho_order']))
    beta = (ball(harmonic(2 * dimension + 1)) + constant - gamma_norm - shift_sum - 2 * error).lower()
    if not beta > 0:
        result = {'status': 'TAIL_LOWER_BOUND_NONPOSITIVE', 'kernel_model': kernel_model,
                  'scope': 'Failure of this scalar tail lower bound, not a negative operator witness',
                  'radius_specification': radius_specification, 'dimension': dimension,
                  'beta_shifted_model': str(beta), 'whole_operator_error': str(error),
                  'gamma_odd_norm_upper': str(gamma_norm), 'arithmetic_degree_upper': str(shift_sum),
                  'head_sha256': hashlib.sha256((args.directory / 'head.txt').read_bytes()).hexdigest(),
                  'gram_sha256': hashlib.sha256((args.directory / 'infinite_gram.txt').read_bytes()).hexdigest(),
                  'actual_operator_counterexample': False, 'all_radii': False}
        (args.directory / 'schur_certificate.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
        print(json.dumps(result, indent=2), flush=True)
        return
    effective = head - gram / beta
    for index in range(dimension):
        effective[index, index] -= error
    (args.directory / 'certified_effective.txt').write_text(str(effective) + '\n', encoding='ascii')
    midpoint = mp.matrix([[mp.mpf(effective[row, column].mid().str(130, radius=False))
                           for column in range(dimension)] for row in range(dimension)])
    result = {'scope': 'Sufficient infinite Schur test for the explicit form at the specified radius only',
              'kernel_model': kernel_model,
              'polar_projection_dimension': projection_dimension,
              'radius_specification': radius_specification, 'active_prime_powers': prime_powers,
              'tail_polar_contribution': 'exactly zero in Q_N for the projected-polar model',
              'beta_shifted_model': str(beta), 'whole_operator_error': str(error),
              'gamma_odd_norm_upper': str(gamma_norm), 'rho_lower': str(rho_lower), 'rho_upper': str(rho_upper),
              'head_sha256': hashlib.sha256((args.directory / 'head.txt').read_bytes()).hexdigest(),
              'gram_sha256': hashlib.sha256((args.directory / 'infinite_gram.txt').read_bytes()).hexdigest(),
              'Weil_bridge': False, 'all_radii': False}
    try:
        factor = None if args.replay else mp.cholesky(midpoint)
    except ValueError:
        try:
            witness_entries, _, negative_pivot = negative_ldl_witness(effective)
            result['negative_LDL_pivot'] = negative_pivot
            result['negative_witness_uses_eigensolver'] = False
        except ValueError:
            values, vectors = mp.eigsy(midpoint)
            witness_entries = [mp.nstr(vectors[row, 0], 110) for row in range(dimension)]
            result['midpoint_least_eigenvalue'] = str(values[0])
            result['negative_witness_uses_eigensolver'] = True
        direction = arb_mat(dimension, 1, [arb(value) for value in witness_entries])
        rayleigh = (direction.transpose() * effective * direction)[0, 0]
        result.update(status='SUFFICIENT_BOUND_INCONCLUSIVE',
                      effective_rayleigh_interval=str(rayleigh),
                      certified_negative_surrogate=bool(rayleigh < 0),
                      counterexample_to_actual_form=False)
        (args.directory / 'negative_witness.json').write_text(json.dumps(witness_entries) + '\n', encoding='utf-8')
    else:
        transform_path = args.directory / 'congruence_transform.json'
        if args.replay:
            entries = json.loads(transform_path.read_text(encoding='utf-8'))
            if len(entries) != dimension or any(len(row) != dimension for row in entries):
                raise ValueError('Invalid saved transform dimensions')
        else:
            inverse = mp.inverse(factor.T)
            entries = [[mp.nstr(inverse[row, column], 95) if row <= column else '0'
                        for column in range(dimension)] for row in range(dimension)]
            transform_path.write_text(json.dumps(entries) + '\n', encoding='utf-8')
        transform = arb_mat([[arb(entry) for entry in row] for row in entries])
        if not all(transform[row, column] == 0 for row in range(dimension)
                   for column in range(row)):
            raise AssertionError('Transform is not upper triangular')
        if not all(transform[index, index] > 0 for index in range(dimension)):
            raise AssertionError('Transform not certified invertible')
        congruence = transform.transpose() * effective * transform
        margin = min((congruence[row, row] - sum((abs(congruence[row, column]).upper()
                      for column in range(dimension) if column != row), arb(0))).lower()
                     for row in range(dimension))
        result.update(status='PASS' if margin > 0 else 'INTERVAL_INCONCLUSIVE',
                      congruence_margin=str(margin), transform_invertibility='positive triangular diagonal',
                      replay_without_numerical_solver=args.replay,
                      transform_sha256=hashlib.sha256(transform_path.read_bytes()).hexdigest())
        if margin > 0:
            transform_norm_squared = sum((abs(transform[row, column]).upper()**2
                for row in range(dimension) for column in range(dimension)), arb(0)).upper()
            schur_lower = (margin / transform_norm_squared).lower()
            coupling_squared = sum((gram[index, index] for index in range(dimension)), arb(0)).upper()
            if not coupling_squared >= 0:
                raise AssertionError('Invalid Gram trace enclosure')
            full_lower = (min(schur_lower, beta) / (1 + coupling_squared.sqrt() / beta)**2).lower()
            result.update(schur_lower=str(schur_lower),
                          infinite_form_lower=str(full_lower),
                          PASS_local_infinite_form=bool(full_lower > 0))
    (args.directory / 'schur_certificate.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
