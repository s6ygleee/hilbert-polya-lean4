"""Integrate the entire tail Gram, not a finite sample of tail rows.

All interval claims refer to the explicit polynomial-core analytic form.
The rho polynomial and projected polar vector have separate operator errors.
"""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from pathlib import Path

from flint import arb, arb_mat, ctx, fmpq, fmpq_mat

sys.path.insert(0, str(Path(__file__).resolve().parent))
from audit_finite_schur import load_symmetric


def harmonic(number):
    return sum((Fraction(1, index) for index in range(1, number + 1)), Fraction(0))


def ball(rational):
    return arb(str(rational.numerator)) / arb(str(rational.denominator))


def basis(dimension):
    length = 2 * dimension
    integers = [[((-1) ** (2 * index + 1 - power)
                  * comb(2 * index + 1, power) * comb(2 * index + 1 + power, power))
                 if power <= 2 * index + 1 else 0 for power in range(length)]
                for index in range(dimension)]
    normalized = arb_mat([[arb(value) * (arb(4 * index + 3) / 2).sqrt()
                           for value in row] for index, row in enumerate(integers)])
    return integers, normalized


def certify_endpoint(integers):
    dimension, length = len(integers), len(integers[0])
    moments = [fmpq(str(Fraction(1, (power + 1) ** 2)
                        + harmonic(power + 1) / (power + 1)))
               for power in range(2 * length - 1)]
    coefficients = fmpq_mat(integers)
    gram = coefficients * fmpq_mat([[fmpq(2, row + column + 1)
                                     for column in range(length)]
                                    for row in range(length)]) * coefficients.transpose()
    potential = coefficients * fmpq_mat([[moments[row + column]
                                          for column in range(length)]
                                         for row in range(length)]) * coefficients.transpose()
    for row in range(dimension):
        degree = 2 * row + 1
        for column in range(dimension):
            other = 2 * column + 1
            expected_gram = fmpq(2, 2 * degree + 1) if row == column else fmpq(0)
            if gram[row, column] != expected_gram:
                raise AssertionError("Exact basis normalization mismatch")
            expected = (Fraction(2, 2 * degree + 1) * (1 + 2 * sum(
                (Fraction(1, (2 * index - 1) * 2 * index * (2 * index + 1))
                 for index in range(1, degree + 1)), Fraction(0)))
                if row == column else Fraction(2, abs(degree - other) * (degree + other + 1)))
            if potential[row, column] != fmpq(str(expected)):
                raise AssertionError("Exact endpoint formula mismatch")
    return dimension * dimension


@lru_cache(maxsize=16)
def rho_coefficients(order):
    result = []
    for degree in range(1, order + 2):
        value = Fraction(3, 2) ** degree / factorial(degree) - Fraction(2**degree, factorial(degree + 1))
        for index in range(2, degree + 1):
            value -= Fraction(2**index, factorial(index)) * result[degree - index]
        result.append(value / 2)
    return tuple(result)


def gamma_action(coefficients, support, order):
    return gamma_action_from_coefficients(coefficients, support,
                                          [ball(value) for value in rho_coefficients(order)])


def gamma_action_from_coefficients(coefficients, support, kernel_coefficients):
    order = len(kernel_coefficients) - 1
    if order < 0:
        raise ValueError('Nonempty kernel polynomial required')
    length = coefficients.ncols()
    output_length = length + order + 1
    kernel = arb_mat(output_length, length)
    beta_cache = [[Fraction(factorial(power) * factorial(degree), factorial(power + degree + 1))
                   for power in range(length)] for degree in range(order + 1)]
    for degree, coefficient in enumerate(kernel_coefficients):
        factor = -2 * support * coefficient * (2 * support) ** degree
        for power in range(degree + 1):
            scale = factor * ((-1) ** power) * comb(degree, power)
            for source in range(length):
                kernel[power, source] += scale / (source + degree - power + 1)
        if degree % 2:
            for source in range(length):
                kernel[source + degree + 1, source] += 2 * factor * ball(beta_cache[degree][source])
    return kernel * coefficients.transpose()


def log_moment_primitive(point, power):
    index = power + 1
    if point == 0:
        return arb(0)
    if point == 1:
        first = -arb(1) / index**2
        second = -ball(harmonic(index)) / index
    else:
        first = point**index * (point.log() / index - arb(1) / index**2)
        series = sum((point**degree / degree for degree in range(1, index + 1)), arb(0))
        second = ((point**index - 1) * (1 - point).log() - series) / index
    return -arb(2).log() * point**index / index - (first + second) / 2


def square_potential_moment(power):
    index = power + 1
    first = ball(harmonic(index))
    second = sum((arb(1) / degree**2 for degree in range(1, index + 1)), arb(0))
    logarithm = arb(2).log()
    return (logarithm**2 / index - logarithm * (arb(1) / index**2 + first / index)
            + (arb(2) / index**3 + (first**2 + second) / index
               + 2 * first / index**2 - 2 * (arb.pi()**2 / 6 - second) / index) / 4)


def log_moment_primitives(point, count):
    if point == 0:
        return [arb(0) for _ in range(count)]
    logarithm_two = arb(2).log()
    result = []
    series = arb(0)
    power = arb(1)
    if point == 1:
        for index in range(1, count + 1):
            series += arb(1) / index
            result.append(-logarithm_two / index + (arb(1) / index**2 + series / index) / 2)
        return result
    if not 0 < point < 1:
        raise ValueError('Moment endpoint must be in [0,1]')
    logarithm = point.log()
    complement_logarithm = (1 - point).log()
    for index in range(1, count + 1):
        power *= point
        series += power / index
        first = power * (logarithm / index - arb(1) / index**2)
        second = ((power - 1) * complement_logarithm - series) / index
        result.append(-logarithm_two * power / index - (first + second) / 2)
    return result


def shift_basis(coefficients, shift, output_length):
    length = coefficients.ncols()
    transform = arb_mat(output_length, length)
    powers = [shift**power for power in range(length)]
    for source in range(length):
        for target in range(source + 1):
            transform[target, source] = comb(source, target) * powers[source - target]
    return transform * coefficients.transpose()


def polar_data(coefficients, support):
    dimension = coefficients.nrows()
    parameter = support / 2
    steps = max(100, int(parameter.upper().ceil().unique_fmpz()))
    values, errors = [], []
    for index in range(dimension):
        degree = 2 * index + 1
        scale = (arb(2 * degree + 1) / 2).sqrt()
        term = arb(2)**(degree + 1) * parameter**degree * factorial(degree) / factorial(2 * degree + 1)
        total = term
        for step in range(steps):
            term *= parameter**2 * (degree + step + 1) / ((step + 1) * (2 * degree + 2 * step + 2) * (2 * degree + 2 * step + 3))
            total += term
        ratio = parameter**2 / (4 * (steps + 1)**2)
        errors.append(scale * term * ratio / (1 - ratio))
        values.append(scale * total)
    series_error = sum((error**2 for error in errors), arb(0)).sqrt()
    degree = 2 * dimension + 1
    projection_error = arb(2).sqrt() * parameter.exp() * parameter**degree / factorial(degree)
    error = series_error + projection_error
    norm = sum((value**2 for value in values), arb(0)).sqrt()
    return arb_mat(dimension, 1, values), (2 * support * (2 * norm * error + error**2)).upper()


def active_prime_powers(support):
    bound = int((2 * support).exp().upper().ceil().unique_fmpz())
    primes = []
    for number in range(2, bound + 1):
        if all(number % prime for prime in primes if prime * prime <= number):
            primes.append(number)
    branches = []
    for prime in primes:
        number = prime
        while number <= bound:
            threshold = arb(number).log()
            if threshold < 2 * support:
                branches.append((number, prime))
            elif not threshold > 2 * support:
                raise ValueError('Unresolved branch birth: use an exact endpoint identity')
            number *= prime
    return sorted(branches)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--dimension", type=int, default=165)
    parser.add_argument("--order", type=int, default=210)
    parser.add_argument("--precision", type=int, default=4096)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--radius", help="Positive numerical radius; default is the exact log(7)/2 endpoint")
    args = parser.parse_args()
    ctx.prec = args.precision
    dimension, length = args.dimension, 2 * args.dimension
    support = arb(args.radius) if args.radius else arb(7).log() / 2
    if not support > 0 or not 2 * support < arb(14) / 5:
        raise ValueError('This producer requires 0 < 2a < 14/5; use the hybrid kernel beyond this disk')
    prime_powers = active_prime_powers(support) if args.radius else [(2, 2), (3, 3), (4, 2), (5, 5)]
    integers, coefficients = basis(dimension)
    checked = certify_endpoint(integers)
    print(f"Exact rational basis and V: {checked} entries PASS", flush=True)
    gamma = gamma_action(coefficients, support, args.order)
    height = gamma.nrows()
    print("Gamma polynomial action built", flush=True)
    square_moments = [2 * square_potential_moment(power) for power in range(2 * length - 1)]
    total = coefficients * arb_mat([[square_moments[row + column] for column in range(length)]
                                    for row in range(length)]) * coefficients.transpose()
    low = arb_mat(dimension, dimension)
    breaks = [arb(0), arb(1)]
    branches = []
    for number, prime in prime_powers:
        shift = arb(number).log() / (2 * support)
        weight = arb(prime).log() / arb(number).sqrt()
        branches.append((shift, weight, shift_basis(coefficients, shift, height),
                         shift_basis(coefficients, -shift, height)))
        breaks.extend([shift, 1 - shift])
    breaks.sort(key=lambda point: float(point.mid()))
    if not all(left < right for left, right in zip(breaks, breaks[1:])):
        raise AssertionError("Uncertified branch ordering")
    arithmetic_degrees = []
    for segment, (left, right) in enumerate(zip(breaks, breaks[1:])):
        midpoint = (left + right) / 2
        image = arb_mat(gamma)
        arithmetic_degree = arb(0)
        for shift, weight, plus, minus in branches:
            if midpoint < 1 - shift:
                image -= weight * plus
                arithmetic_degree += weight
            elif not midpoint > 1 - shift:
                raise AssertionError("Ambiguous plus branch")
            if midpoint > shift:
                image -= weight * minus
                arithmetic_degree += weight
            elif not midpoint < shift:
                raise AssertionError("Ambiguous minus branch")
        arithmetic_degrees.append(arithmetic_degree.upper())
        moments = [2 * (right**(power + 1) - left**(power + 1)) / (power + 1)
                   for power in range(2 * height - 1)]
        right_primitives = log_moment_primitives(right, length + height - 1)
        left_primitives = log_moment_primitives(left, length + height - 1)
        mixed = [2 * (right_value - left_value)
                 for right_value, left_value in zip(right_primitives, left_primitives)]
        plain = arb_mat([[moments[row + column] for column in range(height)] for row in range(height)])
        cross = coefficients * arb_mat([[mixed[row + column] for column in range(height)]
                                        for row in range(length)]) * image
        total += image.transpose() * plain * image + cross + cross.transpose()
        low += coefficients * arb_mat([[moments[row + column] for column in range(height)]
                                       for row in range(length)]) * image
        print(f"Entire action Gram: segment {segment + 1}/{len(breaks) - 1}", flush=True)
    potential_moments = [2 * value for value in log_moment_primitives(arb(1), 2 * length - 1)]
    low += coefficients * arb_mat([[potential_moments[row + column] for column in range(length)]
                                   for row in range(length)]) * coefficients.transpose()
    low = (low + low.transpose()) / 2
    gram = (total + total.transpose()) / 2 - low.transpose() * low
    vector, polar_error = polar_data(coefficients, support)
    head = low - 2 * support * vector * vector.transpose()
    constant = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    for index in range(dimension):
        head[index, index] += ball(harmonic(2 * index + 1)) + constant
    radius = arb(14) / 5
    ratio = 2 * support / radius
    cauchy = (radius / 2).exp() / (2 * radius.sin()) + 1 / (2 * radius)
    gamma_error = (2 * support * cauchy * ratio**(args.order + 1) / (1 - ratio)).upper()
    operator_error = (gamma_error + polar_error).upper()
    beta_exact = ball(harmonic(2 * dimension + 1)) + constant - support
    beta_exact -= max(arithmetic_degrees)
    beta_exact -= 2 * (support.sinh() - support)
    beta = (beta_exact - 2 * operator_error).lower()
    args.output.mkdir(parents=True, exist_ok=True)
    for name, matrix in (("head", head), ("infinite_gram", gram)):
        (args.output / f"{name}.txt").write_text(str(matrix) + "\n", encoding="ascii")
    if beta > 0:
        effective = head - gram / beta
        for index in range(dimension):
            effective[index, index] -= operator_error
        (args.output / 'effective.txt').write_text(str(effective) + '\n', encoding='ascii')
    report = {"dimension": dimension, "rho_order": args.order, "precision": ctx.prec,
              "exact_basis_and_endpoint_checks": checked,
              "scope": "Entire Q_N coupling Gram for rho-polynomial/projected-polar analytic model; no tail-row truncation",
              "gamma_operator_error": str(gamma_error), "polar_operator_error": str(polar_error),
              "total_operator_error": str(operator_error), "beta_shifted_model": str(beta),
              "effective_positivity": "NOT_YET_TESTED", "Weil_bridge": False,
              "radius_specification": args.radius or 'log(7)/2',
              "radius_interval": str(support), "active_prime_powers": prime_powers,
              "arithmetic_degree_upper": str(max(arithmetic_degrees)),
              "crude_tail_positive": bool(beta > 0)}
    if args.reference:
        reference = load_symmetric(args.reference)
        discrepancy = max(sum((abs(head[row, column] - reference[row, column]).upper()
                               for column in range(dimension)), arb(0)).upper() for row in range(dimension))
        report["reference_norm_difference_upper"] = str(discrepancy)
        report["reference_sha256"] = hashlib.sha256(args.reference.read_bytes()).hexdigest()
    (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2), flush=True)


if __name__ == "__main__":
    main()
