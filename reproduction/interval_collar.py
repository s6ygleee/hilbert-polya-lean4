"""Outward-rounded finite physical-collar matrix for the a_7 -> a_8 step."""

import argparse
import json
from pathlib import Path

from flint import acb, arb, arb_mat, ctx


def prime_power_base(integer):
    for prime in range(2, integer + 1):
        if integer % prime:
            continue
        quotient = integer
        while quotient % prime == 0:
            quotient //= prime
        return prime if quotient == 1 else None
    return None


def exp_integral(rate, lo, hi):
    return ((rate * hi).exp() - (rate * lo).exp()) / rate


def segment(lo, hi, width, index, shift, scale, normalization=None):
    frequency = arb.pi() * index / width
    if normalization is None:
        normalization = width.sqrt()
    positive = (-acb(0, frequency) * shift).exp() / (acb(0, 1) * 2 * normalization)
    negative = -(acb(0, frequency) * shift).exp() / (acb(0, 1) * 2 * normalization)
    return {
        "lo": lo,
        "hi": hi,
        "scale": scale,
        "terms": [(positive, frequency, index), (negative, -frequency, -index)],
    }


def old_mode(index, radius):
    return [segment(-radius, radius, radius, index, arb(0), "old", radius.sqrt())]


def collar_mode(index, old_radius, new_radius):
    width = new_radius - old_radius
    return [
        segment(-new_radius, -old_radius, width, index, -old_radius, "collar"),
        segment(old_radius, new_radius, width, index, old_radius, "collar"),
    ]


def mid_value(value):
    return float(value.mid())


def overlap_regime(left, right, midpoint):
    lower_left = mid_value(left["lo"]) >= mid_value(midpoint + right["lo"])
    upper_left = mid_value(left["hi"]) <= mid_value(midpoint + right["hi"])
    lower = left["lo"] if lower_left else midpoint + right["lo"]
    upper = left["hi"] if upper_left else midpoint + right["hi"]
    if mid_value(lower) >= mid_value(upper):
        return None
    return lower_left, upper_left


def add_bound(output, coefficient, frequency, shift, sign, shifted, right_frequency):
    phase = (acb(0, frequency) * shift).exp()
    rate = -right_frequency if not shifted else frequency - right_frequency
    output.append((sign * coefficient * phase, arb(0), rate))


def correlation_terms(left, right, lo, hi):
    midpoint = (lo + hi) / 2
    output = []
    for left_segment in left:
        for right_segment in right:
            regime = overlap_regime(left_segment, right_segment, midpoint)
            if regime is None:
                continue
            lower_left, upper_left = regime
            lower_shift = right_segment["lo"]
            upper_shift = right_segment["hi"]
            for left_coefficient, left_frequency, left_index in left_segment["terms"]:
                for right_coefficient, right_frequency, right_index in right_segment["terms"]:
                    coefficient = left_coefficient * right_coefficient
                    zero_sum = (
                        left_segment["scale"] == right_segment["scale"]
                        and left_index + right_index == 0
                    )
                    if zero_sum:
                        def add_zero(bound, shift, sign, is_shifted):
                            rate = -right_frequency
                            if is_shifted:
                                output.append((sign * coefficient * shift, sign * coefficient, rate))
                            else:
                                output.append((sign * coefficient * bound, arb(0), rate))

                        add_zero(
                            left_segment["lo"], lower_shift, -1, not lower_left
                        )
                        add_zero(
                            left_segment["hi"], upper_shift, 1, not upper_left
                        )
                    else:
                        total_frequency = left_frequency + right_frequency
                        denominator = acb(0, total_frequency)
                        if lower_left:
                            lower_phase = left_segment["lo"]
                        else:
                            lower_phase = lower_shift
                        if upper_left:
                            upper_phase = left_segment["hi"]
                        else:
                            upper_phase = upper_shift
                        add_bound(
                            output,
                            coefficient / denominator,
                            total_frequency,
                            upper_phase,
                            1,
                            not upper_left,
                            right_frequency,
                        )
                        add_bound(
                            output,
                            coefficient / denominator,
                            total_frequency,
                            lower_phase,
                            -1,
                            not lower_left,
                            right_frequency,
                        )
    return output


def symmetric_terms(left, right, lo, hi):
    first = correlation_terms(left, right, lo, hi)
    second = correlation_terms(right, left, lo, hi)
    return [(coefficient / 2, slope / 2, rate) for coefficient, slope, rate in first + second]


def interval_zero_piece(bound, delta):
    width = bound * delta
    enclosure = (-width).union(width)
    return acb(enclosure, enclosure)


def regularized_r0(rate, radius, lo, hi):
    def value(x, analytic):
        numerator = (acb(-2) * x).exp() - (acb(-1) / 2 * x + acb(0, rate) * x).exp()
        return numerator * 2 / (1 - (acb(-2) * x).exp())

    delta = arb(f"1e-{max(8, ctx.dps - 8)}")
    bound = (4 + 2 * abs(rate)) * (2 * delta).exp()
    result = interval_zero_piece(bound, delta)
    result += acb.integral(value, delta, hi, abs_tol=arb(f"1e-{ctx.dps - 12}"), rel_tol=arb(f"1e-{ctx.dps - 12}"), depth_limit=20, eval_limit=200000)
    return result


def regularized_r1(rate, radius, lo, hi):
    def value(x, analytic):
        numerator = (2 * radius * (acb(-2) * x).exp()) - (
            (2 * radius - x) * (acb(-1) / 2 * x + acb(0, rate) * x).exp()
        )
        return numerator * 2 / (1 - (acb(-2) * x).exp())

    delta = arb(f"1e-{max(8, ctx.dps - 8)}")
    bound = (4 + 4 * radius + 4 * radius * abs(rate)) * (2 * delta).exp()
    result = interval_zero_piece(bound, delta)
    result += acb.integral(value, delta, hi, abs_tol=arb(f"1e-{ctx.dps - 12}"), rel_tol=arb(f"1e-{ctx.dps - 12}"), depth_limit=20, eval_limit=200000)
    return result


def ordinary_arch(rate, radius, lo, hi, kind):
    def value(x, analytic):
        kernel = 2 / (1 - (acb(-2) * x).exp())
        exponential = (acb(-1) / 2 * x + acb(0, rate) * x).exp()
        if kind == 0:
            return exponential * kernel
        return (2 * radius - x) * exponential * kernel

    return acb.integral(value, lo, hi, abs_tol=arb(f"1e-{ctx.dps - 12}"), rel_tol=arb(f"1e-{ctx.dps - 12}"), depth_limit=20, eval_limit=200000)


class PhysicalIntervalAssembler:
    def __init__(self, endpoint, old_radius, cutoff_old, cutoff_collar, digits):
        ctx.dps = digits
        self.radius = arb(endpoint).log() / 2
        self.old_radius = old_radius
        self.breakpoints = self.make_breakpoints()
        self.integral_cache = {}
        self.e0_cache = {}
        self.prime_powers = []
        for integer in range(2, endpoint + 1):
            prime = prime_power_base(integer)
            if prime is not None:
                self.prime_powers.append((integer, arb(prime).log()))
        self.old = [old_mode(index, old_radius) for index in range(1, cutoff_old + 1)]
        self.collar = [collar_mode(index, old_radius, self.radius) for index in range(1, cutoff_collar + 1)]

    def cached_regularized(self, kind, rate, lo, hi):
        key = (kind, str(rate), str(lo), str(hi))
        if key not in self.integral_cache:
            function = regularized_r0 if kind == 0 else regularized_r1
            self.integral_cache[key] = function(rate, self.radius, lo, hi)
        return self.integral_cache[key]

    def cached_ordinary(self, kind, rate, lo, hi):
        key = ("ordinary", kind, str(rate), str(lo), str(hi))
        if key not in self.integral_cache:
            self.integral_cache[key] = ordinary_arch(rate, self.radius, lo, hi, kind)
        return self.integral_cache[key]

    def cached_e0(self, lo, hi):
        key = (str(lo), str(hi))
        if key not in self.e0_cache:
            self.e0_cache[key] = acb.integral(
                lambda x, analytic: (acb(-2) * x).exp() * 2 / (1 - (acb(-2) * x).exp()),
                lo,
                hi,
                abs_tol=arb(f"1e-{ctx.dps - 12}"),
                rel_tol=arb(f"1e-{ctx.dps - 12}"),
                depth_limit=20,
                eval_limit=200000,
            )
        return self.e0_cache[key]

    def make_breakpoints(self):
        segments = [
            (-self.radius, -self.old_radius),
            (-self.old_radius, self.old_radius),
            (self.old_radius, self.radius),
        ]
        values = [arb(0), 2 * self.radius]
        for first_lo, first_hi in segments:
            for second_lo, second_hi in segments:
                for value in (first_lo - second_hi, first_hi - second_lo, first_lo - second_lo, first_hi - second_hi):
                    if mid_value(value) > 0 and mid_value(value) < mid_value(2 * self.radius):
                        values.append(value)
        values.sort(key=mid_value)
        unique = []
        for value in values:
            if not unique or mid_value(value) > mid_value(unique[-1]) + 1e-14:
                unique.append(value)
        return unique

    def laplace(self, function, rate):
        total = acb(0)
        for item in function:
            for coefficient, frequency, _ in item["terms"]:
                total += coefficient * exp_integral(acb(rate, frequency), item["lo"], item["hi"])
        return total.real

    def entry(self, left, right):
        pieces = []
        for lo, hi in zip(self.breakpoints, self.breakpoints[1:]):
            pieces.append((lo, hi, symmetric_terms(left, right, lo, hi)))
        first_terms = pieces[0][2]
        g0 = sum((coefficient for coefficient, slope, rate in first_terms), acb(0)).real
        arch = acb(0)
        for piece_index, (lo, hi, terms) in enumerate(pieces):
            converted = []
            for coefficient, slope, rate in terms:
                converted.append((coefficient + 2 * self.radius * slope, -slope, rate))
            if piece_index == 0:
                for constant, linear, rate in converted:
                    arch += constant * self.cached_regularized(0, rate, lo, hi)
                    arch += linear * self.cached_regularized(1, rate, lo, hi)
            else:
                arch += g0 * self.cached_e0(lo, hi)
                for constant, linear, rate in converted:
                    arch -= constant * self.cached_ordinary(0, rate, lo, hi)
                    arch -= linear * self.cached_ordinary(1, rate, lo, hi)
        pole = (
            self.laplace(left, arb(-1) / 2) * self.laplace(right, arb(1) / 2)
            + self.laplace(left, arb(1) / 2) * self.laplace(right, arb(-1) / 2)
        )
        arithmetic = arb(0)
        for integer, weight in self.prime_powers:
            x = arb(integer).log()
            for lo, hi, terms in pieces:
                if mid_value(x) < mid_value(lo) or mid_value(x) > mid_value(hi):
                    continue
                value = acb(0)
                for coefficient, slope, rate in terms:
                    value += (coefficient + slope * x) * (acb(0, rate) * x).exp()
                arithmetic -= 2 * weight / arb(integer).sqrt() * value.real
                break
        archimedean = -arb.const_euler() * g0 + arch.real - g0 * arb(1 - (-4 * self.radius).exp()).log()
        return pole - g0 * arb.pi().log() + archimedean + arithmetic

    def matrix(self, basis):
        output = arb_mat(len(basis), len(basis))
        for row in range(len(basis)):
            for column in range(row, len(basis)):
                value = self.entry(basis[row], basis[column])
                output[row, column] = value
                output[column, row] = value
        return output


def records(operator):
    values = operator.eig(algorithm="rump", multiple=True)
    values.sort(key=lambda value: float(value.real.mid()))
    return [{"lower": str(value.real.lower()), "upper": str(value.real.upper()), "strictly_positive": bool(value.real.lower() > 0), "imaginary_radius": str(value.imag.rad())} for value in values]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--old", type=int, default=1)
    parser.add_argument("--collar", type=int, default=1)
    parser.add_argument("--digits", type=int, default=50)
    parser.add_argument("--output", type=Path, default=Path("interval_physical_collar.json"))
    arguments = parser.parse_args()
    ctx.dps = arguments.digits
    old_radius = arb(7).log() / 2
    new_radius = arb(8).log() / 2
    assembler = PhysicalIntervalAssembler(8, old_radius, arguments.old, arguments.collar, arguments.digits)
    full = assembler.matrix(assembler.old + assembler.collar)
    old_dim = arguments.old
    old = arb_mat(old_dim, old_dim)
    coupling = arb_mat(old_dim, arguments.collar)
    collar = arb_mat(arguments.collar, arguments.collar)
    for row in range(old_dim):
        for column in range(old_dim):
            old[row, column] = full[row, column]
        for column in range(arguments.collar):
            coupling[row, column] = full[row, old_dim + column]
    for row in range(arguments.collar):
        for column in range(arguments.collar):
            collar[row, column] = full[old_dim + row, old_dim + column]
    schur = old - coupling * collar.inv() * coupling.transpose()
    result = {
        "scope": "outward-rounded finite physical-collar matrix; fixed a_7 -> a_8; no infinite-tail claim",
        "old_modes": arguments.old,
        "collar_modes": arguments.collar,
        "digits": arguments.digits,
        "full_eigenvalues": records(full),
        "schur_eigenvalues": records(schur),
        "collar_eigenvalues": records(collar),
    }
    arguments.output.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
