"""Analytic radius derivative of the normalized odd Weil finite section.

The active prime-power list is fixed on one open branch interval.  The
normalized autocorrelation G(t) is independent of L, so every L derivative is
taken analytically before quadrature.  This avoids subtracting O(1) explicit-
formula components to recover a derivative near 1e-34.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path

from mpmath import (cosh, euler, exp, log, matrix, mp, mpf, mpc, pi,
                    quad, sinh, sqrt)


HERE = Path(__file__).resolve().parent
QW_PATH = HERE.parent / "route2_spectral" / "qw_fast.py"
SPEC = importlib.util.spec_from_file_location("d11_qw_fast", QW_PATH)
qw = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(qw)


def normalized_odd_basis(count: int):
    """Odd orthonormal Fourier basis on (-1,1), in exponential form."""
    output = []
    for n in range(1, count + 1):
        c = 1 / mpc(0, 2)
        output.append({n: c, -n: -c})
    return output


def correlation_terms(u, v):
    """Terms for G_uv(t), 0 <= t <= 2, in normalized coordinates."""
    out = []
    for a, cu in u.items():
        for b, cv in v.items():
            m = a + b
            c = cu * cv
            if m == 0:
                out.append((c, 1, a))
            else:
                frequency = pi * m
                s = (-1) ** (m % 2) / (1j * frequency)
                out.append((c * s, 0, -b))
                out.append((-c * s, 0, a))
    return out


def correlation_pair(u, v):
    terms = correlation_terms(u, v) + correlation_terms(v, u)

    def value(t):
        total = mpc(0)
        for coefficient, kind, n in terms:
            phase = exp(1j * pi * n * t)
            total += coefficient * (phase if kind == 0 else (2 - t) * phase)
        return (total / 2).real

    def derivative(t):
        total = mpc(0)
        for coefficient, kind, n in terms:
            omega = 1j * pi * n
            phase = exp(omega * t)
            if kind == 0:
                total += coefficient * omega * phase
            else:
                total += coefficient * (-1 + omega * (2 - t)) * phase
        return (total / 2).real

    return value, derivative


def scaled_laplace(function, rate, radius):
    """Integral of L^-1/2 phi(y/L) exp(rate*y) over (-L,L)."""
    total = mpc(0)
    root = sqrt(radius)
    for n, coefficient in function.items():
        z = 1j * pi * n + rate * radius
        if abs(z) < mpf(10) ** (-(mp.dps // 2)):
            kernel = mpf(2)
        else:
            kernel = 2 * sinh(z) / z
        total += coefficient * root * kernel
    return total.real


def scaled_laplace_derivative(function, rate, radius):
    total = mpc(0)
    root = sqrt(radius)
    for n, coefficient in function.items():
        z = 1j * pi * n + rate * radius
        if abs(z) < mpf(10) ** (-(mp.dps // 2)):
            kernel = mpf(2)
            kernel_prime = mpf(0)
        else:
            kernel = 2 * sinh(z) / z
            kernel_prime = 2 * (z * cosh(z) - sinh(z)) / (z * z)
        total += coefficient * root * (
            kernel / (2 * radius) + rate * kernel_prime)
    return total.real


class AnalyticRadiusDerivative:
    def __init__(self, lambda_squared, count: int, dps: int = 80):
        mp.dps = dps
        self.lambda_squared = mpf(lambda_squared)
        self.radius = log(self.lambda_squared) / 2
        self.count = count
        self.basis = normalized_odd_basis(count)
        # This agrees with qw_fast on an open branch interval.  At an integer
        # endpoint, the boundary branch has zero value and is handled by a
        # one-sided derivative audit rather than silently differentiated.
        self.primes = [
            (k, qw.von_mangoldt(k))
            for k in range(2, int(self.lambda_squared) + 1)
            if qw.von_mangoldt(k) != 0
        ]

    @staticmethod
    def arch_integrand(radius, t, g0, g):
        if t == 0:
            # G'(0+) is supplied by the caller through a separate endpoint
            # closure; quad normally evaluates this endpoint.
            raise ZeroDivisionError("use endpoint closure")
        A = exp(-2 * radius * t)
        B = exp(-radius * t / 2)
        return 2 * radius * (A * g0 - B * g(t)) / (1 - A)

    @staticmethod
    def arch_derivative_integrand(radius, t, g0, g):
        if t == 0:
            return -mpf("1.5") * g0
        A = exp(-2 * radius * t)
        B = exp(-radius * t / 2)
        denominator = 1 - A
        numerator = A * g0 - B * g(t)
        numerator_prime = -2 * t * A * g0 + (t / 2) * B * g(t)
        denominator_prime = 2 * t * A
        return (2 * numerator / denominator
                + 2 * radius * (numerator_prime * denominator
                                  - numerator * denominator_prime)
                / (denominator * denominator))

    def entry_and_derivative(self, i: int, j: int):
        radius = self.radius
        u, v = self.basis[i], self.basis[j]
        g, gp = correlation_pair(u, v)
        g0 = g(mpf(0))
        gp0 = gp(mpf(0))

        def arch_value_integrand(t):
            if t == 0:
                return -mpf("1.5") * radius * g0 - gp0
            return self.arch_integrand(radius, t, g0, g)

        arch_value = quad(arch_value_integrand, [0, 1, 2])
        arch_derivative = quad(
            lambda t: self.arch_derivative_integrand(radius, t, g0, g),
            [0, 1, 2])
        tail = -log(1 - exp(-4 * radius))
        tail_derivative = -4 * exp(-4 * radius) / (1 - exp(-4 * radius))

        um = scaled_laplace(u, mpf("-0.5"), radius)
        up = scaled_laplace(u, mpf("0.5"), radius)
        vm = scaled_laplace(v, mpf("-0.5"), radius)
        vp = scaled_laplace(v, mpf("0.5"), radius)
        ump = scaled_laplace_derivative(u, mpf("-0.5"), radius)
        upp = scaled_laplace_derivative(u, mpf("0.5"), radius)
        vmp = scaled_laplace_derivative(v, mpf("-0.5"), radius)
        vpp = scaled_laplace_derivative(v, mpf("0.5"), radius)
        pole = um * vp + up * vm
        pole_derivative = ump * vp + um * vpp + upp * vm + up * vmp

        prime = mpf(0)
        prime_derivative = mpf(0)
        for integer, weight in self.primes:
            shift = log(mpf(integer))
            t = shift / radius
            factor = -2 * weight / sqrt(integer)
            prime += factor * g(t)
            prime_derivative += factor * gp(t) * (-shift / (radius * radius))

        value = (pole - g0 * log(pi) - euler * g0
                 + arch_value + g0 * tail + prime)
        derivative = (pole_derivative + arch_derivative
                      + g0 * tail_derivative + prime_derivative)
        parts = {
            "pole": pole_derivative,
            "arch": arch_derivative + g0 * tail_derivative,
            "prime": prime_derivative,
        }
        return value, derivative, parts

    def matrices(self):
        value = matrix(self.count, self.count)
        derivative = matrix(self.count, self.count)
        for i in range(self.count):
            for j in range(i, self.count):
                q, dq, _ = self.entry_and_derivative(i, j)
                value[i, j] = value[j, i] = q
                derivative[i, j] = derivative[j, i] = dq
        return value, derivative
