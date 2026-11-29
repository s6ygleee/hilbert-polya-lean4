"""Verify stable Legendre translation and exact segment Gram primitives."""

from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
SOURCE_DIR = RIEMANN / "lib_source"
SCRIPTS = (
    RIEMANN / "lib_scripts"
)
sys.path.insert(0, str(SOURCE_DIR))
sys.path.insert(0, str(SCRIPTS))

from flint import arb, arb_mat, ctx  # noqa: E402
import exact_action_gram as dense  # noqa: E402


def pad(values, length):
    return list(values) + [arb(0) for _ in range(length - len(values))]


def add(a, b, factor=arb(1)):
    length = max(len(a), len(b))
    aa, bb = pad(a, length), pad(b, length)
    return [aa[i] + factor * bb[i] for i in range(length)]


def multiply_t(coefficients):
    result = [arb(0) for _ in range(len(coefficients) + 1)]
    for n, value in enumerate(coefficients):
        up = arb(n + 1) / arb((2*n + 1)*(2*n + 3)).sqrt()
        result[n + 1] += up * value
        if n:
            down = arb(n) / arb((2*n - 1)*(2*n + 1)).sqrt()
            result[n - 1] += down * value
    return result


def shifted_normalized_legendre(degree, shift):
    """Coefficients of phi_degree(x+shift) in phi_n(x), t=2x-1."""
    delta = 2 * shift
    p0 = [arb(2).sqrt()]  # P_0 = sqrt(2) phi_0
    if degree == 0:
        return [value / arb(2).sqrt() for value in p0]
    p1 = [delta * arb(2).sqrt(), (arb(2)/3).sqrt()]
    if degree == 1:
        scale = (arb(3)/2).sqrt()
        return [scale * value for value in p1]
    previous, current = p0, p1
    for n in range(1, degree):
        z_current = add(multiply_t(current), current, delta)
        following = add([arb(2*n+1) * value / (n+1) for value in z_current],
                        previous, -arb(n)/(n+1))
        previous, current = current, following
    scale = (arb(2*degree+1)/2).sqrt()
    return [scale * value for value in current]


def shifted_legendre_monomials(max_degree):
    rows = []
    for n in range(max_degree + 1):
        scale = (arb(2*n + 1) / 2).sqrt()
        rows.append([arb(((-1)**(n-p))*comb(n, p)*comb(n+p, p))*scale
                     for p in range(n+1)])
    return rows


def to_monomial(coefficients, rows):
    result = [arb(0) for _ in range(len(rows))]
    for n, value in enumerate(coefficients):
        for power, entry in enumerate(rows[n]):
            result[power] += value * entry
    return result


def legendre_values(point, max_degree):
    values = [arb(1)]
    if max_degree == 0:
        return values
    values.append(point)
    for n in range(1, max_degree):
        values.append(((2*n+1)*point*values[n]-n*values[n-1])/(n+1))
    return values


@lru_cache(maxsize=None)
def gaunt_coefficient(m, n, ell):
    """Coefficient of P_ell in P_m P_n, as an exact Fraction."""
    if ell < abs(m-n) or ell > m+n or (m+n+ell) % 2:
        return Fraction(0)
    s = (m+n+ell)//2
    square_3j = Fraction(
        factorial(2*s-2*m)*factorial(2*s-2*n)*factorial(2*s-2*ell),
        factorial(2*s+1),
    ) * Fraction(
        factorial(s), factorial(s-m)*factorial(s-n)*factorial(s-ell)
    )**2
    return (2*ell+1)*square_3j


def p_integrals(left, right, max_degree):
    lv = legendre_values(left, max_degree+1)
    rv = legendre_values(right, max_degree+1)
    result = [right-left]
    for ell in range(1, max_degree+1):
        result.append(((rv[ell+1]-rv[ell-1])-(lv[ell+1]-lv[ell-1]))/(2*ell+1))
    return result


def segment_mass(m, n, left_x, right_x):
    """2 integral_[left_x,right_x] phi_m(x) phi_n(x) dx."""
    left, right = 2*left_x-1, 2*right_x-1
    integrals = p_integrals(left, right, m+n)
    scale = (arb((2*m+1)*(2*n+1))/4).sqrt()
    total = arb(0)
    for ell in range(abs(m-n), m+n+1, 2):
        q = gaunt_coefficient(m, n, ell)
        total += scale * dense.ball(q) * integrals[ell]
    return total


def scaled_wronskian(m, n, point, values):
    """(1-t^2)(P_m' P_n-P_n' P_m), endpoint-stable form."""
    pm1 = values[m-1] if m else arb(0)
    pn1 = values[n-1] if n else arb(0)
    return (m*(pm1-point*values[m])*values[n]
            - n*(pn1-point*values[n])*values[m])


def segment_mass_fast(m, n, left_x, right_x):
    """Wronskian formula off diagonal; exact Gaunt sum on diagonal."""
    if m == n:
        return segment_mass(m, n, left_x, right_x)
    left, right = 2*left_x-1, 2*right_x-1
    lv = legendre_values(left, max(m, n))
    rv = legendre_values(right, max(m, n))
    delta_w = (scaled_wronskian(m, n, right, rv)
               - scaled_wronskian(m, n, left, lv))
    integral = -delta_w / (m*(m+1)-n*(n+1))
    return (arb((2*m+1)*(2*n+1))/4).sqrt() * integral


def direct_segment_mass(m, n, left, right, rows):
    total = arb(0)
    for i, a in enumerate(rows[m]):
        for j, b in enumerate(rows[n]):
            total += 2*a*b*(right**(i+j+1)-left**(i+j+1))/(i+j+1)
    return total


def main():
    ctx.prec = 768
    max_degree = 18
    rows = shifted_legendre_monomials(max_degree)
    shift = arb(5).log()/arb(9).log()

    translation_checks = []
    for degree in range(max_degree+1):
        for signed_shift in (shift, -shift):
            recurrent = to_monomial(shifted_normalized_legendre(degree, signed_shift), rows)
            source = arb_mat(max_degree+1, 1)
            for p, value in enumerate(rows[degree]):
                source[p, 0] = value
            # Independent direct binomial translation in monomial coordinates.
            direct = [arb(0) for _ in range(max_degree+1)]
            powers = [signed_shift**j for j in range(max_degree+1)]
            for source_degree in range(degree+1):
                for target in range(source_degree+1):
                    direct[target] += (rows[degree][source_degree]
                                       * comb(source_degree, target)
                                       * powers[source_degree-target])
            translation_checks.extend((recurrent[p]-direct[p]).contains(0)
                                      for p in range(max_degree+1))

    left, right = arb(2)/17, arb(13)/19
    segment_checks = []
    fast_segment_checks = []
    full_interval_checks = []
    for m in range(max_degree+1):
        for n in range(max_degree+1):
            stable = segment_mass(m, n, left, right)
            fast = segment_mass_fast(m, n, left, right)
            direct = direct_segment_mass(m, n, left, right, rows)
            segment_checks.append((stable-direct).contains(0))
            fast_segment_checks.append((fast-stable).contains(0))
            full = segment_mass(m, n, arb(0), arb(1))
            full_interval_checks.append((full-arb(int(m == n))).contains(0))

    checks = {
        "translation_all_coefficients_overlap": all(translation_checks),
        "translation_coefficient_checks": len(translation_checks),
        "segment_gaunt_vs_direct_all_overlap": all(segment_checks),
        "segment_entry_checks": len(segment_checks),
        "wronskian_fast_vs_gaunt_all_overlap": all(fast_segment_checks),
        "wronskian_fast_checks": len(fast_segment_checks),
        "full_interval_orthonormality": all(full_interval_checks),
        "full_interval_checks": len(full_interval_checks),
        "translation_uses_tridiagonal_t_recurrence": True,
        "segment_uses_exact_rational_gaunt_coefficients": True,
        "offdiagonal_segment_uses_endpoint_wronskian": True,
    }
    if not all(value for key, value in checks.items() if not key.endswith("checks")):
        raise AssertionError(checks)

    result = {
        "run": 1042,
        "status": "PASS_STABLE_LEGENDRE_TRANSLATION_AND_SEGMENT_GRAM",
        "max_degree": max_degree,
        "precision_bits": ctx.prec,
        "checks": checks,
        "origin_monomials_required_by_scalable_path": False,
        "centered_head_primitives_complete": True,
        "N200_centered_head_executed": False,
        "effective_head_positive": False,
        "all_radii": False,
        "RH_proved": False,
        "source_sha256": hashlib.sha256((SOURCE_DIR / "exact_action_gram.py").read_bytes()).hexdigest(),
    }
    payload = json.dumps(result, sort_keys=True, separators=(",", ":"))
    result["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    (HERE / "CERTIFICATE.json").write_text(
        json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
