#!/usr/bin/env python3
"""Outward-rounded cover of the k=10 multiplier sublevel set.

Every grid cell not proved good is retained in the cover.  The proof uses a
global derivative bound 20 and an analytic outer cutoff, so missed roots or
component tracking cannot invalidate the measure upper bound.
"""

from __future__ import annotations

import hashlib
import json
from decimal import Decimal, ROUND_CEILING
from fractions import Fraction
from pathlib import Path

from flint import acb, arb, ctx


ctx.dps = 40
K = 10
BETA = arb(1) / 16
STEP = Fraction(1, 20)
OUTER = 136_678
DERIVATIVE_BOUND = arb(20)
ACTIVE = (2, 3, 4, 5, 7, 8, 9)


def von_mangoldt(n: int) -> arb:
    for p in range(2, n + 1):
        if n % p:
            continue
        rest = n
        while rest % p == 0:
            rest //= p
        if rest == 1:
            return arb(p).log()
    return arb(0)


COEFFICIENTS = tuple(2 * von_mangoldt(n) / arb(n).sqrt() for n in ACTIVE)
LOGS = tuple(arb(n).log() for n in ACTIVE)
SIGMA = sum(COEFFICIENTS, arb(0))
LOG_PI = arb.pi().log()


def upper_decimal(x: arb) -> Decimal:
    return Decimal(x.upper().str(80, radius=False))


def ceil_upper(x: arb) -> int:
    return int(upper_decimal(x).to_integral_value(rounding=ROUND_CEILING))


def multiplier(x: arb) -> arb:
    value = acb(arb(1) / 4, x / 2).digamma().real - LOG_PI
    for coefficient, logn in zip(COEFFICIENTS, LOGS):
        value -= coefficient * (x * logn).cos()
    return value


def main() -> None:
    # psi_1(1/4)/2 < 9 because psi_1(1/4) < 16 + pi^2/6 < 18.
    prime_derivative = sum(
        (coefficient * logn for coefficient, logn in zip(COEFFICIENTS, LOGS)),
        arb(0),
    )
    if not 9 + prime_derivative < DERIVATIVE_BOUND:
        raise ArithmeticError("derivative bound 20 was not certified")

    # The manuscript bound Re psi(1/4+i xi/2) > log(xi/2)-2.85 gives this
    # monotone lower bound outside OUTER.
    outer_margin = (arb(OUTER) / 2).log() - arb("2.85") - LOG_PI - SIGMA - BETA
    if not outer_margin > 0:
        raise ArithmeticError("analytic outer cutoff was not certified")

    total_cells = OUTER // STEP.numerator * STEP.denominator
    cover_cells = 0
    components = 0
    previous_cover = False
    component_start = None
    positive_components = []
    half_step_debit = DERIVATIVE_BOUND * arb(STEP.numerator) / (2 * STEP.denominator)

    for i in range(total_cells):
        midpoint = arb(2 * i + 1) * arb(STEP.numerator) / (2 * STEP.denominator)
        cell_lower = multiplier(midpoint) - half_step_debit
        covered = not (cell_lower >= BETA)
        if covered:
            cover_cells += 1
            if not previous_cover:
                components += 1
                component_start = i
        elif previous_cover:
            positive_components.append([component_start, i])
            component_start = None
        previous_cover = covered
        if (i + 1) % 250_000 == 0:
            print(f"cells={i + 1}/{total_cells} cover={cover_cells}", flush=True)

    if previous_cover:
        positive_components.append([component_start, total_cells])
    if len(positive_components) != components:
        raise ArithmeticError("component accounting mismatch")

    full_measure = Fraction(2 * cover_cells * STEP.numerator, STEP.denominator)
    radius = arb(K).log() / 2
    measure_ball = arb(full_measure.numerator) / full_measure.denominator
    trace_upper = radius * measure_ball / arb.pi()

    mstar = acb(arb(1) / 4).digamma().real - LOG_PI - SIGMA
    d = BETA / (2 * (BETA - mstar))
    count_upper = trace_upper * (1 + 1 / d)
    rank_plus_pole = ceil_upper(count_upper) + 2

    result = {
        "run": 1094,
        "status": "PASS_OUTWARD_ROUNDED_RESONANT_SET_COVER",
        "anchor_k": K,
        "beta": "1/16",
        "grid_step": f"{STEP.numerator}/{STEP.denominator}",
        "analytic_outer_cutoff": OUTER,
        "outer_margin": str(outer_margin),
        "global_derivative_bound": 20,
        "prime_derivative_upper": str(prime_derivative),
        "positive_half_cover_components": components,
        "positive_half_component_cell_ranges": positive_components,
        "covered_cells_on_positive_half": cover_cells,
        "full_sublevel_measure_upper": (
            str(full_measure.numerator)
            if full_measure.denominator == 1
            else f"{full_measure.numerator}/{full_measure.denominator}"
        ),
        "trace_upper": str(trace_upper),
        "d_threshold": str(d),
        "eigenvalue_count_upper": str(count_upper),
        "effective_head_rank_upper_including_pole_rank_2": rank_plus_pole,
        "old_run994_rank_before_poles": 396924,
        "scope": (
            "Certifies only the measure/trace finite-codimension bound for the exact "
            "k=10 multiplier sublevel set. It does not certify the effective-head sign."
        ),
    }
    payload = json.dumps(result, sort_keys=True, separators=(",", ":"))
    result["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    out = Path(__file__).with_name("CERTIFICATE.json")
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
