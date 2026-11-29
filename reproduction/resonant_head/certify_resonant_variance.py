#!/usr/bin/env python3
"""Variance-count bound for the certified resonant-set cover.

For K = P_I F^{-1} 1_E F P_I and 0 <= K <= I,

  N_d <= tr(K) + tr(K-K^2)/d.

The double integral for tr(K^2) is evaluated exactly from the interval
endpoints using an Si/Ci antiderivative and Arb outward rounding.
"""

from __future__ import annotations

import hashlib
import json
from decimal import Decimal, ROUND_CEILING
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx


ctx.dps = 50
HERE = Path(__file__).resolve().parent


def upper_decimal(x: arb) -> Decimal:
    return Decimal(x.upper().str(100, radius=False))


def ceil_upper(x: arb) -> int:
    return int(upper_decimal(x).to_integral_value(rounding=ROUND_CEILING))


def as_arb(x: Fraction) -> arb:
    return arb(x.numerator) / x.denominator


def main() -> None:
    source = json.loads((HERE / "CERTIFICATE.json").read_text(encoding="utf-8"))
    if source["status"] != "PASS_OUTWARD_ROUNDED_RESONANT_SET_COVER":
        raise ValueError("measure certificate has the wrong status")
    step = Fraction(source["grid_step"])
    positive = [
        (Fraction(a) * step, Fraction(b) * step)
        for a, b in source["positive_half_component_cell_ranges"]
    ]

    intervals: list[tuple[Fraction, Fraction]] = []
    for a, b in positive:
        if a == 0:
            intervals.append((-b, b))
        else:
            intervals.append((-b, -a))
            intervals.append((a, b))
    intervals.sort()
    for (_, b), (c, _) in zip(intervals, intervals[1:]):
        if b > c:
            raise ArithmeticError("cover intervals overlap")

    k = int(source["anchor_k"])
    radius = arb(k).log() / 2
    A = 2 * radius
    pi = arb.pi()
    cache: dict[Fraction, arb] = {}

    def H(t: Fraction) -> arb:
        t = abs(t)
        if t == 0:
            return arb(0)
        if t not in cache:
            z = A * as_arb(t)
            cache[t] = (
                z * z.si()
                + z.cos()
                - 1
                - arb.const_euler()
                - z.log()
                + z.ci()
            ) / (2 * pi**2)
        return cache[t]

    trace2 = arb(0)
    pair_count = 0
    for a, b in intervals:
        for c, d in intervals:
            trace2 += H(b - c) - H(a - c) - H(b - d) + H(a - d)
            pair_count += 1

    measure = sum((b - a for a, b in intervals), Fraction(0))
    trace = radius * as_arb(measure) / pi
    variance = trace - trace2
    if not trace2 > 0:
        raise ArithmeticError("trace(K^2) enclosure is not positive")
    if not variance > 0:
        raise ArithmeticError("variance enclosure is not positive")

    # Recompute d outwardly from the exact k=10 multiplier minimum.
    active = (2, 3, 4, 5, 7, 8, 9)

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

    sigma = sum((2 * von_mangoldt(n) / arb(n).sqrt() for n in active), arb(0))
    beta = arb(1) / 16
    from flint import acb

    mstar = acb(arb(1) / 4).digamma().real - pi.log() - sigma
    d = beta / (2 * (beta - mstar))
    count_variance = trace + variance / d
    count_markov = trace / d
    count = count_variance if count_variance < count_markov else count_markov
    rank_plus_pole = ceil_upper(count) + 2

    result = {
        "run": 1094,
        "status": "PASS_OUTWARD_ROUNDED_RESONANT_VARIANCE_COUNT",
        "anchor_k": k,
        "cover_interval_count": len(intervals),
        "rectangle_pair_count": pair_count,
        "unique_antiderivative_arguments": len(cache),
        "full_cover_measure": str(measure),
        "trace": str(trace),
        "trace2": str(trace2),
        "variance": str(variance),
        "d_threshold": str(d),
        "variance_count_upper": str(count_variance),
        "markov_count_upper": str(count_markov),
        "selected_count_upper": str(count),
        "effective_head_rank_upper_including_pole_rank_2": rank_plus_pole,
        "old_run994_rank_before_poles": 396924,
        "scope": (
            "This certifies the finite-codimension complement at k=10 for the "
            "resonant-set cover. It does not certify positivity of the remaining head."
        ),
        "source_certificate_sha256": source["payload_sha256"],
    }
    payload = json.dumps(result, sort_keys=True, separators=(",", ":"))
    result["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    (HERE / "VARIANCE_CERTIFICATE.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
