"""Endpoint-partitioned arithmetic tail bound at a=log(9)/2."""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path

from flint import arb, ctx


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
BRANCH_DATA = ((2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2))


def pointwise_degree(radius):
    branches = [(n, arb(n).log()/(2*radius),
                 arb(p).log()/arb(n).sqrt()) for n, p in BRANCH_DATA]
    points = [arb(-1), arb(1)]
    for _n, shift01, _weight in branches:
        # shift on [-1,1] is twice the [0,1] shift.
        shift = 2*shift01
        for point in (-1-shift, 1-shift, -1+shift, 1+shift):
            if point > -1 and point < 1:
                points.append(point)
    points.sort(key=lambda value: float(value.mid()))
    unique = []
    for point in points:
        if unique and (point-unique[-1]).contains(0):
            continue
        unique.append(point)
    points = unique
    if not all(left < right for left, right in zip(points, points[1:])):
        raise AssertionError("unresolved partition ordering")
    maxima = []
    for left, right in zip(points, points[1:]):
        x = (left+right)/2
        degree = arb(0)
        active = []
        for n, shift01, weight in branches:
            shift = 2*shift01
            if -1 < x+shift < 1:
                degree += weight
                active.append((n, "+"))
            if -1 < x-shift < 1:
                degree += weight
                active.append((n, "-"))
        maxima.append((degree, str(left), str(right), active))
    return max(maxima, key=lambda item: float(item[0].upper())), maxima


def lower_at(radius, arithmetic_degree, index):
    degree = 2*index+1
    harmonic = sum((arb(1)/k for k in range(1, degree+1)), arb(0))
    constant = -radius.log()-(2*arb.pi()).log()-arb.const_euler()
    argument = radius/2
    polar_tail = 4*radius*(
        argument.exp()*argument**degree/arb(math.factorial(degree))
    )**2
    return harmonic+constant-radius/2-arithmetic_degree-polar_tail, polar_tail


def main():
    ctx.prec = 512
    radius = arb(9).log()/2
    maximum, segments = pointwise_degree(radius)
    arithmetic_degree = maximum[0]
    first = None
    for index in range(10000):
        lower, polar = lower_at(radius, arithmetic_degree, index)
        if lower > 0:
            first = (index, lower, polar)
            break
    lower240, polar240 = lower_at(radius, arithmetic_degree, 240)
    checks = {
        "first_positive_found": first is not None,
        "first_positive_mode_is_142": first[0] == 142,
        "mode_240_positive": lower240.lower() > 0,
        "pointwise_bound_below_absolute_sum_bound":
            arithmetic_degree.upper() < 2*sum(
                (arb(p).log()/arb(n).sqrt() for n, p in BRANCH_DATA), arb(0)
            ).lower(),
    }
    if not all(checks.values()):
        raise AssertionError(checks)
    report = {
        "run": 1053,
        "status": "PASS_K9_PARTITIONED_TAIL_AT_N240",
        "radius": "log(9)/2",
        "arithmetic_pointwise_degree_upper": str(arithmetic_degree),
        "maximizing_segment": {
            "left": maximum[1], "right": maximum[2], "active": maximum[3]
        },
        "partition_segment_count": len(segments),
        "first_positive_tail_mode": first[0],
        "first_positive_odd_degree": 2*first[0]+1,
        "first_positive_lower": str(first[1]),
        "N240_tail_lower": str(lower240),
        "N240_polar_tail": str(polar240),
        "checks": checks,
        "consequence": {
            "Q240_A_Q240_coercive": True,
            "remaining_fixed_radius_gate":
                "correlated Schur head A240-B^*(Q240 A Q240)^-1 B",
            "cofinal_radii": False,
            "RH_proved": False,
        },
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    HERE.mkdir(parents=True, exist_ok=True)
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
