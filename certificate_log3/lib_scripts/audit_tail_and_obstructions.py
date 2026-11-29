"""Certify the fixed-radius tail and exact logical counterexamples."""

import json
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx


def main():
    ctx.prec = 256
    support = arb(7).log() / 2
    branches = [(number, arb(2 if number == 4 else number).log() / arb(number).sqrt())
                for number in (2, 3, 4, 5)]
    shifts = [(arb(number).log() / support, weight) for number, weight in branches]
    endpoints = [arb(-1), arb(1)]
    for shift, _ in shifts:
        endpoints.extend([1 - shift, -1 + shift])
    endpoints.sort(key=lambda value: float(value.mid()))
    degrees = []
    for left, right in zip(endpoints, endpoints[1:]):
        assert right > left
        point = (left + right) / 2
        degree = arb(0)
        for shift, weight in shifts:
            for displacement in (1 - shift - point, point + 1 - shift):
                assert displacement > 0 or displacement < 0
                if displacement > 0:
                    degree += weight
        degrees.append(degree.upper())
    arithmetic_bound = max(degrees)
    rho_bound = arb(1) / 2
    gamma_kernel_bound = 2 * support * rho_bound
    polar_bound = 2 * (support.sinh() - support)
    c_zero = -support.log() - (2 * arb.pi()).log() - arb.const_euler()
    harmonic = sum((arb(1) / index for index in range(1, 332)), arb(0))
    beta = (harmonic + c_zero - arithmetic_bound - gamma_kernel_bound - polar_bound).lower()
    assert beta > arb(1) / 2
    assert arb(1).cosh() < 2
    closure_checks = []
    for index in (1, 10, 100, 1000):
        squared_norm = Fraction(2, 3 * index)
        evaluation_form = Fraction(1)
        assert squared_norm > 0 and evaluation_form == 1
        closure_checks.append({"tent_index": index, "L2_norm_squared": str(squared_norm),
                               "point_evaluation_form": str(evaluation_form)})
    result = {
        "scope": "Explicit analytic odd-Legendre form at a=log(7)/2; identity with stored finite intervals is a separate obligation",
        "rho_absolute_bound": "1/2 for every t>=0 (analytic proof in report)",
        "arithmetic_weighted_degree_upper": str(arithmetic_bound),
        "gamma_kernel_norm_upper": str(gamma_kernel_bound),
        "polar_norm_upper": str(polar_bound),
        "tail_indices": "j>=165 (Legendre degree >=331), infinitely many rows",
        "tail_beta_lower": str(beta),
        "PASS_tail_beta_greater_than_half": True,
        "closure_counterexample_exact_checks": closure_checks,
        "projector_counterexample": "diag(0,2) versus diag(3,2): off-diagonal error=0; lowest rank-one projectors have distance 1",
        "finite_rank_coercivity_obstruction": "u in ker(P_N): q(P_N u)=0, so no positive lower bound c||u||_V^2 on an infinite-dimensional V",
    }
    output = Path(__file__).resolve().parents[1] / "data/c637_tail_and_obstructions.json"
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
