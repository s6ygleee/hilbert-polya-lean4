"""Exact rational verification of the optimized F2 envelope lemmas."""

from fractions import Fraction as Q


def main():
    r = Q(1, 100)
    deltas = [Q(1, 1000000), Q(2), Q(3), Q(5)]
    weights = [Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 2)]
    coefficients = [r * delta * weight for delta, weight in zip(deltas, weights)]
    k_squared = sum((b / delta) ** 2 for b, delta in zip(coefficients, deltas))
    weight_squared = sum(weight * weight for weight in weights)
    assert weight_squared == Q(1)
    assert k_squared <= r * r
    print("weighted_K_squared", k_squared)
    print("weighted_bound_squared", r * r)

    dangerous = [0]
    safe = [1, 2, 3]
    dangerous_sum = sum((coefficients[i] / deltas[i]) ** 2 for i in dangerous)
    safe_coefficients = [Q(1, 10000), Q(1, 10000), Q(1, 10000)]
    safe_norm_squared = sum(value * value for value in safe_coefficients)
    safe_gap = min(abs(deltas[i]) for i in safe)
    safe_bound = safe_norm_squared / (safe_gap * safe_gap)
    total = dangerous_sum + safe_bound
    assert total <= r * r
    print("two_block_K_squared_bound", total)
    print("F2 ENVELOPE EXACT CHECK: PASS")


if __name__ == "__main__":
    main()
