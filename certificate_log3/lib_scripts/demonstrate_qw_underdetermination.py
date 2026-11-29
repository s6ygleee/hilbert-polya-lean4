"""Exact demonstration that eta/gap data do not determine Feshbach K."""

from fractions import Fraction as Q


def main():
    delta = Q(1, 1000)
    far = Q(2)
    eta = Q(1, 100)
    model_near = [eta, Q(0)]
    model_far = [Q(0), eta]
    k_near_squared = (model_near[0] / delta) ** 2 + (model_near[1] / far) ** 2
    k_far_squared = (model_far[0] / delta) ** 2 + (model_far[1] / far) ** 2
    eta_near_squared = sum(value * value for value in model_near)
    eta_far_squared = sum(value * value for value in model_far)
    print("same_eta_squared", eta_near_squared, eta_far_squared)
    print("same_gap", delta)
    print("K_near_squared", k_near_squared)
    print("K_far_squared", k_far_squared)
    assert eta_near_squared == eta_far_squared
    assert k_near_squared != k_far_squared
    print("QW INPUT UNDERDETERMINATION: PASS")


if __name__ == "__main__":
    main()

