import math
import numpy as np
from sympy import primerange


def primes_up_to(P):
    return np.array(list(primerange(2, P + 1)), dtype=float)


def S_array(E, ps):
    r = ps ** -0.5
    z = np.exp(1j * E * np.log(ps))
    return (1 - r * z) / (1 - r / z)


def schatten_sum(E, P, q):
    ps = primes_up_to(P)
    return float(np.sum(np.abs(S_array(E, ps) - 1) ** q))


def det3_phase(E, P):
    ps = primes_up_to(P)
    q = ps ** -0.5 * np.exp(1j * E * np.log(ps))
    # sum_{m>=3} q^m/m = -log(1-q)-q-q^2/2
    tail = np.sum(-np.log(1 - q) - q - q*q/2)
    return float(-2 * np.imag(tail))


def gaussian_cos_integral(a, center=20.0, sigma=1.0):
    return 2 * math.sqrt(2 * math.pi) * sigma * math.exp(-0.5 * (sigma * a) ** 2) * math.cos(center * a)


def test_function_prime_contribution(P, mmin, mmax, center=20.0, sigma=1.0):
    total = 0.0
    for p_int in primerange(2, P + 1):
        p = float(p_int)
        lp = math.log(p)
        for m in range(mmin, mmax + 1):
            total += -(lp / math.pi) * p ** (-m / 2) * gaussian_cos_integral(m * lp, center, sigma)
    return total


if __name__ == "__main__":
    print("SCHATTEN SUMS AT E=10")
    for P in [100, 1000, 10000, 100000, 1000000]:
        print(P, schatten_sum(10, P, 2), schatten_sum(10, P, 3))

    print("\nDET_3 PHASE AT E=10")
    for P in [100, 1000, 10000, 100000, 1000000]:
        print(P, det3_phase(10, P))

    print("\nGAUSSIAN TEST FUNCTION")
    for P in [100, 1000, 10000, 100000, 1000000]:
        m1 = test_function_prime_contribution(P, 1, 1)
        m2 = test_function_prime_contribution(P, 2, 2)
        m3 = test_function_prime_contribution(P, 3, 30)
        print(P, m1, m2, m3, m1 + m2 + m3)
