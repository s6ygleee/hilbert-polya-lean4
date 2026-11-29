import math
import numpy as np

PRIMES = [2, 3, 5, 7]


def S_p(E, p):
    r = p ** -0.5
    z = np.exp(1j * E * np.log(p))
    return (1 - r * z) / (1 - r / z)


def theta_char(E, p):
    r = p ** -0.5
    z = np.exp(1j * E * np.log(p))
    theta = (z - r) / (1 - r * z)
    return z / theta


def d_p(E, p, M=5000):
    m = np.arange(1, M + 1, dtype=float)
    return -(np.log(p) / np.pi) * np.sum(p ** (-m / 2) * np.cos(E * m * np.log(p)))


def scaled_gap(p):
    return 4 * p * p * math.sin(math.pi / p) ** 2


def coupler(p):
    r = p ** -0.5
    t = math.sqrt(1 - 1 / p)
    C = np.array([[-r, t], [t, r]], dtype=complex)
    return C


def weighted_shift_check(p, n=8):
    H = np.diag(np.arange(n) * math.log(p))
    mu = np.zeros((n, n), dtype=complex)
    for m in range(n - 1):
        mu[m + 1, m] = 1
    ehalf = np.diag(np.exp(-np.diag(H) / 2))
    ehalf_inv = np.diag(np.exp(np.diag(H) / 2))
    W = ehalf @ mu @ ehalf_inv
    return np.linalg.norm(W - p ** -0.5 * mu)


if __name__ == "__main__":
    print("LOCAL FACTOR CHECK")
    for p in PRIMES:
        C = coupler(p)
        unitary_err = np.linalg.norm(C.conj().T @ C - np.eye(2))
        grid = np.linspace(0.1, 30, 500)
        char_err = max(abs(S_p(E, p) - theta_char(E, p)) for E in grid)
        print(
            f"p={p:2d}  r={p**-0.5:.10f}  t={math.sqrt(1-1/p):.10f}  "
            f"unitary_err={unitary_err:.3e}  char_err={char_err:.3e}  "
            f"weighted_shift_err={weighted_shift_check(p):.3e}"
        )

    print("\nSCALED CYCLE GAPS")
    for p in [2, 3, 5, 7, 11, 101, 1009]:
        print(f"p={p:4d} gap={scaled_gap(p):.12f}")
    print("limit 4*pi^2 =", 4 * math.pi**2)

    print("\nFOUR-PRIME DENSITY")
    for E in [0.7, 3.2, 10.0, 20.0]:
        print(E, sum(d_p(E, p) for p in PRIMES))
