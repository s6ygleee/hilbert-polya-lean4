"""Pure-Python checks for the auxiliary prime-local route."""

import cmath
import csv
import itertools
import math
from pathlib import Path


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def local_factor(E, p):
    r = p ** -0.5
    z = cmath.exp(1j * E * math.log(p))
    return (1 - r * z) / (1 - r / z)


def density(E, p):
    r = p ** -0.5
    phase = E * math.log(p)
    return -(math.log(p) / math.pi) * (r * math.cos(phase) - r * r) / (1 - 2 * r * math.cos(phase) + r * r)


def det4(matrix):
    total = 0j
    for permutation in itertools.permutations(range(4)):
        inversions = sum(permutation[i] > permutation[j] for i in range(4) for j in range(i + 1, 4))
        sign = -1 if inversions % 2 else 1
        term = complex(sign)
        for i, j in enumerate(permutation):
            term *= matrix[i][j]
        total += term
    return total


def matmul(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def conjugate_transpose(matrix):
    return [[matrix[j][i].conjugate() for j in range(4)] for i in range(4)]


def global_checks(E):
    primes = [2, 3, 5, 7]
    root = 0.5
    U = [
        [root, root, root, root],
        [root, 1j * root, -root, -1j * root],
        [root, -root, root, -root],
        [root, -1j * root, -root, 1j * root],
    ]
    Ustar = conjugate_transpose(U)
    diagonal = [[local_factor(E, p) if i == j else 0j for j, _ in enumerate(primes)] for i, p in enumerate(primes)]
    S = matmul(matmul(Ustar, diagonal), U)
    unitary = matmul(conjugate_transpose(S), S)
    unitary_error = max(abs(unitary[i][j] - (1 if i == j else 0)) for i in range(4) for j in range(4))
    determinant_error = abs(det4(S) - math.prod(local_factor(E, p) for p in primes))
    h = 1e-6
    plus = matmul(matmul(Ustar, [[local_factor(E + h, p) if i == j else 0j for j, _ in enumerate(primes)] for i, p in enumerate(primes)]), U)
    minus = matmul(matmul(Ustar, [[local_factor(E - h, p) if i == j else 0j for j, _ in enumerate(primes)] for i, p in enumerate(primes)]), U)
    derivative = [[(plus[i][j] - minus[i][j]) / (2 * h) for j in range(4)] for i in range(4)]
    trace_fd = sum(conjugate_transpose(S)[i][j] * derivative[j][i] for i in range(4) for j in range(4)) / (2j * math.pi)
    trace_prime = sum(density(E, p) for p in primes)
    return unitary_error, determinant_error, trace_fd.real, trace_prime


def det3_phase(E, limit):
    total = 0.0
    for p in primes_up_to(limit):
        q = p ** -0.5 * cmath.exp(1j * E * math.log(p))
        total += (-cmath.log(1 - q) - q - q * q / 2).imag
    return -2 * total


def gaussian_integral(a, center=20.0, sigma=1.0):
    return 2 * math.sqrt(2 * math.pi) * sigma * math.exp(-0.5 * (sigma * a) ** 2) * math.cos(center * a)


def gaussian_prime_sum(limit, minimum, maximum):
    total = 0.0
    for p in primes_up_to(limit):
        logarithm = math.log(p)
        for m in range(minimum, maximum + 1):
            total -= (logarithm / math.pi) * p ** (-m / 2) * gaussian_integral(m * logarithm)
    return total


def feshbach_diagnostics(path):
    rows = []
    with Path(path).open(newline="", encoding="ascii") as handle:
        for row in csv.DictReader(handle):
            K = float(row["refined_K"])
            overlap = float(row["overlap"])
            predicted = 1 / math.sqrt(1 + K * K)
            rows.append((row["lambda_sq"], predicted - overlap, abs(predicted - overlap)))
    return rows


def main():
    for E in (0.7, 3.2, 10.0, 20.0):
        print("GLOBAL", E, global_checks(E))
    for limit in (100, 1000, 10000, 100000):
        print("DET3", limit, det3_phase(10.0, limit))
    for limit in (100, 1000, 10000):
        parts = [gaussian_prime_sum(limit, 1, 1), gaussian_prime_sum(limit, 2, 2), gaussian_prime_sum(limit, 3, 30)]
        print("GAUSSIAN", limit, parts, sum(parts))
    checkpoint = Path(__file__).resolve().parents[1] / "data" / "feshbach_checkpoint.csv"
    for row in feshbach_diagnostics(checkpoint):
        print("FESHBACH", row)


if __name__ == "__main__":
    main()
