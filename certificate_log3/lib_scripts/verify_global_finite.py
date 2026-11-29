import numpy as np
from verify_local_factors import S_p, d_p

PRIMES = [2, 3, 5, 7]

U = 0.5 * np.array([
    [1, 1, 1, 1],
    [1, 1j, -1, -1j],
    [1, -1, 1, -1],
    [1, -1j, -1, 1j],
], dtype=complex)


def S_global(E):
    D = np.diag([S_p(E, p) for p in PRIMES])
    return U.conj().T @ D @ U


def finite_difference_trace(E, h=1e-6):
    S = S_global(E)
    Sp = (S_global(E + h) - S_global(E - h)) / (2 * h)
    return (np.trace(S.conj().T @ Sp) / (2j * np.pi)).real


if __name__ == "__main__":
    print("U unitary error:", np.linalg.norm(U.conj().T @ U - np.eye(4)))
    for E in [0.7, 3.2, 10.0, 20.0]:
        S = S_global(E)
        unitarity = np.linalg.norm(S.conj().T @ S - np.eye(4))
        det_direct = np.linalg.det(S)
        det_factor = np.prod([S_p(E, p) for p in PRIMES])
        tr_fd = finite_difference_trace(E)
        tr_prime = sum(d_p(E, p) for p in PRIMES)
        print(f"E={E}")
        print("  global unitarity err =", unitarity)
        print("  determinant err      =", abs(det_direct - det_factor))
        print("  trace FD             =", tr_fd)
        print("  prime formula        =", tr_prime)
        print("  trace difference     =", abs(tr_fd - tr_prime))
