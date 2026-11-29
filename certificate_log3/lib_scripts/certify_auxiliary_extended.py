"""Extended finite checks for the auxiliary prime-local route."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_auxiliary_without_external_packages import (
    det3_phase,
    gaussian_prime_sum,
    global_checks,
)


def require(condition, message):
    if not condition:
        raise AssertionError(message)
    print(f"PASS {message}")


def main():
    energies = [i / 4 for i in range(-40, 41)]
    for energy in energies:
        unitary, determinant, trace, prime = global_checks(energy)
        require(unitary < 2e-14, f"unitarity grid E={energy}")
        require(determinant < 2e-14, f"determinant grid E={energy}")
        require(abs(trace - prime) < 5e-9, f"trace grid E={energy}")

    det3_values = [det3_phase(10.0, cutoff) for cutoff in (100, 1000, 10000, 100000, 1000000)]
    require(all(abs(det3_values[i + 1] - det3_values[i]) < 2e-3 for i in range(4)), "det3 successive convergence")
    require(abs(det3_values[-1] + 0.35404818582555153) < 2e-14, "det3 cutoff=1000000")
    print("DET3_VALUES", det3_values)

    gaussian_values = []
    for cutoff in (100, 1000, 10000, 100000, 1000000):
        total = sum(gaussian_prime_sum(cutoff, low, high) for low, high in ((1, 1), (2, 2), (3, 30)))
        gaussian_values.append(total)
    require(abs(gaussian_values[-1] - 0.26358743318376243) < 2e-14, "Gaussian cutoff=1000000")
    require(abs(gaussian_values[-1] - gaussian_values[-2]) < 2e-12, "Gaussian tail 100000..1000000")
    print("GAUSSIAN_VALUES", gaussian_values)

    target = 4 * 3.141592653589793**2
    gaps = []
    for p in (2, 3, 5, 7, 11, 101, 1009):
        gap = 4 * p * p * __import__("math").sin(__import__("math").pi / p) ** 2
        gaps.append(gap)
        require(gap < target, f"scaled gap below 4pi^2 p={p}")
    require(all(gaps[i + 1] > gaps[i] for i in range(len(gaps) - 1)), "scaled gap monotonic sample")
    print("SCALED_GAPS", gaps)
    print("EXTENDED AUXILIARY CHECKPOINT: PASS")


if __name__ == "__main__":
    main()

