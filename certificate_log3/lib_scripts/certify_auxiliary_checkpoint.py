"""PASS/FAIL certification for the finite auxiliary computations."""

import csv
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from verify_auxiliary_without_external_packages import (
    det3_phase,
    feshbach_diagnostics,
    gaussian_prime_sum,
    global_checks,
)


ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise AssertionError(message)
    print(f"PASS {message}")


def main():
    for energy in (0.7, 3.2, 10.0, 20.0):
        unitary, determinant, trace, prime = global_checks(energy)
        require(unitary < 1e-12, f"unitarity E={energy}")
        require(determinant < 1e-12, f"determinant E={energy}")
        require(abs(trace - prime) < 5e-10, f"trace E={energy}")

    expected_det3 = {
        100: -0.352034163737104,
        1000: -0.3539168376057135,
        10000: -0.35403073193208234,
        100000: -0.35404423136659535,
    }
    for cutoff, expected in expected_det3.items():
        require(abs(det3_phase(10.0, cutoff) - expected) < 2e-14, f"det3 cutoff={cutoff}")

    expected_gaussian = {
        100: 0.2636021639704843,
        1000: 0.2635874332349226,
        10000: 0.26358743318376243,
    }
    for cutoff, expected in expected_gaussian.items():
        value = sum(gaussian_prime_sum(cutoff, low, high) for low, high in ((1, 1), (2, 2), (3, 30)))
        require(abs(value - expected) < 2e-14, f"Gaussian cutoff={cutoff}")

    checkpoint = ROOT / "data" / "feshbach_checkpoint.csv"
    expected_residuals = {"2": 5.2e-8, "3": 1.1e-9, "4": 2.5e-10}
    for label, signed, absolute in feshbach_diagnostics(checkpoint):
        require(absolute < expected_residuals[label], f"Feshbach overlap relation lambda_sq={label}")

    with checkpoint.open(newline="", encoding="ascii") as handle:
        rows = list(csv.DictReader(handle))
    require(len(rows) == 3, "Feshbach checkpoint row count")
    require(all(float(row["refined_K"]) > 0 for row in rows), "Feshbach K positivity")
    require(all(float(rows[i]["refined_K"]) > float(rows[i + 1]["refined_K"]) for i in range(2)), "Feshbach K decreases")
    print("AUXILIARY CHECKPOINT: PASS")


if __name__ == "__main__":
    main()
