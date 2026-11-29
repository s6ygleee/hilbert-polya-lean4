"""Scan the finite all-vector relative derivative constant versus dimension."""

from __future__ import annotations

import json
import sys
from pathlib import Path

from mpmath import eigsy, matrix, mp, mpf, sqrt


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from analytic_radius_derivative import AnalyticRadiusDerivative


def required_constant(value, derivative, lambda_squared):
    eigenvalues, vectors = eigsy(value)
    rotated = vectors.T * derivative * vectors
    count = value.rows
    relative = matrix(count, count)
    for i in range(count):
        for j in range(count):
            relative[i, j] = rotated[i, j] / sqrt(
                eigenvalues[i] * eigenvalues[j])
    rel_eigenvalues, _ = eigsy(relative)
    return eigenvalues[0], rel_eigenvalues[0], max(
        mpf(0), -rel_eigenvalues[0] / lambda_squared)


def main():
    mp.dps = 65
    lambda_squared = mpf("9.5")
    rows = []
    for count in (2, 4, 6, 8):
        producer = AnalyticRadiusDerivative(lambda_squared, count, dps=65)
        value, derivative = producer.matrices()
        bottom, relative_bottom, required = required_constant(
            value, derivative, lambda_squared)
        rows.append({
            "N": count,
            "q_bottom": str(bottom),
            "relative_operator_bottom": str(relative_bottom),
            "required_C": str(required),
        })
        print(json.dumps(rows[-1]))

    constants = [mpf(row["required_C"]) for row in rows]
    report = {
        "run": 1077,
        "lambda_squared": str(lambda_squared),
        "precision_digits": mp.dps,
        "rows": rows,
        "required_C_strictly_increasing": all(
            constants[i + 1] > constants[i] for i in range(len(constants) - 1)),
        "all_vector_uniform_bound_proved": False,
        "ground_state_dini_route_still_open": True,
        "RH_proved": False,
    }
    (HERE / "RELATIVE_CONSTANT_SCAN.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
