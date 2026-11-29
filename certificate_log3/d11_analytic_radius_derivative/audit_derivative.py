"""Independent checks for the analytic normalized-radius derivative."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

from mpmath import eigsy, exp, log, matrix, mp, mpf, sqrt

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from analytic_radius_derivative import AnalyticRadiusDerivative, qw


def maximum_difference(left, right):
    return max(abs(left[i, j] - right[i, j])
               for i in range(left.rows) for j in range(left.cols))


def qmatrix_at_radius(radius, count, dps):
    return qw.Assembler(exp(2 * radius), count, dps=dps).qmatrix("odd")


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    mp.dps = 85
    lambda_squared = mpf("9.5")
    count = 8
    producer = AnalyticRadiusDerivative(lambda_squared, count, dps=85)
    value, derivative = producer.matrices()
    reference = qw.Assembler(lambda_squared, count, dps=85).qmatrix("odd")

    radius = log(lambda_squared) / 2
    epsilon = mpf("1e-24")
    plus = qmatrix_at_radius(radius + epsilon, count, 85)
    minus = qmatrix_at_radius(radius - epsilon, count, 85)
    finite_difference = (plus - minus) / (2 * epsilon)

    value_error = maximum_difference(value, reference)
    derivative_error = maximum_difference(derivative, finite_difference)
    scale = max(abs(derivative[i, j])
                for i in range(count) for j in range(count))
    relative_derivative_error = derivative_error / max(scale, mpf(1))

    eigenvalues, vectors = eigsy(value)
    ground = vectors[:, 0]
    ground_derivative = (ground.T * derivative * ground)[0]
    ratio = -ground_derivative / (eigenvalues[0] * lambda_squared)

    rotated = vectors.T * derivative * vectors
    relative = matrix(count, count)
    for i in range(count):
        for j in range(count):
            relative[i, j] = rotated[i, j] / sqrt(
                eigenvalues[i] * eigenvalues[j])
    relative_eigenvalues, _ = eigsy(relative)
    relative_bottom = relative_eigenvalues[0]
    required_C = max(mpf(0), -relative_bottom / lambda_squared)

    checks = {
        "value_matches_independent_qw": value_error < mpf("1e-70"),
        "analytic_derivative_matches_small_central_difference": (
            derivative_error < mpf("1e-43")
            and relative_derivative_error < mpf("1e-44")),
        "finite_ground_positive": eigenvalues[0] > 0,
        "finite_relative_ratio_positive": ratio > 0,
        "finite_all_vector_relative_constant_finite": mp.isfinite(required_C),
        "all_radius_form_inequality_proved": False,
        "cofinal_positivity_proved": False,
        "RH_proved": False,
    }
    required = (
        "value_matches_independent_qw",
        "analytic_derivative_matches_small_central_difference",
        "finite_ground_positive",
        "finite_relative_ratio_positive",
        "finite_all_vector_relative_constant_finite",
    )
    if not all(checks[key] for key in required):
        raise AssertionError({
            "checks": checks,
            "value_error": str(value_error),
            "derivative_error": str(derivative_error),
            "relative_derivative_error": str(relative_derivative_error),
        })

    source = HERE / "analytic_radius_derivative.py"
    report = {
        "run": 1077,
        "status": "PASS_ANALYTIC_NORMALIZED_RADIUS_DERIVATIVE_PRODUCER",
        "lambda_squared": str(lambda_squared),
        "dimension": count,
        "precision_digits": mp.dps,
        "central_difference_epsilon": str(epsilon),
        "value_matrix_max_error": str(value_error),
        "derivative_matrix_max_error": str(derivative_error),
        "relative_derivative_matrix_error": str(relative_derivative_error),
        "finite_ground_eigenvalue": str(eigenvalues[0]),
        "finite_ground_relative_ratio": str(ratio),
        "relative_derivative_operator_bottom": str(relative_bottom),
        "finite_all_vector_required_C": str(required_C),
        "proved_delta": [
            "normalized autocorrelation is radius independent",
            "archimedean derivative is taken before quadrature",
            "polar and arithmetic derivatives are analytic",
            "no subtraction of neighboring full matrices is needed by the producer",
        ],
        "remaining_obligation": (
            "prove dQ/da + C exp(2a) Q >= 0 uniformly on the infinite form domain, "
            "including one-sided branch-threshold limits"),
        "checks": checks,
        "source_sha256": sha(source),
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE / "CERTIFICATE.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
