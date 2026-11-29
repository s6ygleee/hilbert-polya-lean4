"""Compare sampled first-order well shifts with mean resonance spacing.

This is a diagnostic, not a convergence certificate.
"""

import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
rows = json.loads((HERE / "vacuum_well_shift.json").read_text(encoding="utf-8"))["rows"]
tail = [row for row in rows if row["gamma"] >= 75.0]


def linear_fit(xs, ys):
    xbar = sum(xs) / len(xs)
    ybar = sum(ys) / len(ys)
    denom = sum((x - xbar) ** 2 for x in xs)
    slope = sum((x - xbar) * (y - ybar) for x, y in zip(xs, ys)) / denom
    return slope, ybar - slope * xbar


slope, intercept = linear_fit(
    [math.log(row["gamma"]) for row in tail],
    [math.log(row["|Delta s0|/v"]) for row in tail],
)

diagnostics = []
for row in rows:
    gamma = row["gamma"]
    displacement = row["|Delta s0|/v"]
    mean_r_spacing = math.pi / math.log(gamma / (2.0 * math.pi))
    diagnostics.append({
        "k": row["k"], "gamma": gamma,
        "first_order_displacement_per_unit_v": displacement,
        "mean_r_spacing": mean_r_spacing,
        "ratio_per_unit_v": displacement / mean_r_spacing,
        "ratio_for_v_0.1": 0.1 * displacement / mean_r_spacing,
    })

high = [row for row in diagnostics if row["gamma"] >= 100.0]
out = {
    "status": "diagnostic_only_not_a_convergence_certificate",
    "tail_fit_gamma_ge_75": {"power_slope": slope, "log_intercept": intercept, "sample_count": len(tail)},
    "gamma_ge_100": {
        "max_ratio_per_unit_v": max(row["ratio_per_unit_v"] for row in high),
        "max_ratio_for_v_0.1": max(row["ratio_for_v_0.1"] for row in high),
        "sample_count": len(high),
    },
    "rows": diagnostics,
}
(HERE / "vacuum_well_diagnostic.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
print(json.dumps({key: out[key] for key in ("tail_fit_gamma_ge_75", "gamma_ge_100")}, indent=2))
