"""Diagnose the source of the slow Legendre residual tail."""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
SOURCE = RIEMANN / "d04_rectangular_tail_coupling" / "rows280_340_p1536"
SOURCE_DIR = RIEMANN / "lib_source"
SCRIPTS = (
    RIEMANN / "lib_scripts"
)
D03 = RIEMANN / "d03_centered_head_producer"
for path in (SOURCE_DIR, SCRIPTS, D03):
    sys.path.insert(0, str(path))

from flint import arb, arb_mat, ctx  # noqa: E402
import exact_action_gram as dense  # noqa: E402
from produce_centered_head import BRANCHES, potential_entry  # noqa: E402


def load_rectangular(path):
    rows = []
    for line in path.read_text(encoding="ascii").splitlines():
        tokens = re.findall(r"\[([^\[\]]+)\]", line)
        if tokens:
            rows.append([arb(token) for token in tokens])
    if not rows or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("invalid rectangular matrix")
    return arb_mat(rows)


def frobenius_squared(matrix, r0, r1):
    return sum((matrix[i, j]**2 for i in range(r0, r1)
                for j in range(matrix.ncols())), arb(0))


def main():
    report = json.loads((SOURCE/"report.json").read_text(encoding="utf-8"))
    ctx.prec = report["precision_bits"]
    total = load_rectangular(SOURCE/"coupling.txt")
    row_start, row_end, head = report["row_start"], report["row_end"], report["head_dimension"]
    support = arb(9).log()/2
    potential = arb_mat(row_end-row_start, head)
    for i, row in enumerate(range(row_start, row_end)):
        m = 2*row+1
        for j in range(head):
            potential[i, j] = potential_entry(m, 2*j+1)

    dummy = arb_mat(row_end, 1)
    pole_vector, _ = dense.polar_data(dummy, support)
    pole = arb_mat(row_end-row_start, head)
    for i, row in enumerate(range(row_start, row_end)):
        for j in range(head):
            pole[i, j] = -2*support*pole_vector[row, 0]*pole_vector[j, 0]

    # Gamma polynomial is exactly absent in these rows, so
    # total = potential + arithmetic_signed + pole.
    arithmetic_signed = total-potential-pole
    blocks = []
    prior = None
    monotone = True
    for start in range(row_start, row_end, 20):
        stop = min(start+20, row_end)
        a, b = start-row_start, stop-row_start
        values = {
            "start": start,
            "stop": stop,
            "total_frobenius_squared": str(frobenius_squared(total, a, b)),
            "arithmetic_frobenius_squared": str(frobenius_squared(arithmetic_signed, a, b)),
            "potential_frobenius_squared": str(frobenius_squared(potential, a, b)),
            "pole_frobenius_squared": str(frobenius_squared(pole, a, b)),
        }
        current = frobenius_squared(total, a, b)
        if prior is not None:
            monotone = monotone and current < prior
        prior = current
        blocks.append(values)

    checks = {
        "gamma_polynomial_exactly_zero_on_rows": row_start >= report["gamma_polynomial_zero_for_row_indices_at_least"],
        "all_entries_finite": all(total[i, j].is_finite()
            for i in range(total.nrows()) for j in range(total.ncols())),
        "block_total_strictly_decreasing": monotone,
        "arithmetic_dominates_potential_each_block": all(
            arb(block["arithmetic_frobenius_squared"]).lower()
            > arb(block["potential_frobenius_squared"]).upper()
            for block in blocks),
        "pole_negligible_each_block": all(
            arb(block["pole_frobenius_squared"]).upper()
            < arb("1e-100") for block in blocks),
    }
    if not all(checks.values()):
        raise AssertionError(checks)
    result = {
        "run": 1048,
        "status": "PASS_SLOW_TAIL_IDENTIFIED_AS_ARITHMETIC_BRANCH_BOUNDARY",
        "checks": checks,
        "blocks": blocks,
        "diagnosis": (
            "After the centered Gamma polynomial vanishes, the slow global-"
            "Legendre tail is dominated by restricted arithmetic translations, "
            "not by the potential or pole."
        ),
        "pruned": (
            "A cheap proof by cutting the global Legendre basis at 240 and "
            "paying one scalar Frobenius residual."
        ),
        "next_representation": (
            "Enrich the head with branch-local affine polynomial images, or use "
            "a block/cell projector that represents the branch boundaries exactly."
        ),
        "infinite_tail_bound_proved": False,
        "effective_infinite_head_positive": False,
        "RH_proved": False,
        "source_sha256": hashlib.sha256((SOURCE/"coupling.txt").read_bytes()).hexdigest(),
    }
    payload = json.dumps(result, sort_keys=True, separators=(",", ":"))
    result["payload_sha256"] = hashlib.sha256(payload.encode()).hexdigest()
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
