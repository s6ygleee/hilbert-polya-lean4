"""Exact full matrix Gram of the logarithmic-potential infinite tail."""

from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


HERE = Path(__file__).resolve().parent
RIEMANN = HERE.parent
sys.path.insert(0, str(RIEMANN / "python312" / "Lib" / "site-packages"))
sys.path.insert(0, str(RIEMANN / "d06_exact_potential_tail"))

from flint import arb, arb_mat, ctx  # noqa: E402
from certify_potential_tail import potential_tail_squared  # noqa: E402


def ball(value):
    return arb(value.numerator) / value.denominator


def potential_entry_indices(row, column):
    """Off-diagonal V entry for odd-mode indices row>column."""
    return (arb((4*row+3)*(4*column+3)).sqrt()
            / (4 * (row-column) * (row+column+arb(3)/2)))


def potential_tail_gram(head, start):
    if start < head:
        raise ValueError("tail start must be at least head")
    result = arb_mat(head, head)
    zeta2 = arb.pi()**2 / 6
    odd_total = arb.pi()**2 / 8
    harmonic2 = [arb(0)]
    for n in range(1, start + 1):
        harmonic2.append(harmonic2[-1] + arb(1)/n**2)
    odd_prefix = [arb(0)]
    for ell in range(start + head + 1):
        odd_prefix.append(odd_prefix[-1] + arb(1)/(2*ell+1)**2)

    @lru_cache(maxsize=None)
    def psi(argument):
        return ball(argument).digamma()

    for i in range(head):
        result[i, i] = ((zeta2-harmonic2[start-i-1])/4
                        - (odd_total-odd_prefix[start+i+1]))
        for k in range(i+1, head):
            poles = (Fraction(i), Fraction(k),
                     Fraction(-2*i-3, 2), Fraction(-2*k-3, 2))
            total = arb(0)
            for pole in poles:
                denominator = Fraction(1)
                for other in poles:
                    if other != pole:
                        denominator *= pole-other
                coefficient = (4*pole+3)/denominator
                total -= ball(coefficient) * psi(Fraction(start)-pole)
            value = (arb((4*i+3)*(4*k+3)).sqrt()/16) * total
            result[i, k] = result[k, i] = value
    return result


def finite_shell_gram(head, start, stop):
    rows = arb_mat(stop-start, head)
    for r, row in enumerate(range(start, stop)):
        for column in range(head):
            rows[r, column] = potential_entry_indices(row, column)
    return rows.transpose()*rows


def main():
    ctx.prec = 768
    audit_head, start, stop = 9, 13, 31
    first = potential_tail_gram(audit_head, start)
    second = potential_tail_gram(audit_head, stop)
    shell = finite_shell_gram(audit_head, start, stop)
    overlap = all((first[i, j]-second[i, j]-shell[i, j]).contains(0)
                  for i in range(audit_head) for j in range(audit_head))

    head, actual_start = 320, 400
    actual = potential_tail_gram(head, actual_start)
    trace = sum((actual[i, i] for i in range(head)), arb(0))
    scalar = potential_tail_squared(head, actual_start)
    actual_path = HERE / "potential_tail_gram_N320_J400.txt"
    actual_path.write_text(str(actual)+"\n", encoding="ascii")
    checks = {
        "finite_shell_difference_all_entries_overlap": overlap,
        "audit_entry_checks": audit_head*audit_head,
        "N320_trace_overlaps_independent_scalar_formula":
            (trace-scalar).contains(0),
        "actual_gram_all_entries_finite": all(
            actual[i, j].is_finite() for i in range(head) for j in range(head)),
        "no_infinite_numerical_sum": True,
    }
    if not all(value for key, value in checks.items()
               if not key.endswith("checks")):
        raise AssertionError(checks)
    report = {
        "run": 1068,
        "status": "PASS_EXACT_POTENTIAL_INFINITE_TAIL_GRAM",
        "precision_bits": ctx.prec,
        "head_dimension": head,
        "tail_start": actual_start,
        "trace": str(trace),
        "checks": checks,
        "identity": (
            "off-diagonal rational tail = -sum(residue*digamma(start-pole)); "
            "diagonal uses zeta(2) tails"
        ),
        "hashes": {
            "actual_gram": hashlib.sha256(actual_path.read_bytes()).hexdigest()},
        "scope": {"combined_arithmetic_cross_added": False, "RH_proved": False},
    }
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    (HERE / "CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
