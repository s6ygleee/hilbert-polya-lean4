"""Exact outward-rounded Hilbert--Schmidt tail of the potential block."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from flint import arb, ctx


HERE = Path(__file__).resolve().parent


def potential_tail_squared(head_modes: int, tail_start: int):
    """Sum |V_(2i+1,2j+1)|^2 for i<head_modes and j>=tail_start.

    The producer formula gives, for n>m,
      |V_mn|^2 = 1/(n-m)^2 - 1/(n+m+1)^2.
    Both infinite sums are reduced to pi^2 plus finite rational prefixes.
    """
    if tail_start < head_modes:
        raise ValueError("tail_start must be at least head_modes")
    max_h = tail_start
    harmonic2 = [arb(0)]
    for k in range(1, max_h + 1):
        harmonic2.append(harmonic2[-1] + arb(1)/(k*k))
    odd_prefix = [arb(0)]
    # odd_prefix[q+1] = sum_(ell=0)^q 1/(2ell+1)^2
    for ell in range(tail_start + head_modes + 1):
        odd_prefix.append(odd_prefix[-1] + arb(1)/(2*ell+1)**2)

    zeta2 = arb.pi()**2/6
    odd_total = arb.pi()**2/8
    total = arb(0)
    for i in range(head_modes):
        even_tail = (zeta2 - harmonic2[tail_start-i-1])/4
        odd_tail = odd_total - odd_prefix[tail_start+i+1]
        total += even_tail - odd_tail
    return total


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--head", type=int, default=200)
    parser.add_argument("--starts", type=int, nargs="+",
                        default=[200, 240, 280, 300, 320, 340, 500, 1000, 2000])
    parser.add_argument("--precision", type=int, default=1536)
    args = parser.parse_args()
    ctx.prec = args.precision

    computed = {start: potential_tail_squared(args.head, start)
                for start in args.starts}
    values = {str(start): str(value) for start, value in computed.items()}
    monotone = all(
        potential_tail_squared(args.head, args.starts[j]).lower() >
        potential_tail_squared(args.head, args.starts[j+1]).upper()
        for j in range(len(args.starts)-1)
    )
    positive = all(potential_tail_squared(args.head, start).lower() > 0
                   for start in args.starts)
    d05_path = HERE.parent/"d05_tail_component_diagnosis"/"CERTIFICATE.json"
    d05 = json.loads(d05_path.read_text(encoding="utf-8"))
    block_overlap = []
    for block in d05["blocks"]:
        start, stop = block["start"], block["stop"]
        expected = computed[start]-computed[stop]
        archived = arb(block["potential_frobenius_squared"])
        block_overlap.append({
            "start": start,
            "stop": stop,
            "expected_from_infinite_tail_difference": str(expected),
            "archived_D05": str(archived),
            "overlap": (expected-archived).contains(0),
        })
    report = {
        "run": 1051,
        "status": "PASS_EXACT_POTENTIAL_INFINITE_TAIL",
        "head_modes": args.head,
        "tail_starts": args.starts,
        "precision_bits": args.precision,
        "frobenius_squared": values,
        "identity": "|V_mn|^2=(n-m)^-2-(n+m+1)^-2",
        "checks": {
            "all_certified_positive": positive,
            "strictly_decreasing_at_requested_starts": monotone,
            "no_infinite_numerical_sum": True,
            "D05_block_differences_all_overlap": all(
                item["overlap"] for item in block_overlap
            ),
        },
        "D05_crosscheck": block_overlap,
        "scope": {
            "potential_head_to_global_tail_certified": True,
            "arithmetic_tail_included": False,
            "full_complement_positive": False,
            "RH_proved": False,
        },
    }
    if not all(report["checks"].values()):
        raise AssertionError(report["checks"])
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"))
    report["payload_sha256"] = hashlib.sha256(canonical.encode()).hexdigest()
    HERE.mkdir(parents=True, exist_ok=True)
    (HERE/"CERTIFICATE.json").write_text(
        json.dumps(report, indent=2)+"\n", encoding="utf-8"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
