#!/usr/bin/env python3
from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]


def main() -> int:
    mapping = json.loads((ROOT / "paper_lean_map.json").read_text(encoding="utf-8"))
    comparator = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    allowed = set(mapping["statuses"])
    errors: list[str] = []
    seen: set[str] = set()
    for entry in mapping["entries"]:
        label = entry["label"]
        if entry["status"] not in allowed:
            errors.append(f"{label}: unknown status {entry['status']}")
        if label in seen and label not in {"sec:model"}:
            errors.append(f"{label}: duplicate label")
        seen.add(label)
        if entry["status"] != "not-formalized" and not entry["lean"]:
            errors.append(f"{label}: formal status without Lean declarations")
        if not entry["missing"]:
            errors.append(f"{label}: missing-scope field is empty")
    challenge_names = set(comparator["theorem_names"])
    solution = (ROOT / "Solution.lean").read_text(encoding="utf-8")
    for name in sorted(challenge_names):
        short = name.rsplit(".", 1)[-1]
        if f"theorem {short}" not in solution:
            errors.append(f"comparator theorem missing from Solution.lean: {name}")
    if errors:
        print("\n".join(errors))
        return 1
    print(f"paper mapping: PASS ({len(mapping['entries'])} entries)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
