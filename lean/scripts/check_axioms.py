#!/usr/bin/env python3
from __future__ import annotations

import json
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[1]
REPORT = ROOT / "report" / "generated"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def main() -> int:
    REPORT.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(
        ["lake", "env", "lean", "AxiomAudit.lean"],
        cwd=ROOT,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
    )
    output = (proc.stdout or "") + (proc.stderr or "")
    (REPORT / "axioms.txt").write_text(output, encoding="utf-8")
    if proc.returncode:
        print(output)
        return proc.returncode

    source = (ROOT / "AxiomAudit.lean").read_text(encoding="utf-8")
    expected_names = re.findall(
        r"^\s*#print\s+axioms\s+([^\s]+)\s*$", source, flags=re.MULTILINE
    )

    # Keep the declaration-to-axiom relation, not just the union of axioms.
    # Lean may line-wrap the axiom list, so the parser intentionally spans lines.
    declarations: dict[str, list[str]] = {}
    for name, block in re.findall(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", output, flags=re.DOTALL
    ):
        declarations[name] = [a.strip() for a in block.split(",") if a.strip()]
    for name in re.findall(
        r"'([^']+)'\s+does not depend on any axioms", output
    ):
        declarations[name] = []

    found = {axiom for axioms in declarations.values() for axiom in axioms}
    bad = sorted(found - ALLOWED)
    expected_set = set(expected_names)
    mapping = json.loads((ROOT / "paper_lean_map.json").read_text(encoding="utf-8"))
    mapped_names = sorted({
        name
        for entry in mapping["entries"]
        for name in entry.get("lean", [])
        if isinstance(name, str)
    })
    mapped_missing_from_audit = sorted(set(mapped_names) - expected_set)
    reported_set = set(declarations)
    missing_declarations = sorted(expected_set - reported_set)
    unexpected_declarations = sorted(reported_set - expected_set)
    per_declaration = [
        {
            "name": name,
            "axioms": declarations[name],
            "unlisted_axioms": sorted(set(declarations[name]) - ALLOWED),
        }
        for name in expected_names
        if name in declarations
    ]
    summary = {
        "allowed": sorted(ALLOWED),
        "observed_axioms": sorted(found),
        "forbidden_or_unlisted": bad,
        "expected_declarations": len(expected_names),
        "mapped_declarations": len(mapped_names),
        "mapped_declarations_missing_from_audit": mapped_missing_from_audit,
        "reported_declarations": len(declarations),
        "missing_declarations": missing_declarations,
        "unexpected_declarations": unexpected_declarations,
        "per_declaration": per_declaration,
        "lean_exit_code": proc.returncode,
    }
    (REPORT / "axioms.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    if mapped_missing_from_audit:
        print("axiom audit: FAIL: mapped declarations missing from AxiomAudit.lean: "
              + ", ".join(mapped_missing_from_audit))
        return 1
    if missing_declarations or unexpected_declarations:
        print(
            "axiom audit: FAIL: declaration report mismatch; "
            f"missing={missing_declarations}, unexpected={unexpected_declarations}"
        )
        return 1
    if bad:
        print("axiom audit: FAIL: unlisted axioms: " + ", ".join(bad))
        return 1
    print(
        f"axiom audit: PASS ({len(declarations)} declarations); observed: "
        + (", ".join(sorted(found)) or "none")
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
