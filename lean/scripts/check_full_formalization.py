#!/usr/bin/env python3
"""Fail unless every theorem-like manuscript claim has a scope-audited Lean proof.

A mapped proof object is not automatically a formalization of the manuscript claim:
the Lean theorem may prove only a finite/conditional kernel. Each map entry must
therefore be explicitly audited with claim_scope_verified true and an empty
unresolved_obligations list before it counts toward full completion. Duplicate
paper labels are aggregated; none may silently overwrite another.
"""
from __future__ import annotations

import argparse
import json
import re
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / "paper_lean_map.json"
INVENTORY = ROOT / "paper_theorem_inventory.json"
RECEIPT = ROOT / "report" / "generated" / "full-formalization.json"
LOG = ROOT / "report" / "generated" / "full-formalization.log"
SCOPE = ROOT / "paper_claim_scope.json"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--report-only",
        action="store_true",
        help="write the receipt and report gaps without returning failure",
    )
    args = parser.parse_args()

    mapping = json.loads(MAP.read_text(encoding="utf-8"))
    inventory = json.loads(INVENTORY.read_text(encoding="utf-8"))
    claim_scope = json.loads(SCOPE.read_text(encoding="utf-8"))
    entries_by_label: dict[str, list[dict[str, object]]] = defaultdict(list)
    for entry in mapping["entries"]:
        label = entry.get("label")
        if label:
            entries_by_label[label].append(entry)

    gaps: list[dict[str, object]] = []
    mapped_with_proof = 0
    fully_formalized = 0
    scope_review_pending = 0

    for item in inventory["items"]:
        label = item.get("label")
        if not label:
            gaps.append({
                "id": item["id"],
                "line": item["line"],
                "reason": "theorem-like item has no stable label",
            })
            continue

        entries = entries_by_label.get(label, [])
        if not entries:
            gaps.append({
                "id": label,
                "line": item["line"],
                "reason": "missing map entry",
            })
            continue

        reasons: list[str] = []
        all_mapped_proved = True
        for index, entry in enumerate(entries, start=1):
            suffix = f" (map entry {index}/{len(entries)})" if len(entries) > 1 else ""
            if entry.get("status") != "proved":
                all_mapped_proved = False
                reasons.append(f"status={entry.get('status')}{suffix}")
            lean = entry.get("lean")
            if not isinstance(lean, list) or not lean:
                all_mapped_proved = False
                reasons.append(f"no Lean declaration{suffix}")
            if entry.get("claim_scope_verified") is not True:
                reasons.append(f"paper-to-Lean claim scope not audited{suffix}")
            obligations = entry.get("unresolved_obligations")
            if not isinstance(obligations, list):
                reasons.append(f"unresolved obligations not explicitly audited{suffix}")
            elif obligations:
                reasons.append(
                    f"unresolved obligations remain{suffix}: " + ", ".join(map(str, obligations))
                )

        if all_mapped_proved:
            mapped_with_proof += 1
        if reasons:
            if any("claim scope not audited" in reason for reason in reasons):
                scope_review_pending += 1
            gaps.append({
                "id": label,
                "line": item["line"],
                "reason": "; ".join(dict.fromkeys(reasons)),
            })
        else:
            fully_formalized += 1

    scope_claims = [
        claim for claim in claim_scope["claims"]
        if claim.get("formalization_required") is True
    ]
    audit_source = (ROOT / "AxiomAudit.lean").read_text(encoding="utf-8")
    audited_declarations = set(re.findall(
        r"^\s*#print\s+axioms\s+([^\s]+)\s*$",
        audit_source,
        flags=re.MULTILINE,
    ))
    scope_claim_gaps: list[dict[str, object]] = []
    for claim in scope_claims:
        reasons = []
        declaration = claim.get("lean_declaration")
        if not isinstance(declaration, str) or declaration.strip().lower() in {"", "none"}:
            reasons.append("no Lean declaration")
        elif declaration.strip() not in audited_declarations:
            reasons.append("declaration absent from AxiomAudit.lean")
        obligation = claim.get("outstanding_obligation")
        if not isinstance(obligation, str) or obligation.strip().lower() not in {"", "none"}:
            reasons.append("outstanding obligation remains")
        if reasons:
            anchor = claim.get("source_anchor")
            scope_claim_gaps.append({
                "id": claim.get("id", "unknown-scope-claim"),
                "line": anchor.get("line") if isinstance(anchor, dict) else None,
                "reason": "; ".join(reasons),
            })
    receipt = {
        "schema_version": 2,
        "inventory_items": len(inventory["items"]),
        "mapped_with_proof_objects": mapped_with_proof,
        "scope_review_pending_items": scope_review_pending,
        "fully_formalized_items": fully_formalized,
        "open_items": len(gaps),
        "complete": not gaps and not scope_claim_gaps,
        "gaps": gaps,
        "curated_scope_claims": len(scope_claims),
        "fully_formalized_scope_claims": len(scope_claims) - len(scope_claim_gaps),
        "scope_claim_gaps": scope_claim_gaps,
    }
    RECEIPT.parent.mkdir(parents=True, exist_ok=True)
    RECEIPT.write_text(
        json.dumps(receipt, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    if gaps or scope_claim_gaps:
        lines = [
            f"full formalization: INCOMPLETE "
            f"({fully_formalized}/{len(inventory['items'])}; "
            f"{mapped_with_proof} mapped proof objects; "
            f"{scope_review_pending} need scope audit)"
        ]
        for gap in gaps[:20]:
            lines.append(f"- {gap['id']}:{gap['line']}: {gap['reason']}")
        if len(gaps) > 20:
            lines.append(f"- ... and {len(gaps) - 20} more; see {RECEIPT}")
        for gap in scope_claim_gaps[:20]:
            lines.append(f"- scope:{gap['id']}:{gap['line']}: {gap['reason']}")
        if len(scope_claim_gaps) > 20:
            lines.append(f"- ... and {len(scope_claim_gaps) - 20} more curated claims; see {RECEIPT}")
        output = "\n".join(lines) + "\n"
        LOG.write_text(output, encoding="utf-8")
        print(output, end="")
        return 0 if args.report_only else 1

    output = (
        f"full formalization: PASS ({fully_formalized}/{len(inventory['items'])} theorem environments; "
        f"{len(scope_claims) - len(scope_claim_gaps)}/{len(scope_claims)} curated claims)\n"
    )
    LOG.write_text(output, encoding="utf-8")
    print(output, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
