#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
PAPER = ROOT.parent / "main.tex"
INVENTORY = ROOT / "paper_theorem_inventory.json"
REPORT = ROOT / "report" / "generated"
KINDS = "theorem|lemma|proposition|corollary|definition"
ITEM = re.compile(
    rf"\\begin\{{({KINDS})\}}(?:\[([^\]]*)\])?\s*"
    r"(?:\\label\{([^}]*)\})?"
)
SECTION = re.compile(r"\\(?:part|section|subsection|subsubsection)\{([^}]*)\}")


def extract(text: str) -> list[dict[str, object]]:
    items: list[dict[str, object]] = []
    sections = list(SECTION.finditer(text))
    section_index = 0
    section = ""
    for match in ITEM.finditer(text):
        while section_index < len(sections) and sections[section_index].start() < match.start():
            section = sections[section_index].group(1)
            section_index += 1
        kind, title, label = match.groups()
        line_no = text.count("\n", 0, match.start()) + 1
        item_id = label or f"main.tex:{line_no}:{kind}"
        items.append(
            {
                "id": item_id,
                "line": line_no,
                "kind": kind,
                "title": title or "",
                "label": label or "",
                "section": section,
            }
        )
    return items


def main() -> int:
    text = PAPER.read_text(encoding="utf-8")
    expected = json.loads(INVENTORY.read_text(encoding="utf-8"))
    actual = extract(text)
    errors: list[str] = []
    digest = hashlib.sha256(PAPER.read_bytes()).hexdigest()
    if "--update" in sys.argv[1:]:
        refreshed = {
            "schema_version": 1,
            "source": "../main.tex",
            "source_sha256": digest,
            "items": actual,
        }
        INVENTORY.write_text(
            json.dumps(refreshed, indent=2) + "\n", encoding="utf-8"
        )
        print(f"paper inventory: UPDATED ({len(actual)} items)")
        return 0

    if expected["source_sha256"] != digest:
        errors.append("main.tex SHA-256 differs from the checked inventory")
    if expected["items"] != actual:
        errors.append("the theorem inventory differs from main.tex")

    mapping = json.loads((ROOT / "paper_lean_map.json").read_text(encoding="utf-8"))
    mapped = {entry["label"] for entry in mapping["entries"]}
    labels = {item["label"] for item in actual if item["label"]}
    allowed_supplemental = {"sec:model"}
    stale = sorted(mapped - labels - allowed_supplemental)
    if stale:
        errors.append("mapping labels absent from main.tex: " + ", ".join(stale))

    mapped_paper = sorted(labels & mapped)
    unmapped = sorted(labels - mapped)
    if unmapped:
        errors.append("unmapped manuscript labels: " + ", ".join(unmapped))
    report = {
        "total_items": len(actual),
        "labeled_items": len(labels),
        "mapped_labeled_items": len(mapped_paper),
        "unmapped_labeled_items": unmapped,
        "source_sha256": digest,
    }
    REPORT.mkdir(parents=True, exist_ok=True)
    (REPORT / "paper-inventory.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    if errors:
        print("\n".join(errors))
        return 1
    print(
        "paper inventory: PASS "
        f"({len(actual)} items; {len(mapped_paper)}/{len(labels)} labeled items mapped)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
