#!/usr/bin/env python3
"""Validate the curated manuscript claim-scope registry; not a proof checker."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "paper_claim_scope.json"
ALLOWED = {
    "proved theorem", "conditional claim", "certificate",
    "numerical observation", "heuristic", "conjecture",
    "scope note", "exposition", "no-go",
}
FORMAL = {"proved theorem", "conditional claim", "no-go"}
NONFORMAL = {
    "numerical observation", "heuristic", "conjecture",
    "scope note", "exposition",
}
REQUIRED = {
    "id", "remark_id", "source_anchor", "classification",
    "formalization_required", "current_status", "lean_declaration",
    "evidence_artifact", "outstanding_obligation",
}


class ScopeError(Exception):
    pass


def require_text(value: Any, where: str) -> None:
    if not isinstance(value, str) or not value.strip():
        raise ScopeError(f"{where} must be an explicit non-empty string (use 'none' if absent)")


def visible_tex(text: str) -> str:
    """Blank TeX comments without changing offsets or line numbers."""
    chars = list(text)
    i = 0
    while i < len(chars):
        if chars[i] != "%":
            i += 1
            continue
        backslashes = 0
        j = i - 1
        while j >= 0 and chars[j] == "\\":
            backslashes += 1
            j -= 1
        if backslashes % 2:
            i += 1
            continue
        while i < len(chars) and chars[i] != "\n":
            chars[i] = " "
            i += 1
    return "".join(chars)


def parse_remarks(text: str) -> list[dict[str, Any]]:
    visible = visible_tex(text)
    token = re.compile(
        r"\\begin\s*\{\s*remark\s*\}(?:\[(?P<title>[^\]]*)\])?"
        r"|\\end\s*\{\s*remark\s*\}"
    )
    result: list[dict[str, Any]] = []
    opened = None
    for match in token.finditer(visible):
        if match.group(0).lstrip().startswith(r"\begin"):
            if opened is not None:
                raise ScopeError(f"nested/unclosed remark at line {text.count(chr(10), 0, match.start()) + 1}")
            opened = match
            continue
        if opened is None:
            raise ScopeError(f"remark end without begin at line {text.count(chr(10), 0, match.start()) + 1}")
        block = visible[opened.start():match.end()]
        label_match = re.search(r"\\label\s*\{\s*([^}]+)\s*\}", block)
        result.append({
            "line": text.count("\n", 0, opened.start()) + 1,
            "title": opened.group("title"),
            "label": label_match.group(1).strip() if label_match else None,
            "start": opened.start(),
            "end": match.end(),
        })
        opened = None
    if opened is not None:
        raise ScopeError(f"unclosed remark at line {text.count(chr(10), 0, opened.start()) + 1}")
    return result


def line_offset(starts: list[int], line: int) -> int:
    return starts[line - 1]


def validate(data: Any, text: str, digest: str) -> tuple[int, int, int]:
    if not isinstance(data, dict) or data.get("schema_version") != 1:
        raise ScopeError("malformed registry root or unsupported schema_version")
    scope = data.get("scope")
    require_text(scope, "scope")
    if "not exhaustive sentence-level NLP coverage" not in scope:
        raise ScopeError("scope must disclaim exhaustive sentence-level NLP coverage")
    source = data.get("source")
    if not isinstance(source, dict) or source.get("path_from_lean_root") != "../main.tex":
        raise ScopeError("source must identify ../main.tex")
    expected = source.get("sha256")
    if not isinstance(expected, str) or not re.fullmatch(r"[0-9a-f]{64}", expected):
        raise ScopeError("source.sha256 must be a lowercase SHA-256")
    if expected != digest:
        raise ScopeError(f"stale main.tex hash: registry={expected}, current={digest}")

    parsed = parse_remarks(text)
    actual = {row["line"]: row for row in parsed}
    if len(actual) != len(parsed):
        raise ScopeError("duplicate remark starts in main.tex")
    remark_rows = data.get("remark_environments")
    claims = data.get("claims")
    if not isinstance(remark_rows, list) or not isinstance(claims, list):
        raise ScopeError("remark_environments and claims must be arrays")

    registered: dict[int, dict[str, Any]] = {}
    ids: set[str] = set()
    for i, row in enumerate(remark_rows):
        where = f"remark_environments[{i}]"
        if not isinstance(row, dict):
            raise ScopeError(f"{where} must be an object")
        rid = row.get("id")
        require_text(rid, f"{where}.id")
        if rid in ids:
            raise ScopeError(f"duplicate remark id {rid}")
        ids.add(rid)
        anchor = row.get("source_anchor")
        if not isinstance(anchor, dict) or type(anchor.get("line")) is not int:
            raise ScopeError(f"{where}.source_anchor.line must be an integer")
        line = anchor["line"]
        found = actual.get(line)
        if found is None:
            raise ScopeError(f"{where} points to no remark begin at line {line}")
        if "label" not in anchor or "title" not in anchor:
            raise ScopeError(f"{where} must record both label and title, including null when absent")
        if anchor["label"] != found["label"] or anchor["title"] != found["title"]:
            raise ScopeError(f"{where} label/title mismatch at line {line}")
        cids = row.get("claim_ids")
        if not isinstance(cids, list) or not cids or any(not isinstance(x, str) for x in cids):
            raise ScopeError(f"{where}.claim_ids must be a non-empty string array")
        if line in registered:
            raise ScopeError(f"duplicate registry entry for remark at line {line}")
        registered[line] = row

    missing = sorted(set(actual) - set(registered))
    extra = sorted(set(registered) - set(actual))
    if missing:
        raise ScopeError(f"missing remark registry entry at line(s) {missing}")
    if extra:
        raise ScopeError(f"registry has stale remark line(s) {extra}")
    if len(registered) != len(parsed):
        raise ScopeError(f"remark coverage mismatch: {len(registered)}/{len(parsed)}")

    starts = [0]
    for match in re.finditer("\n", text):
        starts.append(match.end())
    claim_map: dict[str, dict[str, Any]] = {}
    formal_count = 0
    for i, claim in enumerate(claims):
        where = f"claims[{i}]"
        if not isinstance(claim, dict):
            raise ScopeError(f"{where} must be an object")
        absent = sorted(REQUIRED - set(claim))
        if absent:
            raise ScopeError(f"{where} missing fields {absent}")
        cid = claim["id"]
        require_text(cid, f"{where}.id")
        if cid in claim_map:
            raise ScopeError(f"duplicate claim id {cid}")
        claim_map[cid] = claim
        kind = claim["classification"]
        if kind not in ALLOWED:
            raise ScopeError(f"{where} has missing/unclassified type {kind!r}")
        required = claim["formalization_required"]
        if type(required) is not bool:
            raise ScopeError(f"{where}.formalization_required must be boolean")
        if kind in FORMAL and not required:
            raise ScopeError(f"{where}: mathematical claim must require formalization")
        if kind in NONFORMAL and required:
            raise ScopeError(f"{where}: {kind} must not count as proved mathematics")
        if kind == "certificate" and not required:
            raise ScopeError(f"{where}: certificate claim must remain in the formalization inventory")
        for field in ("current_status", "lean_declaration", "evidence_artifact", "outstanding_obligation"):
            require_text(claim[field], f"{where}.{field}")
        anchor = claim["source_anchor"]
        if not isinstance(anchor, dict) or type(anchor.get("line")) is not int:
            raise ScopeError(f"{where}.source_anchor.line must be an integer")
        line = anchor["line"]
        if not 1 <= line <= len(starts):
            raise ScopeError(f"{where} line {line} is outside main.tex")
        offset = line_offset(starts, line)
        rid = claim["remark_id"]
        if rid is not None:
            if rid not in ids:
                raise ScopeError(f"{where} references unknown remark {rid}")
            parent = next(x for x in remark_rows if x["id"] == rid)
            block = actual[parent["source_anchor"]["line"]]
            if not block["start"] <= offset < block["end"]:
                raise ScopeError(f"{where} line {line} is outside {rid}")
        elif any(block["start"] <= offset < block["end"] for block in parsed):
            raise ScopeError(f"{where} is inside a remark but has no remark_id")
        formal_count += int(required)

    for row in remark_rows:
        rid = row["id"]
        cids = row["claim_ids"]
        if len(set(cids)) != len(cids):
            raise ScopeError(f"{rid}.claim_ids contains duplicates")
        for cid in cids:
            if cid not in claim_map:
                raise ScopeError(f"{rid} references missing claim {cid}")
            if claim_map[cid]["remark_id"] != rid:
                raise ScopeError(f"{rid} and claim {cid} disagree on remark_id")
    for cid, claim in claim_map.items():
        rid = claim["remark_id"]
        if rid is not None:
            row = next(x for x in remark_rows if x["id"] == rid)
            if cid not in row["claim_ids"]:
                raise ScopeError(f"claim {cid} is not listed by {rid}")

    return len(parsed), len(claims), formal_count


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--require-formalization",
        action="store_true",
        help="fail if any formalization-required curated claim lacks an audited Lean declaration or has an open obligation",
    )
    args = parser.parse_args()
    try:
        data = json.loads(REGISTRY.read_text(encoding="utf-8"))
        source = data.get("source")
        if not isinstance(source, dict):
            raise ScopeError("malformed or missing source object")
        rel = source.get("path_from_lean_root")
        if rel != "../main.tex":
            raise ScopeError("source path must be ../main.tex")
        tex_path = (ROOT / rel).resolve()
        raw = tex_path.read_bytes()
        text = raw.decode("utf-8")
        digest = hashlib.sha256(raw).hexdigest()
        remarks, claims, formal = validate(data, text, digest)
        if args.require_formalization:
            audit_source = (ROOT / "AxiomAudit.lean").read_text(encoding="utf-8")
            audited = set(re.findall(
                r"^\s*#print\s+axioms\s+([^\s]+)\s*$",
                audit_source,
                flags=re.MULTILINE,
            ))
            open_claims = []
            for claim in data["claims"]:
                if claim["formalization_required"] is not True:
                    continue
                reasons = []
                declaration = claim["lean_declaration"].strip()
                if declaration.lower() in {"", "none"}:
                    reasons.append("no Lean declaration")
                elif declaration not in audited:
                    reasons.append("declaration absent from AxiomAudit.lean")
                obligation = claim["outstanding_obligation"].strip()
                if obligation.lower() not in {"", "none"}:
                    reasons.append("outstanding obligation remains")
                if reasons:
                    open_claims.append((claim["id"], "; ".join(reasons)))
            if open_claims:
                print(
                    f"CLAIM-SCOPE COMPLETION: INCOMPLETE "
                    f"({formal - len(open_claims)}/{formal}; {len(open_claims)} open)"
                )
                for claim_id, reason in open_claims[:20]:
                    print(f"- {claim_id}: {reason}")
                if len(open_claims) > 20:
                    print(f"- ... and {len(open_claims) - 20} more")
                return 1
            print(f"CLAIM-SCOPE COMPLETION: PASS ({formal}/{formal})")
        print("CLAIM-SCOPE AUDIT: PASS")
        print(f"main.tex SHA-256: {digest}")
        print(f"remark environments registered: {remarks}/{remarks}")
        print(f"curated claim entries: {claims}")
        print(f"formalization-required entries: {formal}")
        print("Heuristics, numerical observations, conjectures, scope notes, and exposition are not counted as proved mathematics.")
        print("PASS validates registry/hash/coverage only; it does not assert that open mathematical obligations are proved.")
        return 0
    except (OSError, UnicodeError, json.JSONDecodeError, TypeError, KeyError, ScopeError) as exc:
        print(f"CLAIM-SCOPE AUDIT: FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
