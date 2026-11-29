#!/usr/bin/env python3
from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
REPRO = ROOT.parent / "reproduction"
MANIFEST = REPRO / "manifest.json"
REPORT = ROOT / "report" / "generated" / "reproduction-audit.json"


def digest(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    data = json.loads(MANIFEST.read_text(encoding="utf-8"))
    allowed = set(data["policy"])
    listed: dict[str, str] = {}
    declared_outputs: set[str] = set()
    errors: list[str] = []

    for group in data["groups"]:
        cls = group["class"]
        if cls not in allowed:
            errors.append(f"unknown class: {cls}")
        if not group.get("paper_scope"):
            errors.append(f"empty paper_scope for class {cls}")
        for name in group["scripts"]:
            if name in listed:
                errors.append(f"script listed twice: {name}")
            listed[name] = cls
        declared_outputs.update(group.get("outputs", []))

    scripts: list[dict[str, str]] = []
    actual_scripts = {
        path.relative_to(REPRO).as_posix()
        for path in REPRO.rglob("*.py")
        if "__pycache__" not in path.parts
    }
    for name in sorted(actual_scripts - set(listed)):
        errors.append(f"unregistered script: {name}")

    for name in sorted(listed):
        path = REPRO / name
        if not path.is_file():
            errors.append(f"missing script: {name}")
            continue
        try:
            ast.parse(path.read_text(encoding="utf-8"), filename=name)
        except (SyntaxError, UnicodeDecodeError) as exc:
            errors.append(f"syntax/encoding failure in {name}: {exc}")
        scripts.append({"path": name, "class": listed[name], "sha256": digest(path)})

    actual_outputs = {
        path.relative_to(REPRO).as_posix()
        for path in REPRO.rglob("*")
        if path.is_file()
        and path.suffix.lower() in {".json", ".jsonl", ".dat"}
        and path != MANIFEST
        and "__pycache__" not in path.parts
    }
    for name in sorted(actual_outputs - declared_outputs):
        errors.append(f"unregistered output: {name}")

    outputs: list[dict[str, str]] = []
    for name in sorted(declared_outputs):
        path = REPRO / name
        if not path.is_file():
            errors.append(f"declared output missing: {name}")
            continue
        try:
            text = path.read_text(encoding="utf-8")
            if path.suffix.lower() == ".json":
                json.loads(text)
            elif path.suffix.lower() == ".jsonl":
                rows = [line for line in text.splitlines() if line.strip()]
                if not rows:
                    errors.append(f"invalid JSONL output {name}: no rows")
                for line_number, line in enumerate(rows, start=1):
                    try:
                        if not isinstance(json.loads(line), dict):
                            errors.append(f"invalid JSONL output {name}:{line_number}: expected object")
                    except json.JSONDecodeError as exc:
                        errors.append(f"invalid JSONL output {name}:{line_number}: {exc}")
            elif path.suffix.lower() == ".md":
                if not text.strip():
                    errors.append(f"invalid Markdown output {name}: empty file")
            elif path.suffix.lower() == ".dat":
                rows = [line.split() for line in text.splitlines() if line.strip()]
                if len(rows) < 2 or not rows[0]:
                    errors.append(f"invalid DAT table {name}: missing header or data rows")
                else:
                    width = len(rows[0])
                    for line_number, row in enumerate(rows[1:], start=2):
                        if len(row) != width:
                            errors.append(
                                f"invalid DAT table {name}:{line_number}: expected {width} columns"
                            )
                            break
                        try:
                            [float(value) for value in row]
                        except ValueError:
                            errors.append(
                                f"invalid DAT table {name}:{line_number}: nonnumeric data"
                            )
                            break
            else:
                errors.append(f"unsupported output format: {name}")
        except (json.JSONDecodeError, UnicodeDecodeError) as exc:
            errors.append(f"invalid output {name}: {exc}")
        outputs.append({"path": name, "sha256": digest(path)})

    receipt = {
        "schema_version": 1,
        "manifest_sha256": digest(MANIFEST),
        "scripts": scripts,
        "declared_outputs": outputs,
        "errors": errors,
    }
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    if errors:
        print("\n".join(errors))
        return 1
    print(f"reproduction archive: PASS ({len(scripts)} scripts; {len(outputs)} stored outputs)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
