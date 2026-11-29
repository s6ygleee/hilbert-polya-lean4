#!/usr/bin/env python3
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import platform
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[1]
REPORT = ROOT / "report" / "generated"
REQUIRED_KERNELS = ("nanoda", "con-leche", "lean4lean")


def console_print(message: str) -> None:
    """Print UTF-8 subprocess output safely on legacy Windows consoles."""
    encoding = sys.stdout.encoding or "utf-8"
    safe = message.encode(encoding, errors="backslashreplace").decode(encoding)
    print(safe)


def run(name: str, command: list[str]) -> str:
    REPORT.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(
        command,
        cwd=ROOT,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
    )
    output = (proc.stdout or "") + (proc.stderr or "")
    (REPORT / f"{name}.log").write_text(output, encoding="utf-8")
    if proc.returncode:
        if name in {"comparator", "paranoid-check"}:
            (REPORT / "independent-kernels.json").write_text(
                json.dumps(
                    {
                        "status": "failed",
                        "failed_stage": name,
                        "exit_code": proc.returncode,
                        "log": f"{name}.log",
                        "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
            )
        console_print(output)
        raise SystemExit(f"{name}: FAIL (exit {proc.returncode})")
    print(f"{name}: PASS")
    return output


def main() -> int:
    os.environ.setdefault("ELAN_NO_UPDATE_CHECK", "1")
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--local-preflight", action="store_true",
        help="build and audit only; does not claim independent-kernel verification"
    )
    parser.add_argument(
        "--with-numerics", action="store_true",
        help="also run the portable numerical smoke profile in an isolated copy"
    )
    parser.add_argument(
        "--require-full", action="store_true",
        help="fail unless every theorem-like manuscript item has status proved"
    )
    args = parser.parse_args()

    lean_toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    lakefile = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    mathlib = next((r for r in lakefile.get("require", []) if r.get("name") == "mathlib"), None)
    if mathlib is None:
        raise SystemExit("toolchain audit: lakefile.toml does not pin mathlib")
    lean_version = run("lean-version", ["lean", "--version"]).strip()
    lake_version = run("lake-version", ["lake", "--version"]).strip()
    expected_version = lean_toolchain.rsplit(":v", 1)[-1]
    if not expected_version or expected_version not in lean_version:
        raise SystemExit(
            f"toolchain mismatch: lean-toolchain pins {lean_toolchain!r}, "
            f"but executable reports {lean_version!r}"
        )
    if mathlib.get("rev") != f"v{expected_version}":
        raise SystemExit(
            "toolchain mismatch: Mathlib revision must match the pinned Lean release; "
            f"Lean={expected_version}, Mathlib={mathlib.get('rev')!r}"
        )
    versions = {
        "platform": platform.platform(),
        "python": sys.version,
        "lean_toolchain": lean_toolchain,
        "lean": lean_version,
        "lake": lake_version,
        "mathlib": {
            "repository": mathlib.get("git"),
            "revision": mathlib.get("rev"),
            "manifest_sha256": hashlib.sha256((ROOT / "lake-manifest.json").read_bytes()).hexdigest(),
        },
        "external_kernels": "bundled with the pinned Lean toolchain; see independent-kernels.json receipts",
    }
    (REPORT / "versions.json").write_text(json.dumps(versions, indent=2) + "\n", encoding="utf-8")

    run("build", ["lake", "build", "WindowWeil", "Solution", "AxiomAudit"])
    run("source-audit", [sys.executable, "scripts/check_source.py"])
    run("claim-scope-audit", [sys.executable, "scripts/check_claim_scope.py"])
    run("mapping-audit", [sys.executable, "scripts/check_mapping.py"])
    run("paper-inventory-audit", [sys.executable, "scripts/check_paper_inventory.py"])
    run("reproduction-audit", [sys.executable, "scripts/check_reproduction.py"])
    if args.with_numerics:
        run("reproduction-smoke", [sys.executable, "scripts/run_reproduction.py", "--profile", "smoke"])
    run("axiom-audit", [sys.executable, "scripts/check_axioms.py"])
    run("kernel-replay", ["lake", "env", "lean", "Solution.lean"])
    run(
        "full-formalization-report",
        [sys.executable, "scripts/check_full_formalization.py", "--report-only"],
    )

    if args.local_preflight:
        (REPORT / "independent-kernels.json").write_text(
            json.dumps(
                {
                    "status": "not_run",
                    "reason": "--local-preflight explicitly skips independent kernel checks",
                    "toolchain": lean_toolchain,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
        if args.require_full:
            run("full-formalization", [sys.executable, "scripts/check_full_formalization.py"])
            run("claim-scope-formalization", [sys.executable, "scripts/check_claim_scope.py", "--require-formalization"])
        print("local preflight only: PASS; NOT strict verification (independent kernels were not run)")
        return 0

    comparator = run(
        "comparator",
        ["lake", "comparator", "--config", "comparator.json", "--paranoid", "--json"],
    )
    kernel_check = run("paranoid-check", ["lake", "check", "--paranoid", "--json"])
    combined = (comparator + "\n" + kernel_check).lower()
    checker_receipts = {
        name: [line.strip() for line in combined.splitlines() if name in line.lower()]
        for name in REQUIRED_KERNELS
    }
    missing = [name for name, lines in checker_receipts.items() if not lines]
    if missing:
        (REPORT / "independent-kernels.json").write_text(
            json.dumps(
                {
                    "status": "failed",
                    "reason": "one or more required checker names were absent from the receipts",
                    "missing_checkers": missing,
                    "toolchain": lean_toolchain,
                    "checker_receipts": checker_receipts,
                },
                indent=2,
                ensure_ascii=False,
            )
            + "\n",
            encoding="utf-8",
        )
        raise SystemExit("strict verification: FAIL; missing checker receipts: " + ", ".join(missing))
    (REPORT / "independent-kernels.json").write_text(
        json.dumps(
            {
                "status": "passed",
                "toolchain": lean_toolchain,
                "receipt_sources": ["comparator.log", "paranoid-check.log"],
                "checkers": checker_receipts,
                "all_required_checkers_reported": True,
            },
            indent=2,
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
    )
    if args.require_full:
        run("full-formalization", [sys.executable, "scripts/check_full_formalization.py"])
        run("claim-scope-formalization", [sys.executable, "scripts/check_claim_scope.py", "--require-formalization"])
    print("strict verification: PASS; nanoda, con-leche, and lean4lean receipts present")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
