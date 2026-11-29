#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent / "reproduction"
REPORT_DIR = ROOT / "report" / "generated"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", choices=("smoke",), default="smoke")
    args = parser.parse_args()
    manifest = json.loads((SOURCE / "manifest.json").read_text(encoding="utf-8"))
    commands = manifest[f"{args.profile}_commands"]
    files = [name for group in manifest["groups"] for name in group["scripts"]]
    files += [name for group in manifest["groups"] for name in group.get("outputs", [])]
    files += ["manifest.json"]
    receipts: list[dict[str, object]] = []
    failed = False
    REPORT_DIR.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="integrated-repro-") as temp:
        work = pathlib.Path(temp) / "reproduction"
        work.mkdir()
        for name in files:
            source = SOURCE / name
            if not source.is_file():
                continue
            target = work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)
        for index, command in enumerate(commands, 1):
            actual = [sys.executable if part == "python" else part for part in command]
            proc = subprocess.run(actual, cwd=work, text=True, encoding="utf-8",
                                  errors="replace", capture_output=True)
            log = (proc.stdout or "") + (proc.stderr or "")
            (REPORT_DIR / f"reproduction-{args.profile}-{index}.log").write_text(log, encoding="utf-8")
            receipts.append({"command": command, "exit_code": proc.returncode})
            failed = failed or proc.returncode != 0

    (REPORT_DIR / "reproduction-run.json").write_text(
        json.dumps({"profile": args.profile, "commands": receipts}, indent=2) + "\n",
        encoding="utf-8",
    )
    if failed:
        print("reproduction smoke: FAIL")
        return 1
    print(f"reproduction smoke: PASS ({len(commands)} commands in isolated copy)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
