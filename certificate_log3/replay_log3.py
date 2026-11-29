"""Replay of the certificate for odd positivity on the window of half-width log 3.

Runs the eleven verifiers in dependency order inside a copy of this folder and compares each
regenerated CERTIFICATE.json with the stored one (status, scope, consequence, checks).

usage:  python replay_log3.py REPLAY_DIR [--fresh]
"""
import json, os, shutil, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
CHAIN = [
 [
  "s01_affine_entire_action",
  "affine_entire_action.py",
  []
 ],
 [
  "s02_weighted_affine_stream",
  "weighted_affine_stream.py",
  []
 ],
 [
  "s03_endpoint9_g44_window16",
  "certify_g44_window16.py",
  [
   "--reuse-selected"
  ]
 ],
 [
  "s04_residual_shell336_352",
  "certify_residual_shell.py",
  [
   "--reuse-selected"
  ]
 ],
 [
  "s05_residual_shell352_400",
  "certify_residual_shell.py",
  [
   "--reuse-selected"
  ]
 ],
 [
  "s06_local_potential_multiplier",
  "local_potential_multiplier.py",
  []
 ],
 [
  "s07_exact_potential_tail_gram",
  "potential_tail_gram.py",
  []
 ],
 [
  "s08_combined_residual_tail400",
  "certify_combined_tail.py",
  [
   "--reuse"
  ]
 ],
 [
  "s09_risk_subspace_certificate",
  "certify_risk_subspace.py",
  []
 ],
 [
  "s10_exact_kernel_transfer",
  "certify_exact_transfer.py",
  []
 ],
 [
  "s11_endpoint9_frontier",
  "audit_frontier.py",
  []
 ]
]
KEYS = ("status", "consequence", "scope", "checks")

def main(root, fresh):
    root = os.path.abspath(root)
    if os.path.exists(root):
        sys.exit("REPLAY_DIR must not exist")
    shutil.copytree(HERE, root, ignore=shutil.ignore_patterns("__pycache__", "replay_report.json"))
    report = []
    for d, script, flags in CHAIN:
        orig = json.load(open(os.path.join(HERE, d, "CERTIFICATE.json"), encoding="utf-8"))
        args = [] if fresh and flags and flags[0].startswith("--reuse") else flags
        t0 = time.time()
        p = subprocess.run([sys.executable, script] + args, cwd=os.path.join(root, d), capture_output=True, text=True, errors="replace")
        new_path = os.path.join(root, d, "CERTIFICATE.json")
        new = json.load(open(new_path, encoding="utf-8")) if os.path.exists(new_path) else {}
        same = {k: orig.get(k) == new.get(k) for k in KEYS if k in orig}
        ok = p.returncode == 0 and str(new.get("status", "")).startswith(("PASS", "INCONCLUSIVE")) and all(same.values())
        row = {"step": d, "seconds": round(time.time() - t0, 1), "status": new.get("status"), "matches": same, "ok": ok}
        if p.returncode != 0:
            row["stderr_tail"] = p.stderr[-600:]
        report.append(row); print(json.dumps(row), flush=True)
        if p.returncode != 0:
            break
    allok = len(report) == len(CHAIN) and all(r["ok"] for r in report)
    json.dump({"all_ok": allok, "steps": report}, open(os.path.join(HERE, "replay_report.json"), "w"), indent=1)
    print("ALL_OK" if allok else "REPLAY_FAILED_OR_MISMATCH")

if __name__ == "__main__":
    main(sys.argv[1], "--fresh" in sys.argv)
