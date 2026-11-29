"""Numerical check of the key inequality in Proposition boxtracking: |N(s)| < |F_0(s)| off the strip.

F_0(s) = zeta(2s) (1/v + G_{1-s}),  N(s) = 2 zeta(s) L(s, chi_-4) E(i, 1-s)/(1 - 2s),  E(i,s) = 2 zeta(s) L(s,chi_-4)/zeta(2s).
G_{1-s} is replaced by its leading term -(1/pi) psi(1-s) (Lemma LW gives it up to O(1)).  For several Re s off the line
Re s = 1/4 we report the largest ratio |N|/|F_0| over heights gamma = 2 Im s in blocks, for v = 1 (mu = e^pi = 23.1)
and v = 0.5 (mu = 535).  The ratio should fall below 1 and decrease with gamma.
Then 60 heights are sampled near gamma = 1000, 3000, 10000 for v = 1.
usage: python contact_offstrip.py TMAX
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, mpc, zeta, digamma, pi, fabs

mp.dps = 20
TMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 400
def L4(s): return mpf(4) ** (-s) * (zeta(s, mpf(1) / 4) - zeta(s, mpf(3) / 4))
def E(s): return 2 * zeta(s) * L4(s) / zeta(2 * s)
out = {}
for v in [mpf(1), mpf("0.5")]:
    rows = {}
    for sig in [mpf("-0.5"), mpf(0), mpf("0.15"), mpf("0.35"), mpf("0.45")]:
        blocks = {}
        for g in range(20, TMAX + 1, 2):
            s = mpc(sig, mpf(g) / 2)
            F0 = zeta(2 * s) * (1 / v - digamma(1 - s) / pi)
            N = 2 * zeta(s) * L4(s) * E(1 - s) / (2 * s - 1)
            r = float(fabs(N) / fabs(F0))
            key = f"{(g // 100) * 100}-{(g // 100) * 100 + 99}"
            blocks[key] = max(blocks.get(key, 0), r)
        rows[f"Re s = {float(sig)}"] = {k: round(x, 4) for k, x in blocks.items()}
    out[f"v = {float(v)}"] = rows
high = {}
for G0 in [1000, 3000, 10000]:
    for sig in [mpf("0.15"), mpf("0.35"), mpf("0.45")]:
        m = 0
        for k in range(60):
            g = G0 + k * mpf("1.37"); s = mpc(sig, g / 2)
            F0 = zeta(2 * s) * (1 - digamma(1 - s) / pi)
            N = 2 * zeta(s) * L4(s) * E(1 - s) / (2 * s - 1)
            m = max(m, float(fabs(N) / fabs(F0)))
        high[f"gamma {G0}-{G0 + 81}, Re s = {float(sig)}"] = round(m, 3)
out["v = 1.0, sampled high"] = high
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("contact_offstrip.json"), "w"), indent=1)
