"""Jump of the relation-gas energy across the self-dual line.

J_sigma(t) = Re (zeta'/zeta)(1/2 + sigma + i t) - Re (zeta'/zeta)(1/2 - sigma + i t).
As sigma -> 0+, J_sigma -> 2 pi sum_{Re rho = 1/2} m_rho delta(t - gamma) as distributions; the Gamma
factor and the pole are smooth across the line and do not contribute, and zeros off the line
contribute nothing in the limit.  We integrate J_sigma over [gamma_k - 1/2, gamma_k + 1/2] for the first
zeros and over gaps between zeros, for decreasing sigma.
usage: python energy_jump.py
"""
import json
from pathlib import Path
from mpmath import mp, zeta, quad, zetazero, re, mpf, pi

mp.dps = 15
def dlog(s):
    return zeta(s, derivative=1) / zeta(s)
def J(t, sig):
    return re(dlog(mpf(1) / 2 + sig + 1j * t)) - re(dlog(mpf(1) / 2 - sig + 1j * t))

g = [zetazero(k).imag for k in (1, 2, 3)]
rows = []
for sig in (mpf("0.1"), mpf("0.03"), mpf("0.01")):
    r = {"sigma": float(sig)}
    for k, gk in enumerate(g, 1):
        val = quad(lambda t: J(t, sig), [gk - 0.5, gk - 0.05, gk, gk + 0.05, gk + 0.5])
        r[f"int near gamma_{k} / 2pi"] = float(val / (2 * pi))
    gap = quad(lambda t: J(t, sig), [g[0] + 1.5, (g[0] + g[1]) / 2, g[1] - 1.5])
    r["int over a gap / 2pi"] = float(gap / (2 * pi))
    rows.append(r)
out = {"zeros": [float(x) for x in g], "rows": rows,
       "limit": "2 pi m_gamma near each zero on the line, 0 in the gaps"}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("energy_jump.json"), "w"), indent=1)
