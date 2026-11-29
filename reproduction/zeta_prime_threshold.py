"""How close do the zeros come to the threshold of the tracking condition?

Proposition shiftsize reduces first-order tracking to |zeta'(rho_n)| >= gamma_n^{-1/2+2 eps}.  We compute
q_n = |zeta'(rho_n)| * gamma_n^{1/2} for the first K zeros; the condition holds with room to spare as long as
q_n stays far above gamma_n^{2 eps}, that is, bounded away from zero.  We report the smallest q_n, where it
occurs, and the smallest |zeta'(rho_n)| / log(gamma_n / 2 pi) (its typical scale).
usage: python zeta_prime_threshold.py K
"""
import json, sys
from pathlib import Path
from mpmath import mp, zeta, zetazero, log, pi, fabs, sqrt

mp.dps = 15
K = int(sys.argv[1]) if len(sys.argv) > 1 else 600
rows = []
for k in range(1, K + 1):
    rho = zetazero(k); g = rho.imag
    zp = fabs(zeta(rho, derivative=1))
    rows.append((k, float(g), float(zp), float(zp * sqrt(g)), float(zp / log(g / (2 * pi)))))
qmin = min(rows, key=lambda r: r[3]); zmin = min(rows, key=lambda r: r[2]); smin = min(rows, key=lambda r: r[4])
blocks = []
for a in range(0, K, 100):
    blk = rows[a:a + 100]
    blocks.append({"k": f"{a + 1}-{a + len(blk)}", "min q_n": round(min(r[3] for r in blk), 4),
                   "min |zeta'|": round(min(r[2] for r in blk), 4)})
out = {"K": K, "smallest q_n = |zeta'| gamma^{1/2}": {"k": qmin[0], "gamma": round(qmin[1], 3), "q": round(qmin[3], 4)},
       "smallest |zeta'(rho)|": {"k": zmin[0], "gamma": round(zmin[1], 3), "value": round(zmin[2], 5)},
       "smallest |zeta'|/log(gamma/2pi)": {"k": smin[0], "gamma": round(smin[1], 3), "value": round(smin[4], 5)},
       "blocks": blocks}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("zeta_prime_threshold.json"), "w"), indent=1)
