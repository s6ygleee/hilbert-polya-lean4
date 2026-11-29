"""Size of the first-order resonance shift under a vacuum well.

Delta s_n / v = r_n E(i, 1-s_n)^2 / (1 - rho_n),  r_n = xi(rho-1)/(2 xi'(rho)),  E(i,w) = 2 zeta(w) L(w,chi_-4)/zeta(2w).
Claim: |Delta s_n|/v = C_n * gamma^{-1/2} |zeta(w) L(w,chi_-4)|^2 / |zeta'(rho)|, w = 1 - rho/2,
with C_n bounded above and below (it involves only |zeta(3/2 +- i gamma)|, |zeta(2w)| and Gamma ratios).
We print C_n for zeros up to the K-th.
usage: python shift_size.py K
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, zeta, zetazero, gamma, pi, fabs, sqrt

mp.dps = 25
K = int(sys.argv[1]) if len(sys.argv) > 1 else 100
def xi(s): return pi ** (-s / 2) * gamma(s / 2) * zeta(s)
def Lchi(s): return mpf(4) ** (-s) * (zeta(s, mpf(1) / 4) - zeta(s, mpf(3) / 4))
rows = []
for k in list(range(1, 11)) + list(range(20, K + 1, 20)):
    rho = zetazero(k); g = rho.imag; s0 = rho / 2; w = 1 - s0
    zp = zeta(rho, derivative=1)
    r = xi(rho - 1) / (2 * pi ** (-rho / 2) * gamma(rho / 2) * zp)
    E = 2 * zeta(w) * Lchi(w) / zeta(2 * w)
    ds = fabs(r * E ** 2 / (1 - rho))
    pred = g ** mpf(-0.5) * fabs(zeta(w) * Lchi(w)) ** 2 / fabs(zp)
    rows.append({"k": k, "gamma": round(float(g), 3), "|zeta'(rho)|": round(float(fabs(zp)), 4),
                 "|Delta s|/v": float(ds), "C_n": round(float(ds / pred), 4)})
cs = [r["C_n"] for r in rows]
out = {"rows": rows, "C_n range": [min(cs), max(cs)]}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("shift_size.json"), "w"), indent=1)
