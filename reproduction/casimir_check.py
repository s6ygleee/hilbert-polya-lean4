"""Casimir (all-mode zero-point) energy of a flat torus as a function of shape, at fixed area.

E0(tau) = (1/2) sum' omega_mn, omega_mn = (2 pi / sqrt(A y)) |m + n tau|, regularized by the
Epstein zeta: E0 = (pi / sqrt A) Z(tau, -1/2) (zeta regularization).
Functional equation: pi^{-s} Gamma(s) Z(tau,s) = pi^{-(1-s)} Gamma(1-s) Z(tau,1-s), so
Z(tau,-1/2) = pi^{-2} Gamma(3/2)/Gamma(-1/2) Z(tau,3/2) = -(1/(4 pi^2))... < 0 times Z(tau,3/2).
Z(tau,3/2) ~ 2 zeta(3) y^{3/2} -> infinity at the cusp, so E0 -> -infinity: no shape minimum.
"""
import json
from mpmath import mp, mpf, gamma, pi, zeta, sqrt, exp, cos

mp.dps = 20


def Z(x, y, s, R=200):
    tot = mpf(0)
    for n in range(-R, R + 1):
        for m in range(-R, R + 1):
            if m or n:
                tot += y ** s / ((m + n * x) ** 2 + (n * y) ** 2) ** s
    return tot


c = pi ** -2 * gamma(mpf(3) / 2) / gamma(mpf(-1) / 2)       # Z(-1/2) = c Z(3/2)
rows = []
for name, x, y in [("square tau=i", 0, 1), ("hexagonal tau=e^{i pi/3}", mpf(1) / 2, sqrt(3) / 2),
                   ("rectangle y=2", 0, 2), ("rectangle y=4", 0, 4), ("rectangle y=8", 0, 8)]:
    z = Z(mpf(x), mpf(y), mpf(3) / 2, R=150)
    rows.append({"shape": name, "Z(tau,3/2)": mp.nstr(z, 8), "Z(tau,-1/2)=c Z(3/2)": mp.nstr(c * z, 8)})
out = {"c = Gamma(3/2)/(pi^2 Gamma(-1/2))": mp.nstr(c, 8), "rows": rows}
for r in rows:
    print(r)
print("c =", out["c = Gamma(3/2)/(pi^2 Gamma(-1/2))"])
json.dump(out, open(__file__.replace("casimir_check.py", "casimir_check.json"), "w"), indent=1)
