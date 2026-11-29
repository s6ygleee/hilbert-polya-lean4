"""Near-miss analysis of exponential walls for the breathing phase condition (BW).

Exact reflection phase of -psi'' + (A e^{4 rho} + B e^{2 rho}) psi = k^2 psi (Whittaker, kappa = -B/(4 sqrt A)):
   half phase = arg G(ik/2) + arg G(1/2+ik/2) - arg G(1/2-kappa+ik/2) + k log 2   (up to a constant).
Target (BW): arg G(1/4+ik/2) + affine(k).  Residual r(k) after removing the best affine fit on [kmin, kmax].
Asymptotically the 1/k term cancels iff (1/2-kappa)^2 - (1/2-kappa) + 1/16 = 0, i.e. kappa = -+ sqrt(3)/4.
"""
import json
from pathlib import Path
from mpmath import mp, loggamma, im, mpf, sqrt, matrix, lu_solve

mp.dps = 30
def argG(a, y):
    return im(loggamma(a + 1j * y))

def half_phase(k, kappa):
    return argG(0, k / 2) + argG(mpf(1) / 2, k / 2) - argG(mpf(1) / 2 - kappa, k / 2)

def residual(kappa, ks):
    f = [half_phase(k, kappa) - argG(mpf(1) / 4, k / 2) for k in ks]
    # least squares fit c + c' k
    n = len(ks); Sx = sum(ks); Sxx = sum(k * k for k in ks); Sy = sum(f); Sxy = sum(k * y for k, y in zip(ks, f))
    det = n * Sxx - Sx * Sx
    c1 = (n * Sxy - Sx * Sy) / det; c0 = (Sy - c1 * Sx) / n
    return {str(int(k)): float(y - c0 - c1 * k) for k, y in zip(ks, f)}, float(c1)

ks = [mpf(x) for x in (20, 40, 80, 160, 320, 640)]
out = {}
for name, kappa in [("pure wall A e^{4rho} (kappa=0)", mpf(0)),
                    ("kappa=+sqrt3/4", sqrt(3) / 4), ("kappa=-sqrt3/4", -sqrt(3) / 4),
                    ("kappa=1/4", mpf(1) / 4), ("kappa=-1/4", -mpf(1) / 4)]:
    r, slope = residual(kappa, ks)
    out[name] = {"residual after affine fit": r, "fitted slope c'": slope}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("wall_near_miss.json"), "w"), indent=1)
