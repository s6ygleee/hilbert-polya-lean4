"""Modular-invariant all-mode shape potential: Epstein Z(tau,s) = sum' (y/|m+n tau|^2)^s at s = 3/2
(the Casimir energy of all torus waves is proportional to -Z(tau,3/2) A^{-1/2} after zeta regularization).
Checks: value at the square (i) and hexagonal (e^{i pi/3}) points, location of the minimum on the
fundamental domain, and growth in the cusp (Z ~ 2 zeta(3) y^{3/2})."""
import json, math
from pathlib import Path
import numpy as np
from mpmath import zeta

def Z(x, y, s=1.5, R=60):
    m = np.arange(-R, R + 1)
    M, N = np.meshgrid(m, m)
    q = (M + N * x) ** 2 + (N * y) ** 2
    q = q[q > 0]
    return float(np.sum((y / q) ** s))

out = {"square tau=i": Z(0, 1), "hexagonal tau=e^{i pi/3}": Z(0.5, math.sqrt(3) / 2)}
best = None
for x in np.linspace(0, 0.5, 11):
    for y in np.linspace(math.sqrt(1 - x * x), 1.6, 12):
        v = Z(x, y)
        if best is None or v < best[0]:
            best = (v, x, y)
out["minimum on fundamental-domain grid (value, x, y)"] = [round(best[0], 6), round(best[1], 3), round(best[2], 4)]
out["cusp: Z / (2 zeta(3) y^1.5)"] = {str(y): round(Z(0, y) / (2 * float(zeta(3)) * y ** 1.5), 5) for y in (2, 5, 10)}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("epstein_vacuum.json"), "w"), indent=1)
