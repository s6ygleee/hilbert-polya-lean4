"""Sampling with the central hole: how far the effective lower bound for lambda(L) extends.

For phi of exponential type L (Fourier support in [-L, L]) the energy in (-a, a) is at most lambda_0(aL) ||phi||^2, where
lambda_0(c) is the largest eigenvalue of the time-band-limiting kernel sin(c(x-y))/(pi(x-y)) on [-1, 1] (Slepian).
Cells of the ordinates with |gamma| >= gamma_1 tile |x| >= gamma_1 with half-lengths <= delta'/2, and Wirtinger plus Bernstein give
  (sum w_j |phi(x_j)|^2)^{1/2} >= (sqrt(1 - lambda_0(gamma_1 L)) - delta' L/pi) ||phi||,
so lambda(L) >= (2 pi/delta') (sqrt(1 - lambda_0(gamma_1 L)) - delta' L/pi)^2 while the bracket is positive.
delta' bounds every gap above gamma_1: we use delta' = 10 (Trudgian's bound for S(T) gives a zero in every (T, T+10] for
T >= T1; below T1 the computed zeros are checked).  We report T1, the computed maximal gap, lambda_0, and the bound.
usage: python hole_sampling.py
"""
import json, math
from pathlib import Path
import numpy as np
from mpmath import mp, mpf, zetazero, siegeltheta, log, pi

def lam0(c, n=200):
    x, w = np.polynomial.legendre.leggauss(n)
    d = x[:, None] - x[None, :]
    with np.errstate(divide='ignore', invalid='ignore'):
        K = np.where(np.abs(d) < 1e-14, c / np.pi, np.sin(c * d) / (np.pi * d))
    sw = np.sqrt(w)
    return float(np.linalg.eigvalsh(sw[:, None] * K * sw[None, :])[-1])

mp.dps = 20
H = mpf(10)
def Sb(T): return mpf("0.112") * log(T) + mpf("0.278") * log(log(T)) + mpf("2.510")
def ok(T): return (siegeltheta(T + H) - siegeltheta(T)) / pi > Sb(T) + Sb(T + H)
grid = [mpf(14) + k * mpf("0.5") for k in range(0, 6000)] + [mpf(3000) * mpf("1.01") ** k for k in range(0, 800)]
bad = [T for T in grid if not ok(T)]
T1 = float(max(bad)) if bad else 14.0
g = []; k = 1
while True:
    t = float(zetazero(k).imag); g.append(t); k += 1
    if t > T1 + 12: break
maxgap = max(g[i + 1] - g[i] for i in range(len(g) - 1))
g1 = g[0]; dp = 10.0
rows = []
for L in [0.05, 0.08, 0.10, 0.111, 0.12, 0.13, 0.14, 0.15]:
    l0 = lam0(g1 * L)
    br = math.sqrt(max(0.0, 1 - l0)) - dp * L / math.pi
    rows.append({"L": L, "c = gamma_1 L": round(g1 * L, 4), "lambda_0(c)": round(l0, 6),
                 "bracket": round(br, 5), "lower bound": (2 * math.pi / dp) * br ** 2 if br > 0 else None,
                 "central-gap bound (L<0.1111)": (math.pi / g1) * (1 - 2 * g1 * L / math.pi) ** 2 if L < math.pi / (2 * g1) else None})
out = {"delta'": dp, "T1 (Trudgian, H=10)": T1, "zeros checked": len(g), "max gap up to T1": round(maxgap, 4),
       "lambda_0 check c=1,2,3": [round(lam0(c), 6) for c in (1, 2, 3)], "rows": rows}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("hole_sampling.json"), "w"), indent=1)
