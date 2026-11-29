"""Landau-level xp candidate (charged node in a magnetic field + quadrupole potential).

LLL projection of V = lambda x y: guiding centres X, Y with [X, Y] = i (magnetic length 1),
X = (b + b^+)/sqrt2, Y = i(b^+ - b)/sqrt2, so (XY + YX)/2 = (i/2)(b^+^2 - b^2): the dilation (xp) generator.
T1 outer cutoff: truncate to n < N (a disc of N flux quanta = finite node area). Count eigenvalues
   0 < E_k <= E and compare with the semiclassical area {|XY| <= E} inside the disc (density ~ log(R^2/E),
   DECREASING), and with Riemann-von Mangoldt (density ~ log E, increasing).
T2 inner cutoff X >= l, Y >= l with l^2 = 2 pi: N_BK(E) = (E/2pi)(log(E/2pi) - 1) + 1; compare with the zero
   counting N(T) of zeta for T up to 100.
T3 prime orbits from the identification x ~ n x of the dilation flow: Gutzwiller amplitude
   sqrt(n)/(n-1) versus the explicit-formula amplitude 1/sqrt(n).
"""
import json, math
from pathlib import Path
import numpy as np
from mpmath import zetazero

out = {}
# T1
rows = []
for N in (200, 400, 800):
    b = np.diag(np.sqrt(np.arange(1, N)), 1)          # annihilation
    bd = b.T
    K = 0.5j * (bd @ bd - b @ b)
    ev = np.linalg.eigvalsh(K)
    pos = np.sort(ev[ev > 0])
    R2 = 2.0 * N
    for E in (1.0, 5.0, 20.0):
        cnt = int(np.sum(pos <= E))
        # semiclassical: quarter of {|xy|<=E, x^2+y^2<=R2}, positive-energy half -> area/(2pi)/2... computed numerically
        xs = np.linspace(1e-6, math.sqrt(R2), 200001)
        ymax = np.minimum(E / xs, np.sqrt(np.maximum(R2 - xs ** 2, 0)))
        area_q = np.trapezoid(ymax, xs)                  # one quadrant with xy in (0, E]
        sc = 2 * area_q / (2 * math.pi)                  # xy > 0 in two quadrants
        rows.append({"N": N, "E": E, "count": cnt, "semiclassical": round(sc, 2),
                     "local density dN/dE ~ log(R^2/E)/pi": round(math.log(R2 / E) / math.pi, 3)})
out["T1 outer cutoff (finite node area)"] = rows

# T2
g = [float(zetazero(k).imag) for k in range(1, 30)]
def NBK(E):
    return E / (2 * math.pi) * (math.log(E / (2 * math.pi)) - 1) + 1
def NRvM(E):
    return E / (2 * math.pi) * (math.log(E / (2 * math.pi)) - 1) + 7 / 8
t2 = []
for E in (20.0, 40.0, 60.0, 80.0, 100.0):
    t2.append({"E": E, "zeros <= E": sum(1 for x in g if x <= E), "N_BK (inner cutoff)": round(NBK(E), 3),
               "smooth Riemann-von Mangoldt": round(NRvM(E), 3)})
out["T2 inner cutoff vs zero count"] = t2

# T3
t3 = []
for n in (2, 3, 4, 5, 7, 11, 101):
    t3.append({"n": n, "Gutzwiller sqrt(n)/(n-1)": round(math.sqrt(n) / (n - 1), 5),
               "explicit formula 1/sqrt(n)": round(1 / math.sqrt(n), 5),
               "ratio": round(n / (n - 1), 5)})
out["T3 orbit amplitudes"] = t3
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("landau_xp_test.json"), "w"), indent=1)
