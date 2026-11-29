"""physical window states and their concentration on the zeros.

Theory (spectral theorem): rho-translation on L^2(d rho) has absolutely continuous spectrum, so no
state/observable autocorrelation equals the Weil distribution exactly (its Fourier transform is the point
measure on the zeros).  On a window (-L, L), however, the Weil data are reproduced exactly by the
a.c. state with spectral density 1/(pi |E_L(r)|^2) (Krein / de Branges).  As L grows this density must
concentrate on the zeros.  Test: Christoffel function c_L(r) = 1 / K_L(r, r),
K_L(r, r) = v_r^* Q_L^{-1} v_r, v_r = Fourier transforms of the even basis at r.
Prediction: c_L(gamma_k) stays bounded below, c_L(r) -> 0 off the zeros, and the local maxima move
toward gamma_1 = 14.1347, gamma_2 = 21.0220, gamma_3 = 25.0109, gamma_4 = 30.4249, gamma_5 = 32.9351.
usage: python christoffel.py LAM2 [N]
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, sin, pi, matrix, lu_solve, log
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import qw_fast as q

mp.dps = int(sys.argv[3]) if len(sys.argv) > 3 else 40
lam2 = mpf(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 12
A = q.Assembler(lam2, N, dps=mp.dps)
Q = A.qmatrix("even"); L = A.L
B = q.basis("even", N, L)

def ft(fun, r):   # int_{-L}^{L} sum_n c_n e^{i pi n y/L} e^{i r y} dy
    s = 0
    for n, c in fun.items():
        w = r + pi * n / L
        s += c * (2 * L if abs(w) < mpf('1e-30') else 2 * sin(w * L) / w)
    return s

rs = [mpf(k) / 4 for k in range(0, 161)]
rows = []
for r in rs:
    v = matrix([ft(f, r) for f in B])
    x = lu_solve(Q, v)
    K = sum((v[i].conjugate() * x[i]).real for i in range(len(B)))
    rows.append((float(r), float(1 / K)))
cmax = max(c for _, c in rows)
peaks = [r for i, (r, c) in enumerate(rows) if 0 < i < len(rows) - 1 and c > rows[i - 1][1] and c > rows[i + 1][1] and c > 1e-3 * cmax]
out = {"lam2": float(lam2), "L": float(L), "N": N, "local maxima of c_L(r) (r<=40)": peaks,
       "c_L at 14.1347 / median c_L": None, "rows": rows}
import statistics
med = statistics.median(c for _, c in rows)
def c_at(r0):
    v = matrix([ft(f, mpf(r0)) for f in B]); x = lu_solve(Q, v)
    return float(1 / sum((v[i].conjugate() * x[i]).real for i in range(len(B))))
out["c_L at zeros"] = {g: c_at(g) for g in ["14.134725", "21.022040", "25.010858"]}
out["c_L at midpoints"] = {m: c_at(m) for m in ["17.5", "23.0", "28.0"]}
out["c_L at 14.1347 / median c_L"] = out["c_L at zeros"]["14.134725"] / med
print(json.dumps({k: v for k, v in out.items() if k != "rows"}, indent=1))
json.dump(out, open(Path(__file__).with_name(f"christoffel_lam{sys.argv[1]}_N{N}.json"), "w"), indent=1)
