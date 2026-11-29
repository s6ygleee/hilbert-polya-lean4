"""Slope of the lowest window eigenfunction at the first zero, and the predicted peak width.

For the even window form on (-L, L) (Galerkin size N), let e be the normalized eigenvector of the
least eigenvalue lambda.  The width bound of the paper is delta* = sqrt(lambda / 2) / kappa with
kappa = |e^'(gamma_1)|.  The script prints lambda, |e^(gamma_1)|, kappa, delta*, and the measured
half-width, i.e. the delta at which c_L(gamma_1 + delta) drops to 1 (bisection in log delta).
usage: python window_slope.py LAM2 [N] [DPS]
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, sin, cos, pi, matrix, lu_solve, zetazero, eigsy, sqrt, log10
sys.path.insert(0, str(Path(__file__).resolve().parent))
import qw_fast as q

lam2 = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 12; dps = int(sys.argv[3]) if len(sys.argv) > 3 else 50
mp.dps = dps
A = q.Assembler(mpf(lam2), N, dps=dps); Q = A.qmatrix("even"); L = A.L; B = q.basis("even", N, L)

def ft(fun, r):
    s = 0
    for n, c in fun.items():
        w = r + pi * n / L
        s += c * (2 * L if abs(w) < mpf(10) ** (-dps + 5) else 2 * sin(w * L) / w)
    return s

def dft(fun, r):
    s = 0
    for n, c in fun.items():
        w = r + pi * n / L
        if abs(w) < mpf(10) ** (-dps + 5):
            continue
        s += c * 2 * (L * cos(w * L) * w - sin(w * L)) / w ** 2
    return s

def christoffel(r):
    v = matrix([ft(f, r) for f in B]); x = lu_solve(Q, v)
    return 1 / sum((v[i].conjugate() * x[i]).real for i in range(len(B)))

g1 = zetazero(1).imag
E, V = eigsy(Q)
k = min(range(len(E)), key=lambda i: E[i])
lam = E[k]
e = [V[i, k] for i in range(len(B))]
ehat = sum(e[i] * ft(B[i], g1) for i in range(len(B)))
kappa = abs(sum(e[i] * dft(B[i], g1) for i in range(len(B))))
pred = sqrt(lam / 2) / kappa
lo, hi = mpf(-16), mpf(-1)
for _ in range(40):
    mid = (lo + hi) / 2
    if christoffel(g1 + mpf(10) ** mid) >= 1: lo = mid
    else: hi = mid
meas = mpf(10) ** ((lo + hi) / 2)
out = {"lam2": lam2, "N": N, "lambda_min": mp.nstr(lam, 6), "abs_ehat_gamma1": mp.nstr(abs(ehat), 6),
       "kappa": mp.nstr(kappa, 6), "predicted_width": mp.nstr(pred, 6), "measured_halfwidth": mp.nstr(meas, 6),
       "measured/predicted": mp.nstr(meas / pred, 6), "sqrt_lambda": mp.nstr(sqrt(lam), 6)}
print(json.dumps(out))
json.dump(out, open(Path(__file__).with_name(f"window_slope_lam{lam2}_N{N}.json"), "w"), indent=1)
