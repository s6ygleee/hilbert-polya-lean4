"""Two-sided rate of lambda(L): converged Galerkin values against the upper bound and the Landau--Widom law.

For lambda^2 = LAM2 (L = log lambda) we compute the least even eigenvalue lambda_N(L) of the window form for
increasing Galerkin size N (an upper bound for lambda(L) for every N, decreasing in N) and report
log(-log lambda_N), the paper's upper bound exp(-0.22 L e^L) in the same units, and the Landau--Widom
prediction -ln lambda ~ 2 pi^2 N(T*)/ln N(T*), T* = 2 pi e^{2L}, N(T) the zero-counting function.
usage: python two_sided_rate.py "LAM2,LAM2,..." "N,N,..."
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, log, pi, exp, eigsy
sys.path.insert(0, str(Path(__file__).resolve().parent))
import qw_fast as q

mp.dps = 80
lams = [mpf(x) for x in (sys.argv[1] if len(sys.argv) > 1 else "2,3,4,5").split(",")]
Ns = [int(x) for x in (sys.argv[2] if len(sys.argv) > 2 else "12,16,20").split(",")]
def NT(T): return T / (2 * pi) * log(T / (2 * pi * mp.e)) + mpf(7) / 8
out = []
for l2 in lams:
    L = log(l2) / 2
    row = {"lam2": str(l2), "L": float(L), "lambda_N": {}}
    for N in Ns:
        A = q.Assembler(l2, N, dps=mp.dps); E, _ = eigsy(A.qmatrix("even"))
        row["lambda_N"][N] = mp.nstr(min(E), 6)
        print(l2, N, row["lambda_N"][N], flush=True)
    lam = mpf(row["lambda_N"][Ns[-1]])
    Ts = 2 * pi * exp(2 * L); n = NT(Ts)
    row["-ln lambda_N (largest N)"] = float(-log(lam)) if lam > 0 else None
    row["upper bound 0.22 L e^L"] = float(mpf("0.22") * L * exp(L))
    row["Landau-Widom 2 pi^2 N/ln N"] = float(2 * pi ** 2 * n / log(n)) if n > 1 else None
    out.append(row)
json.dump(out, open(Path(__file__).with_name("two_sided_rate.json"), "w"), indent=1)
print(json.dumps(out, indent=1))
