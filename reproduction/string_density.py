"""Krein-string density of the Weil form along the log-area coordinate.

For the window (-L, L), the even Weil form with Galerkin matrix Q_L (route-2 qw_fast, even
basis: constant 1/sqrt(2L), cos(pi n y/L)/sqrt(L)) defines a de Branges space of entire
functions F(z) = f^(z). Its reproducing kernel at 0 is
    K_L(0,0) = sup |F(0)|^2 / W[f] = v^T Q_L^{-1} v,   v = (sqrt(2L), 0, ..., 0),
and along the nested chain of windows the canonical-system Hamiltonian satisfies
    H_11(L) = d K_L(0,0) / dL.
usage: python string_density.py DPS N L2a,L2b,...
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, log, sqrt, matrix, lu_solve
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import qw_fast as q

mp.dps = int(sys.argv[1]); N = int(sys.argv[2])
L2s = [mpf(x) for x in sys.argv[3].split(",")]
rows = []
for l2 in L2s:
    A = q.Assembler(l2, N, dps=mp.dps)
    Q = A.qmatrix("even")
    L = A.L
    n = Q.rows
    e0 = matrix(n, 1); e0[0] = 1
    x = lu_solve(Q, e0)
    K = 2 * L * x[0]
    rows.append({"lam2": str(l2), "L": mp.nstr(L, 10), "K_L(0,0)": mp.nstr(K, 12), "log10 K": mp.nstr(log(abs(K), 10), 8)})
    print(json.dumps(rows[-1]), flush=True)
out = Path(__file__).with_name(f"string_density_N{N}.json")
json.dump(rows, open(out, "w"), indent=1)
