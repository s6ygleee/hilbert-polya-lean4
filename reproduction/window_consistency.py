"""consistency of the Christoffel computation.
For the minimizer g* = Q^{-1} v(gamma_1), compare W[g*] = g*^T Q g* with the zero sum
S_K = sum_{k<=K} 2 |g*^(gamma_k)|^2 (K zeros) plus a tail estimate. Under RH, W = S_inf.
Also report |g*^(gamma_1)|^2 and the resulting ratio. usage: consistency.py LAM2 N DPS K
"""
import sys, json
from pathlib import Path
from mpmath import mp, mpf, sin, pi, matrix, lu_solve, zetazero
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import qw_fast as q
lam2, N, dps, K = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
mp.dps = dps
A = q.Assembler(mpf(lam2), N, dps=dps); Q = A.qmatrix("even"); L = A.L; B = q.basis("even", N, L)
def ft(fun, r):
    s = 0
    for n, c in fun.items():
        w = r + pi * n / L
        s += c * (2 * L if abs(w) < mpf(10) ** (-dps + 5) else 2 * sin(w * L) / w)
    return s
mp.dps = 20
zs = [zetazero(k).imag for k in range(1, K + 1)]
mp.dps = dps
g1 = zs[0]
v = matrix([ft(f, g1) for f in B]); x = lu_solve(Q, v)
W = sum((x[i].conjugate() * sum(Q[i, j] * x[j] for j in range(len(B)))).real for i in range(len(B)))
def ghat(r): return sum(x[i] * ft(B[i], r) for i in range(len(B)))
terms = [2 * abs(ghat(g)) ** 2 for g in zs]
S = sum(terms)
out = {"lam2": lam2, "N": N, "dps": dps, "K": K,
       "W[g*] (matrix)": mp.nstr(W, 10), "zero sum S_K": mp.nstr(S, 10),
       "2|g^(gamma1)|^2": mp.nstr(terms[0], 10), "last 5 terms": [mp.nstr(t, 3) for t in terms[-5:]],
       "c = W/|g^(gamma1)|^2": mp.nstr(W / abs(ghat(g1)) ** 2, 10)}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name(f"consistency_lam{lam2}_N{N}.json"), "w"), indent=1)
