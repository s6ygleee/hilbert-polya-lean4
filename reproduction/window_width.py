"""width of the Christoffel peak at gamma_1: c(gamma_1 + delta) for delta = 10^-k; also lambda_min."""
import sys, json
from pathlib import Path
from mpmath import mp, mpf, sin, pi, matrix, lu_solve, zetazero, eigsy
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import qw_fast as q
lam2, N, dps = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); mp.dps = dps
A = q.Assembler(mpf(lam2), N, dps=dps); Q = A.qmatrix("even"); L = A.L; B = q.basis("even", N, L)
def ft(fun, r):
    s = 0
    for n, c in fun.items():
        w = r + pi * n / L
        s += c * (2 * L if abs(w) < mpf(10) ** (-dps + 5) else 2 * sin(w * L) / w)
    return s
def c(r):
    v = matrix([ft(f, r) for f in B]); x = lu_solve(Q, v)
    return 1 / sum((v[i].conjugate() * x[i]).real for i in range(len(B)))
g1 = zetazero(1).imag
E, _ = eigsy(Q)
rows = {"0": mp.nstr(c(g1), 12)}
for k in [2, 4, 6, 8, 10, 12, 14]:
    rows["1e-%d" % k] = mp.nstr(c(g1 + mpf(10) ** (-k)), 6)
out = {"lam2": lam2, "N": N, "lambda_min": mp.nstr(min(E), 6), "sqrt(lambda_min)": mp.nstr(min(E) ** 0.5, 6), "c(gamma1+delta)": rows}
print(json.dumps(out, indent=1)); json.dump(out, open(Path(__file__).with_name(f"width_lam{lam2}.json"), "w"), indent=1)
