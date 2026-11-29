"""Effective lower bound for lambda(L) under RH on small windows, by irregular sampling.

Under RH, W[f] = sum over zeros of |F(1/2+i gamma)|^2, and F(1/2+i.) is of exponential type L when f is supported
in (-L, L).  If every gap between consecutive points of {+-gamma_n} is at most delta < pi/L, Groechenig's
sampling theorem gives sum w_j |F|^2 >= (1 - delta L/pi)^2 int |F|^2 with weights w_j <= delta, hence
  lambda(L) >= (2 pi/delta) (1 - delta L/pi)^2 .
The largest gap is the central one, 2 gamma_1.  We check that every other gap is smaller:
(i) directly for the first K zeros, (ii) above T1 from N(T) = theta(T)/pi + 1 + S(T) and Trudgian's bound
|S(T)| <= 0.112 log T + 0.278 log log T + 2.510 (T >= e): a zero lies in (T, T+H] when
(theta(T+H) - theta(T))/pi > |S(T)| + |S(T+H)|.
Then we compare the bound with even Galerkin values lambda_N(L), which are upper bounds for lambda(L).
usage: python sampling_lower_bound.py K
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, zetazero, siegeltheta, log, pi, exp, eigsy
sys.path.insert(0, str(Path(__file__).resolve().parent))
import qw_fast as q

mp.dps = 30
K = int(sys.argv[1]) if len(sys.argv) > 1 else 200
g = [zetazero(k).imag for k in range(1, K + 1)]
delta = 2 * g[0]
gaps = [g[k + 1] - g[k] for k in range(K - 1)]
def Sb(T): return mpf("0.112") * log(T) + mpf("0.278") * log(log(T)) + mpf("2.510")
H = delta
def ok(T): return (siegeltheta(T + H) - siegeltheta(T)) / pi > Sb(T) + Sb(T + H)
# smallest T1 from which ok(T) holds on a fine grid up to 1e6, then monotone (main term grows like log T)
grid = [mpf(10) + k * mpf("0.5") for k in range(0, 4000)] + [mpf(2000) * mpf("1.01") ** k for k in range(0, 700)]
bad = [T for T in grid if not ok(T)]
T1 = max(bad) if bad else mpf(10)
covered = g[-1] > T1 + H
out = {"K": K, "delta = 2 gamma_1": float(delta), "max gap among first K": float(max(gaps)),
       "T1 (Trudgian criterion holds above)": float(T1), "gamma_K": float(g[-1]), "list covers T1": bool(covered),
       "L_max = pi/delta": float(pi / delta), "rows": []}
for L in [mpf("0.02"), mpf("0.05"), mpf("0.08"), mpf("0.10")]:
    lb = 2 * pi / delta * (1 - delta * L / pi) ** 2
    A = q.Assembler(exp(2 * L), 12, dps=40); E, _ = eigsy(A.qmatrix("even"))
    out["rows"].append({"L": float(L), "lower bound": float(lb), "Galerkin lambda_12 (upper)": float(min(E)),
                        "-ln lambda upper bound": float(-log(lb))})
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("sampling_lower_bound.json"), "w"), indent=1)
