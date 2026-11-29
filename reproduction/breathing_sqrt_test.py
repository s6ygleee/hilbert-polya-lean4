"""Square root of the breathing operator as a counting candidate.

h = -d^2/drho^2 + s1 e^{rho} + s2 e^{-rho/2}   (exponents 1 and -1/2 fixed by dimension in the model).
Walls at rho_+ = 2 log(k/sqrt s1), rho_- = -4 log(k/sqrt s2): length ~ 6 log k, so N_h(k^2) ~ (6/pi) k log k,
and with t = 12 k this is (t/2pi) log t, the Riemann-von Mangoldt form.
Eigenvalues by Sturm node counting (Numerov, vectorized over levels, bisection).
An optional Whittaker term s3 e^{rho/2} on the right wall shifts the Maslov constant.
usage: python breathing_sqrt_test.py s1 s2 nlev [s3]
"""
import json, math, sys
from pathlib import Path
import numpy as np

s1 = float(sys.argv[1]) if len(sys.argv) > 1 else 1.0
s2 = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0
nlev = int(sys.argv[3]) if len(sys.argv) > 3 else 60
kmax = 40.0
lo = -4 * math.log(kmax / math.sqrt(s2)) - 5
hi = 2 * math.log(kmax / math.sqrt(s1)) + 3.5
h = 0.002
x = np.arange(lo, hi, h)
s3 = float(sys.argv[4]) if len(sys.argv) > 4 else 0.0
V = s1 * np.exp(x) + s3 * np.exp(x / 2) + s2 * np.exp(-x / 2)

def nodes(E):
    E = np.atleast_1d(E)
    c = h * h / 12.0
    y0 = np.zeros_like(E); y1 = np.full_like(E, 1e-30)
    cnt = np.zeros(E.shape, dtype=int)
    f_prev = V[0] - E; f_cur = V[1] - E
    for i in range(1, len(x) - 1):
        f_next = V[i + 1] - E
        y2 = (2 * y1 * (1 + 5 * c * f_cur) - y0 * (1 - c * f_prev)) / (1 - c * f_next)
        cnt += (y2 * y1 < 0)
        m = np.abs(y2) > 1e100
        if m.any():
            y1[m] /= 1e100; y2[m] /= 1e100
        y0, y1 = y1, y2
        f_prev, f_cur = f_cur, f_next
    return cnt

# bisection for levels n = 0..nlev-1 (level n has n nodes)
n = np.arange(nlev)
a = np.full(nlev, 0.0); b = np.full(nlev, kmax ** 2)
for _ in range(34):
    mid = 0.5 * (a + b)
    c = nodes(mid)
    up = c > n
    b = np.where(up, mid, b); a = np.where(up, a, mid)
E = 0.5 * (a + b)
k = np.sqrt(E)


def N0(T):
    return T / (2 * math.pi) * math.log(T / (2 * math.pi * math.e)) + 7 / 8

rows = []
for j in list(range(0, nlev, max(1, nlev // 10))) + [nlev - 1]:
    kk = float(k[j])
    rows.append({"n": j, "k_n": round(kk, 6), "t_n=12k_n": round(12 * kk, 4), "N0(t_n) (Riemann smooth count)": round(N0(12 * kk), 4),
                 "n+1 - N0(t_n)": round(j + 1 - N0(12 * kk), 4)})
upper = slice(nlev // 3, nlev)
dev = np.array([j + 1 - N0(12 * float(kk)) for j, kk in enumerate(k)])
A = np.vstack([12 * k, np.ones_like(k)]).T
coef, *_ = np.linalg.lstsq(A[upper], dev[upper], rcond=None)
out = {"s1": s1, "s2": s2, "s3 (Whittaker term e^{rho/2})": s3, "levels": nlev, "rows": rows,
       "n+1-N0(12k_n): linear fit in t (slope, intercept), upper levels": [float(cc) for cc in coef],
       "std after linear fit": float(np.std(dev[upper] - A[upper] @ coef))}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name(f"breathing_sqrt_{s1}_{s2}_{s3}.json"), "w"), indent=1)
