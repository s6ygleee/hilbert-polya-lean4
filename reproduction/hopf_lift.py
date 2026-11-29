"""Two checks on the lift of the square torus to S^3 by the Hopf fibration.

(1) Lattice count.  The square torus is the Clifford torus |z1| = |z2| in S^3, and Z[i] lifts to
    Z[i]^2, the Lipschitz quaternions.  Their norm counts r_4(n) satisfy
    r_4(n) = 8 sum_{d | n, 4 not dividing d} d, i.e. sum r_4(n) n^-s = 8 (1 - 4^(1-s)) zeta(s) zeta(s-1).
    We verify the coefficient identity for n <= N and the Dirichlet series at s = 3, 4.
(2) Fibre rotation.  The Hopf flow (theta1, theta2) -> (theta1 + t, theta2 + t) on the Clifford torus
    has every orbit closed with period 2 pi.  Its heat-regularized trace
    Z(t) = sum_{m in Z^2} exp(i (m1 + m2) t - tau |m|^2) is concentrated at t in 2 pi Z.  We
    evaluate it at t = 2 pi k and at the prime-orbit lengths t = log p.
usage: python hopf_lift.py [N]
"""
import json, math, sys
from pathlib import Path
from mpmath import mp, zeta, mpf

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
R = int(math.isqrt(N)) + 1
r4 = [0] * (N + 1)
for a in range(-R, R + 1):
    for b in range(-R, R + 1):
        ab = a * a + b * b
        if ab > N:
            continue
        for c in range(-R, R + 1):
            abc = ab + c * c
            if abc > N:
                continue
            d = int(math.isqrt(N - abc))
            for e in range(-d, d + 1):
                r4[abc + e * e] += 1
jac = [0] + [8 * sum(k for k in range(1, n + 1) if n % k == 0 and k % 4) for n in range(1, N + 1)]
mismatch = [n for n in range(1, N + 1) if r4[n] != jac[n]]

mp.dps = 20
series = {}
for s in (3, 4):
    partial = sum(mpf(r4[n]) / mpf(n) ** s for n in range(1, N + 1))
    closed = 8 * (1 - mpf(4) ** (1 - s)) * zeta(s) * zeta(s - 1)
    series[str(s)] = {"partial sum n<=N": mp.nstr(partial, 10), "8(1-4^(1-s))zeta(s)zeta(s-1)": mp.nstr(closed, 10)}

tau = 0.01
M = 60
def Z(t):
    one = sum(math.exp(-tau * m * m) * complex(math.cos(m * t), math.sin(m * t)) for m in range(-M, M + 1))
    return abs(one * one)
peak = Z(0.0)
trace = {"t=2pi k (k=0,1,2)": [round(Z(2 * math.pi * k) / peak, 6) for k in range(3)],
         "t=pi": round(Z(math.pi) / peak, 6),
         "t=log p (p=2,3,5,7,11,13)": [round(Z(math.log(p)) / peak, 6) for p in (2, 3, 5, 7, 11, 13)]}

out = {"N": N, "r4 = 8 sigma* mismatches": len(mismatch), "Dirichlet series": series,
       "fibre-rotation trace / Z(0)": trace,
       "pole": "zeta(s-1) has its pole at s = 2: the lifted ensemble has its transition at beta = 2"}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("hopf_lift.json"), "w"), indent=1)
