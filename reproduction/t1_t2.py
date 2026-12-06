"""Euclidean route: heat trace of D^2 from the zeros and from the torus orbit data; Hankel positivity tests."""
import json, os, sys
import numpy as np
import mpmath as mp
mp.mp.dps = 30
zc = 'zeros300.json'
gam = np.array(json.load(open(zc)))                     # first 300 positive ordinates

def C_zeros(tau):
    return 2 * float(np.sum(np.exp(-tau * gam ** 2)))   # both signs

# von Mangoldt up to X
X = 200000
lam = np.zeros(X + 1)
sieve = np.ones(X + 1, dtype=bool); sieve[:2] = False
for p in range(2, X + 1):
    if sieve[p]:
        sieve[p * p::p] = False
        pk = p
        while pk <= X:
            lam[pk] = np.log(p); pk *= p
ns = np.nonzero(lam)[0]

def C_orbits(tau):
    tau = mp.mpf(tau)
    g = lambda x: mp.e ** (-x ** 2 / (4 * tau)) / mp.sqrt(4 * mp.pi * tau)
    pole = 2 * mp.e ** (tau / 4)
    arch = -g(0) * mp.log(mp.pi) + mp.quad(lambda t: mp.e ** (-tau * t ** 2) * mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)),
                                           [-mp.inf, 0, mp.inf]) / (2 * mp.pi)
    prime = 2 * mp.fsum(mp.mpf(lam[n]) / mp.sqrt(n) * g(mp.log(n)) for n in ns if mp.log(n) ** 2 / (4 * tau) < 200)
    return float(pole + arch - prime)

rows = []
for tau in [0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0]:
    a, b = C_zeros(tau), C_orbits(tau)
    rows.append({"tau": tau, "zeros_side": a, "orbit_side": b, "abs_diff": abs(a - b), "tail_bound_zeros": 2 * float(np.exp(-tau * gam[-1] ** 2)) * 50})
    print(json.dumps(rows[-1]), flush=True)
# T2: Hankel matrix from the orbit side only
taus = np.linspace(0.02, 0.6, 12)
H = np.array([[C_orbits(ti + tj) for tj in taus] for ti in taus])
ev = np.linalg.eigvalsh(H)
t2 = {"hankel_size": len(taus), "lambda_min": float(ev[0]), "lambda_max": float(ev[-1]),
      "relative_min": float(ev[0] / ev[-1])}
print(json.dumps(t2))
json.dump({"T1": rows, "T2": t2}, open('t1_t2.json', 'w'), indent=1)
