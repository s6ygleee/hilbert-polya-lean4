"""three candidate sign mechanisms for the absorption sign of the zeta prime echoes.

(1) mirror holonomy: sign = Galois character chi(p); chi(p) = +1 on split primes (density 1/2),
    so a uniform -1 is impossible.  Check: fraction of primes p<=X with chi_-4(p) = -1.
(2) fermion statistics (exclusion): Z_F = prod (1 + p^-s) = zeta(s)/zeta(2s);
    -Z_F'/Z_F = sum Lambda(n) n^-s - 2 sum Lambda(n) n^-2s : absorption for zeta at 2s (line beta=1/4).
(3) rotor phase pi per prime step: weight e^{i pi Omega(n)} = liouville(n);
    Z_R = sum liouville(n) n^-s = zeta(2s)/zeta(s);
    -Z_R'/Z_R = -sum Lambda(n) n^-s + 2 sum Lambda(n) n^-2s : absorption for zeta(s) itself,
    on its critical line at beta = 1/2.
Each identity is checked through the log-derivative coefficients of the Dirichlet series.
"""
import json
from math import log


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def mangoldt(n):
    f = factor(n)
    return log(next(iter(f))) if len(f) == 1 else 0.0


NMAX = 400
sqfree = [0] + [1 if all(e == 1 for e in factor(n).values()) else 0 for n in range(1, NMAX + 1)]   # fermions
liou = [0] + [(-1) ** sum(factor(n).values()) for n in range(1, NMAX + 1)]                         # rotor pi


def logder(a):
    c = [0.0] * (NMAX + 1)
    for n in range(2, NMAX + 1):
        c[n] = a[n] * log(n) - sum(a[d] * c[n // d] for d in range(2, n) if n % d == 0)
    return c


cF, cR = logder(sqfree), logder(liou)


def pred_F(n):   # Lambda(n) - 2 Lambda(sqrt n) [n square]
    r = mangoldt(n)
    m = int(round(n ** 0.5))
    if m * m == n and m > 1:
        r -= 2 * mangoldt(m)
    return r


def pred_R(n):   # -Lambda(n) + 2 Lambda(sqrt n) [n square]
    return -pred_F(n)


primes = [p for p in range(3, 20001) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
out = {
    "(1) mirror: fraction of odd primes <= 2e4 with chi_-4(p) = +1 (cannot flip)": round(sum(1 for p in primes if p % 4 == 1) / len(primes), 4),
    "(2) fermion: max |c_F(n) - [Lambda(n) - 2 Lambda(sqrt n)]|": max(abs(cF[n] - pred_F(n)) for n in range(2, NMAX + 1)),
    "(3) rotor pi: max |c_R(n) - [-Lambda(n) + 2 Lambda(sqrt n)]|": max(abs(cR[n] - pred_R(n)) for n in range(2, NMAX + 1)),
    "(3) rotor: c_R(p) for p=2,3,5,7 (should be -log p)": [round(cR[p], 6) for p in [2, 3, 5, 7]],
}
print(json.dumps(out, indent=1))
json.dump(out, open(__file__.replace("three_candidates.py", "three_candidates.json"), "w"), indent=1)
