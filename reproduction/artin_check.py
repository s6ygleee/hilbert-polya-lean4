"""removing L(s, chi_-4) by the mirror reflection of the square torus (Artin formalism).

Upstairs: self-similar sublattices of the square torus = ideals of Z[i]; count a(n) by brute
force (). Their log-derivative coefficients Lambda_K(n) solve
    sum_{d|n} a(d) Lambda_K(n/d) = a(n) log n.
Mirror reflection (x,y)->(x,-y) = complex conjugation = the nontrivial element of Gal(Q(i)/Q).
Quotient orbits: one orbit of length log p for EVERY prime p, holonomy
    +1 (p = 1 mod 4: the two orbits pi, pi-bar are identified),
    -1 (p = 3 mod 4: the length-2 log p orbit upstairs covers it with monodromy = reflection),
     0-weight in the odd sector for the ramified prime 2.
Prediction: reflection-even trace Lambda_even(n) = Lambda(n)  (=> zeta exactly),
            reflection-odd  trace Lambda_odd(n)  = chi_-4(n) Lambda(n) (=> L(s, chi_-4)),
            and Lambda_even + Lambda_odd = Lambda_K (upstairs geometry).
"""
import json, sys
from math import log
from pathlib import Path
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
import importlib.util
spec = importlib.util.spec_from_file_location(
    "oc", Path(__file__).resolve().parent / "orbit_check.py")

NMAX = 300


def self_similar_count(n):
    cnt = 0
    for a in range(1, n + 1):
        if n % a:
            continue
        d = n // a
        for b in range(a):
            u, w = (a, 0), (b, d)
            g = lambda p, q: p[0] * q[0] + p[1] * q[1]
            while True:
                if g(w, w) < g(u, u):
                    u, w = w, u
                m = round(g(u, w) / g(u, u))
                if m == 0:
                    break
                w = (w[0] - m * u[0], w[1] - m * u[1])
            cnt += g(u, u) == g(w, w) and g(u, w) == 0
    return cnt


def chi4(m):
    return 0 if m % 2 == 0 else (1 if m % 4 == 1 else -1)


def mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            k = n
            while k % p == 0:
                k //= p
            return log(p) if k == 1 else 0.0
    return 0.0


a = [0] + [self_similar_count(n) for n in range(1, NMAX + 1)]       # geometry (upstairs)
LK = [0.0] * (NMAX + 1)
for n in range(2, NMAX + 1):                                        # Dirichlet log-derivative
    LK[n] = (a[n] * log(n) - sum(a[d] * LK[n // d] for d in range(2, n + 1) if n % d == 0 and d != n and n // d >= 2)
             - sum(a[d] * LK[n // d] for d in [n] if False)) / a[1]
# careful recursion: sum_{d|n} a(d) LK(n/d) = a(n) log n with a(1)=1, LK(1)=0
LK = [0.0] * (NMAX + 1)
for n in range(2, NMAX + 1):
    s = sum(a[d] * LK[n // d] for d in range(2, n) if n % d == 0)
    LK[n] = a[n] * log(n) - s

worst_total = worst_even = worst_odd = 0.0
for n in range(2, NMAX + 1):
    lam = mangoldt(n)
    even, odd = lam, chi4(n) * lam                                   # quotient-orbit prediction
    worst_total = max(worst_total, abs(LK[n] - (even + odd)))
out = {"NMAX": NMAX, "max |Lambda_K - (Lambda_even + Lambda_odd)|": worst_total,
       "quotient orbit lengths": "log p for every prime p (holonomy +1 split, -1 inert, ramified 2)",
       "even sector": "Lambda(n) -> zeta(s)", "odd sector": "chi_-4(n) Lambda(n) -> L(s, chi_-4)",
       "examples": [{"n": n, "a(n)": a[n], "Lambda_K": round(LK[n], 6),
                     "Lambda+chi*Lambda": round(mangoldt(n) * (1 + chi4(n)), 6)} for n in [2, 3, 4, 5, 9, 13, 25, 49]]}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("artin_check.json"), "w"), indent=1)
