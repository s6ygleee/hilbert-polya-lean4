"""prime orbits of the square torus (pure geometry, no zeros as input).

A sublattice L of Z^2 of index n is 'self-similar' if L = c R Z^2 for a rotation R and scale c,
i.e. its reduced basis is orthogonal with equal lengths. Self-similar sublattices are exactly
alpha Z[i] (alpha in Z[i]\0), i.e. ideals of Z[i]; their count is a(n) = sum_{d|n} chi_{-4}(d).
Euler product: sum a(n) n^-s = zeta(s) L(s, chi_-4) = zeta_{Q(i)}(s).
Primitive orbits = prime ideals: norm p (p = 1 mod 4, two of them), p^2 (p = 3 mod 4), 2.
Hexagonal torus (tau = e^{2 pi i/3}): same with Z[omega], chi_{-3}.
"""
import json
from math import gcd, isqrt


def self_similar_count(n, hexagonal=False):
    """Brute force over HNF bases [[a,b],[0,d]] (rows = basis vectors (a,0)?? use columns)."""
    cnt = 0
    for a in range(1, n + 1):
        if n % a:
            continue
        d = n // a
        for b in range(a):
            # lattice basis v1 = (a, 0), v2 = (b, d) in Z^2 coordinates;
            # for hexagonal use Z[omega] coordinates: point (u, w) -> u + w*omega
            v1, v2 = (a, 0), (b, d)
            if hexagonal:
                # Gram matrix in Z[omega] with |1|^2=1, <1,omega>=-1/2, |omega|^2=1 (times 2 for integers)
                g = lambda p, q: 2 * p[0] * q[0] - p[0] * q[1] - p[1] * q[0] + 2 * p[1] * q[1]
            else:
                g = lambda p, q: p[0] * q[0] + p[1] * q[1]
            # Lagrange-Gauss reduction
            u, w = v1, v2
            while True:
                if g(w, w) < g(u, u):
                    u, w = w, u
                m = round(g(u, w) / g(u, u))
                if m == 0:
                    break
                w = (w[0] - m * u[0], w[1] - m * u[1])
            G = (g(u, u), g(u, w), g(w, w))
            if hexagonal:
                ok = G[0] == G[2] and 2 * abs(G[1]) == G[0]        # 60-degree equal vectors
            else:
                ok = G[0] == G[2] and G[1] == 0                    # orthogonal equal vectors
            cnt += ok
    return cnt


def chi4(m):
    return 0 if m % 2 == 0 else (1 if m % 4 == 1 else -1)


def chi3(m):
    return 0 if m % 3 == 0 else (1 if m % 3 == 1 else -1)


out = {"square": [], "hexagonal": []}
bad_sq = bad_hex = 0
for n in range(1, 301):
    sq = self_similar_count(n)
    th = sum(chi4(d) for d in range(1, n + 1) if n % d == 0)
    hx = self_similar_count(n, hexagonal=True)
    th3 = sum(chi3(d) for d in range(1, n + 1) if n % d == 0)
    bad_sq += sq != th
    bad_hex += hx != th3
    if n <= 30:
        out["square"].append((n, sq, th))
        out["hexagonal"].append((n, hx, th3))
out["n<=300 square mismatches vs sum chi_-4"] = bad_sq
out["n<=300 hexagonal mismatches vs sum chi_-3"] = bad_hex
# primitive orbits (prime ideals) up to norm 50 for the square torus
prim = []
for p in range(2, 51):
    if all(p % q for q in range(2, isqrt(p) + 1)):
        if p == 2:
            prim.append({"p": 2, "orbits": 1, "length": "log 2"})
        elif p % 4 == 1:
            prim.append({"p": p, "orbits": 2, "length": f"log {p}"})
        else:
            prim.append({"p": p, "orbits": 1, "length": f"2 log {p}"})
out["square primitive orbits (norm-length) p<=50"] = prim
print("square mismatches:", bad_sq, " hexagonal mismatches:", bad_hex)
print("first square counts (n, brute, sum chi4):", out["square"][:12])
json.dump(out, open(__file__.replace("orbit_check.py", "orbit_check.json"), "w"), indent=1)
