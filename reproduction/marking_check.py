"""sign (absorption) mechanism from the Q-lattice marking / torsion structure.

Points of exact order n on the torus T^2 = R^2/Z^2 (invertible level-n markings):
  J2(n) = #{x in (Z/n)^2 : order(x) = n} = n^2 prod_{p|n} (1 - p^-2)     (Jordan totient)
  sum_n J2(n) n^{-s} = zeta(s-2)/zeta(s)
Log-derivative: -Z'/Z = sum Lambda(n) n^{2-s} - sum Lambda(n) n^{-s}:
  the prime echoes of zeta(s) enter with the NEGATIVE (absorption) sign, inside ONE positive
  partition function (weights J2(n) >= 0), the sign coming from Moebius inclusion-exclusion
  (exact order = all torsion minus lower orders).
Checks: brute-force exact-order counts, Dirichlet series at s = 5, log-derivative coefficients.
"""
import json
from math import gcd, log
from mpmath import mp, zeta, mpf

mp.dps = 20
NMAX = 150


def exact_order_count(n):
    c = 0
    for a in range(n):
        for b in range(n):
            # order of (a/n, b/n) in R^2/Z^2 is n / gcd(a, b, n)
            if gcd(gcd(a, b), n) == 1:
                c += 1
    return c


def J2(n):
    r, m, p = n * n, n, 2
    while p * p <= m:
        if m % p == 0:
            r = r * (p * p - 1) // (p * p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        r = r * (m * m - 1) // (m * m)
    return r


bad = sum(1 for n in range(1, NMAX + 1) if exact_order_count(n) != J2(n))
S = sum(mpf(J2(n)) / mpf(n) ** 5 for n in range(1, 20001))
target = zeta(3) / zeta(5)


def mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            k = n
            while k % p == 0:
                k //= p
            return log(p) if k == 1 else 0.0
    return 0.0


# log-derivative coefficients c(n) of -Z'/Z for Z = sum J2(n) n^-s:  sum_{d|n} J2(d) c(n/d) = J2(n) log n
c = [0.0] * (NMAX + 1)
for n in range(2, NMAX + 1):
    c[n] = J2(n) * log(n) - sum(J2(d) * c[n // d] for d in range(2, n) if n % d == 0)
worst = max(abs(c[n] - mangoldt(n) * (n * n - 1)) for n in range(2, NMAX + 1))
out = {"n<=150 brute-force exact-order count == J2(n) mismatches": bad,
       "sum_{n<=2e4} J2(n) n^-5": mp.nstr(S, 12), "zeta(3)/zeta(5)": mp.nstr(target, 12),
       "max |c(n) - Lambda(n)(n^2 - 1)|  (emission n^2 minus absorption 1)": worst,
       "examples c(p)": {p: round(c[p], 6) for p in [2, 3, 5, 7]},
       "Lambda(p)(p^2-1)": {p: round(mangoldt(p) * (p * p - 1), 6) for p in [2, 3, 5, 7]}}
print(json.dumps(out, indent=1))
json.dump(out, open(__file__.replace("marking_check.py", "marking_check.json"), "w"), indent=1)
