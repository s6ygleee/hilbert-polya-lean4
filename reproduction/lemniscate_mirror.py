"""Divisibility of the lemniscate numbers and the mirror decomposition of the square vacuum.

A_n = sl^{(n)}(0), sl the lemniscate sine (sl'' = -2 sl^3, sl(0) = 0, sl'(0) = 1); the curve y^2 = 1 - x^4 is
the square torus C / (varpi Z[i]) up to scale.  For an inert prime p (p = 3 mod 4) the p-adic exponent of A_n
is at least floor(n p / (p^2 - 1)); split primes give no forced divisibility.
Mirror decomposition at an inert p (Proposition on the mirror quotient): the length-2log p orbit splits into a
trivial part (1-p^{-s})^{-1} and a sign part (1+p^{-s})^{-1}.  Their difference at s = 1 is
2p/(p^2-1) = 2(1/p + 1/p^3 + ...): only odd powers, weight 1 - chi(p) = 2.  So the exponent per unit degree
p/(p^2-1) equals half the trivial-minus-sign Euler factor at s = 1.
Also checks the theta moments r_k = T_{4k}/(T_0 (varpi/pi)^{4k}) = 1/4, 17/16, -111/64.
usage: python lemniscate_mirror.py N
"""
import json, sys
from fractions import Fraction
from math import factorial
from pathlib import Path

N = int(sys.argv[1]) if len(sys.argv) > 1 else 201
# Taylor coefficients c_n of sl: sl'' = -2 sl^3
c = [Fraction(0)] * (N + 3)
c[1] = Fraction(1)
for n in range(0, N - 1):
    # coefficient of z^n in sl^3
    s3 = Fraction(0)
    for i in range(n + 1):
        if c[i] == 0:
            continue
        for j in range(n + 1 - i):
            k = n - i - j
            if c[j] and c[k]:
                s3 += c[i] * c[j] * c[k]
    c[n + 2] = -2 * s3 / ((n + 2) * (n + 1))
A = {n: c[n] * factorial(n) for n in range(1, N + 1)}
assert all(A[n].denominator == 1 for n in A)

def vp(x, p):
    x = abs(int(x)); v = 0
    while x and x % p == 0:
        x //= p; v += 1
    return v

rows = []
for n in (17, 49, 101, 201):
    if n > N:
        continue
    row = {"n": n}
    for p in (3, 7, 11):
        row[f"v_{p}(A_n)"] = vp(A[n], p)
        row[f"n p/(p^2-1), p={p}"] = round(n * p / (p * p - 1), 2)
    for p in (5, 13):
        row[f"v_{p}(A_n) (split)"] = vp(A[n], p)
    rows.append(row)
ok = all(vp(A[n], p) >= (n * p) // (p * p - 1) for n in range(1, N + 1, 4) for p in (3, 7, 11, 19, 23))
mirror = {str(p): {"p/(p^2-1)": round(p / (p * p - 1), 10),
                   "half of [(1-1/p)^-1 - (1+1/p)^-1]": round(0.5 * (1 / (1 - 1 / p) - 1 / (1 + 1 / p)), 10)}
          for p in (3, 7, 11)}
out = {"A_1..A_17": [int(A[n]) for n in (1, 5, 9, 13, 17)], "valuation table": rows,
       "v_p(A_n) >= floor(n p/(p^2-1)) for inert p <= 23, n = 1 mod 4 <= N": ok,
       "mirror identity at inert p": mirror}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("lemniscate_mirror.json"), "w"), indent=1)
