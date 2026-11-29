"""Even-parity phase of the inverted harmonic oscillator against the Riemann--Siegel theta.

Solve psi'' + (x^2 + 2E) psi = 0 (H = (p^2 - x^2)/2, energy E) with psi(0)=1, psi'(0)=0, using the
exact even solution in terms of confluent hypergeometric functions:
  psi(x) = exp(-i x^2/2) 1F1(1/4 - iE/2; 1/2; i x^2).
At large x, psi ~ A x^{-1/2} cos(x^2/2 + E log x + phi(E)).  The phase phi(E) is read off from psi and
psi' at a large x0 with the WKB form.  The test: phi(E) - arg Gamma(1/4 + iE/2) is affine in E
(second differences vanish), i.e. the even-parity phase equals the theta phase up to a constant and a
term linear in E, with no 1/E remainder.
"""
import json
from pathlib import Path
from mpmath import mp, mpf, mpc, hyp1f1, exp, log, arg, loggamma, sqrt, atan2, im, re, pi, diff

mp.dps = 30
import sys
x0 = mpf(sys.argv[1]) if len(sys.argv) > 1 else mpf(200)

def phase(E):
    E = mpf(E)
    f = lambda x: exp(-1j * x * x / 2) * hyp1f1(mpf(1) / 4 - 1j * E / 2, mpf(1) / 2, 1j * x * x)
    psi = f(x0); dpsi = diff(f, x0)
    # psi is real for real x; WKB: psi = A x^{-1/2} cos(S), S = x^2/2 + E log x + phi
    # dpsi/psi ~ -(x + E/x) tan(S) - 1/(2x)
    t = -(re(dpsi) / re(psi) + 1 / (2 * x0)) / (x0 + E / x0)
    S = atan2(t, 1)
    return S - (x0 * x0 / 2 + E * log(x0))

def theta_part(E):
    return im(loggamma(mpf(1) / 4 + 1j * mpf(E) / 2))

Es = [2, 4, 6, 8, 10, 12, 14]
rows = []
for E in Es:
    d = phase(E) - theta_part(E)
    d = (d + pi / 2) % pi - pi / 2   # the phase is defined modulo pi (cos sign)
    rows.append((E, d))
sec = [rows[i + 1][1] - 2 * rows[i][1] + rows[i - 1][1] for i in range(1, len(rows) - 1)]
out = {"phi - argGamma(1/4+iE/2) mod pi": [(E, mp.nstr(d, 12)) for E, d in rows],
       "second differences (0 means affine in E)": [mp.nstr(s, 6) for s in sec]}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("inverted_oscillator.json"), "w"), indent=1)
