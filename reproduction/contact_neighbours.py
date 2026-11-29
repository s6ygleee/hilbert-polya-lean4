"""Neighbouring-resonance part of the contact-well denominator.

For the contact well, the perturbed resonance satisfies s - s_n = -a_n/(v^{-1} + b_n(s)), with
G^ren_s(i,i) = a_n/(s - s_n) + b_n(s).  The Mittag-Leffler expansion of G^ren in s splits b_n(s_n) into
  local part  -(1/pi) psi(s_n) (the identity and the elliptic element S both fix i),  the neighbouring resonances  S_n = sum_{m != n} a_m/(s_n - s_m),
  the Maass cusp forms, and a constant.
Here a_m = r_m E(i, 1 - s_m)^2/(1 - 2 s_m) is the first-order coefficient (v = 1), s_m = rho_m/2, and both
s_m and its conjugate are included.  We compare |S_n| with |psi(s_n)|/pi for the first zeros.
usage: python contact_neighbours.py K N   (K zeros in the sum, report n <= N)
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, mpc, zeta, zetazero, gamma, pi, digamma, fabs, conj

mp.dps = 20
K = int(sys.argv[1]) if len(sys.argv) > 1 else 120
N = int(sys.argv[2]) if len(sys.argv) > 2 else 40
def xi(s): return pi ** (-s / 2) * gamma(s / 2) * zeta(s)
def Lchi(s): return mpf(4) ** (-s) * (zeta(s, mpf(1) / 4) - zeta(s, mpf(3) / 4))
def E_i(s): return 2 * zeta(s) * Lchi(s) / zeta(2 * s)
S, A = [], []
for k in range(1, K + 1):
    rho = zetazero(k); s = rho / 2
    r = xi(rho - 1) / (2 * pi ** (-rho / 2) * gamma(rho / 2) * zeta(rho, derivative=1))
    a = r * E_i(1 - s) ** 2 / (2 * s - 1)
    S.append(s); A.append(a)
# include conjugate resonances
poles = [(S[k], A[k]) for k in range(K)] + [(conj(S[k]), conj(A[k])) for k in range(K)]
rows = []
for n in list(range(1, 11)) + list(range(15, N + 1, 5)):
    sn = S[n - 1]
    Sn = sum(a / (sn - s) for j, (s, a) in enumerate(poles) if j != n - 1)
    loc = digamma(sn) / pi
    rows.append({"n": n, "gamma": round(float(2 * sn.imag), 3), "|a_n|": float(fabs(A[n - 1])),
                 "|S_n| (neighbours)": float(fabs(Sn)), "|psi(s_n)|/pi (local)": float(fabs(loc)),
                 "ratio": round(float(fabs(Sn) / fabs(loc)), 4)})
out = {"K": K, "rows": rows, "max ratio": max(r["ratio"] for r in rows)}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("contact_neighbours.json"), "w"), indent=1)
