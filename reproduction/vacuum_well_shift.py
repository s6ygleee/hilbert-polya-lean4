"""First-order shift of the shape resonances under a weak well concentrated at the square vacuum.

The code evaluates the upper pole s0 = rho/2.  The paper uses the outgoing lower-half-plane
pole conjugate(s0) = conjugate(rho)/2; all absolute shifts reported here are unchanged by
conjugation.  Resonant state u0 = Res_{s0} E(z,s)
= r0 E(z,1-s0), r0 = Res_{s0} phi = xi(rho-1) / (2 xi'(rho)).  Maass-Selberg normalization with
phi(1-s0) = 0 gives the regularized norm int u0^2 = r0.  For V = v delta_i (a contact well at the
vacuum tau = i) first-order perturbation gives Delta lambda = v u0(i)^2 / r0 = v r0 E(i,1-s0)^2, and with
lambda = s(1-s), Delta s0 = v r0 E(i,1-s0)^2 / (1 - 2 s0).
E(i,s) = 2 zeta(s) L(s,chi_-4) / zeta(2s).
Asymptotic realization requires |Delta s0| -> 0 as gamma -> infinity.  We report
|r0|, |E(i,1-s0)|^2 and |Delta s0| / v for the first zeros.
usage: python vacuum_well_shift.py K
"""
import json, sys
from pathlib import Path
from mpmath import mp, mpf, zeta, zetazero, gamma, pi, diff, fabs, log

mp.dps = 30
K = int(sys.argv[1]) if len(sys.argv) > 1 else 60

def xi(s):
    return pi ** (-s / 2) * gamma(s / 2) * zeta(s)

def Lchi(s):
    return mpf(4) ** (-s) * (zeta(s, mpf(1) / 4) - zeta(s, mpf(3) / 4))

def E_i(s):
    return 2 * zeta(s) * Lchi(s) / zeta(2 * s)

rows = []
for k in list(range(1, 11)) + list(range(20, K + 1, 10)):
    rho = zetazero(k)
    s0 = rho / 2
    dxi = pi ** (-rho / 2) * gamma(rho / 2) * zeta(rho, derivative=1)
    r0 = xi(rho - 1) / (2 * dxi)
    e = E_i(1 - s0)
    ds = r0 * e ** 2 / (2 * s0 - 1)
    g = float(rho.imag)
    rows.append({"k": k, "gamma": round(g, 4), "|r0|": float(fabs(r0)), "|E(i,1-s0)|^2": float(fabs(e) ** 2),
                 "|Delta s0|/v": float(fabs(ds)), "gamma*|Delta s0|/v": float(g * fabs(ds))})
out = {"rows": rows}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("vacuum_well_shift.json"), "w"), indent=1)
