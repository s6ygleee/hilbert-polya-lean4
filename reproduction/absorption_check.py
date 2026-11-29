"""Quantization condition of the absorption realization at the first zeros.

Dilation eigenfunctions psi_E(A) = A^{s/2}, s = 1/2 + iE. The Hecke-averaged / circle-heat-trace
functional  l(psi) = int_0^inf psi(A) (theta(A)-1)/2 dA/A  equals pi^{-s/2} Gamma(s/2) zeta(s)
(Riemann). The eigenvalue condition l(psi_E) = 0 therefore holds exactly at zeta zeros; the
Gamma factor never vanishes. Check |l(psi_E)| at E = gamma_k (k = 1..5) against off-zero values.
"""
import json
from mpmath import mp, mpf, mpc, zetazero, pi, gamma, zeta, quad, exp, inf, nsum

mp.dps = 25


def ell(s):
    th = lambda t: nsum(lambda n: exp(-pi * n * n * t), [1, inf])
    return -1 / s - 1 / (1 - s) + quad(lambda t: th(t) * (t ** (s / 2) + t ** ((1 - s) / 2)) / t, [1, inf])


rows = []
for k in range(1, 6):
    g = zetazero(k).imag
    on = abs(ell(mpc(0.5, g)))
    off = abs(ell(mpc(0.5, g + mpf("0.5"))))
    rows.append({"k": k, "gamma_k": mp.nstr(g, 12), "|l(psi)| at gamma_k": mp.nstr(on, 3),
                 "|l(psi)| at gamma_k+0.5": mp.nstr(off, 3)})
    print(rows[-1])
json.dump(rows, open(__file__.replace("absorption_check.py", "absorption_check.json"), "w"), indent=1)
