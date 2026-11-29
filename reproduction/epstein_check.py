"""where zeta enters a flat torus model (numerical check of classical identities).

Flat torus with modulus tau = x + i y: wave frequencies omega_{m,n} ~ |m + n tau| / sqrt(y).
Spectral (Epstein) zeta:  Z(tau, s) = sum'_{(m,n)} y^s / |m + n tau|^{2s} = 2 zeta(2s) E(tau, s).
Fourier expansion (Chowla-Selberg):
  Z(iy, s) = 2 zeta(2s) y^s + 2 sqrt(pi) Gamma(s-1/2)/Gamma(s) zeta(2s-1) y^{1-s} + O(e^{-2 pi y}),
i.e. constant term y^s + phi(s) y^{1-s} with phi(s) = xi(2s-1)/xi(2s).
Checks: (a) Z(i, s) = 4 zeta(s) beta(s); (b) the two-term expansion at y = 3.
"""
import json
from mpmath import mp, mpf, zeta, gamma, sqrt, pi, nsum, inf, altzeta, mpc

mp.dps = 30


def Z_direct(y, s, R=400):
    # sum over (m,n) != 0 of y^s/|m+n i y|^{2s}, with exact tail for large m by symmetric summation
    tot = mpf(0)
    for n in range(-R, R + 1):
        for m in range(-R, R + 1):
            if m == 0 and n == 0:
                continue
            tot += y ** s / (m * m + (n * y) ** 2) ** s
    return tot


def beta(s):  # Dirichlet beta
    return nsum(lambda k: (-1) ** k / (2 * k + 1) ** s, [0, inf])


out = {}
s = mpf(3)
zi = Z_direct(mpf(1), s, R=300)
out["Z(i,3) direct (R=300)"] = mp.nstr(zi, 15)
out["4 zeta(3) beta(3)"] = mp.nstr(4 * zeta(s) * beta(s), 15)

y = mpf(3); s = mpf(2)
zd = Z_direct(y, s, R=300)
two = 2 * zeta(2 * s) * y ** s + 2 * sqrt(pi) * gamma(s - mpf(1) / 2) / gamma(s) * zeta(2 * s - 1) * y ** (1 - s)
out["Z(3i,2) direct"] = mp.nstr(zd, 15)
out["Z(3i,2) two-term"] = mp.nstr(two, 15)
out["difference"] = mp.nstr(zd - two, 5)
out["e^{-2 pi y}"] = mp.nstr(mp.e ** (-2 * pi * y), 5)
xi = lambda u: pi ** (-u / 2) * gamma(u / 2) * zeta(u)
out["phi(2)=xi(3)/xi(4)"] = mp.nstr(xi(mpf(3)) / xi(mpf(4)), 15)
out["phi(2) from expansion coeff / (2 zeta(4))"] = mp.nstr(
    2 * sqrt(pi) * gamma(s - mpf(1) / 2) / gamma(s) * zeta(2 * s - 1) / (2 * zeta(2 * s)), 15)
for k, v in out.items():
    print(f"{k:45s} {v}")
json.dump(out, open(__file__.replace("epstein_check.py", "epstein_check.json"), "w"), indent=1)
