"""The Hilbert-Polya norm from the shape sector: jump of the continued Wigner time delay.

phi(s) = xi(2s-1)/xi(2s) is the scattering matrix of the cusp of PSL2(Z)\\H.  Its logarithmic derivative
phi'/phi(s) = 2 xi'/xi(2s-1) - 2 xi'/xi(2s).  Across the resonance line Re s = 1/4 only the second term jumps:
J_sigma(r) = Re phi'/phi(1/4+sigma+ir) - Re phi'/phi(1/4-sigma+ir) -> -2pi sum_{Re rho=1/2} m delta(r - gamma/2).
(1) integral of J_sigma over [gamma_k/2 - 1/4, gamma_k/2 + 1/4] -> -2pi, and over gaps -> 0;
(2) the time delay on the physical line, tau(r) = -d/dr arg phi(1/2+ir), equals the Poisson smoothing of
    width 1/4 of 2pi sum delta(r-gamma/2) plus a smooth Gamma part: check tau minus that sum is smooth.
"""
import json
from pathlib import Path
from mpmath import mp, mpf, zeta, digamma, log, pi, re, quad, zetazero, arg, gamma, sqrt

mp.dps = 15
def dxi(w):  # xi'/xi
    return -log(pi) / 2 + digamma(w / 2) / 2 + zeta(w, derivative=1) / zeta(w)
def dphi(s):
    return 2 * dxi(2 * s - 1) - 2 * dxi(2 * s)
def J(r, sig):
    return re(dphi(mpf(1) / 4 + sig + 1j * r)) - re(dphi(mpf(1) / 4 - sig + 1j * r))

g = [zetazero(k).imag / 2 for k in (1, 2, 3)]
rows = []
for sig in (mpf("0.05"), mpf("0.015"), mpf("0.005")):
    row = {"sigma": float(sig)}
    for k, c in enumerate(g, 1):
        v = quad(lambda r: J(r, sig), [c - 0.25, c - 0.02, c, c + 0.02, c + 0.25])
        row[f"int near gamma_{k}/2, divided by -2pi"] = float(v / (-2 * pi))
    gap = quad(lambda r: J(r, sig), [g[0] + 0.8, (g[0] + g[1]) / 2, g[1] - 0.8])
    row["int over a gap / -2pi"] = float(gap / (-2 * pi))
    rows.append(row)

# (2) time delay minus the width-1/4 Lorentzians of the zeros
zs = [float(zetazero(k).imag) / 2 for k in range(1, 40)]
def tau(r):
    h = mpf("1e-5")
    a1 = arg(sqrt(pi) * gamma(mpf(1) / 2 + 1j * (r + h) - mpf(1) / 2) * zeta(2j * (r + h)) / (gamma(mpf(1) / 2 + 1j * (r + h)) * zeta(1 + 2j * (r + h))))
    a0 = arg(sqrt(pi) * gamma(mpf(1) / 2 + 1j * (r - h) - mpf(1) / 2) * zeta(2j * (r - h)) / (gamma(mpf(1) / 2 + 1j * (r - h)) * zeta(1 + 2j * (r - h))))
    return -float((a1 - a0) / (2 * h))
def lor(r):
    return sum(2 * 0.25 / ((r - c) ** 2 + 0.0625) + 2 * 0.25 / ((r + c) ** 2 + 0.0625) for c in zs)
res = []
for j in range(0, 41):
    r = 6.0 + j * 0.15
    res.append((round(r, 2), round(tau(r), 4), round(lor(r), 4), round(tau(r) - lor(r), 4)))
out = {"(1) jump at Re s = 1/4": rows,
       "(2) r, time delay, Lorentzian sum, difference (should be smooth)": res}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("shape_jump.json"), "w"), indent=1)
