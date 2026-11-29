"""(A) Breathing + Hecke: Fourier transform of the staircase fluctuation dN(k), eps = 0 versus eps > 0.
(B) Shape sector: scattering phase of the Laplacian on the modular surface SL2(Z)\\H (the shape space of
    flat tori).  phi(s) = sqrt(pi) Gamma(s-1/2) zeta(2s-1) / (Gamma(s) zeta(2s)); on s = 1/2 + i r it has
    modulus one, and the zeros rho = 1/2 + i gamma of zeta give poles at s = rho/2 = 1/4 + i gamma/2,
    i.e. resonances at r = gamma/2 - i/4.  Test: peaks of -d/dr arg phi(1/2+ir) at r = gamma/2.
"""
import json, math, sys
from pathlib import Path
import numpy as np
from mpmath import mp, zeta, gamma, zetazero, arg, mpf, sqrt, pi, diff

out = {}
# ---------- (A)
def levels(eps):
    s1, s2 = 1.3204, 1.0
    kmax = 16.0
    lo = -4 * math.log(kmax / math.sqrt(s2)) - 4
    hi = 2 * math.log(kmax / math.sqrt(s1)) + 3
    h = 0.02
    x = np.arange(lo, hi, h); M = len(x)
    H = np.diag(2 / h ** 2 + s1 * np.exp(x) + s2 * np.exp(-x / 2))
    H -= np.diag(np.ones(M - 1) / h ** 2, 1) + np.diag(np.ones(M - 1) / h ** 2, -1)
    lam = {2: math.log(2), 3: math.log(3), 4: math.log(2), 5: math.log(5), 7: math.log(7), 8: math.log(2),
           9: math.log(3), 11: math.log(11), 13: math.log(13)}
    for n, L in lam.items():
        a = math.log(n); m, f = divmod(a / h, 1.0); m = int(m)
        S = np.zeros((M, M))
        i = np.arange(M)
        j = i + m
        ok = j < M; S[i[ok], j[ok]] += 1 - f
        ok = j + 1 < M; S[i[ok], (j + 1)[ok]] += f
        H -= eps * L / math.sqrt(n) * (S + S.T)
    E = np.linalg.eigvalsh(H)
    k = np.sqrt(E[E > 0])
    return k[k < 15.0]

def fluct_spectrum(k, Ls):
    grid = np.linspace(4.0, 14.5, 8000)
    N = np.searchsorted(np.sort(k), grid)
    A = np.vstack([grid * np.log(grid), grid, np.ones_like(grid)]).T
    c, *_ = np.linalg.lstsq(A, N, rcond=None)
    dN = (N - A @ c) * np.hanning(len(grid))
    return np.array([abs(np.trapezoid(dN * np.exp(1j * L * grid), grid)) for L in Ls])

Ls = np.linspace(0.4, 16, 1600)
F0 = fluct_spectrum(levels(0.0), Ls)
F1 = fluct_spectrum(levels(0.3), Ls)
ratio = F1 / (F0 + 1e-12)
def at(L0, arr, w=0.06):
    m = (Ls > L0 - w) & (Ls < L0 + w)
    return float(arr[m].max())
med = float(np.median(F1))
out["(A) breathing+Hecke, |FT dN|"] = {
    "median eps=0.3": med,
    "at L=log n (eps=0 -> eps=0.3)": {str(n): [round(at(math.log(n), F0), 4), round(at(math.log(n), F1), 4)] for n in (2, 3, 5, 7)},
    "at L=12 log n (eps=0 -> eps=0.3)": {str(n): [round(at(12 * math.log(n), F0), 4), round(at(12 * math.log(n), F1), 4)] for n in (2, 3)},
    "control L=2.0, 4.5": [[round(at(2.0, F0), 4), round(at(2.0, F1), 4)], [round(at(4.5, F0), 4), round(at(4.5, F1), 4)]]}

# ---------- (B)
mp.dps = 20
def argphi(r):
    s = mpf(1) / 2 + 1j * r
    return arg(sqrt(pi) * gamma(s - mpf(1) / 2) * zeta(2 * s - 1) / (gamma(s) * zeta(2 * s)))
rs = [mpf(6) + mpf(j) / 50 for j in range(0, 451)]          # r in [6, 15]  -> gamma in [12, 30]
ph = [argphi(r) for r in rs]
# unwrap and differentiate
phu = np.unwrap(np.array([float(p) for p in ph]))
d = -np.gradient(phu, 0.02)
# local maxima of -dphase/dr
peaks = [float(rs[i]) for i in range(1, len(d) - 1) if d[i] > d[i - 1] and d[i] > d[i + 1]]
g = [float(zetazero(k).imag) / 2 for k in range(1, 6)]
out["(B) modular-surface scattering phase"] = {
    "peaks of -d arg phi/dr in [6,15]": [round(p, 3) for p in peaks],
    "gamma_n/2 for the first five zeros": [round(x, 3) for x in g],
    "peak heights": [round(float(d[i]), 3) for i in range(1, len(d) - 1) if d[i] > d[i - 1] and d[i] > d[i + 1]]}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("two_candidates.json"), "w"), indent=1)
