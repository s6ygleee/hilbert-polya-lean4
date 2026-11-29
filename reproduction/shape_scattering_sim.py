"""Virtual experiment: scattering of shape waves on the modular surface, computed from geometry only.

No zeta function and no list of zeros is used.  The even scattering solution is expanded in the cusp,
   psi(x+iy) = y^s + S y^{1-s} + sum_{n=1}^M b_n sqrt(y) K_{ir}(2 pi n y) cos(2 pi n x),   s = 1/2 + i r,
and the unknowns S, b_n are fixed by automorphy (Hejhal's collocation): for points z_j below the
fundamental domain, psi(z_j) = psi(z_j^*) with z_j^* the PSL2(Z)-reduction of z_j.
Outputs: (1) S(r) against phi(s) = xi(2s-1)/xi(2s) at a few r (the only place zeta appears is this check);
(2) the time delay -d/dr arg S on rmin <= r <= rmax and its local maxima, to be compared with gamma_n/2.
usage: python shape_scattering_sim.py M step rmin rmax
"""
import json, sys, math, cmath
from pathlib import Path
import numpy as np
from mpmath import mp, mpf

mp.dps = 25
M = int(sys.argv[1]) if len(sys.argv) > 1 else 12
step = float(sys.argv[2]) if len(sys.argv) > 2 else 0.05
rmin = float(sys.argv[3]) if len(sys.argv) > 3 else 6.0
rmax = float(sys.argv[4]) if len(sys.argv) > 4 else 13.0
Y0 = 0.42
Q = 2 * M + 4

def reduce(z):
    # pull z into the standard fundamental domain |Re z| <= 1/2, |z| >= 1
    for _ in range(100):
        z = complex(z.real - round(z.real), z.imag)
        if abs(z) < 1 - 1e-14:
            z = -1 / z
        else:
            break
    return complex(abs(z.real), z.imag)   # even sector: fold x -> |x|

pts = []
for j in range(Q):
    x = (j + 0.5) / (2 * Q)
    z = complex(x, Y0)
    zs = reduce(z)
    pts.append((z, zs))

T = np.linspace(0.0, 6.0, 6001)
def Kir(r, x):
    # K_{ir}(x) = int_0^inf exp(-x cosh t) cos(r t) dt, x > 0 (vectorized in x)
    x = np.atleast_1d(x)[:, None]
    f = np.exp(-x * np.cosh(T)[None, :]) * np.cos(r * T)[None, :]
    return np.trapezoid(f, T, axis=1)

def basis_row(z, r):
    s = 0.5 + 1j * r
    y = z.imag; x = z.real
    n = np.arange(1, M + 1)
    k = Kir(r, 2 * np.pi * n * y)
    scale = math.exp(math.pi * r / 2)
    row = np.concatenate(([y ** (1 - s)], scale * math.sqrt(y) * k * np.cos(2 * np.pi * n * x)))
    return row, y ** s

def S_of_r(r):
    A = []; bvec = []
    for z, zs in pts:
        rz, cz = basis_row(z, r)
        rs, cs = basis_row(zs, r)
        A.append(rz - rs); bvec.append(-(cz - cs))
    A = np.array(A); bvec = np.array(bvec)
    sol, *_ = np.linalg.lstsq(A, bvec, rcond=None)
    res = np.linalg.norm(A @ sol - bvec) / np.linalg.norm(bvec)
    return sol[0], res

out = {"M": M, "Y0": Y0, "collocation points": Q}
# (1) check against phi (zeta used only here, for comparison)
from mpmath import zeta, gamma, pi as mpi
def phi(r):
    s = mpf(1) / 2 + 1j * r
    xi = lambda w: mpi ** (-w / 2) * gamma(w / 2) * zeta(w)
    return complex(xi(2 * s - 1) / xi(2 * s))
chk = []
for r in (3.0, 7.067, 9.0, 12.0):
    S, res = S_of_r(r)
    p = phi(r)
    chk.append({"r": r, "S (geometry)": [round(S.real, 6), round(S.imag, 6)], "phi (theory)": [round(p.real, 6), round(p.imag, 6)],
                "|S - phi|": float(abs(S - p)), "residual": float(res)})
out["(1) S vs phi"] = chk
# (2) time delay from geometry
rs = np.arange(rmin, rmax + 1e-9, step)
ph = []
for r in rs:
    S, _ = S_of_r(float(r))
    ph.append(cmath.phase(S))
ph = np.unwrap(np.array(ph))
tau = -np.gradient(ph, step)
peaks = [round(float(rs[i]), 3) for i in range(1, len(tau) - 1) if tau[i] > tau[i - 1] and tau[i] > tau[i + 1]]
out["(2) peaks of -d arg S/dr (geometry only)"] = peaks
from mpmath import zetazero
out["gamma_n/2 in range (comparison only)"] = [round(float(zetazero(k).imag) / 2, 3) for k in range(1, 60) if rmin <= float(zetazero(k).imag) / 2 <= rmax]
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name(f"shape_scattering_sim_{rmin}_{rmax}.json"), "w"), indent=1)
