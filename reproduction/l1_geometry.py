"""Proposition prop:L1 with the scattering coefficient computed from the geometry alone (no zeta).

Primary result: lhs_geometry_by_parts (integral taken by parts against the phase, no numerical
differentiation); 2026-12-02: 0.0169963 vs zero side 0.0169991 (rel 1.7e-4). lhs_geometry_no_zeta
differentiates the phase on the grid and is kept only as a diagnostic (finite-difference error at the
sharp resonance peaks, rel 4.9e-3).

Left side of (L1): (1/4pi) int F(t) (-tau_R(t/2)) dt with
  tau_R(k) = d/dk arg S(k) - 1/(1/4 + k^2),
where S(k) is the scattering coefficient of the shape waves computed by Hejhal collocation on
PSL2(Z)\H (as in shape_scattering_sim.py, no zeta), and -1/(1/4+k^2) is d/dk arg((s-1)/s), s = 1/2+ik.
Test function: A(x) = B(x) e^{-|x|/2}, B(x) = exp(-1/(1-(x/L)^2)) on [-L, L], L = 8 by default, so that
F = FT(B) is negligible beyond t = 30 (k = 15).
Right side: sum over zeros of G = FT(A): first 300 zeros (zeros300.json) + analytic density tail
int_{gamma_300}^inf (B(0)/t^2) log(t/2pi)/(2pi) dt, doubled for both signs.
Control: the same integral with tau_R evaluated from the zeta formula on the same grid (zeta used only
for this comparison), which separates the collocation error from the truncation error.
usage: python l1_geometry.py [M] [dk] [kmax] [L]
The collocation is accurate to 1e-7 in the time delay for k <= 12 and loses accuracy beyond k ~ 16 in
double precision (l1_geometry_diag.py); the default kmax = 15 with L = 8 keeps F(2 kmax) negligible.
"""
import json, sys, math, cmath
from pathlib import Path
import numpy as np
import mpmath as mp

M = int(sys.argv[1]) if len(sys.argv) > 1 else 16
dk = float(sys.argv[2]) if len(sys.argv) > 2 else 0.01
kmax = float(sys.argv[3]) if len(sys.argv) > 3 else 15.0
L = float(sys.argv[4]) if len(sys.argv) > 4 else 8.0
ZETA_CONTROL = not (len(sys.argv) > 5 and sys.argv[5] == 'nozeta')
Y0 = 0.42
Q = 2 * M + 4
HERE = Path(__file__).parent

# ---- Hejhal collocation (identical to shape_scattering_sim.py) ----
def reduce(z):
    for _ in range(100):
        z = complex(z.real - round(z.real), z.imag)
        if abs(z) < 1 - 1e-14:
            z = -1 / z
        else:
            break
    return complex(abs(z.real), z.imag)

pts = [(complex((j + 0.5) / (2 * Q), Y0), reduce(complex((j + 0.5) / (2 * Q), Y0))) for j in range(Q)]
T = np.linspace(0.0, 6.0, 6001)

def Kir(r, x):
    x = np.atleast_1d(x)[:, None]
    f = np.exp(-x * np.cosh(T)[None, :]) * np.cos(r * T)[None, :]
    return np.trapezoid(f, T, axis=1)

def basis_row(z, r):
    s = 0.5 + 1j * r
    y, x = z.imag, z.real
    n = np.arange(1, M + 1)
    k = Kir(r, 2 * np.pi * n * y)
    row = np.concatenate(([y ** (1 - s)], math.exp(math.pi * r / 2) * math.sqrt(y) * k * np.cos(2 * np.pi * n * x)))
    return row, y ** s

def S_of_r(r):
    A, b = [], []
    for z, zs in pts:
        rz, cz = basis_row(z, r)
        rs, cs = basis_row(zs, r)
        A.append(rz - rs); b.append(-(cz - cs))
    sol, *_ = np.linalg.lstsq(np.array(A), np.array(b), rcond=None)
    return sol[0]

# ---- geometric time delay on the grid k_i = (i + 1/2) dk ----
ks = (np.arange(int(round(kmax / dk))) + 0.5) * dk
ph = np.unwrap(np.array([cmath.phase(S_of_r(float(k))) for k in ks]))
tauS = np.gradient(ph, dk)
tauR_geo = tauS - 1.0 / (0.25 + ks ** 2)

# ---- zeta control on the same grid ----
mp.mp.dps = 20
def dlogxi(w):
    return 1 / w + 1 / (w - 1) - mp.log(mp.pi) / 2 + mp.digamma(w / 2) / 2 + mp.zeta(w, derivative=1) / mp.zeta(w)
def tauR_zeta(k):
    s = mp.mpf(0.5) + 1j * mp.mpf(k)
    return float(mp.re(2 * (dlogxi(2 * s - 1) - dlogxi(2 * s))))
tauR_z = np.array([tauR_zeta(float(k)) for k in ks]) if ZETA_CONTROL else None

# ---- test function ----
xs = np.linspace(-L, L, 80001); dx = xs[1] - xs[0]
B = np.where(np.abs(xs) < L, np.exp(-1 / np.maximum(1e-300, 1 - (xs / L) ** 2)), 0.0)
AB = B * np.exp(-np.abs(xs) / 2)
F = lambda t: float(np.sum(B * np.cos(t * xs)) * dx)
G = lambda t: float(np.sum(AB * np.cos(t * xs)) * dx)
ts = 2 * ks; dt = 2 * dk
Fv = np.array([F(t) for t in ts])
# (1/4pi) int_R F(t) (-tau_R(t/2)) dt = 2 * (1/4pi) int_0^inf ..., midpoint rule in t
lhs_geo = 2 * float(np.sum(Fv * (-tauR_geo)) * dt) / (4 * np.pi)
lhs_zeta = 2 * float(np.sum(Fv * (-tauR_z)) * dt) / (4 * np.pi) if ZETA_CONTROL else None
# integration by parts, no numerical differentiation of the phase:
# (1/4pi) int_R F(t)(-tau_R(t/2)) dt = (1/pi) int_0^inf F'(t) argR(t/2) dt, argR(0) = 0, F(T) ~ 0
argR = ph + (np.pi - 2 * np.arctan(2 * ks))
argR = argR - 2 * np.pi * np.round(argR[0] / (2 * np.pi))
dF = lambda t: float(-np.sum(B * xs * np.sin(t * xs)) * dx)
dFv = np.array([dF(t) for t in ts])
lhs_geo_parts = float(np.sum(dFv * argR) * dt) / np.pi

gam = json.load(open(HERE / 'zeros300.json'))
gK = gam[-1]
B0 = math.exp(-1)
tail = B0 / (2 * np.pi) * (math.log(gK / (2 * np.pi)) + 1) / gK
rhs = 2 * (sum(G(g) for g in gam) + tail)

out = {"M": M, "dk": dk, "kmax": kmax, "L": L,
       "lhs_geometry_no_zeta": lhs_geo, "lhs_geometry_by_parts": lhs_geo_parts, "lhs_zeta_control_same_grid": lhs_zeta, "rhs_zero_side": rhs,
       "rel_geometry_vs_zeros": abs(lhs_geo - rhs) / abs(rhs), "rel_parts_vs_zeros": abs(lhs_geo_parts - rhs) / abs(rhs),
       "rel_geometry_vs_zeta_control": (abs(lhs_geo - lhs_zeta) / abs(lhs_zeta)) if ZETA_CONTROL else None,
       "max_abs_tau_difference": float(np.max(np.abs(tauR_geo - tauR_z))) if ZETA_CONTROL else None,
       "F_at_tmax_over_F0": F(2 * kmax) / F(0.0)}
print(json.dumps(out, indent=1))
json.dump(out, open(HERE / 'l1_geometry.json', 'w'), indent=1)
