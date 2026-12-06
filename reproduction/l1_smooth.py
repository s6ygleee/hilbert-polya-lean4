"""Numerical check of the limit-free norm identity (L1) with a smooth deconvolved test function.

Choose the transform of G as A(x) = B(x) e^{-|x|/2}, B a smooth even bump on [-2, 2]. Then
  F = P^{-1} G = FT(B)          (smooth, rapidly decaying; computed without zeros)
  G = FT(B e^{-|x|/2})          (decays like t^-2; summed over zeros + analytic density tail).
(L1): sum over all ordinates (both signs) G(gamma) = int F(t) m(t) dt,  m(t) = -tau_R(t/2) / (4 pi).
Left: first K zeros plus tail int_{gamma_K}^inf G(t) (1/2pi) log(t/2pi) dt, doubled for both signs.
Right: midpoint quadrature in t over [0, Tint], doubled (even integrand).
"""
import json, sys
import numpy as np
import mpmath as mp
mp.mp.dps = 20
xs = np.linspace(-2, 2, 20001); dx = xs[1] - xs[0]
B = np.where(np.abs(xs) < 2, np.exp(-1 / np.maximum(1e-300, 1 - (xs / 2) ** 2)), 0.0)
AB = B * np.exp(-np.abs(xs) / 2)
F = lambda t: float(np.sum(B * np.cos(t * xs)) * dx)
G = lambda t: float(np.sum(AB * np.cos(t * xs)) * dx)
gam = json.load(open('zeros300.json'))
K = len(gam); gK = gam[-1]
zsum = sum(G(g) for g in gam)
# density tail: G(t) = B(0)/t^2 + O(t^-4) beyond gamma_K (checked in tail_check.py), so the tail is
# int_{gamma_K}^inf B(0)/t^2 * log(t/2pi)/(2pi) dt, in closed form
B0 = float(B[len(B) // 2])
tail = B0 / (2 * np.pi) * (np.log(gK / (2 * np.pi)) + 1) / gK
lhs = 2 * (zsum + tail)

def dlogxi(w):
    return 1 / w + 1 / (w - 1) - mp.log(mp.pi) / 2 + mp.digamma(w / 2) / 2 + mp.zeta(w, derivative=1) / mp.zeta(w)
def m(t):
    s = mp.mpf(0.5) + 1j * mp.mpf(t) / 2
    return -float(mp.re(2 * (dlogxi(2 * s - 1) - dlogxi(2 * s)))) / (4 * np.pi)
Tint = float(sys.argv[1]) if len(sys.argv) > 1 else 80.0
step = 0.02
tq = (np.arange(int(Tint / step)) + 0.5) * step
rhs = 2 * float(sum(F(t) * m(t) for t in tq) * step)
out = {"K": K, "gamma_K": gK, "zero_sum_K": 2 * zsum, "density_tail": 2 * tail, "lhs": lhs,
       "rhs": rhs, "abs_diff": abs(lhs - rhs), "rel_diff": abs(lhs - rhs) / abs(lhs),
       "F_at_Tint": F(Tint), "G_at_gammaK": G(gK)}
print(json.dumps(out, indent=1))
json.dump(out, open('l1_smooth.json', 'w'), indent=1)
