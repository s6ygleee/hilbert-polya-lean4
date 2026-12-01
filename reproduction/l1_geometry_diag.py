"""Diagnose the collocation error of l1_geometry.py: |S - phi| and the time-delay error along k."""
import sys, cmath, math
import numpy as np
import mpmath as mp
sys.argv = ['x', '16', '0.01', '0.02']           # import the solver without running the long loops
src = open('l1_geometry.py', encoding='utf-8').read()
src = src.split('# ---- geometric time delay')[0]
exec(src)
mp.mp.dps = 20
def phi(k):
    s = mp.mpf(1) / 2 + 1j * mp.mpf(k)
    xi = lambda w: mp.pi ** (-w / 2) * mp.gamma(w / 2) * mp.zeta(w)
    return complex(xi(2 * s - 1) / xi(2 * s))
for k in [0.005, 0.05, 0.2, 0.5, 1, 2, 4, 8, 12, 16, 19, 20, 20.5, 21]:
    S = S_of_r(k); p = phi(k)
    h = 1e-3
    dS = (cmath.phase(S_of_r(k + h) / S_of_r(k - h))) / (2 * h)
    dp = (cmath.phase(phi(k + h) / phi(k - h))) / (2 * h)
    print(f"k={k:6.3f} |S-phi|={abs(S - p):.2e}  tau_S={dS: .5f} tau_phi={dp: .5f} diff={dS - dp: .2e}", flush=True)
