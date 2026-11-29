"""torus origin of the archimedean and pole terms (Riemann's theta representation).

Circle factor of the torus: Laplacian heat trace theta(t) = sum_{n in Z} e^{-pi n^2 t}.
Riemann: xi_0(s) := pi^{-s/2} Gamma(s/2) zeta(s) = int_0^inf (theta(t)-1)/2 t^{s/2} dt/t   (Re s > 1)
  - nonzero modes (theta - 1) give the Gamma factor (archimedean place),
  - the zero mode n = 0 (the '-1' together with theta(1/t) = sqrt(t) theta(t)) gives the
    poles at s = 0, 1:  xi_0(s) = -1/s - 1/(1-s) + int_1^inf (theta-1)/2 (t^{s/2} + t^{(1-s)/2}) dt/t.
Checks at s = 3 and s = 1/2 + 14.134725i (near the first zero).
"""
import json
from mpmath import mp, mpf, mpc, pi, gamma, zeta, quad, exp, inf, nsum

mp.dps = 25


def theta_m1_half(t):  # (theta(t) - 1)/2 = sum_{n>=1} e^{-pi n^2 t}
    return nsum(lambda n: exp(-pi * n * n * t), [1, inf])


def xi0_direct(s):
    return pi ** (-s / 2) * gamma(s / 2) * zeta(s)


def xi0_theta(s):
    tail = quad(lambda t: theta_m1_half(t) * (t ** (s / 2) + t ** ((1 - s) / 2)) / t, [1, inf])
    return -1 / s - 1 / (1 - s) + tail


out = {}
for s in [mpf(3), mpc(0.5, 14.134725141734693)]:
    a, b = xi0_direct(s), xi0_theta(s)
    out[str(s)] = {"pi^{-s/2}Gamma(s/2)zeta(s)": mp.nstr(a, 15), "circle heat-trace Mellin": mp.nstr(b, 15),
                   "abs diff": mp.nstr(abs(a - b), 3)}
print(json.dumps(out, indent=1))
json.dump(out, open(__file__.replace("theta_check.py", "theta_check.json"), "w"), indent=1)
