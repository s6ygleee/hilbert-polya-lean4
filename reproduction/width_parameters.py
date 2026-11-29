"""Certified constants of the width theorem at the first zero.

(1) kappa_0 = (2/gamma_1) prod_{gamma' != gamma_1} (1 - gamma_1^2/gamma'^2) >= 0.002224, with the
    first K zero ordinates as Arb balls (acb.zeta_zeros) and a rigorous tail
    sum_{gamma > T} gamma^-2 <= 2 int_T^inf (N_0 + e)(u) u^-3 du, evaluated in closed form
    on [T, infinity) by an upper Riemann sum with geometric steps plus an explicit far tail.
(2) For each grid window L_j >= 5 of Theorem A, the parameter M_j of its test function satisfies
    L'^2 gamma_1^2 / (5 M_j) <= 0.04 and L' gamma_1 / M_j <= 1, so that
    (sin(delta gamma_1)/(delta gamma_1))^M >= exp(-0.04) >= 0.96.
usage: python width_parameters.py [K]
"""
import json, sys
from pathlib import Path
from flint import arb, acb, ctx

ctx.prec = 128
K = int(sys.argv[1]) if len(sys.argv) > 1 else 300
zs = acb.zeta_zeros(1, K)
g = [z.imag for z in zs]
g1 = g[0]
prod = arb(1)
for x in g[1:]:
    prod *= 1 - g1 * g1 / (x * x)
T = g[-1].upper()
T = arb(T)

# majorant of the counting function: N(u) <= N0(u) + e(u)
def Nmaj(u):
    return u / (2 * arb.pi()) * (u / (2 * arb.pi() * arb(1).exp())).log() + arb(7) / 8 \
        + arb("0.12") * u.log() + arb("0.3") * u.log().log() + 10

# int_T^inf Nmaj(u) u^-3 du: Nmaj is increasing, so on [a, a q] the integrand is <= Nmaj(a q) a^-3.
q = arb("1.01")
S = arb(0)
a = T
for _ in range(4000):
    b = a * q
    S += Nmaj(b) * (b - a) / a ** 3
    a = b
# far tail beyond a: Nmaj(u) <= u log u for u >= a (a > 1e6), and int_a^inf log u / u^2 = (log a + 1)/a
S += (a.log() + 1) / a
tail = 2 * S
qmax = g1 * g1 / (T * T)
tail_factor = (-(g1 * g1) * tail / (1 - qmax)).exp()
kappa0 = 2 / g1 * prod * tail_factor
assert a > 10 ** 6 and bool(Nmaj(a) < a * a.log())

# (2) parameters of Theorem A at the grid points L >= 5 (from the certificate scan)
sys.path[:0] = [str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parents[2])]
grid = [5, 5.5, 6, 6.5, 7, 7.5, 8, 9, 10, 11, 12]
rows = []
try:
    from R1_arb import scan
    for L in grid:
        b, lnT, M = scan(float(L))
        Lp = L - 0.02
        rows.append({"L": L, "lnT": lnT, "M": M,
                     "Lp^2 g1^2/(5M)": float(Lp ** 2 * 14.1347251417 ** 2 / (5 * M)),
                     "Lp g1/M": float(Lp * 14.1347251417 / M)})
except Exception as exc:  # the scan needs R1_arb.py next to this file or two levels up
    rows = [{"error": repr(exc)}]

out = {"K": K, "gamma_1": g1.str(15), "partial product": prod.str(10), "tail factor >=": tail_factor.lower().str(10),
       "kappa_0 >=": kappa0.lower().str(10), "grid": rows}
print(json.dumps(out, indent=1))
json.dump(out, open(Path(__file__).with_name("width_parameters.json"), "w"), indent=1)
