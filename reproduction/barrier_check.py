"""Explicit check of the barrier construction (Proposition prop:barrier) for C = 0.96.

Lattice x_k = k pi/L', N_Gamma(t) = max over j<=k of floor(N_0(x_j + h/2)) on [x_k, x_{k+1}),
N_0(t) = theta(t)/pi + 1. Checks |N_Gamma(t) - N_0(t)| <= 0.96 log t / loglog t on a fine grid of
[2 pi, t_max], and the closed-form bound |S_Gamma| <= log(t/2pi)/(4L') + 1 used beyond.
"""
import math
import mpmath as mp

C = 0.96


def theta(t):
    if t < 20:
        return float(mp.siegeltheta(t))
    return t / 2 * math.log(t / (2 * math.pi)) - t / 2 - math.pi / 8 + 1 / (48 * t) + 7 / (5760 * t ** 3)


def N0(t):
    return theta(t) / math.pi + 1


def check(Lp, tmax):
    h = math.pi / Lp
    worst_ratio, worst_formula = 0.0, -1e9
    k = 1
    cur = 0
    while k * h < tmax:
        xk = k * h
        cur = max(cur, math.floor(N0(xk + h / 2)))
        for j in range(40):
            t = xk + h * j / 40
            if t < 2 * math.pi:
                continue
            S = cur - N0(t)
            bound = C * math.log(t) / math.log(math.log(t))
            worst_ratio = max(worst_ratio, abs(S) / bound)
            if t >= 10:
                worst_formula = max(worst_formula, abs(S) - (math.log((t + h) / (2 * math.pi)) / (4 * Lp) + 1))
        k += 1
    return worst_ratio, worst_formula


if __name__ == '__main__':
    for Lp in [1.31, 2, 3]:
        r, f = check(Lp, 2e5)
        print(f"L'={Lp}: max |S_Gamma|/(0.96 log t/loglog t) on [2pi, 2e5] = {r:.4f};"
              f" max |S_Gamma| - (log((t+h)/2pi)/(4L')+1) on [10,2e5] = {f:.4f}")
    # small-t claim: theta'(t) <= max(1/2 log(t/2pi), 0.25) on [0.1, 10]
    m = max(float((mp.re(mp.digamma(0.25 + 0.5j * t)) - mp.log(mp.pi)) / 2) - max(0.5 * math.log(t / (2 * math.pi)), 0.25)
            for t in [0.1 + 0.01 * i for i in range(990)])
    print('max theta\'(t) - max(1/2 log(t/2pi), 0.25) on [0.1,10]:', round(m, 5))
