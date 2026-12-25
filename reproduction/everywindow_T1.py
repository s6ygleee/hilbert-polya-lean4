"""Constants of the effective lower bound for lambda(L) on every window, under RH (Corollary cor:everywindow).

Proposition prop:everywindow with the Kaiser-Bessel cutoff: for kappa > 0, eps, eps_K in (0,1) and T_1,
    c = L (1+kappa) T_1,  E = 1/(1 + e^{1/2} sqrt(8c+2) e^{2c}),
    alpha >= 4 with 2.0101 e^2 sqrt(alpha) log((2+eps_K)/eps_K) e^{-2 alpha} <= (pi eps^2 E/(24 L T_1))^{1/2},
    B = L + 4 alpha (1+eps_K)/(kappa T_1),  delta = pi (1-eps)/B,
and the bound lambda(L) >= pi eps^2 E/(4 delta) holds if every interval [t, t+delta], t >= T_1, contains an
ordinate. Gap criterion (under RH, Simonic: |S(t)| <= 0.96 log t / loglog t for t >= 2 pi):
    F(t) = delta (1/2 log(t/2pi) - 1/t^2)/pi - 1.92 log(t+delta)/loglog t > 0.
We work with x = loglog T_1 and alpha = c/2 + log T_1 (the choice of the corollary), find the least
admissible x on a grid of L, and check the clean bound x = 12.2 L + 6. Also checks theta'(t) >= ... on
[10, 1e4].
Usage: python everywindow_T1.py
"""
import mpmath as mp

mp.mp.dps = 40
KAPPA, EPS, EPSK = mp.mpf(30), mp.mpf('0.03'), mp.mpf('0.001')
C_SLOPE, C0 = mp.mpf('12.2'), 6


def admissible(L, x):
    L, x = mp.mpf(L), mp.mpf(x)
    logT = mp.e ** x
    iT = mp.exp(-logT)  # 1/T_1, never forming T_1 itself
    # alpha/T_1 = c/(2 T_1) + log T_1 / T_1, c/T_1 = L (1 + kappa)
    alpha_over_T = L * (1 + KAPPA) / 2 + logT * iT
    B = L + 4 * alpha_over_T * (1 + EPSK) / KAPPA
    delta = mp.pi * (1 - EPS) / B
    lhs = delta * ((logT - mp.log(2 * mp.pi)) / 2 - iT ** 2) / mp.pi
    rhs = mp.mpf('1.92') * (logT + mp.log1p(delta * iT)) / x
    return lhs > rhs, B / L


def alpha_condition(L, x):
    """log of (right side / left side) of the alpha condition for alpha = c/2 + log T_1; must be >= 0."""
    L, x = mp.mpf(L), mp.mpf(x)
    logT = mp.e ** x
    logc = mp.log(L * (1 + KAPPA)) + logT
    # c = e^{logc}; alpha = c/2 + logT. Work with logs, using log E >= -2c - log(1 + 1.65 (8c+2)).
    c = mp.e ** logc
    alpha = c / 2 + logT
    log_lhs = mp.log(mp.mpf('2.0101')) + 2 + mp.log(alpha) / 2 + mp.log(mp.log((2 + EPSK) / EPSK)) - 2 * alpha
    logE = -2 * c - mp.log(1 + mp.mpf('1.65') * (8 * c + 2))
    log_rhs = (mp.log(mp.pi * EPS ** 2) + logE - mp.log(24 * L) - logT) / 2
    return log_rhs - log_lhs


def least_x(L):
    lo, hi = mp.mpf(1.5), mp.mpf(10)
    while not admissible(L, hi)[0]:
        hi *= 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if admissible(L, mid)[0]:
            hi = mid
        else:
            lo = mid
    return hi


def check_theta_prime():
    # theta'(t) = 1/2 Re psi(1/4 + i t/2) - 1/2 log pi
    worst = mp.inf
    for k in range(0, 4001):
        t = mp.mpf(10) * mp.mpf(1000) ** (mp.mpf(k) / 4000)
        d = (mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)) / 2 - ((mp.log(t / (2 * mp.pi))) / 2 - 1 / t ** 2)
        worst = min(worst, d)
    return worst


if __name__ == '__main__':
    print('min over t in [10,1e4] of theta\'(t) - (1/2 log(t/2pi) - 1/t^2):', mp.nstr(check_theta_prime(), 5))
    print(' L       least loglog T1   12.2L+6   B/L      gap ok   alpha ok')
    ok_all = True
    for L in [0.05, 0.1, 0.2, 0.3, 0.5, 0.75, 1, 1.5, 2, 3, 5, 10, 20, 50]:
        x = least_x(L)
        bound = C_SLOPE * L + C0
        ok, BL = admissible(L, bound)
        aok = alpha_condition(L, bound) >= 0
        ok_all &= ok and aok
        print(f'{L:6}  {mp.nstr(x, 8):>14}  {mp.nstr(bound, 6):>8}  {mp.nstr(BL, 6):>7}  {ok}  {aok}')
    print('all admissible at x = 12.2 L + 6:', ok_all)
