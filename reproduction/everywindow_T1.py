"""Constants of the effective lower bound for lambda(L) on every window, under RH (Remark rem:everywindow).

For parameters kappa > 0, theta in (0,1) and a window half-width L, the proposition needs a height T_1
above which every interval [t, t+delta] contains an ordinate, where
    m     = least even integer >= 4 L (1+kappa) T_1 + 1/2 log(2T_1+delta) + 1/2 log(1+L) + log(1/theta) + 4,
    B     = L + 2 e m / (kappa T_1),     delta = pi (1-theta) / B.
Gap criterion (under RH, Simonic: |S(t)| <= 0.96 log t / loglog t for t >= 2 pi):
an interval (t, t+delta] contains an ordinate if
    F(t) = delta (1/2 log(t/2pi) - 1/t^2)/pi - 1.92 log(t+delta)/loglog t > 0,
using theta(t+delta)-theta(t) >= delta min theta' and theta'(t) >= 1/2 log(t/2pi) - 1/t^2 (t >= 10).
F(T_1) > 0 implies delta loglog T_1 > 3.84 pi, hence F' > 0 on [T_1, oo) and F > 0 there.
We work with x = loglog T_1 (T_1 = exp(exp(x))) in mpmath, find the least admissible x on a grid of L
and check the clean bound x <= c L + c0 used in the paper. Also checks theta'(t) >= ... on [10, 1e4].
Usage: python everywindow_T1.py
"""
import mpmath as mp

mp.mp.dps = 40
KAPPA, THETA = mp.mpf(30), mp.mpf('0.03')
C_SLOPE, C0 = 93, 6


def admissible(L, x, kappa=KAPPA, theta=THETA):
    L, x = mp.mpf(L), mp.mpf(x)
    logT = mp.e ** x
    iT = mp.exp(-logT)  # 1/T_1, never forming T_1 itself
    # m <= 4L(1+kappa)T_1 + r, r = ceil slack; so m/T_1 <= 4L(1+kappa) + r/T_1
    r = (mp.log(3) + logT) / 2 + mp.log(1 + L) / 2 + mp.log(1 / theta) + 6
    B = L + 2 * mp.e * (4 * L * (1 + kappa) + r * iT) / kappa
    delta = mp.pi * (1 - theta) / B
    lhs = delta * ((logT - mp.log(2 * mp.pi)) / 2 - iT ** 2) / mp.pi
    rhs = mp.mpf('1.92') * (logT + mp.log1p(delta * iT)) / x
    return lhs > rhs, B / L, delta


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
    print(' L       least loglog T1   c*L+c0   B/L      ok')
    ok_all = True
    for L in [0.05, 0.1, 0.2, 0.3, 0.5, 0.75, 1, 1.5, 2, 3, 5, 10, 20, 50]:
        x = least_x(L)
        bound = C_SLOPE * L + C0
        ok = admissible(L, bound)[0]
        ok_all &= ok
        print(f'{L:6}  {mp.nstr(x, 8):>14}  {bound:8.2f}  {mp.nstr(admissible(L, bound)[1], 6):>7}  {ok}')
    print('all admissible at x = %d L + %d:' % (C_SLOPE, C0), ok_all)
