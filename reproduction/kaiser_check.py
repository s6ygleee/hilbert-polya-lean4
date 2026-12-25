"""Kaiser-Bessel cutoff for the every-window proposition.

F_a(u) = sinh(sqrt(a^2-u^2))/sqrt(a^2-u^2) (= sin(sqrt(u^2-a^2))/sqrt(u^2-a^2) for |u|>a) is the Fourier
transform of (1/2) I_0(a sqrt(1-t^2)) 1_{[-1,1]}(t), so F_a has type 1 and psi = |F_a|^2/||F_a||^2 is a
probability density of type 2. Scaled by sigma: type 2 sigma.
Tail: mass of psi outside [-a(1+e), a(1+e)] <= eta_K(a,e) = 2.0101 e^2 sqrt(a) log((2+e)/e) e^{-2a} (a >= 4).
Usage: python kaiser_check.py
"""
import mpmath as mp

mp.mp.dps = 30
C_S = mp.mpf('0.96')


def F(a, u):
    r2 = a * a - u * u
    if r2 > 0:
        r = mp.sqrt(r2)
        return mp.sinh(r) / r
    if r2 < 0:
        r = mp.sqrt(-r2)
        return mp.sin(r) / r
    return mp.mpf(1)


def check_transform():
    worst = 0
    for a in [2, 5, 10]:
        for x in [0, 1.5, 4, 9, 13]:
            lhs = mp.quad(lambda t: mp.besseli(0, a * mp.sqrt(1 - t * t)) * mp.cos(x * t), [-1, 0, 1])
            rhs = 2 * F(mp.mpf(a), mp.mpf(x))
            worst = max(worst, abs(lhs - rhs) / abs(rhs))
    return worst


def eta_K(a, e):
    return mp.mpf('2.0101') * mp.e ** 2 * mp.sqrt(a) * mp.log((2 + e) / e) * mp.e ** (-2 * a)


def check_tail():
    rows = []
    for a in [4, 6, 10, 15]:
        a = mp.mpf(a)
        e = mp.mpf('0.01')
        s = a * (1 + e)
        f2 = lambda u: F(a, u) ** 2
        pts = [0, a / 2, a, s]
        total = 2 * (mp.quad(f2, pts) + mp.quad(f2, [s, 2 * s, 10 * s, mp.inf]))
        tail = 2 * mp.quad(f2, [s, 2 * s, 10 * s, 100 * s, mp.inf])
        rows.append((a, tail / total, eta_K(a, e)))
    return rows


def admissible(L, x, kappa, theta, eK):
    L, x = mp.mpf(L), mp.mpf(x)
    logT = mp.e ** x
    iT = mp.exp(-logT)
    logc = mp.log(L * (1 + kappa)) + logT
    # log(1/eta_req) = c + 1/2 log(8 L (2T_1+delta)(1+1.65 sqrt(8c+2))/(pi theta^2)) with 2T_1+delta <= 3T_1
    extra = (mp.log(8 * L * 3 / (mp.pi * theta ** 2)) + logT + mp.log(1 + 1.65 * mp.sqrt(10)) + (logc) / 2) / 2
    # 2a >= log(1/eta_req) + log(2.0101 e^2 sqrt(a) log((2+eK)/eK)); a <= c, so sqrt(a) <= e^{logc/2}
    extra += mp.log(mp.mpf('2.0101') * mp.e ** 2 * mp.log((2 + eK) / eK)) + logc / 2
    # a/T_1 = L(1+kappa)/2 + extra/(2 T_1);  sigma = a(1+eK)/s, s = kappa T_1/2
    a_over_T = L * (1 + kappa) / 2 + extra * iT / 2
    sigma = a_over_T * (1 + eK) * 2 / kappa
    B = L + 2 * sigma
    delta = mp.pi * (1 - theta) / B
    lhs = delta * ((logT - mp.log(2 * mp.pi)) / 2 - iT ** 2) / mp.pi
    rhs = 2 * C_S * (logT + mp.log1p(delta * iT)) / x
    return lhs > rhs, B / L


def least_x(L, kappa, theta, eK):
    lo, hi = mp.mpf(1.5), mp.mpf(10)
    while not admissible(L, hi, kappa, theta, eK)[0]:
        hi *= 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if admissible(L, mid, kappa, theta, eK)[0]:
            hi = mid
        else:
            lo = mid
    return hi


if __name__ == '__main__':
    print('transform identity, max rel. error:', mp.nstr(check_transform(), 5))
    for a, true, bound in check_tail():
        print(f'tail a={a}: true {mp.nstr(true, 5)}  bound {mp.nstr(bound, 5)}  ok={true <= bound}')
    for kappa, theta, eK in [(30, '0.03', '0.001'), (100, '0.03', '0.001'), (1000, '0.02', '0.0001')]:
        kappa, theta, eK = mp.mpf(kappa), mp.mpf(theta), mp.mpf(eK)
        out = []
        for L in [0.05, 1, 10, 50]:
            x = least_x(L, kappa, theta, eK)
            out.append(f'L={L}: x/L={mp.nstr(x / L, 5)} B/L={mp.nstr(admissible(L, x, kappa, theta, eK)[1], 5)}')
        print('kappa=%s theta=%s eK=%s:' % (kappa, theta, eK), '; '.join(out))
    ok = True
    for L in [0.05, 0.1, 0.2, 0.5, 1, 2, 3, 5, 10, 20, 50, 100]:
        ok &= admissible(L, mp.mpf('12.2') * L + 6, mp.mpf(30), mp.mpf('0.03'), mp.mpf('0.001'))[0]
    print('x = 12.2 L + 6 admissible on grid (kappa=30, theta=0.03, eK=0.001):', ok)
