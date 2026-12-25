"""Checks for Lemma lem:outside (outside energy of band-limited functions, sharp exponent).

Lemma: for phi of exponential type L and a, d > 0,
    int_{|x|>=a} |phi|^2 >= ||phi||^2 / (1 + e^{2L(a+d)} sqrt(2(a+d)/d)),
so 1 - Lambda_0(c) >= max_s 1/(1 + e^{2c+2s} sqrt(2(c+s)/s)), c = L a, s = L d.
This script checks
  1. the total mass of the harmonic measure of the slit plane C minus ((-oo,-1] u [1,oo)) at points of (-1,1);
  2. the closed form H(t) = 2/(eta(1+eta)^2(|t|-1)^2), eta = sqrt((|t|+1)/(|t|-1)), of int_{-1}^1 omega_x(t) dx;
  3. Im sqrt(z^2-1) >= |Im z| on random points (branch with value i at 0);
  4. the lemma against the prolate defect 1 - Lambda_0(c), computed in the even Legendre basis at 80 digits
     (numerical class: the eigenproblem is solved in floating point without an error bound).
Usage: python outside_energy_check.py
"""
import random
import mpmath as mp

mp.mp.dps = 80


def lambda0(c, K=60):
    """Top eigenvalue of the sinc kernel sin c(x-y)/(pi(x-y)) on [-1,1], via the prolate ODE."""
    c = mp.mpf(c)
    ks = [2 * j for j in range(K)]
    A = mp.zeros(K, K)
    for i, k in enumerate(ks):
        A[i, i] = k * (k + 1) + c ** 2 * mp.mpf(2 * k * (k + 1) - 1) / ((2 * k + 3) * (2 * k - 1))
        if i + 1 < K:
            v = c ** 2 * mp.mpf((k + 1) * (k + 2)) / ((2 * k + 3) * mp.sqrt((2 * k + 1) * (2 * k + 5)))
            A[i, i + 1] = v
            A[i + 1, i] = v
    E, Q = mp.eigsy(A)
    j = min(range(K), key=lambda t: E[t])
    beta = [Q[i, j] for i in range(K)]
    psi0 = mp.fsum(b * mp.sqrt(k + mp.mpf(1) / 2) * mp.legendre(k, 0) for b, k in zip(beta, ks))
    mu = mp.sqrt(2) * beta[0] / psi0
    return c * mu ** 2 / (2 * mp.pi)


def omega_density(x, t):
    """Density, both sides of the slit, of the harmonic measure at x in (-1,1), at |t| > 1.
    The map w = sqrt((1+z)/(1-z)) sends x to rho > 0 and t to +-i eta."""
    rho = mp.sqrt((1 + x) / (1 - x))
    s = abs(t)
    if t > 1:
        eta = mp.sqrt((s + 1) / (s - 1))
        deta = 1 / (eta * (s - 1) ** 2)
    else:
        eta = mp.sqrt((s - 1) / (s + 1))
        deta = 1 / (eta * (s + 1) ** 2)
    return 2 * rho / (mp.pi * (rho ** 2 + eta ** 2)) * deta


def H_closed(t):
    s = abs(t)
    eta = mp.sqrt((s + 1) / (s - 1))
    return 2 / (eta * (1 + eta) ** 2 * (s - 1) ** 2)


if __name__ == '__main__':
    mp.mp.dps = 30
    masses = [mp.quad(lambda t: omega_density(x, t), [1, 2, mp.inf])
              + mp.quad(lambda t: omega_density(x, t), [-mp.inf, -2, -1]) for x in [0, 0.5, -0.9]]
    print('1. harmonic measure mass at x = 0, 0.5, -0.9:', [mp.nstr(m, 12) for m in masses])
    worst = max(abs(mp.quad(lambda x: omega_density(x, t), [-1, 0, 1]) / H_closed(t) - 1)
                for t in [1.001, 1.1, 2, 5, 50, -1.01, -3])
    print('2. closed form of H, max relative error:', mp.nstr(worst, 5))
    random.seed(1)
    bad = 0
    for _ in range(20000):
        z = mp.mpc(random.uniform(-6, 6), random.uniform(-6, 6))
        if mp.im(1j * mp.sqrt(1 - z ** 2)) < abs(z.imag) - mp.mpf('1e-20'):
            bad += 1
    print('3. violations of Im sqrt(z^2-1) >= |Im z| in 20000 samples:', bad)
    mp.mp.dps = 80
    print('4.   c   1-Lambda_0(c)   lemma bound (best s)   Fuchs 4 sqrt(pi c) e^{-2c}   ok')
    for c in [0.5, 1, 2, 4, 8, 12, 16, 20]:
        d = 1 - lambda0(c)
        best = max(1 / (1 + mp.e ** (2 * c + 2 * s) * mp.sqrt(2 * (c + s) / s))
                   for s in [mp.mpf(k) / 100 for k in range(5, 200, 5)])
        fuchs = 4 * mp.sqrt(mp.pi * c) * mp.e ** (-2 * c)
        print(f'   {c:4}  {mp.nstr(d, 6):>13}  {mp.nstr(best, 6):>13}  {mp.nstr(fuchs, 6):>13}  {best <= d}')
