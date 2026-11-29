"""Galerkin matrices of the window form.

(Weil explicit formula, real Fourier basis on
[-L, L], L = log(lambda)), but the archimedean integral is reduced to O(N) basic integrals:
with all frequencies pi*n/L, the correlation g(x) of two basis functions is a combination of
e^{i w x} and (2L - x) e^{i w x}, w = pi*n/L, so

  int_0^{2L} (e^{-2x} g(0) - e^{-x/2} g(x)) * 2/(1-e^{-2x}) dx = sum_j coef_j * R_kind(w_j).

API: qmatrix(parity, lam2, N, dps) -> mpmath matrix; spectrum(...) -> sorted eigenvalues.
"""
from functools import lru_cache
from mpmath import mp, mpf, mpc, exp, log, pi, sqrt, euler, quad, eigsy, matrix


def von_mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return log(p) if m == 1 else mpf(0)
    return mpf(0)


def basis(parity, N, L):
    """Each basis function as {n: coef}, meaning sum_n coef * e^{i pi n y / L}."""
    out = []
    if parity == 'even':
        out.append({0: 1 / sqrt(2 * L)})
        for n in range(1, N + 1):
            c = 1 / sqrt(L) / 2
            out.append({n: c, -n: c})
    else:
        for n in range(1, N + 1):
            c = 1 / sqrt(L) / mpc(0, 2)
            out.append({n: c, -n: -c})
    return out


class Assembler:
    def __init__(self, lam2, N, dps=50):
        mp.dps = dps
        self.lam2, self.N = lam2, N
        self.L = L = log(mpf(lam2)) / 2
        self.w = lambda n: pi * n / L
        self.primes = [(k, von_mangoldt(k)) for k in range(2, int(lam2) + 1)]
        self.primes = [(k, wt) for k, wt in self.primes if wt != 0]
        kx = lambda x: 2 / (1 - exp(-2 * x))
        # R0(n) = int (e^{-2x} - e^{-x/2} e^{iwx}) k(x) dx ; R1(n) = int (2L e^{-2x} - e^{-x/2}(2L-x) e^{iwx}) k(x) dx
        self.R0, self.R1 = {}, {}
        for n in range(-2 * N, 2 * N + 1):
            w = self.w(n)
            self.R0[n] = quad(lambda x: (exp(-2 * x) - exp(-x / 2) * exp(1j * w * x)) * kx(x), [0, L, 2 * L])
            self.R1[n] = quad(lambda x: (2 * L * exp(-2 * x) - exp(-x / 2) * (2 * L - x) * exp(1j * w * x)) * kx(x), [0, L, 2 * L])
        self.tail = -log(1 - exp(-4 * L))

    def terms(self, u, v):
        """Correlation g(x) = int u(y) v(y-x) dy, x in [0,2L], as list of (coef, kind, n):
        kind 0 -> e^{i w_n x}, kind 1 -> (2L - x) e^{i w_n x}."""
        L, out = self.L, []
        for a, cu in u.items():
            for b, cv in v.items():
                m = a + b
                c = cu * cv
                if m == 0:
                    out.append((c, 1, a))           # e^{-i w_b x}(2L-x) with b = -a
                else:
                    k = self.w(m)
                    s = (-1) ** (m % 2) / (1j * k)
                    out.append((c * s, 0, -b))      # e^{-i w_b x}
                    out.append((-c * s, 0, a))      # -e^{i w_a x}
        return out

    def entry(self, u, v):
        L = self.L
        T = self.terms(u, v) + self.terms(v, u)     # symmetrized g, times 2
        half = mpf(1) / 2
        g_at = lambda x: half * sum(c * (exp(1j * self.w(n) * x) if kind == 0 else (2 * L - x) * exp(1j * self.w(n) * x))
                                    for c, kind, n in T)
        g0 = g_at(mpf(0)).real
        arch_int = half * sum(c * (self.R0[n] if kind == 0 else self.R1[n]) for c, kind, n in T).real
        lap = lambda f, s: sum(c * (exp((1j * self.w(n) + s) * L) - exp(-(1j * self.w(n) + s) * L)) / (1j * self.w(n) + s)
                               for n, c in f.items()).real
        pole = lap(u, mpf(-0.5)) * lap(v, mpf(0.5)) + lap(u, mpf(0.5)) * lap(v, mpf(-0.5))
        arch = -euler * g0 + arch_int + g0 * self.tail
        prime = -2 * sum(wt / sqrt(k) * g_at(log(mpf(k))).real for k, wt in self.primes)
        return pole - g0 * log(pi) + arch + prime

    def qmatrix(self, parity):
        B = basis(parity, self.N, self.L)
        n = len(B)
        Q = matrix(n, n)
        for i in range(n):
            for j in range(i, n):
                Q[i, j] = Q[j, i] = self.entry(B[i], B[j])
        return Q


def spectrum(Q):
    E, V = eigsy(Q)
    order = sorted(range(len(E)), key=lambda i: E[i])
    return [E[i] for i in order], V, order
