"""R1 certified upper bound for ln lambda(L) (Arb, outward rounded).

Same bound as the derivation in R1_derivation.md (E0-E5):
  lambda(L) <= (2/c0) * sum over cells exp(log cnt + 2 Phi(right) + 2 Psi(left)) + tail.
Stage 1 (float, numpy): parameter scan for (T, M).
Stage 2 (Arb): certified evaluation at the chosen (T, M); integrals I1 by acb.integral
(rigorous), I2 in closed form.
usage: python R1_arb.py L [L ...]      -> JSON rows
"""
import json, sys
import numpy as np
from flint import arb, acb, ctx

ETA_NUM, ETA_DEN = 1, 100           # eta = 0.01
H = 0.004                            # cell ratio 1 + H (certificate)
XFAC = 40

# ---------------- float stage ----------------
TWOPI = 2 * np.pi
CN = np.log(TWOPI * np.e)
GX, GW = np.polynomial.legendre.leggauss(160)


def N0f(u):
    return u / TWOPI * (np.log(u) - CN) + 7 / 8


def errf(u):
    return 0.12 * np.log(u) + 0.3 * np.log(np.log(u)) + 10


def I1f(Xs, T):
    # int_14^T 2u/(X^2-u^2) N0(u) du, u = X - e^v
    a, b = np.log(Xs - T), np.log(Xs - 14.0)
    v = (a[:, None] + b[:, None]) / 2 + (b - a)[:, None] / 2 * GX[None, :]
    u = Xs[:, None] - np.exp(v)
    g = 2 * u / (Xs[:, None] ** 2 - u * u) * N0f(u) * np.exp(v)
    return (b - a) / 2 * (g @ GW)


def I2f(T):
    F = lambda u: (u * np.log(u) - u - u * CN) / np.pi + 1.75 * np.log(u)
    return F(T) - F(14.0)


def Phif(xs, T, Ns_sign_e=True, NT=None):
    X = xs + 1
    G = lambda u: np.log(X * X - u * u) - 2 * np.log(u)
    eT = errf(T)
    NT = N0f(T) if NT is None else NT
    GT = G(T)
    Ns = NT + np.where(GT > 0, eT, -eT)
    return GT * Ns + I1f(X, T) + I2f(T) + eT * (G(14.0) - GT)


def boundf(L, T, M, h=H):
    eta = ETA_NUM / ETA_DEN
    Lp = L - 2 * eta
    if M <= 2 * (N0f(T) + errf(T)) + 4:
        return None
    n = int(np.ceil(np.log(XFAC) / np.log1p(h)))
    xl = T * (1 + h) ** np.arange(n)
    xr = xl * (1 + h)
    Psi = lambda x: -M * np.log(Lp * x / M) + Lp ** 2 / (8 * M) + eta / 2
    cnt = N0f(xr) - N0f(xl) + 2 * errf(xr)
    terms = np.log(cnt) + 2 * Phif(xr, T) + 2 * Psi(xl)
    X = xr[-1]
    NTu = N0f(T) + errf(T)
    c1 = -np.log(1 - (T / (X + 1)) ** 2) / 2
    p = 2 * (M - 2 * NTu)
    FX = 2 * Phif(np.array([X]), T, NT=NTu)[0] + 2 * Psi(X) + 4 * NTu * c1
    tail = FX + np.log((np.log(X) / TWOPI + 1) * X / (p - 1) + 2 * errf(X))
    allt = np.append(terms, tail)
    m = allt.max()
    lse = m + np.log(np.exp(allt - m).sum())
    c0 = np.exp(-0.2) / np.pi * np.exp(-2 * Lp ** 2 / (5 * M)) * np.cos(eta) ** 2
    return np.log(2) + lse - np.log(c0)


def scan(L):
    Lp = L - 0.02
    best = None
    for lnT in np.arange(3.0, 26.0, 0.25):
        T = np.exp(lnT)
        for r in np.arange(0.30, 0.81, 0.05):
            M = int(r * Lp * T)
            b = boundf(L, T, M)
            if b is not None and (best is None or b < best[0]):
                best = (b, float(lnT), M)
    # refine
    b0, l0, _ = best
    for lnT in np.arange(l0 - 0.25, l0 + 0.26, 0.05):
        T = np.exp(lnT)
        for r in np.arange(0.30, 0.81, 0.01):
            M = int(r * Lp * T)
            b = boundf(L, T, M)
            if b is not None and b < best[0]:
                best = (b, float(lnT), M)
    return best


# ---------------- Arb stage ----------------
def certify(L_str, lnT_q, M, prec=96):
    """L_str decimal string; T = exp(lnT_q) with lnT_q a decimal string rounded to 2 dp."""
    ctx.prec = prec
    L = arb(L_str)
    eta = arb(ETA_NUM) / ETA_DEN
    Lp = L - 2 * eta
    T = arb(lnT_q).exp()
    pi = arb.pi()
    CNa = (2 * pi).log() + 1
    N0 = lambda u: u / (2 * pi) * (u.log() - CNa) + arb(7) / 8
    er = lambda u: arb("0.12") * u.log() + arb("0.3") * u.log().log() + 10
    NT, eT = N0(T), er(T)
    assert M > 2 * (NT + eT) + 4
    Fi = lambda u: (u * u.log() - u - u * CNa) / pi + arb("1.75") * u.log()
    I2 = Fi(T) - Fi(arb(14))
    piC = acb.pi()
    CNc = (2 * piC).log() + 1
    Tc = acb(T)

    def Phi(x, NTv):
        X = x + 1
        X2 = X * X
        G = lambda u: (X2 - u * u).log() - 2 * u.log()
        Xc = acb(X)
        X2c = Xc * Xc
        I1 = acb.integral(lambda u, a: 2 * u / (X2c - u * u) *
                          (u / (2 * piC) * (u.log() - CNc) + acb(7) / 8), acb(14), Tc).real
        GT = G(T)
        # GT * N(T) with N(T) in [NT - eT, NT + eT]: take the larger upper end
        c1_, c2_ = GT * (NTv + eT), GT * (NTv - eT)
        lead = c1_ if c1_.upper() >= c2_.upper() else c2_
        return lead + I1 + I2 + eT * (G(arb(14)) - GT)

    Psi = lambda x: -M * (Lp * x / M).log() + Lp * Lp / (8 * M) + eta / 2
    h = arb(H)
    terms = []
    xl = T
    Xend = XFAC * T
    while xl < Xend:
        xr = xl * (1 + h)
        cnt = N0(xr) - N0(xl) + 2 * er(xr)
        terms.append(cnt.log() + 2 * Phi(xr, NT) + 2 * Psi(xl))
        xl = xr
    X = xl
    NTu = NT + eT
    c1 = -(1 - (T / (X + 1)) ** 2).log() / 2
    p = 2 * (M - 2 * NTu)
    assert p > 2
    FX = 2 * Phi(X, NTu) + 2 * Psi(X) + 4 * NTu * c1
    terms.append(FX + ((X.log() / (2 * pi) + 1) * X / (p - 1) + 2 * er(X)).log())
    m = max(t.upper() for t in terms)
    m = arb(m)
    s = sum((t - m).exp() for t in terms)
    lse = m + s.log()
    c0 = arb("-0.2").exp() / pi * (-2 * Lp * Lp / (5 * M)).exp() * eta.cos() ** 2
    res = arb(2).log() + lse - c0.log()
    return res, len(terms)


if __name__ == "__main__":
    for s in sys.argv[1:]:
        b, lnT, M = scan(float(s))
        lnT_q = "%.2f" % lnT
        cert, ncell = certify(s, lnT_q, M)
        up = float(cert.upper())
        print(json.dumps({"L": s, "float_bound": float(b), "lnT": lnT_q, "M": M,
                          "cert_upper": up, "cert": cert.str(12, radius=True),
                          "cells": ncell,
                          "ln(-ub)/L": float(np.log(-up) / float(s)) if up < 0 else None}),
              flush=True)
