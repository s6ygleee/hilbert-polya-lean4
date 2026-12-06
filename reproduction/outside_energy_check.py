"""Numerical check of the outside-energy inequality of Remark rem:everywindow against the prolate defect 1 - Lambda_0(c), c = L a.

Lemma: for phi of exponential type L, int_{|x|>=a} |phi|^2 >= (1/8) e^{-8 L a} ||phi||^2,
i.e. 1 - Lambda_0(c) >= e^{-8c}/8. Lambda_0(c) is the top eigenvalue of the sinc kernel on [-1,1],
computed by Gauss-Legendre Nystrom discretization in double precision (numerical class: no error bound).
Also prints the Fuchs asymptotic 4 sqrt(pi c) e^{-2c} for comparison.
Usage: python outside_energy_check.py
"""
import numpy as np
from numpy.polynomial.legendre import leggauss


def lam0(c, n=200):
    x, w = leggauss(n)
    K = np.sinc(c * (x[:, None] - x[None, :]) / np.pi) * c / np.pi
    M = np.sqrt(w)[:, None] * K * np.sqrt(w)[None, :]
    return np.linalg.eigvalsh(M).max()


if __name__ == '__main__':
    print(f"{'c':>5} {'1-Lambda0':>12} {'Fuchs asympt.':>14} {'lemma bound':>12}  ok")
    for c in [0.5, 1, 2, 3, 4, 5, 6]:
        d = 1 - lam0(c)
        b = np.exp(-8 * c) / 8
        print(f"{c:5} {d:12.4e} {4*np.sqrt(np.pi*c)*np.exp(-2*c):14.4e} {b:12.4e}  {d >= b}")
