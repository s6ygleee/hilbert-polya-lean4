"""counting-law filter for the torus Hamiltonian candidates H_wg / H_wr.

Zeta zeros: N(E) = (E/2pi) log(E/(2pi e)) + 7/8 + O(log E)   ("E log E").

(1) Born-Oppenheimer breathing subsector of one node (1D):
      h = p^2/(2M) + sigma e^rho + b e^{-rho/2} F,  F = 2 at the shape minimum.
    Count its eigenvalues by finite differences and compare with E log E and sqrt(E) log E.
(2) Full single-node spectrum: rigorous lower bound N(E) >= c E^{11/2} by Dirichlet
    bracketing (see the proof of the counting proposition in the paper); here only the separable comparison count is evaluated.
usage: python counting_test.py
"""
import json, numpy as np

M = sigma = b = 1.0; F = 2.0


def bo_eigs(lo=-40.0, hi=12.0, n=12000):
    x = np.linspace(lo, hi, n); h = x[1] - x[0]
    V = sigma * np.exp(x) + b * np.exp(-x / 2) * F
    main = 1 / (M * h * h) + V                 # -1/(2M) d^2 with Dirichlet ends
    off = -0.5 / (M * h * h) * np.ones(n - 1)
    from scipy.linalg import eigh_tridiagonal
    return eigh_tridiagonal(main, off, eigvals_only=True, select="i", select_range=(0, 1500))


try:
    ev = bo_eigs()
except ImportError:  # no scipy: dense fallback on a coarser grid
    x = np.linspace(-30, 10, 3000); h = x[1] - x[0]
    V = sigma * np.exp(x) + b * np.exp(-x / 2) * F
    A = np.diag(1 / (M * h * h) + V) + np.diag(-0.5 / (M * h * h) * np.ones(2999), 1) \
        + np.diag(-0.5 / (M * h * h) * np.ones(2999), -1)
    ev = np.linalg.eigvalsh(A)[:800]

rows = []
for E in [1e2, 3e2, 1e3, 3e3, 1e4, 3e4]:
    n = int(np.sum(ev <= E))
    if n >= len(ev) - 5:
        break
    # semiclassical Weyl: (1/pi) int sqrt(2M(E-V)) drho
    xs = np.linspace(-60, 15, 400001)
    V = sigma * np.exp(xs) + b * np.exp(-xs / 2) * F
    weyl = float(np.trapezoid(np.sqrt(np.clip(2 * M * (E - V), 0, None)), xs) / np.pi)
    rows.append({"E": E, "N_BO": n, "weyl": round(weyl, 2),
                 "N/(sqrtE logE)": round(n / (np.sqrt(E) * np.log(E)), 4),
                 "N/(E logE)": round(n / (E * np.log(E)), 6),
                 "zeta_N(E)": round(E / (2 * np.pi) * np.log(E / (2 * np.pi * np.e)) + 7 / 8, 1)})
for r in rows:
    print(json.dumps(r))
json.dump(rows, open(__file__.replace("counting_test.py", "bo_counting.json"), "w"), indent=1)
