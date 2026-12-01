"""RUN1102 T2: Gram matrix of normalized Szego kernels of the strip |Im z| < b at the zero ordinates.
|G_mn| = sech(pi (gamma_m - gamma_n) / (4 b)); the full kernel has a phase, but the Gram matrix with these
moduli and the exact phases is Hermitian: G_mn = sech(pi (gamma_m - gamma_n)/(4b)) for real points
(the conformal factor is real and positive on the centre line). Zero ordinates cached in zeros.json.
"""
import json, os, sys
import numpy as np
import mpmath as mp
mp.mp.dps = 25
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
cache = 'zeros300.json'
gam = json.load(open(cache)) if os.path.exists(cache) else []
if len(gam) < N:
    gam = [float(mp.im(mp.zetazero(n))) for n in range(1, N + 1)]
    json.dump(gam, open(cache, 'w'))
gam = np.array(gam[:N])
rows = []
for b in [0.75, 1.0, 2.0]:
    G = 1 / np.cosh(np.pi * (gam[:, None] - gam[None, :]) / (4 * b))
    for n in [10, 50, 100, 200, 300]:
        if n > N:
            break
        ev = np.linalg.eigvalsh(G[:n, :n])
        rows.append({"b": b, "N": n, "lambda_min": float(ev[0]), "lambda_max": float(ev[-1]), "cond": float(ev[-1] / ev[0]),
                     "max_offdiag_consecutive": float(max(G[k, k + 1] for k in range(n - 1)))})
        print(json.dumps(rows[-1]), flush=True)
json.dump(rows, open('strip_gram.json', 'w'), indent=1)
