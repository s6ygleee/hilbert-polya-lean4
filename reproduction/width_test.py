"""Strip kernels: smallest Gram eigenvalue as a function of b, and the running minimum of |zeta| on vertical lines."""
import json
import numpy as np
import mpmath as mp
gam = np.array(json.load(open('zeros300.json')))
out = {"gram_vs_b": [], "zeta_min_lines": []}
for b in [1.0, 0.75, 0.5, 0.25, 0.1, 0.05, 0.02]:
    G = 1 / np.cosh(np.pi * (gam[:, None] - gam[None, :]) / (4 * b))
    row = {"b": b}
    for n in [50, 100, 300]:
        row["lambda_min_N%d" % n] = float(np.linalg.eigvalsh(G[:n, :n])[0])
    out["gram_vs_b"].append(row); print(json.dumps(row), flush=True)
mp.mp.dps = 15
for sigma in [1.25, 0.9, 0.75]:
    run_min = np.inf; checkpoints = {}
    t = 0.05
    while t <= 2000:
        v = abs(mp.zeta(mp.mpf(sigma) + 1j * t))
        run_min = min(run_min, float(v))
        for T in (100, 250, 500, 1000, 2000):
            if T - 0.05 < t <= T + 0.05 and T not in checkpoints:
                checkpoints[T] = run_min
        t += 0.1
    row = {"sigma": sigma, "running_min": checkpoints}
    out["zeta_min_lines"].append(row); print(json.dumps(row), flush=True)
json.dump(out, open('width_test.json', 'w'), indent=1)
