"""T2b: does the Hankel reflection-positivity test detect an off-line zero?

Heat trace C(tau) = sum_rho exp(-tau ((rho-1/2)/i)^2). Move the k-th zero off the line by delta
(quartet rho, 1-rho, conj): its two ordinates contribute 2 * 2 Re exp(-tau (gamma - i delta)^2).
Hankel H_ij = C(tau_i + tau_j) at 60 digits. A complex pair of exponents gives a negative eigenvalue
in exact arithmetic; we record lambda_min / lambda_max and which tau window is needed.
"""
import json
import mpmath as mp
mp.mp.dps = 60
gam = [mp.mpf(g) for g in json.load(open('zeros300.json'))]

def C(tau, k=None, delta=0):
    s = mp.mpf(0)
    for j, g in enumerate(gam):
        if j == k:
            s += 2 * mp.re(mp.exp(-tau * (g - 1j * delta) ** 2))
        else:
            s += 2 * mp.exp(-tau * g ** 2)
    return s

def hankel_min(k, delta, tau0, h, n=14):
    vals = [C(tau0 + i * h, k, delta) for i in range(2 * n - 1)]
    H = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            H[i, j] = vals[i + j]
    ev = mp.eigsy(H)[0]
    lo, hi = min(ev), max(ev)
    return float(lo / hi)

rows = []
for k in [0, 9, 49]:
    g = float(gam[k])
    tau0 = 0.5 / g ** 2          # window where the k-th zero is still visible
    h = tau0 / 4
    for delta in [0.0, 0.01, 0.1]:
        r = {"zero_index": k + 1, "gamma": g, "delta": delta, "tau0": tau0,
             "rel_lambda_min": hankel_min(k, delta, tau0, h)}
        rows.append(r); print(json.dumps(r), flush=True)
json.dump(rows, open('t2_discriminate.json', 'w'), indent=1)
