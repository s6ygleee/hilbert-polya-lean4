"""removing the zeta(s-1) copy by the split (shear-free) Hecke sector; resonance check.

(1) Index-n sublattices of Z^2 in Hermite normal form [[a,b],[0,d]], ad=n, 0<=b<d.
    all:          count = sigma_1(n)  -> zeta(w) zeta(w-1)   (off-centre, Prop. K)
    shear-free b=0 (rectangular a Z + d Z): count = tau(n) -> zeta(w)^2 (centre Re w = 1/2)
(2) Weil form additivity: -(zeta^2)'/zeta^2 = 2(-zeta'/zeta), so W_{zeta^2} = 2 W_zeta.
    Checked numerically on the explicit-formula prime weights.
(3) Shape-space scattering phi(s) = xi(2s-1)/xi(2s): 1/phi vanishes at s = rho/2.
"""
import json
from mpmath import mp, mpf, mpc, zetazero, zeta, gamma, pi, log

mp.dps = 25
out = {}

# (1) brute-force HNF enumeration
mism_all = mism_split = 0
for n in range(1, 401):
    all_count = sum(d for d in range(1, n + 1) if n % d == 0)            # sum over d|n of d choices of b
    brute_all = sum(1 for a in range(1, n + 1) if n % a == 0 for b in range(n // a))
    split = sum(1 for a in range(1, n + 1) if n % a == 0)                # b = 0 only
    tau = sum(1 for d in range(1, n + 1) if n % d == 0)
    mism_all += brute_all != all_count
    mism_split += split != tau
out["n<=400: HNF count == sigma_1(n) mismatches"] = mism_all
out["n<=400: shear-free count == tau(n) mismatches"] = mism_split

# Dirichlet series check at w = 3: sum tau(n) n^-3 vs zeta(3)^2 (tail small)
N = 20000
tau_cache = [0] * (N + 1)
for d in range(1, N + 1):
    for m in range(d, N + 1, d):
        tau_cache[m] += 1
s3 = sum(mpf(tau_cache[n]) / mpf(n) ** 3 for n in range(1, N + 1))
out["sum_{n<=2e4} tau(n) n^-3"] = mp.nstr(s3, 12)
out["zeta(3)^2"] = mp.nstr(zeta(3) ** 2, 12)

# (2) von Mangoldt of zeta^2: coefficients of -(zeta^2)'/zeta^2 = 2 Lambda(n)  (check via Dirichlet convolution)
# log-derivative identity: tau * Lambda2 = tau log  where Lambda2 = 2 Lambda
def mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            k = n
            while k % p == 0:
                k //= p
            return log(p) if k == 1 else mpf(0)
    return mpf(0)
bad = 0
for n in range(1, 301):
    lhs = sum(tau_cache[d] * 2 * mangoldt(n // d) for d in range(1, n + 1) if n % d == 0)
    rhs = tau_cache[n] * log(n)
    bad += abs(lhs - rhs) > mpf(10) ** -15
out["n<=300: (tau * 2Lambda)(n) == tau(n) log n mismatches"] = bad

# (3) scattering poles at rho/2
xi = lambda u: pi ** (-u / 2) * gamma(u / 2) * zeta(u)
res = []
for k in range(1, 6):
    rho = zetazero(k)
    s = rho / 2
    inv_phi = xi(2 * s) / xi(2 * s - 1)
    res.append({"k": k, "s=rho/2": mp.nstr(s, 12), "|1/phi(s)|": mp.nstr(abs(inv_phi), 3)})
out["scattering poles"] = res
for k, v in out.items():
    print(k, ":", v)
json.dump(out, open(__file__.replace("split_check.py", "split_check.json"), "w"), indent=1, default=str)
