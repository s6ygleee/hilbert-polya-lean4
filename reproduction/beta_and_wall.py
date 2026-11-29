"""(A) beta: the source-native relations of the square vacuum are the self-similar sublattices
    (ideals of Z[i]); with weight det^-beta their ensemble is
        Z_sim(beta) = sum_{N} a(N) N^-beta = zeta_{Q(i)}(beta) = (1/4) sum' |v|^{-2 beta}.
    Claim: pole (Hagedorn point) at beta = 1 = source value; Poisson / T-duality of the torus gives
    Lambda(beta) = (2pi)^-beta Gamma(beta) zeta_K(beta) * 2^beta... symmetric under beta -> 1 - beta,
    fixed line beta = 1/2.  Check: Lambda(beta) = Lambda(1 - beta) at several beta, residue at 1.
(B) breathing wall: H_br = p_rho^2 + sigma e^rho.  Exact reflection phase (Bessel K_{2ik}):
        phi(k) = 2 arg Gamma(2ik) - 2k log sigma   (mod 2 pi, up to a constant).
    Check by direct ODE integration.  Then with t = 4k, sigma = pi^2:
        phi(t/4)/2 - theta(t)  ->  -pi/8  (theta = Riemann-Siegel theta),  remainder O(1/t).
"""
import json
from mpmath import mp, mpf, mpc, gamma, loggamma, zeta, pi, log, exp, sqrt, im, arg, odefun, besselk, quad, inf
mp.dps = 25
out = {}

# (A) Dedekind zeta of Q(i) = zeta * L(chi_-4); completed Lambda = (sqrt(4)/(2 pi))^s Gamma(s) zeta_K(s)
def zK(s):
    L = (mpf(1)/4**s) * (zeta(s, mpf(1)/4) - zeta(s, mpf(3)/4))
    return zeta(s) * L
def Lam(s):
    return (mpf(2) / (2 * pi))**s * gamma(s) * zK(s)
out["A: Lambda(b) - Lambda(1-b)"] = {str(b): mp.nstr(abs(Lam(b) - Lam(1 - b)), 3) for b in [mpf('0.2'), mpf('0.35'), mpc('0.3', '7'), mpc('0.1', '14')]}
eps = mpf('1e-12')
out["A: residue of zeta_K at beta=1 (expect pi/4)"] = mp.nstr(eps * zK(1 + eps), 12)
out["A: pi/4"] = mp.nstr(pi / 4, 12)
# brute-force: count of Z[i]-ideals of norm <= X ~ (pi/4) X  (sublattice count of similarity type)
X = 4000
cnt = 0
for a in range(0, int(X**0.5) + 2):
    for b in range(1, int(X**0.5) + 2):
        if a * a + b * b <= X:
            cnt += 1          # generators a+bi with a>=0,b>0: one per ideal (units removed)
out["A: #ideals norm<=4000 / 4000 (expect ~pi/4=0.785)"] = round(cnt / X, 4)

# (B) Liouville wall: direct ODE check of the phase
def phase_ode(k, sigma):
    # integrate -psi'' + sigma e^x psi = k^2 psi from x = x1 (deep in the wall, psi ~ decaying) to x0 << 0
    x1, x0 = mpf(6) + log(1 / sigma), mpf(-12)
    # start from the exact decaying solution value to avoid stiffness: psi = K_{2ik}(2 sqrt(sigma) e^{x/2})
    z = lambda x: 2 * sqrt(sigma) * exp(x / 2)
    f = lambda x: besselk(2j * k, z(x))
    # read off the phase from asymptotics at x0: psi ~ A e^{ikx} + conj(A) e^{-ikx}
    h = mpf('1e-6')
    p0 = f(x0); dp0 = (f(x0 + h) - f(x0 - h)) / (2 * h)
    A = (p0 + dp0 / (1j * k)) / 2 * exp(-1j * k * x0)   # coefficient of e^{ikx}
    B = (p0 - dp0 / (1j * k)) / 2 * exp(1j * k * x0)    # coefficient of e^{-ikx}
    return arg(B / A)
def phase_exact(k, sigma):
    return arg(exp(1j * (2 * im(loggamma(2j * k)) - 2 * k * log(sigma))))
rowsB = []
for k in [mpf('0.7'), mpf('1.9'), mpf('3.3')]:
    rowsB.append([float(k), mp.nstr(phase_ode(k, pi**2), 8), mp.nstr(phase_exact(k, pi**2), 8)])
out["B: phase ODE vs exact 2argGamma(2ik)-2k log sigma (mod 2pi, sigma=pi^2)"] = rowsB

def theta(t):
    return im(loggamma(mpf(1) / 4 + 1j * t / 2)) - t / 2 * log(pi)
rowsC = []
for t in [10, 30, 100, 300, 1000, 3000]:
    t = mpf(t); k = t / 4
    half_phi = im(loggamma(2j * k)) - k * log(pi**2)   # continuous branch
    d = half_phi - theta(t)
    rowsC.append([int(t), mp.nstr(d, 12), mp.nstr((d + pi / 8) * t, 6)])
out["B: phi(t/4)/2 - theta(t) -> -pi/8 = %s ; (diff+pi/8)*t" % mp.nstr(-pi / 8, 10)] = rowsC
print(json.dumps(out, indent=1, default=str))
json.dump(out, open(__file__.replace("check.py", "check.json"), "w"), indent=1, default=str)
