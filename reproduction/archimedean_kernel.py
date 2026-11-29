"""Check: archimedean kernel kappa(x) = e^{-x/2}/(1-e^{-2x}) = 1/(2x) + 1/4 + O(x), poles at x = i pi k,
and the identity  Re psi(1/4+ir/2) = int_0^inf (e^{-2x}/x - 2 kappa(x) cos(rx)) dx."""
from mpmath import mp, mpf, exp, psi, quad, cos, inf, taylor, re, mpc
mp.dps=30
kap=lambda x: exp(-x/2)/(1-exp(-2*x))
reg=lambda x: kap(x)-1/(2*x)
print("reg(1e-8), reg(0.3), reg(0.69):", mp.nstr(reg(mpf('1e-8')),12), mp.nstr(reg(mpf('0.3')),12), mp.nstr(reg(mpf('0.69')),12))
print("taylor of reg at 0 (via 1e-3 shift):", [mp.nstr(c,8) for c in taylor(lambda x: reg(x+mpf('1e-20')), 0, 3)])
for r in [mpf(0), mpf('3.7'), mpf(14)]:
    lhs=re(psi(0, mpf(1)/4+1j*r/2))
    rhs=quad(lambda x: exp(-2*x)/x-2*kap(x)*cos(r*x),[0,1,10,inf])
    print("r=%s  Re psi=%s  integral=%s"%(r, mp.nstr(lhs,15), mp.nstr(rhs,15)))
