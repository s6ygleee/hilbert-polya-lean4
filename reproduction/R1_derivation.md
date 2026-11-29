# Theorem A: explicit derivation of the bounds used by R1_arb.py and R1_analytic.py

This note gives the explicit inequalities (E0)-(E6) behind the certified bounds of Theorem A of the paper,
$\lambda(L)\le\exp(-0.22\,Le^L)$ and $\lambda(L)\le\exp(-0.15\,Le^{1.1L})$ for $L\ge3$. Steps (E1)-(E4) and
(E6) are steps (A1)-(A5) of the paper. `R1_arb.py` evaluates (E1)-(E4) on the grid; `R1_analytic.py`
evaluates (E6) and the grid chain. Commands: see `README.md`.

## E0. Inputs (all explicit, unconditional)
- (Trudgian, arXiv:1208.5846, Cor. 1) for T >= e:
  `|N(T) - (T/2pi) log(T/(2 pi e)) - 7/8| <= 0.112 log T + 0.278 log log T + 2.510 + 0.2/T`.
  Write `N(T) = N_0(T) + E(T)`, `N_0(T) = (T/2pi) log(T/(2pi e)) + 7/8`,
  `|E(T)| <= e(T) := 0.112 log T + 0.278 log log T + 2.53` (T >= 14).
- No zero has `0 < Im rho < 14`; zeros are symmetric under `gamma -> -gamma, conj`.
- `sum_rho 1/|gamma_rho|^2 <= 0.05` (tail by partial summation with N(T); numerics give
  0.0421 for the first 199 pairs).

## E1. Denominator (exact constants)
For |t| <= 1: `|P(t)| >= exp(-2 * 0.05) = e^{-0.1}`; `(sin(delta t)/(delta t))^M >= exp(-L'^2/(5M))`;
`Re phihat_eta(t) >= cos eta`. Hence
`||f||^2 >= (1/pi) e^{-0.2} exp(-2L'^2/(5M)) cos^2(eta) =: c_0`.

## E2. Polynomial factor on the strip, x = Re z > T, |Im z| < 1/2
`|1 - z/gamma'| <= (|x - u'| + 1)/|u'|`, u' = Re gamma'. Pairing +-u (u > 0):

```text
log|P(z)| <= Phi_T(x) := int_{14}^{T} G_x(u) dN(u),
G_x(u) = log((x+1)^2 - u^2) - 2 log u,     G_x'(u) < 0 on (0, T].
```

Integration by parts with N(14) = 0:
`Phi_T(x) = G_x(T) N(T) + int_{14}^{T} |G_x'(u)| N(u) du`
`        <= G_x(T) N_s(T) + int_{14}^{T} |G_x'(u)| (N_0(u) + e(u)) du`,
where N_s(T) = N_0(T) + sign(G_x(T)) e(T). Every term is an explicit one-variable
integral.

## E3. Fourier factor
`log|psihat(z)| <= -M log(L' x / M) + M delta^2/8 + eta/2`, delta = L'/M.

## E4. Tail sum
For x >= T put `F(x) = 2[Phi_T(x) + log|psihat|_bound(x)]`. With M > 2N(T) + 2,
`F` is eventually decreasing and

```text
sum_{|Re gamma| > T} m |fhat(gamma)|^2 <= 2 int_{T}^{inf} e^{F(x)} dN(x)
   <= 2 [ e^{F(T)} N(T+1) ... ]   (partial summation, explicit)
```

## E5. Final inequality
`lambda(L) <= (2/c_0) * TailBound(L; T, M, eta)`. Choose
`M = floor(L' T / e)`, `eta = 1/L`, and T from `log(T/2pi) = (pi/e)(1 - 2 eps) L'`,
eps = L'^{-1/2}; evaluate E2–E4 with outward-rounded quadrature (Arb) on a grid of L
and prove monotonicity in L for L >= L_0 to obtain the explicit statement.

## E6. Analytic majorant (all large L)
For x > T, X = x+1, s = X/T, ell_e = log(T/(2 pi e)) >= 0, e = e(T). From E2, using
N(u) <= (u/2pi) ell_e + 7/8 + e on [14, T] and extending the ell_e-integral to [0, T]:

```text
Phi_T(x) <= (ell_e T/2pi) g(s) + (7/4 + 2e) log(X/14) + 2e log(T/2),
g(s) = (1+s) log(1+s) - (s-1) log(s-1)   (increasing, g(1) = 2 log 2, g(s) <= 2 + 2 log s).
```

(The last inequality: with t = 1/s, g(s) - 2 log s = 2 + sum_k t^{2k}(2/(2k+1) - 1/k) <= 2.)
With M = floor(r L' T), r' = M/(L'T), log(x/T) >= log s - 2/T, and
`sum_{gamma>T} gamma^{-2} <= (log(T/2pi)+1)/(2 pi T) + (2e + 0.21)/T^2` (partial summation,
e(u) - e(T) <= 0.42 log(u/T)), one gets, with q = kappa/pi when T = e^{kappa L'},

```text
ln lambda(L) <= -L' T [2 r' log(1/r') - A*(q, rho)] + P(L),
A*(q, rho) = sup_{s>=1} [q g(s) - 2 rho log s],   rho = r' - (2 + c_b)/(2 T L'),
c_b = 2(7/4 + 2e),
P(L) = 4 r' L' + c_b log(T/14) + 4 e log(T/2) + L'^2/(4M) + eta
       + log(2/c0) + log(T (log(T/2pi)+1)/(2pi) + 2e + 0.21).
```

A* is bounded rigorously by subdivision in s (g increasing) plus the far bound
2q - 2(rho - q) log S. Uniformity for L >= L1: delta(L) = r - rho is decreasing, so
alpha(L) >= alpha_min (endpoint evaluation, x log(1/x) concave); P(L) <= C L^2 with
explicit C (each coefficient non-increasing in L); and e^{kappa L}/L is increasing. Hence
the single inequality `[alpha_min e^{-2 eta kappa}(1 - 2eta/L1) - c] e^{kappa L1}/L1 > C`
gives `ln lambda(L) <= -c L e^{kappa L}` for every L >= L1.
Cross-check: at the same (T, M) the cell bound of E4 is always below this majorant
(L = 13: -2.32e6 vs -1.28e6), as it must be.
