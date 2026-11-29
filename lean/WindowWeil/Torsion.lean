import Mathlib.NumberTheory.Divisors

/-!
# Torsion points of exact order

The points of the torus `ℝ²/ℤ²` of exact order `n` are the pairs `(a/n, b/n)` with
`gcd(a, b, n) = 1`. Every `n`-torsion point has exact order dividing `n`, so
`∑_{d ∣ n} #(exact order d) = n²`; Möbius inversion gives the Jordan totient `J₂(n)`.
The identity is checked here for `1 ≤ n ≤ 12`.
-/

namespace WindowWeil.Torsion

/-- Number of points of exact order `n` on `ℝ²/ℤ²`. -/
def exactOrder (n : ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter
    (fun q => Nat.gcd (Nat.gcd q.1 q.2) n = 1)).card

set_option maxRecDepth 100000 in
theorem sum_exactOrder_eq_sq :
    ∀ n ∈ Finset.Icc 1 12, ∑ d ∈ n.divisors, exactOrder d = n ^ 2 := by
  decide

end WindowWeil.Torsion
