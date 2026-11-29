import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Finite Hecke counting kernels

This module formalizes the exact finite counting statement behind the
shear-free part of Proposition `prop:split`.  It does not formalize the
Dirichlet-series continuation or the Weil explicit formula.
-/

namespace WindowWeil.Hecke

/-- Divisors `d | n` are in bijection with shear-free Hermite-normal-form
pairs `(d, n / d)`. -/
theorem shearFreePairs_card (n : Nat) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  rw [← Nat.map_div_right_divisors]
  exact Finset.card_map _

/-- The finite index-n Hermite-normal-form matrix count: for each diagonal
factor pair (a,d) with a*d=n, the shear entry has exactly d choices
0 ≤ b < d. -/
def hnfMatrixCount (n : Nat) : Nat :=
  ∑ pair ∈ n.divisorsAntidiagonal, (Finset.range pair.2).card

/-- Summing the shear fibers over all diagonal pairs gives the exact finite
coefficient sum over divisors. This does not assert an analytic Dirichlet
series identity. -/
theorem hnfMatrixCount_eq_divisorSum (n : Nat) :
    hnfMatrixCount n = ∑ d ∈ n.divisors, d := by
  unfold hnfMatrixCount
  simp only [Finset.card_range]
  rw [← Nat.map_div_left_divisors, Finset.sum_map]
  rfl

/-- The full finite HNF coefficient is the divisor-sum function sigma_1.
This identifies the finite coefficient with the standard arithmetic function;
it does not yet identify HNF data with all finite-index subgroups of Z^2. -/
theorem hnfMatrixCount_eq_sigma_one (n : Nat) :
    hnfMatrixCount n = ArithmeticFunction.sigma 1 n := by
  rw [hnfMatrixCount_eq_divisorSum, ArithmeticFunction.sigma_one_apply]

/-- At the coefficient level, the full HNF count is the Dirichlet convolution
of the constant-one function with the identity coefficient function. This is
the arithmetic-coefficient kernel behind zeta(s) zeta(s-1); analytic series
convergence and HNF classification are separate obligations. -/
theorem hnfMatrixCount_eq_zeta_mul_id (n : Nat) :
    hnfMatrixCount n =
      ((ArithmeticFunction.zeta : ArithmeticFunction Nat) * ArithmeticFunction.id) n := by
  calc
    hnfMatrixCount n = ArithmeticFunction.sigma 1 n := hnfMatrixCount_eq_sigma_one n
    _ = (ArithmeticFunction.zeta * ArithmeticFunction.pow 1) n := by
      rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma]
    _ = (ArithmeticFunction.zeta * ArithmeticFunction.id) n := by
      rw [ArithmeticFunction.pow_one_eq_id]
/-- The divisor-counting function `tau(n)`. -/
def tau (n : Nat) : Nat := n.divisors.card

/-- Exact finite split-sector count: factor pairs of `n`, representing the
shear-free Hermite normal forms with diagonal entries whose product is `n`,
are counted by `tau(n)`. -/
theorem splitCount_eq_tau (n : Nat) :
    n.divisorsAntidiagonal.card = tau n := by
  exact shearFreePairs_card n

/-- The split-sector coefficient is the Dirichlet convolution of the
constant-one coefficient function with itself. This is the coefficient-level
identity underlying the analytic series `sum tau(n) n^(-s) = zeta(s)^2`;
the analytic convergence and series multiplication are separate. -/
theorem tau_eq_zeta_dirichlet_square (n : Nat) :
    tau n =
      (((ArithmeticFunction.zeta : ArithmeticFunction Nat) *
        ArithmeticFunction.zeta) n) := by
  rw [ArithmeticFunction.zeta_mul_apply]
  simp only [tau]
  calc
    n.divisors.card = ∑ _d ∈ n.divisors, (1 : Nat) := by simp
    _ = ∑ d ∈ n.divisors, ArithmeticFunction.zeta d := by
      apply Finset.sum_congr rfl
      intro d hd
      symm
      exact ArithmeticFunction.zeta_apply_ne
        (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))

end WindowWeil.Hecke
