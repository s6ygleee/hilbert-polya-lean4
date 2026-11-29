import WindowWeil.HNF
import WindowWeil.Hecke
import WindowWeil.LatticeDirichlet
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Concrete lattice and split-sector links

This file connects the normalized HNF parameterization to actual finite-index
additive sublattices of `ℤ × ℤ`, proves the all-index count and the split-sector
Dirichlet-series identity in its true half-plane of absolute convergence, and
records the generic logarithmic-derivative scaling. It does not identify a Weil
test space or prove that the residual form in `cor:latticeprojection` is
indefinite; the latter requires additional definitions and a separate sign
argument.
-/

open scoped LSeries.notation

namespace WindowWeil.Paper.Concrete

open WindowWeil.HNF

/-- Actual index-`n` sublattices of the integer plane are exactly the HNF data
whose determinant is `n`. -/
noncomputable def hnfAtEquivSublattices (n : ℕ) :
    At n ≃ SublatticesOfIndex n where
  toFun h := ⟨hnfToFiniteIndex h.1, by
    rw [quotientCard_hnfToFiniteIndex]
    exact h.2⟩
  invFun S := ⟨hnfEquivFiniteIndexSublattice.symm S.1, by
    calc
      index (hnfEquivFiniteIndexSublattice.symm S.1) =
          quotientCard (hnfToFiniteIndex (hnfEquivFiniteIndexSublattice.symm S.1)) :=
        (quotientCard_hnfToFiniteIndex _).symm
      _ = quotientCard S.1 := congrArg quotientCard
        (hnfEquivFiniteIndexSublattice.apply_symm_apply S.1)
      _ = n := S.2⟩
  left_inv := by
    intro h
    apply Subtype.ext
    exact hnfEquivFiniteIndexSublattice.symm_apply_apply h.1
  right_inv := by
    intro S
    apply Subtype.ext
    exact hnfEquivFiniteIndexSublattice.apply_symm_apply S.1

/-- The actual index-`n` sublattices inherit a finite structure from HNF. -/
noncomputable def sublatticesOfIndexFintype (n : ℕ) (hn : 0 < n) :
    Fintype (SublatticesOfIndex n) := by
  letI : Fintype (At n) := allHNF_fintype n hn
  exact Fintype.ofEquiv (At n) (hnfAtEquivSublattices n)

/-- The number of actual index-`n` sublattices of `ℤ²` is `σ₁(n)`. -/
theorem finiteIndexSublattice_count_eq_sigma_one (n : ℕ) (hn : 0 < n) :
    @Fintype.card (SublatticesOfIndex n) (sublatticesOfIndexFintype n hn) =
      ArithmeticFunction.sigma 1 n := by
  letI : Fintype (At n) := allHNF_fintype n hn
  letI : Fintype (SublatticesOfIndex n) := sublatticesOfIndexFintype n hn
  calc
    @Fintype.card (SublatticesOfIndex n) (sublatticesOfIndexFintype n hn) =
        @Fintype.card (At n) (allHNF_fintype n hn) :=
      (Fintype.card_congr (hnfAtEquivSublattices n)).symm
    _ = WindowWeil.Hecke.hnfMatrixCount n := allHNF_card_eq_hnfMatrixCount n hn
    _ = ∑ d ∈ n.divisors, d := WindowWeil.Hecke.hnfMatrixCount_eq_divisorSum n
    _ = ArithmeticFunction.sigma 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]

/-- The counting function of actual finite-index sublattices of `ℤ × ℤ`.
It is set to zero at index zero, which is invisible to Mathlib's Dirichlet
series. -/
noncomputable def latticeCount (n : ℕ) : ℕ :=
  if hn : 0 < n then
    @Fintype.card (SublatticesOfIndex n) (sublatticesOfIndexFintype n hn)
  else 0

/-- At every positive index, the actual subgroup count agrees with the
all-HNF coefficient. -/
theorem latticeCount_eq_hnfMatrixCount {n : ℕ} (hn : 0 < n) :
    latticeCount n = WindowWeil.Hecke.hnfMatrixCount n := by
  rw [latticeCount, dif_pos hn,
    finiteIndexSublattice_count_eq_sigma_one n hn]
  exact (WindowWeil.Hecke.hnfMatrixCount_eq_sigma_one n).symm

/-- The Dirichlet series of the actual sublattice count is
`ζ(s) ζ(s - 1)` in its half-plane of absolute convergence. -/
theorem lseries_actual_sublattice_count_eq_riemannZeta_mul_shift
    {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n : ℕ => (latticeCount n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 1) := by
  calc
    LSeries (fun n : ℕ => (latticeCount n : ℂ)) s =
        LSeries (fun n : ℕ => (WindowWeil.Hecke.hnfMatrixCount n : ℂ)) s := by
      apply LSeries_congr
      intro n hn
      exact_mod_cast latticeCount_eq_hnfMatrixCount (Nat.pos_of_ne_zero hn)
    _ = riemannZeta s * riemannZeta (s - 1) :=
      WindowWeil.Hecke.lseries_hnfMatrixCount_eq_riemannZeta_mul_shift hs

private theorem zetaNatCast_eq_zetaComplex :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp
  · simp [ArithmeticFunction.zeta_apply_ne hn]

/-- The Dirichlet series of the split coefficient `τ(n)` is `ζ(s)^2` on the
full half-plane `Re(s) > 1`. -/
theorem lseries_tau_eq_riemannZeta_sq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (WindowWeil.Hecke.tau n : ℂ)) s =
      riemannZeta s ^ 2 := by
  let zNat : ArithmeticFunction ℕ := ArithmeticFunction.zeta
  let zC : ArithmeticFunction ℂ := ArithmeticFunction.zeta
  have hz : LSeriesSummable zC s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have hζseries : LSeries zC s = riemannZeta s :=
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  have hcast : (zNat : ArithmeticFunction ℂ) = zC :=
    zetaNatCast_eq_zetaComplex
  have hmulCast : ((zNat * zNat : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) =
      (zC * zC : ArithmeticFunction ℂ) := by
    rw [ArithmeticFunction.natCoe_mul, hcast]
  calc
    LSeries (fun n : ℕ => (WindowWeil.Hecke.tau n : ℂ)) s =
        LSeries (↗(zC * zC)) s := by
      apply LSeries_congr
      intro n hn
      calc
        (WindowWeil.Hecke.tau n : ℂ) =
            ((zNat * zNat : ArithmeticFunction ℕ) n : ℂ) :=
          congrArg (fun m : ℕ => (m : ℂ)) (WindowWeil.Hecke.tau_eq_zeta_dirichlet_square n)
        _ = (((zNat * zNat : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) n) := rfl
        _ = ((zC * zC : ArithmeticFunction ℂ) n) := congrArg
          (fun f : ArithmeticFunction ℂ => f n) hmulCast
    _ = (LSeries (↗zC) s) ^ 2 := by
      rw [ArithmeticFunction.LSeries_mul' hz hz]
      ring
    _ = riemannZeta s ^ 2 := by rw [hζseries]

/-- Logarithmic differentiation doubles under squaring wherever the original
function is differentiable and nonzero. This is the formal algebraic core of
the log-derivative clause in `prop:split`; no zeta zero-free theorem is hidden
in this generic statement. -/
theorem negative_log_derivative_square {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f s) (hne : f s ≠ 0) :
    -deriv (fun z : ℂ => f z ^ 2) s / (f s ^ 2) =
      2 * (-deriv f s / f s) := by
  have hderiv : deriv (fun z : ℂ => f z ^ 2) s = 2 * f s * deriv f s := by
    change deriv (f ^ (2 : ℕ)) s = 2 * f s * deriv f s
    simpa using (hf.hasDerivAt.pow 2).deriv
  rw [hderiv]
  field_simp
  <;> ring

/-- The shear-free HNF count is the divisor function `τ(n)` at every positive
index. -/
theorem split_count_eq_tau (n : ℕ) (hn : 0 < n) :
    @Fintype.card (ShearFreeAt n) (shearFreeHNF_fintype n hn) =
      WindowWeil.Hecke.tau n :=
  shearFreeHNF_card_eq_tau n hn

/-- The all-index lattice Dirichlet coefficient is not the coefficient of
`ζ(s)` already at index two. This records the extra-factor obstruction at the
coefficient level; it does not assert indefiniteness of an undefined residual
quadratic form. -/
theorem all_lattice_count_differs_from_zeta_coefficient_at_two :
    WindowWeil.Hecke.hnfMatrixCount 2 ≠ (1 : ℕ) := by
  rw [WindowWeil.Hecke.hnfMatrixCount_eq_divisorSum]
  decide

end WindowWeil.Paper.Concrete
