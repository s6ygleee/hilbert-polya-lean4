import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The finite-codimension-one short of a positive form

This file proves the explicit scalar-complement case of the positive-short
argument in Proposition `prop:short`. The old-variable space is arbitrary;
the eliminated complement is one-dimensional. No analytic or numerical input
is used.
-/

namespace WindowWeil.Paper.Concrete

/-- A quadratic block form with an arbitrary old-variable contribution and a
one-dimensional complement. The mixed block is encoded by `b x`. -/
def scalarComplementForm {P : Type*} (q b : P → ℝ) (c : ℝ)
    (x : P) (y : ℝ) : ℝ :=
  q x + 2 * b x * y + c * y ^ 2

/-- The Schur short obtained by eliminating the scalar complement. -/
noncomputable def scalarShortForm {P : Type*} (q b : P → ℝ) (c : ℝ)
    (x : P) : ℝ :=
  q x - (b x) ^ 2 / c

/-- Exact square completion for the scalar complement block. -/
theorem scalarComplement_square_completion {P : Type*}
    (q b : P → ℝ) (c : ℝ) (hc : c ≠ 0) (x : P) (y : ℝ) :
    scalarComplementForm q b c x y =
      scalarShortForm q b c x + c * (y + b x / c) ^ 2 := by
  unfold scalarComplementForm scalarShortForm
  field_simp [hc]
  <;> ring

/-- If the eliminated scalar block is strictly positive, the short is an
attained minimum, with the minimizer constructed explicitly. -/
theorem scalarComplement_attains_short {P : Type*}
    (q b : P → ℝ) (c : ℝ) (hc : 0 < c) (x : P) :
    ∃ y₀ : ℝ,
      scalarComplementForm q b c x y₀ = scalarShortForm q b c x ∧
      ∀ y : ℝ, scalarShortForm q b c x ≤ scalarComplementForm q b c x y := by
  let y₀ : ℝ := -(b x / c)
  refine ⟨y₀, ?_, ?_⟩
  · rw [scalarComplement_square_completion q b c (ne_of_gt hc) x y₀]
    simp [y₀]
  · intro y
    rw [scalarComplement_square_completion q b c (ne_of_gt hc) x y]
    exact le_add_of_nonneg_right
      (mul_nonneg (le_of_lt hc) (sq_nonneg (y + b x / c)))

/-- The codimension-one positive-short implication: positivity of the full
block form and strict positivity of the eliminated scalar block imply
positivity of its Schur short. The minimizer is supplied by
`scalarComplement_attains_short`, rather than assumed. -/
theorem scalar_short_nonneg_of_full_nonneg {P : Type*}
    (q b : P → ℝ) (c : ℝ) (hc : 0 < c)
    (hfull : ∀ x y, 0 ≤ scalarComplementForm q b c x y) :
    ∀ x, 0 ≤ scalarShortForm q b c x := by
  intro x
  obtain ⟨y₀, hmin, _⟩ := scalarComplement_attains_short q b c hc x
  rw [← hmin]
  exact hfull x y₀

end WindowWeil.Paper.Concrete
