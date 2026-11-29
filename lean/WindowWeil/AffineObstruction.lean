import Mathlib.Tactic

/-!
# An affine two-block obstruction

This file gives the explicit elementary counterexample used by obstruction
(O1) in the manuscript.  It shows that a uniformly coercive complement,
positivity at one radius, and affine (hence continuous) radius dependence do
not force positivity at later radii.
-/

namespace WindowWeil.AffineObstruction

/-- A symmetric diagonal two-block quadratic family.  The first coordinate is
the head block and the second coordinate is the uniformly coercive complement. -/
def twoBlockForm (radius x y : ℝ) : ℝ :=
  (1 - radius) * x ^ 2 + y ^ 2

/-- The complement block has coercivity constant one, uniformly in radius. -/
theorem complement_uniformly_coercive (radius y : ℝ) :
    y ^ 2 ≤ twoBlockForm radius 0 y := by
  simp [twoBlockForm]

/-- At radius zero the whole two-block form is nonnegative. -/
theorem nonnegative_at_zero (x y : ℝ) :
    0 ≤ twoBlockForm 0 x y := by
  simp [twoBlockForm, add_nonneg (sq_nonneg x) (sq_nonneg y)]

/-- At radius zero the form is in fact positive definite. -/
theorem positive_at_zero_of_ne {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < twoBlockForm 0 x y := by
  rcases hxy with hx | hy
  · have hxsq : 0 < x ^ 2 := by positivity
    have hysq : 0 ≤ y ^ 2 := sq_nonneg y
    simp only [twoBlockForm, sub_zero, one_mul]
    linarith
  · have hxsq : 0 ≤ x ^ 2 := sq_nonneg x
    have hysq : 0 < y ^ 2 := by positivity
    simp only [twoBlockForm, sub_zero, one_mul]
    linarith

/-- The family is exactly affine in the radius parameter. -/
theorem affine_in_radius (r₀ r₁ t x y : ℝ) :
    twoBlockForm ((1 - t) * r₀ + t * r₁) x y =
      (1 - t) * twoBlockForm r₀ x y + t * twoBlockForm r₁ x y := by
  simp only [twoBlockForm]
  ring

/-- In particular, each scalar matrix coefficient is continuous in radius. -/
theorem continuous_in_radius (x y : ℝ) :
    Continuous (fun radius : ℝ => twoBlockForm radius x y) := by
  unfold twoBlockForm
  fun_prop

/-- The same family has a negative direction at the later radius `2`. -/
theorem negative_at_two :
    twoBlockForm 2 1 0 < 0 := by
  norm_num [twoBlockForm]

/-- Exact packaged counterexample to O1: uniform complement coercivity,
positive definiteness at one endpoint, and affine/continuous radius dependence
all hold, while positivity fails at a later radius. -/
theorem affine_twoBlock_counterexample :
    (∀ radius y : ℝ, y ^ 2 ≤ twoBlockForm radius 0 y) ∧
    (∀ x y : ℝ, 0 ≤ twoBlockForm 0 x y) ∧
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < twoBlockForm 0 x y) ∧
    (∀ r₀ r₁ t x y : ℝ,
      twoBlockForm ((1 - t) * r₀ + t * r₁) x y =
        (1 - t) * twoBlockForm r₀ x y + t * twoBlockForm r₁ x y) ∧
    (∀ x y : ℝ, Continuous (fun radius : ℝ => twoBlockForm radius x y)) ∧
    twoBlockForm 2 1 0 < 0 := by
  exact ⟨complement_uniformly_coercive, nonnegative_at_zero,
    fun _ _ h => positive_at_zero_of_ne h, affine_in_radius,
    continuous_in_radius, negative_at_two⟩

end WindowWeil.AffineObstruction
