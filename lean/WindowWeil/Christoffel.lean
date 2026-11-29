import Mathlib.Analysis.Complex.Basic

/-!
# Variational Christoffel bounds for a window state

These order-theoretic estimates formalize the test-vector and zero-coefficient
bounds in the paper's width proposition.  The Taylor remainder estimate
converting them into a quantitative peak-width theorem is not included here.
-/

namespace WindowWeil.Christoffel

/-- Ratios of a nonnegative quadratic form to a nonzero evaluation weight. -/
def ratioSet {V : Type*} (q : V → ℝ) (eval : V → ℂ) : Set ℝ :=
  {r | ∃ v, eval v ≠ 0 ∧ r = q v / (‖eval v‖) ^ 2}

/-- The Christoffel value is the infimum of all admissible evaluation ratios. -/
noncomputable def christoffel {V : Type*} (q : V → ℝ) (eval : V → ℂ) : ℝ :=
  sInf (ratioSet q eval)

/-- Nonnegativity of the form makes its Christoffel ratio set bounded below. -/
theorem ratioSet_bddBelow {V : Type*} (q : V → ℝ) (eval : V → ℂ)
    (hq : ∀ v, 0 ≤ q v) : BddBelow (ratioSet q eval) := by
  refine ⟨0, ?_⟩
  intro r hr
  rcases hr with ⟨v, hv, rfl⟩
  exact div_nonneg (hq v) (sq_nonneg (‖eval v‖))

/-- The infimum defining a Christoffel function is no larger than the
quotient evaluated at any admissible trial vector. -/
theorem christoffel_le_test {V : Type*} (q : V → ℝ) (eval : V → ℂ)
    (hq : ∀ v, 0 ≤ q v) (e : V) (he : eval e ≠ 0) :
    christoffel q eval ≤ q e / (‖eval e‖) ^ 2 := by
  unfold christoffel
  apply csInf_le (ratioSet_bddBelow q eval hq)
  exact ⟨e, he, rfl⟩

/-- A lower bound on the form by a zero's weighted coefficient implies the
coefficient bound used in the paper's width proposition. -/
theorem zero_coefficient_sq_le {mass lambda value : ℝ}
    (hmass : 0 < mass)
    (hform : 2 * mass * value ≤ lambda) :
    value ≤ lambda / (2 * mass) := by
  rw [le_div_iff₀ (by positivity : 0 < 2 * mass)]
  nlinarith

end WindowWeil.Christoffel
