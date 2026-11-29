import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic

/-!
# Reflection-positive jump Hamiltonian: finite algebraic core

This module formalizes two exact kernels used in the manuscript's
reflection-positive reconstruction and relative-universality propositions.

* `weightedGram_nonnegative` is the finite positive-measure Gram argument.
  It is independent of RH and of any numerical zero table.
* `continuous_clock_eq_log` proves that a continuous multiplicative clock,
  normalized at `2`, is necessarily the logarithm on the positive reals.

The passage from the finite Gram identity to the manuscript's infinite zero
measure still requires summability and density arguments; those obligations
are deliberately not hidden here.
-/

namespace WindowWeil.JumpHamiltonian

open scoped BigOperators

/-- Finite weighted Gram form underlying reflection positivity. -/
def weightedGram {Γ I : Type*} [Fintype Γ] [Fintype I]
    (weight : Γ → ℝ) (vector : Γ → I → ℂ) (coeff : I → ℂ) : ℝ :=
  ∑ γ, weight γ * Complex.normSq (∑ i, coeff i * vector γ i)

/-- A finite positive atomic measure gives a nonnegative Gram form. -/
theorem weightedGram_nonnegative {Γ I : Type*} [Fintype Γ] [Fintype I]
    (weight : Γ → ℝ) (vector : Γ → I → ℂ) (coeff : I → ℂ)
    (hweight : ∀ γ, 0 ≤ weight γ) :
    0 ≤ weightedGram weight vector coeff := by
  unfold weightedGram
  exact Finset.sum_nonneg fun γ _ ↦
    mul_nonneg (hweight γ) (Complex.normSq_nonneg _)

/-- The abstract covariance kernel associated with the same finite atomic
measure.  In the application `vector γ i = exp (-γ t_i)`. -/
def covariance {Γ I : Type*} [Fintype Γ]
    (weight : Γ → ℝ) (vector : Γ → I → ℂ) (i j : I) : ℂ :=
  ∑ γ, (weight γ : ℂ) * star (vector γ i) * vector γ j

/-- A continuous multiplicative clock normalized by `clock 2 = log 2` is the
ordinary logarithm on positive arguments.  This is the analytic core of the
manuscript's relative clock uniqueness statement. -/
theorem continuous_clock_eq_log
    (clock : ℝ → ℝ)
    (hmul : ∀ x y : ℝ, 0 < x → 0 < y →
      clock (x * y) = clock x + clock y)
    (hcontinuous : Continuous clock)
    (hnormalized : clock 2 = Real.log 2) :
    ∀ x : ℝ, 0 < x → clock x = Real.log x := by
  have hclock_one : clock 1 = 0 := by
    have h := hmul 1 1 (by positivity) (by positivity)
    norm_num at h
    linarith
  let h : ℝ →+ ℝ :=
    { toFun := fun t ↦ clock (Real.exp t)
      map_zero' := by simp [hclock_one]
      map_add' := by
        intro x y
        rw [Real.exp_add]
        exact hmul _ _ (Real.exp_pos x) (Real.exp_pos y) }
  have hcont : Continuous h := hcontinuous.comp Real.continuous_exp
  have hlinear (t : ℝ) : h t = t * h 1 := by
    have hs := map_real_smul h hcont t (1 : ℝ)
    simpa [smul_eq_mul] using hs
  have hlogtwo : h (Real.log 2) = Real.log 2 := by
    change clock (Real.exp (Real.log 2)) = Real.log 2
    rw [Real.exp_log (by norm_num)]
    exact hnormalized
  have h_one : h 1 = 1 := by
    rw [hlinear] at hlogtwo
    have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    apply (mul_left_cancel₀ hne)
    simpa [mul_comm] using hlogtwo
  intro x hx
  calc
    clock x = clock (Real.exp (Real.log x)) := by rw [Real.exp_log hx]
    _ = h (Real.log x) := rfl
    _ = Real.log x * h 1 := hlinear _
    _ = Real.log x := by rw [h_one, mul_one]

end WindowWeil.JumpHamiltonian
