import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic translations on the log-area line

This module closes the zero-independent algebraic core of the all-index Hecke
translation candidate.  It does not assert convergence of the unrestricted
prime sum and it does not construct a Hilbert--Polya operator.
-/

namespace WindowWeil.ArithmeticShift

/-- Translation by `a` on the log-area coordinate. -/
def logTranslate {E : Type*} (a : ℝ) (f : ℝ → E) : ℝ → E :=
  fun rho => f (rho - a)

theorem logTranslate_zero {E : Type*} (f : ℝ → E) :
    logTranslate 0 f = f := by
  funext rho
  simp [logTranslate]

theorem logTranslate_add {E : Type*} (a b : ℝ) (f : ℝ → E) :
    logTranslate a (logTranslate b f) = logTranslate (a + b) f := by
  funext rho
  simp only [logTranslate]
  congr 1
  ring


/-- Translation attached to an index `n`.  The value at `n=0` is harmless for
the definition; the multiplicative law below is stated for nonzero indices. -/
noncomputable def heckeTranslate {E : Type*} (n : ℕ) (f : ℝ → E) : ℝ → E :=
  logTranslate (Real.log n) f

/-- Positive-index Hecke translations form a representation of the
multiplicative monoid of indices. -/
theorem heckeTranslate_mul {E : Type*} (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (f : ℝ → E) :
    heckeTranslate m (heckeTranslate n f) = heckeTranslate (m * n) f := by
  rw [heckeTranslate, heckeTranslate, heckeTranslate, logTranslate_add]
  congr 1
  rw [Nat.cast_mul, Real.log_mul]
  · exact_mod_cast hm
  · exact_mod_cast hn

/-- The symmetric shift used by the even prime kernel. -/
def symmetricTranslate (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun rho => f (rho - a) + f (rho + a)

/-- A symmetric translation has the exact cosine multiplier on an even Fourier
mode. -/
theorem symmetricTranslate_cos (a t rho : ℝ) :
    symmetricTranslate a (fun x => Real.cos (t * x)) rho =
      2 * Real.cos (t * a) * Real.cos (t * rho) := by
  rw [symmetricTranslate]
  rw [show t * (rho - a) = t * rho - t * a by ring]
  rw [show t * (rho + a) = t * rho + t * a by ring]
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- A finite weighted family of symmetric arithmetic shifts. -/
def finiteSymmetricKernel {I : Type*} [DecidableEq I]
    (s : Finset I) (length weight : I → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun rho => ∑ i ∈ s, weight i * symmetricTranslate (length i) f rho

/-- Exact finite trace multiplier.  Substituting
`length(p,m)=m*log p` and `weight(p,m)=(log p)*p^(-m/2)` gives the finite
prime-power part of the explicit formula without inserting any zero. -/
theorem finiteSymmetricKernel_cos {I : Type*} [DecidableEq I]
    (s : Finset I) (length weight : I → ℝ) (t rho : ℝ) :
    finiteSymmetricKernel s length weight (fun x => Real.cos (t * x)) rho =
      (∑ i ∈ s, 2 * weight i * Real.cos (t * length i)) * Real.cos (t * rho) := by
  classical
  unfold finiteSymmetricKernel
  simp_rw [symmetricTranslate_cos]
  calc
    ∑ i ∈ s, weight i * (2 * Real.cos (t * length i) * Real.cos (t * rho)) =
        ∑ i ∈ s, (2 * weight i * Real.cos (t * length i)) * Real.cos (t * rho) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = (∑ i ∈ s, 2 * weight i * Real.cos (t * length i)) *
          Real.cos (t * rho) := by
          rw [Finset.sum_mul]

/-- At zero Fourier frequency the finite symmetric kernel is exactly twice
the sum of its weights.  For the negative prime weights in the explicit
formula this is the finite-cutoff obstruction to a uniform lower bound. -/
theorem finiteSymmetricKernel_constant {I : Type*} [DecidableEq I]
    (s : Finset I) (length weight : I → ℝ) (rho : ℝ) :
    finiteSymmetricKernel s length weight (fun _ => (1 : ℝ)) rho =
      ∑ i ∈ s, 2 * weight i := by
  classical
  unfold finiteSymmetricKernel symmetricTranslate
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- If `f` is supported in `[-L,L]`, a shift longer than `2L` has no pointwise
overlap with the unshifted function.  This is the exact local-finiteness
mechanism of the compact-core prime form. -/
theorem compactSupport_shift_overlap_zero {E : Type*} [Zero E]
    (f : ℝ → E) (L a rho : ℝ)
    (hvanish : ∀ x, x < -L ∨ L < x → f x = 0)
    (ha : 2 * L < a) :
    f rho = 0 ∨ f (rho - a) = 0 := by
  by_cases hzero : f rho = 0
  · exact Or.inl hzero
  · right
    have hrho : rho ≤ L := by
      by_contra h
      exact hzero (hvanish rho (Or.inr (lt_of_not_ge h)))
    apply hvanish (rho - a)
    left
    linarith

end WindowWeil.ArithmeticShift
