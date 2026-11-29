import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Eigenvalue counting in the finite-codimension lemma

The counting step and the final constant in the lemma "Finite codimension at every
radius": for eigenvalues `κ ∈ [0,1]` of a time--band-limiting operator,
`#{κ ≥ d} ≤ ∑ κ + (∑ κ(1-κ))/d`, and the choice `d = β/(2(β-m₀))` leaves `β/2`.
-/

namespace WindowWeil

open Finset

/-- For `κ ∈ [0,1]` and `d > 0`: `1_{κ ≥ d} ≤ κ + κ(1-κ)/d`. -/
theorem indicator_le_quadratic (κ d : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hd : 0 < d) :
    (if d ≤ κ then (1 : ℝ) else 0) ≤ κ + κ * (1 - κ) / d := by
  have hq : 0 ≤ κ * (1 - κ) := mul_nonneg hκ0 (by linarith)
  split_ifs with h
  · have : 1 - κ ≤ κ * (1 - κ) / d := by
      rw [le_div_iff₀ hd]
      nlinarith
    linarith
  · have : 0 ≤ κ * (1 - κ) / d := div_nonneg hq hd.le
    linarith

/-- The number of `κ_i ≥ d` is at most `∑ κ_i + (∑ κ_i (1-κ_i))/d`. -/
theorem count_ge_le {ι : Type*} (s : Finset ι) (κ : ι → ℝ) (d : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ κ i) (h1 : ∀ i ∈ s, κ i ≤ 1) (hd : 0 < d) :
    ((s.filter (fun i => d ≤ κ i)).card : ℝ)
      ≤ ∑ i ∈ s, κ i + (∑ i ∈ s, κ i * (1 - κ i)) / d := by
  classical
  have hcard : ((s.filter (fun i => d ≤ κ i)).card : ℝ)
      = ∑ i ∈ s, (if d ≤ κ i then (1 : ℝ) else 0) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, Finset.sum_div, ← Finset.sum_add_distrib]
  exact sum_le_sum fun i hi => indicator_le_quadratic (κ i) d (h0 i hi) (h1 i hi) hd

/-- The choice `d = β/(2(β - m₀))` gives the coercivity constant `β/2`. -/
theorem codim_constant (β m₀ : ℝ) (h : 0 < β - m₀) :
    β - (β - m₀) * (β / (2 * (β - m₀))) = β / 2 := by
  field_simp
  ring

/-- The final quadratic-form step in the finite-codimension argument.
If the low-frequency contribution is bounded by `d * ‖f‖²`, and the
multiplier splitting gives `β‖f‖² - (β-m₀) low ≤ q[f]`, then the choice of
head threshold encoded by `β - (β-m₀)d = β/2` yields coercivity. This is an
algebraic lemma; it does not assert the spectral-tail hypothesis for the
time--band-limiting operator. -/
theorem coercive_from_spectral_tail
    (β m₀ d normSq low q : ℝ)
    (hnorm : 0 ≤ normSq)
    (hm₀ : m₀ ≤ β)
    (hconstant : β - (β - m₀) * d = β / 2)
    (hsplit : β * normSq - (β - m₀) * low ≤ q)
    (htail : low ≤ d * normSq) :
    β / 2 * normSq ≤ q := by
  have hcoef : 0 ≤ β - m₀ := sub_nonneg.mpr hm₀
  have hmul := mul_le_mul_of_nonneg_left htail hcoef
  nlinarith [hmul, hconstant]

end WindowWeil
