import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Concrete link: the Lee--Yang line of the marking ensemble (`cor:leeyang`)

Stated for mathlib's `riemannZeta`, with mathlib's `RiemannHypothesis` as the cited input.
The partition function of the marking ensemble is `Z(s) = ζ(s - 2) / ζ(s)`. In the strip
`0 < Re s < 1` the numerator does not vanish (proved here from the functional equation), so the Fisher
singularities of `Z` in the strip are the zeros of `ζ`; under RH they lie on `Re s = 1/2`.
-/

namespace WindowWeil.Paper.Concrete

open Complex Real

/-- In the strip `0 < Re s < 1`, `ζ(s - 2) ≠ 0`. -/
theorem zeta_sub_two_ne_zero (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) : riemannZeta (s - 2) ≠ 0 := by
  set w : ℂ := 3 - s with hw
  have hre : w.re = 3 - s.re := by simp [hw]
  have hw2 : 2 < w.re := by rw [hre]; linarith
  have hw3 : w.re < 3 := by rw [hre]; linarith
  have hnat : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hone : w ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hsub : s - 2 = 1 - w := by rw [hw]; ring
  rw [hsub, riemannZeta_one_sub hnat hone]
  have hπ : (2 * (π : ℂ)) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hpow : (2 * (π : ℂ)) ^ (-w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  have hgamma : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have hcos : Complex.cos (π * w / 2) ≠ 0 := by
    intro h
    rw [Complex.cos_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h' : (π : ℂ) * w = (π : ℂ) * (2 * k + 1) := by linear_combination 2 * hk
    have hk' : w = 2 * k + 1 := mul_left_cancel₀ hπ0 h'
    have := congrArg Complex.re hk'
    simp at this
    have h2 : (2 : ℝ) < 2 * k + 1 := by linarith
    have h3 : (2 : ℝ) * k + 1 < 3 := by linarith
    have hk1 : (1 : ℝ) / 2 < k := by linarith
    have hk2 : (k : ℝ) < 1 := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have : k < 1 := by exact_mod_cast hk2
    omega
  have hzeta : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hgamma) hcos) hzeta

/-- `cor:leeyang`: under RH, every zero of `ζ` in the strip, hence every Fisher singularity of
`Z(s) = ζ(s - 2)/ζ(s)` there, lies on `Re s = 1/2`, and the numerator does not vanish there. -/
theorem leeyang_line (hRH : RiemannHypothesis) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hs : riemannZeta s = 0) : riemannZeta (s - 2) ≠ 0 ∧ s.re = 1 / 2 := by
  refine ⟨zeta_sub_two_ne_zero s h0 h1, hRH s hs ?_ ?_⟩
  · rintro ⟨n, rfl⟩
    simp at h0
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rintro rfl
    simp at h1

end WindowWeil.Paper.Concrete
