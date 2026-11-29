import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# the digamma lower bounds used in `lem:fc`

From the series of `ψ`, `Re ψ(a + iy) = ψ(a) + Σ_{n ≥ 0} y² / ((n + a)((n + a)² + y²))` (external, classical).
Proved here: every term is nonnegative, so `Re ψ(a + iy) ≥ ψ(a)`; the summand is decreasing in `n`, so the sum is
at least `∫_a^∞ y² / (u (u² + y²)) du = ½ log(1 + y²/a²) ≥ log(|y|/a)`; with `ψ(1/4) = -γ - π/2 - 3 log 2`
(Gauss, external) and `γ < 0.5773` (classical value, external), `Re ψ(1/4 + iy) ≥ log|y| - 2.85`.
-/

namespace WindowWeil.Paper.Concrete.Window

open Real MeasureTheory intervalIntegral

/-- The summand `f(u) = y² / (u (u² + y²))`. -/
noncomputable def kern (y u : ℝ) : ℝ := y ^ 2 / (u * (u ^ 2 + y ^ 2))

/-- Antiderivative `G(u) = log u - ½ log(u² + y²)` on `u > 0`. -/
noncomputable def antider (y u : ℝ) : ℝ := Real.log u - Real.log (u ^ 2 + y ^ 2) / 2

theorem kern_nonneg (y u : ℝ) (hu : 0 < u) : 0 ≤ kern y u := by
  unfold kern; positivity

theorem hasDerivAt_antider (y u : ℝ) (hu : 0 < u) : HasDerivAt (antider y) (kern y u) u := by
  have hq : 0 < u ^ 2 + y ^ 2 := by positivity
  have h1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have h2 : HasDerivAt (fun u => u ^ 2 + y ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (y ^ 2)
  have h3 : HasDerivAt (fun u => Real.log (u ^ 2 + y ^ 2)) ((2 * u) / (u ^ 2 + y ^ 2)) u :=
    h2.log hq.ne'
  have h4 := h1.sub (h3.div_const 2)
  unfold antider
  convert h4 using 1
  unfold kern
  field_simp
  ring

theorem kern_antitoneOn (y a : ℝ) (ha : 0 < a) : AntitoneOn (kern y) (Set.Ici a) := by
  intro u hu v hv huv
  have hu0 : 0 < u := lt_of_lt_of_le ha hu
  have hv0 : 0 < v := lt_of_lt_of_le ha hv
  unfold kern
  apply div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
  have : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu0.le huv 2
  nlinarith [mul_le_mul huv this (by positivity) hv0.le]

/-- `∫_a^b f = G(b) - G(a)` for `0 < a ≤ b`. -/
theorem integral_kern (y a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, kern y u = antider y b - antider y a := by
  apply integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [Set.uIcc_of_le hab] at hu
    exact hasDerivAt_antider y u (lt_of_lt_of_le ha hu.1)
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
    apply ContinuousAt.continuousWithinAt
    have hne : u * (u ^ 2 + y ^ 2) ≠ 0 := by positivity
    have hc : ContinuousAt (fun u : ℝ => u * (u ^ 2 + y ^ 2)) u := by fun_prop
    exact (continuousAt_const (y := y ^ 2)).div hc hne

/-- Finite comparison: `G(a + N) - G(a) ≤ Σ_{i<N} f(a + i)`. -/
theorem antider_le_partialSum (y a : ℝ) (ha : 0 < a) (N : ℕ) :
    antider y (a + N) - antider y a ≤ ∑ i ∈ Finset.range N, kern y (a + i) := by
  have hanti : AntitoneOn (kern y) (Set.Icc a (a + N)) :=
    (kern_antitoneOn y a ha).mono (fun u hu => hu.1)
  have h := AntitoneOn.integral_le_sum hanti
  rw [integral_kern y a (a + N) ha (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])] at h
  exact h

/-- `G(b) ≥ -y²/(2b²)` for `b > 0`. -/
theorem antider_lower (y b : ℝ) (hb : 0 < b) : -(y ^ 2 / (2 * b ^ 2)) ≤ antider y b := by
  unfold antider
  have hb2 : 0 < b ^ 2 := by positivity
  have hsplit : Real.log (b ^ 2 + y ^ 2) = 2 * Real.log b + Real.log (1 + y ^ 2 / b ^ 2) := by
    have : b ^ 2 + y ^ 2 = b ^ 2 * (1 + y ^ 2 / b ^ 2) := by field_simp
    rw [this, Real.log_mul hb2.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hlog : Real.log (1 + y ^ 2 / b ^ 2) ≤ y ^ 2 / b ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + y ^ 2 / b ^ 2 by positivity)
    linarith
  rw [hsplit]
  have : y ^ 2 / (2 * b ^ 2) = (y ^ 2 / b ^ 2) / 2 := by field_simp
  rw [this]
  linarith

/-- The series is at least `-G(a) = ½ log(a² + y²) - log a`. -/
theorem series_ge (y a S : ℝ) (ha : 0 < a) (hS : HasSum (fun n : ℕ => kern y (a + n)) S) :
    -antider y a ≤ S := by
  have hpart : ∀ N : ℕ, -antider y a - y ^ 2 / (2 * (a + N) ^ 2) ≤ S := by
    intro N
    have hN : 0 < a + N := by have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith
    have h1 := antider_le_partialSum y a ha N
    have h2 := antider_lower y (a + N) hN
    have h3 : ∑ i ∈ Finset.range N, kern y (a + i) ≤ S :=
      sum_le_hasSum (Finset.range N) (fun i _ => kern_nonneg y _ (by
        have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith)) hS
    linarith
  have hlim : Filter.Tendsto (fun N : ℕ => -antider y a - y ^ 2 / (2 * (a + N) ^ 2)) Filter.atTop
      (nhds (-antider y a)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => (2 * (a + N) ^ 2)) Filter.atTop Filter.atTop := by
      have hc : Filter.Tendsto (fun N : ℕ => a + (N : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop
      exact Filter.Tendsto.const_mul_atTop (by norm_num) ((Filter.tendsto_pow_atTop two_ne_zero).comp hc)
    have h1 : Filter.Tendsto (fun N : ℕ => y ^ 2 / (2 * (a + N) ^ 2)) Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds h0
    simpa using (tendsto_const_nhds (x := -antider y a)).sub h1
  exact le_of_tendsto' hlim hpart

/-- `-G(a) ≥ log|y| - log a` for `y ≠ 0`. -/
theorem neg_antider_ge (y a : ℝ) (ha : 0 < a) (hy : y ≠ 0) :
    Real.log |y| - Real.log a ≤ -antider y a := by
  unfold antider
  have hy2 : 0 < y ^ 2 := by positivity
  have h1 : Real.log (y ^ 2) ≤ Real.log (a ^ 2 + y ^ 2) := Real.log_le_log hy2 (by nlinarith [sq_nonneg a])
  have h2 : Real.log (y ^ 2) = 2 * Real.log |y| := by
    rw [← sq_abs, Real.log_pow]; push_cast; ring
  linarith

/-- The digamma lower bounds of `lem:fc`. External inputs: the real-part series of `ψ` at `1/4`, Gauss's value
`ψ(1/4) = -γ - π/2 - 3 log 2`, and the numerical value `γ < 0.5773`. -/
theorem digamma_bounds (rePsi : ℝ → ℝ) (psiQ : ℝ)
    (hser : ∀ y : ℝ, HasSum (fun n : ℕ => kern y (1 / 4 + n)) (rePsi y - psiQ))
    (hgauss : psiQ = -Real.eulerMascheroniConstant - π / 2 - 3 * Real.log 2)
    (hγ : Real.eulerMascheroniConstant < 0.5773) :
    (∀ y, psiQ ≤ rePsi y) ∧ (∀ y, y ≠ 0 → Real.log |y| - 2.85 ≤ rePsi y) := by
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · have h := (hser y).nonneg (fun n => kern_nonneg y _ (by
      have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith))
    linarith
  · have h1 := series_ge y (1 / 4) _ (by norm_num) (hser y)
    have h2 := neg_antider_ge y (1 / 4) (by norm_num) hy
    have hlog4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
    have hπ := Real.pi_lt_d2
    have hl2 := Real.log_two_lt_d9
    rw [hlog4] at h2
    rw [hgauss] at h1
    nlinarith

end WindowWeil.Paper.Concrete.Window
