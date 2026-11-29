import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import WindowWeil.Counting

/-!
# finite codimension at every radius (`lem:fc`)

The multiplier of the window form, exactly as in the manuscript,
`m_L(ξ) = Re ψ(1/4 + iξ/2) - log π - Σ_{log n < 2L} (2Λ(n)/√n) cos(ξ log n)`,
with mathlib's `Complex.digamma` and `ArithmeticFunction.vonMangoldt`.

Proved here: the lower bound `m_L ≥ m_{0,L}`, the high-frequency bound `m_L ≥ β` for `|ξ| ≥ Ω_L`, the splitting
inequality, the spectral tail estimate and the final constant `β/2`.

Hypotheses of two kinds:
* external inputs: the spectral decomposition of the time--band-limiting operator `K_L` (spectral theorem for a
  compact self-adjoint operator) and the Fourier representation of the form;
* the two digamma lower bounds `Re ψ(1/4 + iy) ≥ ψ(1/4)` and `Re ψ(1/4 + iy) ≥ log|y| - 2.85`. These are the
  manuscript's own computation from the series of `ψ` and are discharged in `WindowDigamma.lean`; here they are
  explicit parameters, not inputs.
-/

namespace WindowWeil.Paper.Concrete.Window

open Real Complex

/-- The active prime powers of the window `(-L, L)`: `1 ≤ n` and `log n < 2L`. -/
noncomputable def activeSet (L : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil (Real.exp (2 * L)) + 1)).filter fun n => 1 ≤ n ∧ Real.log n < 2 * L

/-- `Σ_L = Σ_{log n < 2L} 2Λ(n)/√n`. -/
noncomputable def SigmaL (L : ℝ) : ℝ :=
  ∑ n ∈ activeSet L, 2 * ArithmeticFunction.vonMangoldt n / Real.sqrt n

/-- The prime-power part of the multiplier. -/
noncomputable def primePart (L ξ : ℝ) : ℝ :=
  ∑ n ∈ activeSet L, 2 * ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (ξ * Real.log n)

/-- The multiplier `m_L(ξ)`. -/
noncomputable def mult (L ξ : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + I * ((ξ / 2 : ℝ) : ℂ))).re - Real.log π - primePart L ξ

theorem primePart_le_SigmaL (L ξ : ℝ) : primePart L ξ ≤ SigmaL L := by
  unfold primePart SigmaL
  apply Finset.sum_le_sum
  intro n _
  have hc : 0 ≤ 2 * ArithmeticFunction.vonMangoldt n / Real.sqrt n :=
    div_nonneg (mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg) (Real.sqrt_nonneg _)
  calc 2 * ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (ξ * Real.log n)
      ≤ 2 * ArithmeticFunction.vonMangoldt n / Real.sqrt n * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) hc
    _ = _ := by ring

/-- `m_L ≥ m_{0,L} = ψ(1/4) - log π - Σ_L`, from `Re ψ(1/4 + iy) ≥ ψ(1/4)`. -/
theorem mult_ge_m0 (L ψ₀ : ℝ) (hdig0 : ∀ y : ℝ, ψ₀ ≤ (Complex.digamma (1 / 4 + I * y)).re) (ξ : ℝ) :
    ψ₀ - Real.log π - SigmaL L ≤ mult L ξ := by
  unfold mult
  have := hdig0 (ξ / 2)
  have := primePart_le_SigmaL L ξ
  linarith

/-- `m_L(ξ) ≥ β` for `|ξ| ≥ Ω_L = 2π e^{Σ_L + β + 3}`, from `Re ψ(1/4 + iy) ≥ log|y| - 2.85`. -/
theorem mult_ge_beta (L β : ℝ)
    (hdig1 : ∀ y : ℝ, y ≠ 0 → Real.log |y| - 2.85 ≤ (Complex.digamma (1 / 4 + I * y)).re)
    (ξ : ℝ) (hξ : 2 * π * Real.exp (SigmaL L + β + 3) ≤ |ξ|) :
    β ≤ mult L ξ := by
  have hπ : 0 < π := Real.pi_pos
  have hΩ : 0 < 2 * π * Real.exp (SigmaL L + β + 3) := by positivity
  have hξ0 : ξ ≠ 0 := by
    intro h; rw [h, abs_zero] at hξ; linarith
  have hy : ξ / 2 ≠ 0 := div_ne_zero hξ0 two_ne_zero
  have hlog : Real.log π + (SigmaL L + β + 3) ≤ Real.log |ξ / 2| := by
    have h1 : π * Real.exp (SigmaL L + β + 3) ≤ |ξ / 2| := by
      rw [abs_div, abs_two]; linarith
    have h2 : Real.log (π * Real.exp (SigmaL L + β + 3)) ≤ Real.log |ξ / 2| :=
      Real.log_le_log (by positivity) h1
    rwa [Real.log_mul hπ.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  unfold mult
  have h3 := hdig1 (ξ / 2) hy
  have h4 := primePart_le_SigmaL L ξ
  linarith

/-- Splitting: with `g = |f̂|² ≥ 0`, `m ≥ m₀` everywhere and `m ≥ β` on `S`,
`∫ m g ≥ β ∫ g - (β - m₀) ∫_{Sᶜ} g`. -/
theorem split_integral (μ : MeasureTheory.Measure ℝ) (m g : ℝ → ℝ) (m₀ β : ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hg0 : ∀ ξ, 0 ≤ g ξ) (hgi : MeasureTheory.Integrable g μ)
    (hmgi : MeasureTheory.Integrable (fun ξ => m ξ * g ξ) μ)
    (hm0 : ∀ ξ, m₀ ≤ m ξ) (hmβ : ∀ ξ ∈ S, β ≤ m ξ) :
    β * ∫ ξ, g ξ ∂μ - (β - m₀) * ∫ ξ in Sᶜ, g ξ ∂μ ≤ ∫ ξ, m ξ * g ξ ∂μ := by
  have hsplit_g := MeasureTheory.integral_add_compl hS hgi
  have hsplit_mg := MeasureTheory.integral_add_compl hS hmgi
  have hA : β * ∫ ξ in S, g ξ ∂μ ≤ ∫ ξ in S, m ξ * g ξ ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_mono_on (hgi.integrableOn.const_mul β) hmgi.integrableOn hS
    intro ξ hξ
    exact mul_le_mul_of_nonneg_right (hmβ ξ hξ) (hg0 ξ)
  have hB : m₀ * ∫ ξ in Sᶜ, g ξ ∂μ ≤ ∫ ξ in Sᶜ, m ξ * g ξ ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_mono_on (hgi.integrableOn.const_mul m₀) hmgi.integrableOn hS.compl
    intro ξ _
    exact mul_le_mul_of_nonneg_right (hm0 ξ) (hg0 ξ)
  rw [← hsplit_mg, ← hsplit_g]
  nlinarith [hA, hB]

/-- Spectral tail: if `⟨f, K f⟩ = Σ κⱼ aⱼ` with `aⱼ = |⟨f, uⱼ⟩|² ≥ 0`, `Σ aⱼ ≤ ‖f‖²`, `aⱼ = 0` for the first
eigenvectors (`f ⊥ E_L`), and `κⱼ < d` on the rest, then `⟨f, K f⟩ ≤ d ‖f‖²`. -/
theorem spectral_tail {ι : Type*} (κ a : ι → ℝ) (head : Set ι) (d nf2 Kf : ℝ) (hd : 0 ≤ d)
    (ha0 : ∀ j, 0 ≤ a j) (hκ0 : ∀ j, 0 ≤ κ j) (hsum : Summable a) (hKsum : Summable fun j => κ j * a j)
    (hK : Kf = ∑' j, κ j * a j) (hBessel : ∑' j, a j ≤ nf2)
    (horth : ∀ j ∈ head, a j = 0) (htail : ∀ j, j ∉ head → κ j ≤ d) :
    Kf ≤ d * nf2 := by
  rw [hK]
  have hle : ∀ j, κ j * a j ≤ d * a j := by
    intro j
    by_cases hj : j ∈ head
    · rw [horth j hj]; simp
    · exact mul_le_mul_of_nonneg_right (htail j hj) (ha0 j)
  calc ∑' j, κ j * a j ≤ ∑' j, d * a j := hKsum.tsum_le_tsum hle (hsum.mul_left d)
    _ = d * ∑' j, a j := tsum_mul_left
    _ ≤ d * nf2 := mul_le_mul_of_nonneg_left hBessel hd

/-- `lem:fc`, assembly: on `Ran(I - P_L)` (so `⟨f, F_L f⟩ = 0` and the spectral tail applies with `d = d_L`),
`q_L[f] ≥ (β/2) ‖f‖²`. -/
theorem fc_final (β m₀ q nf2 lowEnergy : ℝ) (hβm : 0 < β - m₀) (hnf : 0 ≤ nf2)
    (hsplit : β * nf2 - (β - m₀) * lowEnergy ≤ q)
    (hlow : lowEnergy ≤ β / (2 * (β - m₀)) * nf2) :
    β / 2 * nf2 ≤ q := by
  have hc := WindowWeil.codim_constant β m₀ hβm
  have h1 : (β - m₀) * lowEnergy ≤ (β - m₀) * (β / (2 * (β - m₀)) * nf2) :=
    mul_le_mul_of_nonneg_left hlow hβm.le
  have h2 : β * nf2 - (β - m₀) * (β / (2 * (β - m₀)) * nf2) = β / 2 * nf2 := by
    have : β - (β - m₀) * (β / (2 * (β - m₀))) = β / 2 := hc
    calc β * nf2 - (β - m₀) * (β / (2 * (β - m₀)) * nf2)
        = (β - (β - m₀) * (β / (2 * (β - m₀)))) * nf2 := by ring
      _ = β / 2 * nf2 := by rw [this]
  linarith

end WindowWeil.Paper.Concrete.Window
