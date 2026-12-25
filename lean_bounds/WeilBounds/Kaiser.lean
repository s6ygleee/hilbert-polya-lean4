/-
The Kaiser-Bessel cutoff of Proposition `prop:everywindow`.

`F(u) = sinh √(α²-u²) / √(α²-u²)`. The analytic inputs are hypotheses: the Paley-Wiener statement
(type 1), the pointwise bound `|F(u)|² ≤ 1/(u²-α²)` for `|u| > α` with its integral
`(1/α) log((2+ε)/ε)` beyond `α(1+ε)`, and the monotonicity of `sinh r / r`. Proved here: the lower
bound `√(α²-u²) ≥ α-1` for `u² ≤ α`, the lower bound for `sinh`, the mass bound
`‖F‖² ≥ 0.4975 e^{2α-2} α^{-3/2}`, and the resulting tail ratio.
-/
import Mathlib

namespace WeilBounds

open Real

/-- For `α ≥ 1` and `u² ≤ α`: `√(α² - u²) ≥ α - 1`. -/
theorem kaiser_sqrt_ge {α u : ℝ} (hα : 1 ≤ α) (hu : u ^ 2 ≤ α) : α - 1 ≤ Real.sqrt (α ^ 2 - u ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith

/-- For `α ≥ 4`: `sinh(α-1) ≥ (1 - e^{-6}) e^{α-1}/2`. -/
theorem kaiser_sinh_ge {α : ℝ} (hα : 4 ≤ α) :
    (1 - Real.exp (-6)) * Real.exp (α - 1) / 2 ≤ Real.sinh (α - 1) := by
  rw [Real.sinh_eq]
  have h : Real.exp (-(α - 1)) ≤ Real.exp (-6) * Real.exp (α - 1) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  linarith

/-- The mass bound. On `|u| ≤ √α` one has `F(u) ≥ sinh(α-1)/α`, so
`‖F‖² ≥ 2√α (sinh(α-1)/α)²`; this is at least `0.4975 e^{2α-2} α^{-3/2}` because
`2 sinh(α-1)² ≥ 0.4975 e^{2α-2}` for `α ≥ 4`, which is the statement proved here. -/
theorem kaiser_mass {α : ℝ} (hα : 4 ≤ α) :
    0.4975 * Real.exp (2 * α - 2) ≤ 2 * Real.sinh (α - 1) ^ 2 := by
  have hs := kaiser_sinh_ge hα
  have he6 : Real.exp (-6) ≤ 0.0025 := by
    have h6 : (400 : ℝ) ≤ Real.exp 6 := by
      have he : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      have : (2.718 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he.le 6
      rw [h]; nlinarith
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
    norm_num; linarith
  have hE : 0 < Real.exp (α - 1) := Real.exp_pos _
  have hE2 : Real.exp (2 * α - 2) = Real.exp (α - 1) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc : (0.9975 : ℝ) * Real.exp (α - 1) / 2 ≤ Real.sinh (α - 1) := by
    have : (0.9975 : ℝ) * Real.exp (α - 1) / 2 ≤ (1 - Real.exp (-6)) * Real.exp (α - 1) / 2 := by
      have := mul_le_mul_of_nonneg_right (show (0.9975 : ℝ) ≤ 1 - Real.exp (-6) by linarith) hE.le
      linarith
    linarith
  have hc0 : 0 ≤ (0.9975 : ℝ) * Real.exp (α - 1) / 2 := by positivity
  have hsq := mul_self_le_mul_self hc0 hc
  rw [hE2]
  nlinarith [hsq]

/-- The tail ratio. If the tail of `|F|²` is at most `ℓ/α` and the mass is at least
`m₀ = 0.4975 e^{2α-2}/α^{3/2}`, then `tail/mass ≤ 2.0101 e² √α ℓ e^{-2α}`. -/
theorem kaiser_tail_ratio {α ℓ tail mass : ℝ} (hα : 4 ≤ α) (hℓ : 0 ≤ ℓ)
    (htail : tail ≤ ℓ / α) (hmass : 0.4975 * Real.exp (2 * α - 2) / (α * Real.sqrt α) ≤ mass) :
    tail / mass ≤ 2.0101 * Real.exp 2 * Real.sqrt α * ℓ * Real.exp (-2 * α) := by
  have hα0 : 0 < α := by linarith
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hss : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα0.le
  have hm0 : 0 < 0.4975 * Real.exp (2 * α - 2) / (α * Real.sqrt α) := by positivity
  have hmass0 : 0 < mass := lt_of_lt_of_le hm0 hmass
  rw [div_le_iff₀ hmass0]
  have hsplit : Real.exp (2 * α - 2) = Real.exp (2 * α) * Real.exp (-2) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-2 * α) * Real.exp (2 * α) = 1 := by rw [← Real.exp_add]; simp
  have hinv2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
  have hR : 0 ≤ 2.0101 * Real.exp 2 * Real.sqrt α * ℓ * Real.exp (-2 * α) := by positivity
  have key : ℓ / α ≤ 2.0101 * Real.exp 2 * Real.sqrt α * ℓ * Real.exp (-2 * α)
      * (0.4975 * Real.exp (2 * α - 2) / (α * Real.sqrt α)) := by
    rw [hsplit]
    have : 2.0101 * Real.exp 2 * Real.sqrt α * ℓ * Real.exp (-2 * α)
        * (0.4975 * (Real.exp (2 * α) * Real.exp (-2)) / (α * Real.sqrt α))
        = (2.0101 * 0.4975) * ℓ / α * ((Real.exp (-2 * α) * Real.exp (2 * α))
          * (Real.exp 2 * Real.exp (-2))) := by
      field_simp
    rw [this, hinv, hinv2]
    have : ℓ / α ≤ (2.0101 * 0.4975) * ℓ / α := by
      rw [div_le_div_iff_of_pos_right hα0]; nlinarith
    linarith
  calc tail ≤ ℓ / α := htail
    _ ≤ _ := key
    _ ≤ 2.0101 * Real.exp 2 * Real.sqrt α * ℓ * Real.exp (-2 * α) * mass :=
        mul_le_mul_of_nonneg_left hmass hR

end WeilBounds
