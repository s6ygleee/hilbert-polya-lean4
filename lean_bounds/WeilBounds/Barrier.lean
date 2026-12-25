/-
Proposition `prop:barrier` (a barrier for zero-counting arguments).

Proved here: the deviation of the cluster counting function on one cell (rounding at the midpoint),
the half-cell increment of `N₀` from a derivative bound (mean value theorem), the decay of the
window `w(x) = (sin(βx/m)/(βx/m))^m`, its comparison with `e^{-m}(x_K/x)^m`, and the final ratio.
The inputs are hypotheses: the bound `θ' ≤ ½ log(t/2π)` (Stirling), the concavity in `log t` that
reduces the counting bound to the two endpoints, the count of the points above `x_K`, and the lower
bound `sin u/u ≥ e^{-u²/5}` on `|u| ≤ 1` used for `‖φ‖`.
-/
import Mathlib

namespace WeilBounds

open Real

/-- On a cell `[x, x']` where `N₀` is monotone, the cluster count `⌊N₀(m)⌋` (`m` the midpoint, or any
point of the cell) differs from `N₀(t)` by at most the larger half-cell increment plus one. -/
theorem cluster_deviation {N0 : ℝ → ℝ} {x x' m t : ℝ} (hmono : MonotoneOn N0 (Set.Icc x x'))
    (hm : m ∈ Set.Icc x x') (ht : t ∈ Set.Icc x x') :
    |(⌊N0 m⌋ : ℝ) - N0 t| ≤ max (N0 m - N0 x) (N0 x' - N0 m) + 1 := by
  have hf1 : (⌊N0 m⌋ : ℝ) ≤ N0 m := Int.floor_le _
  have hf2 : N0 m < (⌊N0 m⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : x ∈ Set.Icc x x' := ⟨le_rfl, le_trans hm.1 hm.2⟩
  have hx' : x' ∈ Set.Icc x x' := ⟨le_trans hm.1 hm.2, le_rfl⟩
  have hA := le_max_left (N0 m - N0 x) (N0 x' - N0 m)
  have hB := le_max_right (N0 m - N0 x) (N0 x' - N0 m)
  rw [abs_le]
  rcases le_total t m with htm | htm
  · have h1 : N0 x ≤ N0 t := hmono hx ht ht.1
    have h2 : N0 t ≤ N0 m := hmono ht hm htm
    constructor <;> linarith
  · have h1 : N0 m ≤ N0 t := hmono hm ht htm
    have h2 : N0 t ≤ N0 x' := hmono ht hx' ht.2
    constructor <;> linarith

/-- The increment of `N₀` over an interval of length `ℓ` is at most `ℓ D` if `N₀' ≤ D` there. -/
theorem increment_le {N0 N0' : ℝ → ℝ} {x y D : ℝ} (hxy : x < y)
    (hd : ∀ u ∈ Set.Icc x y, HasDerivAt N0 (N0' u) u) (hD : ∀ u ∈ Set.Icc x y, N0' u ≤ D) :
    N0 y - N0 x ≤ D * (y - x) := by
  have hcont : ContinuousOn N0 (Set.Icc x y) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo x y, HasDerivAt N0 (N0' u) u := fun u hu => hd u (Set.Ioo_subset_Icc_self hu)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope N0 N0' hxy hcont hderiv
  have h := hD ξ (Set.Ioo_subset_Icc_self hξ)
  rw [hξeq, div_le_iff₀ (by linarith)] at h
  linarith

/-- The half-cell increment with `h = π/L'` and `N₀' = θ'/π ≤ log(t/2π)/(2π) ≤ Λ/(2π)`:
`(h/2) · Λ/(2π) = Λ/(4L')`. -/
theorem half_cell {Lp Λ : ℝ} (hLp : 0 < Lp) : (π / Lp / 2) * (Λ / (2 * π)) = Λ / (4 * Lp) := by
  have := Real.pi_pos
  field_simp; ring

/-- `|sin u / u| ≤ 1/|u|` for `u ≠ 0`, hence the decay of the window: for `x ≠ 0`,
`|(sin(βx/m)/(βx/m))^m| ≤ (m/(β|x|))^m`. -/
theorem window_decay {β m x : ℝ} (hβ : 0 < β) (hm : 0 < m) (hx : x ≠ 0) (k : ℕ) :
    |(Real.sin (β * x / m) / (β * x / m)) ^ k| ≤ (m / (β * |x|)) ^ k := by
  have hu : β * x / m ≠ 0 := by positivity
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div]
  have h1 : |Real.sin (β * x / m)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |β * x / m| = β * |x| / m := by
    rw [abs_div, abs_mul, abs_of_pos hβ, abs_of_pos hm]
  have hxpos : 0 < |x| := abs_pos.mpr hx
  rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : m * (β * |x| / m) = β * |x| := by field_simp
  rw [h3]
  have h4 : 0 < β * |x| := mul_pos hβ hxpos
  nlinarith [mul_le_mul_of_nonneg_right h1 h4.le]

/-- If `m ≤ β x_K / e` and `|x| ≥ x_K > 0`, then `(m/(β|x|))^m ≤ e^{-m} (x_K/|x|)^m`. -/
theorem decay_shift {β m xK x : ℝ} (hβ : 0 < β) (hm : 0 < m) (hxK : 0 < xK) (hx : xK ≤ |x|)
    (hmK : m ≤ β * xK / Real.exp 1) (k : ℕ) (hk : (k : ℝ) = m) :
    (m / (β * |x|)) ^ k ≤ Real.exp (-m) * (xK / |x|) ^ k := by
  have hx0 : 0 < |x| := lt_of_lt_of_le hxK hx
  have hsplit : m / (β * |x|) = (m / (β * xK)) * (xK / |x|) := by field_simp
  rw [hsplit, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hq : m / (β * xK) ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity), Real.exp_neg]
    rw [le_div_iff₀ (Real.exp_pos 1)] at hmK
    calc m = m * Real.exp 1 * (Real.exp 1)⁻¹ := by field_simp
      _ ≤ β * xK * (Real.exp 1)⁻¹ := by
          apply mul_le_mul_of_nonneg_right hmK (by positivity)
      _ = (Real.exp 1)⁻¹ * (β * xK) := by ring
  calc (m / (β * xK)) ^ k ≤ Real.exp (-1) ^ k := pow_le_pow_left₀ (by positivity) hq k
    _ = Real.exp (-m) := by rw [← Real.exp_nat_mul, hk]; ring_nf

/-- The final ratio of Proposition `prop:barrier`: if the sum over the points above `x_K`
(both sides) is at most `2 e^{-2m}(1 + X)` and `‖φ‖² ≥ e^{-2/5} √m/(2β)`, then
`Σ |φ(γ)|² ≤ 4 e^{0.4} β m^{-1/2} e^{-2m} (1+X) ‖φ‖²`. -/
theorem barrier_ratio {Sum Norm β m X : ℝ} (hβ : 0 < β) (hm : 0 < m) (hX : 0 ≤ X)
    (hSum : Sum ≤ 2 * Real.exp (-2 * m) * (1 + X))
    (hNorm : Real.exp (-(2 / 5)) * Real.sqrt m / (2 * β) ≤ Norm) :
    Sum ≤ 4 * Real.exp 0.4 * β / Real.sqrt m * Real.exp (-2 * m) * (1 + X) * Norm := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hK : 0 ≤ 4 * Real.exp 0.4 * β / Real.sqrt m * Real.exp (-2 * m) * (1 + X) := by positivity
  have hprod : 4 * Real.exp 0.4 * β / Real.sqrt m * Real.exp (-2 * m) * (1 + X)
      * (Real.exp (-(2 / 5)) * Real.sqrt m / (2 * β)) = 2 * Real.exp (-2 * m) * (1 + X) := by
    have h04 : Real.exp 0.4 * Real.exp (-(2 / 5)) = 1 := by rw [← Real.exp_add]; norm_num
    field_simp
    nlinarith [h04]
  calc Sum ≤ 2 * Real.exp (-2 * m) * (1 + X) := hSum
    _ = _ := hprod.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hNorm hK

end WeilBounds
