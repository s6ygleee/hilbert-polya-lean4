/-
Proposition `prop:widthlower` (lower bound for the width of the peaks).

The inputs are hypotheses: `W[g] ≥ 2 |ĝ(γ)|²` (RH, an ordinate of multiplicity at least one),
`W[g] ≥ λ(L) ‖g‖²`, and `|ĝ(γ+δ)| ≤ |ĝ(γ)| + |δ| L √(2L) ‖g‖` (Bernstein). Proved here: the
conclusion `|ĝ(γ+δ)|² ≤ W[g]`, i.e. `c_L(γ+δ) ≥ 1`, when `δ² ≤ λ(L)/(24 L³)`.
-/
import Mathlib

namespace WeilBounds

open Real

theorem width_lower {W p q n lam L δ : ℝ} (hL : 0 < L) (hlam : 0 < lam) (hn : 0 ≤ n)
    (hW2 : 2 * p ^ 2 ≤ W) (hWl : lam * n ^ 2 ≤ W)
    (hq : |q| ≤ |p| + |δ| * (L * Real.sqrt (2 * L)) * n)
    (hδ : δ ^ 2 ≤ lam / (24 * L ^ 3)) :
    q ^ 2 ≤ W := by
  set K := L * Real.sqrt (2 * L) with hK
  have hK2 : K ^ 2 = 2 * L ^ 3 := by
    rw [hK, mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hq2 : q ^ 2 ≤ (|p| + |δ| * K * n) ^ 2 := by
    rw [← sq_abs q]; exact pow_le_pow_left₀ (abs_nonneg q) hq 2
  have hsq : (|p| + |δ| * K * n) ^ 2 ≤ 3 / 2 * p ^ 2 + 3 * (δ ^ 2 * K ^ 2 * n ^ 2) := by
    have h := sq_nonneg (|p| - 2 * (|δ| * K * n))
    have hp : |p| ^ 2 = p ^ 2 := sq_abs p
    have hd : (|δ| * K * n) ^ 2 = δ ^ 2 * K ^ 2 * n ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    nlinarith
  have hδK : δ ^ 2 * K ^ 2 * n ^ 2 ≤ lam * n ^ 2 / 12 := by
    rw [hK2]
    have hL3 : 0 < L ^ 3 := by positivity
    have h1 : δ ^ 2 * (2 * L ^ 3) ≤ lam / 12 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 12)]
      have := mul_le_mul_of_nonneg_right hδ (show (0:ℝ) ≤ 24 * L ^ 3 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg n)
    nlinarith
  nlinarith

end WeilBounds
