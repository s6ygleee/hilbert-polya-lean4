/-
Lemma `lem:sampling` (sampling at points with bounded gaps), the deduction from its analytic inputs.

Inputs (hypotheses): `N = ‖ψ‖`, `S² = Σ w_j |ψ(x_j)|²` is the squared norm of the step function equal
to `ψ(x_j)` on the cell of `x_j`, `D = ‖ψ - step‖`; the triangle inequality `N ≤ S + D`;
Wirtinger's inequality on the half-cells, `D² ≤ (δ/π)² P²` with `P = ‖ψ'‖`; Bernstein's inequality
`P ≤ B N`.
-/
import Mathlib

namespace WeilBounds

open Real

theorem sampling_deduction {N S D P B δ : ℝ} (hN : 0 ≤ N) (hS : 0 ≤ S) (hD0 : 0 ≤ D)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hBδ : B * δ < π)
    (htri : N ≤ S + D) (hW : D ^ 2 ≤ (δ / π) ^ 2 * P ^ 2) (hP0 : 0 ≤ P) (hBern : P ≤ B * N) :
    (1 - B * δ / π) ^ 2 * N ^ 2 ≤ S ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hq0 : 0 ≤ δ / π := div_nonneg hδ hpi.le
  have hD : D ≤ δ / π * P := by
    have h1 : D ^ 2 ≤ (δ / π * P) ^ 2 := by rw [mul_pow]; exact hW
    exact (pow_le_pow_iff_left₀ hD0 (mul_nonneg hq0 hP0) (by norm_num)).1 h1
  have hD' : D ≤ B * δ / π * N := by
    calc D ≤ δ / π * P := hD
      _ ≤ δ / π * (B * N) := mul_le_mul_of_nonneg_left hBern hq0
      _ = B * δ / π * N := by ring
  have hc : 0 ≤ 1 - B * δ / π := by
    rw [sub_nonneg, div_le_one hpi]; exact hBδ.le
  have hlow : (1 - B * δ / π) * N ≤ S := by nlinarith
  have h0 : 0 ≤ (1 - B * δ / π) * N := mul_nonneg hc hN
  calc (1 - B * δ / π) ^ 2 * N ^ 2 = ((1 - B * δ / π) * N) ^ 2 := by ring
    _ ≤ S ^ 2 := pow_le_pow_left₀ h0 hlow 2

end WeilBounds
