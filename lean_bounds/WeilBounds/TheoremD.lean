/-
Theorem `thm:D` (double-exponential lower bound under RH): the elementary steps.

The analytic inputs are not formalized: the Beurling-Selberg bounds for `S(t)` with the explicit formula
(CCM13), the Montgomery-Vaughan mean value theorem, Bernstein's inequality, Taylor's series, Jensen's
formula, Harnack's inequality and Lagrange interpolation. Proved here: the mass of the bad intervals,
the bound for the number of zeros, the count of separated ordinates against the degree, the measure of
the bad set from the mean square, and the Lagrange product bound.
-/
import Mathlib

namespace WeilBounds

open Real

/-- The bad intervals of Lemma `lem:remez` carry at most a third of `‖g‖²`: `Σ_{k≥1} 4^{-k} = 1/3`. -/
theorem bad_mass : ∑' k : ℕ, ((1 : ℝ) / 4) ^ (k + 1) = 1 / 3 := by
  have h := tsum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  have hk : ∀ k : ℕ, ((1 : ℝ) / 4) ^ (k + 1) = 1 / 4 * ((1 : ℝ) / 4) ^ k := fun k => by ring
  simp_rw [hk]
  rw [tsum_mul_left, h]; norm_num

/-- The number of zeros: `log M₀ / log 2 ≤ 21 B W` for `M₀ = (1 + 2BW) e^{13BW}` and `BW ≥ 1`.
(With the constant `20` the bound fails at `BW = 1`: `log 3 + 13 > 20 log 2`.) -/
theorem zero_count {x : ℝ} (hx : 1 ≤ x) :
    Real.log ((1 + 2 * x) * Real.exp (13 * x)) ≤ 21 * x * Real.log 2 := by
  have h1 : Real.log ((1 + 2 * x) * Real.exp (13 * x)) = Real.log (1 + 2 * x) + 13 * x := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have h2 : Real.log (1 + 2 * x) ≤ Real.log (4 * x) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (4 * x) = 2 * Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h4 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h5 : (21 * x - 2) * 0.69 ≤ (21 * x - 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (by linarith)
  rw [h1]; nlinarith

/-- Enough separated ordinates: `K b W/(4π) - 2 ≥ 21 b W + 1` for `K = 300` and `bW ≥ 2`.
(In the application `b ≥ 1` and `W ≥ 16`; the inequality needs `bW ≥ 1.05`.) -/
theorem enough_points {x : ℝ} (hx : 2 ≤ x) : 21 * x + 1 ≤ 300 * x / (4 * π) - 2 := by
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < π := Real.pi_pos
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hpi.le (show (0 : ℝ) ≤ 21 * x + 1 + 2 by linarith)]

/-- The measure of the bad set from the mean square: if `∫_I |U±|² ≤ 4 W M` for both signs and
`V² ≥ 16 M`, then the set where `|U+| > V` or `|U-(· + δ₀)| > V` has measure at most `W/2`
(Chebyshev: `2 · 4WM/V² ≤ W/2`). -/
theorem bad_measure {W M V : ℝ} (hW : 0 ≤ W) (hV : 16 * M ≤ V ^ 2) (hV0 : 0 < V) :
    2 * (4 * W * M / V ^ 2) ≤ W / 2 := by
  have hV2 : 0 < V ^ 2 := by positivity
  rw [show 2 * (4 * W * M / V ^ 2) = 8 * W * M / V ^ 2 by ring, div_le_div_iff₀ hV2 (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hV (show 0 ≤ W by linarith)]

/-- The threshold: `V = δ₀ log t/(16π)` with `δ₀ = π/(KB)` satisfies `V² ≥ 16 M` once
`log t ≥ 64 √M K B`. -/
theorem threshold {K B M y : ℝ} (hK : 0 < K) (hB : 0 < B) (hM : 0 ≤ M)
    (hy : 64 * Real.sqrt M * K * B ≤ y) :
    16 * M ≤ (π / (K * B) * y / (16 * π)) ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have hV : π / (K * B) * y / (16 * π) = y / (16 * K * B) := by field_simp
  rw [hV, div_pow]
  rw [le_div_iff₀ (by positivity)]
  have hs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  have hy0 : 0 ≤ 64 * Real.sqrt M * K * B := by positivity
  have hsq : (64 * Real.sqrt M * K * B) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hy0 hy 2
  nlinarith [hsq, hs]

/-- The Lagrange product bound: for points `q`-separated and indexed in increasing order,
`∏_{j ≠ i} |e_i - e_j| ≥ q^d i! (d-i)!`, in the form used: `|e_i - e_j| ≥ |i - j| q`. -/
theorem separated_gap {q : ℝ} {e : ℕ → ℝ} (hmono : ∀ j, e j + q ≤ e (j + 1))
    {i j : ℕ} (hij : i ≤ j) : ((j - i : ℕ) : ℝ) * q ≤ e j - e i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h; simp
    · have h' : i ≤ n := by omega
      have := ih h'
      have hstep := hmono n
      have hcast : ((n + 1 - i : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) + 1 := by
        rw [show n + 1 - i = (n - i) + 1 by omega]; push_cast; ring
      rw [hcast]; nlinarith

end WeilBounds
