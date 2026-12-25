/-
Lemma `lem:outside` (outside energy of band-limited functions, sharp exponent).

The analytic inputs are hypotheses: the Phragmen-Lindelof bound on the slit plane with Jensen's
inequality, the explicit harmonic measure after the conformal map onto a half-plane, and the
averaging over `b ∈ [a, a+d]` (Fubini). The real-variable steps between them are proved here:
the bound for the integrated kernel `H`, the value of the averaged kernel, the final inequality
and the form of the constant for `L d = 1/4`.
-/
import Mathlib

namespace WeilBounds

open Real

/-- The integrated harmonic-measure kernel: if `s > 1`, `η > 0` and `η² (s-1) = s+1`, then
`H(s) = 2/(η (1+η)² (s-1)²) ≤ 1/√(2(s-1))`. -/
theorem kernel_bound {s η : ℝ} (hs : 1 < s) (hη : 0 < η) (hη2 : η ^ 2 * (s - 1) = s + 1) :
    2 / (η * (1 + η) ^ 2 * (s - 1) ^ 2) ≤ 1 / Real.sqrt (2 * (s - 1)) := by
  have hs1 : 0 < s - 1 := by linarith
  have hD : 0 < η * (1 + η) ^ 2 * (s - 1) ^ 2 := by positivity
  have hr : 0 < Real.sqrt (2 * (s - 1)) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_div_iff₀ hD hr]
  have hη1 : η ^ 3 * (s - 1) ^ 2 ≤ η * (1 + η) ^ 2 * (s - 1) ^ 2 := by
    have h1 : η ^ 2 ≤ (1 + η) ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η * (s - 1) ^ 2)
    nlinarith
  have hsq : (2 * Real.sqrt (2 * (s - 1))) ^ 2 ≤ (η ^ 3 * (s - 1) ^ 2) ^ 2 := by
    have h1 : (2 * Real.sqrt (2 * (s - 1))) ^ 2 = 8 * (s - 1) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have h2 : (η ^ 3 * (s - 1) ^ 2) ^ 2 = (η ^ 2 * (s - 1)) ^ 3 * (s - 1) := by ring
    rw [h1, h2, hη2]
    have h8 : (8 : ℝ) ≤ (s + 1) ^ 3 := by nlinarith
    nlinarith
  have ha : 0 ≤ 2 * Real.sqrt (2 * (s - 1)) := by positivity
  have hb : 0 ≤ η ^ 3 * (s - 1) ^ 2 := by positivity
  have hab : 2 * Real.sqrt (2 * (s - 1)) ≤ η ^ 3 * (s - 1) ^ 2 := by nlinarith
  linarith

/-- The averaged kernel: `(1/d) · √((a+d)/2) · 2√d = √(2(a+d)/d)`. -/
theorem avg_kernel {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    (1 / d) * (Real.sqrt ((a + d) / 2) * (2 * Real.sqrt d)) = Real.sqrt (2 * (a + d) / d) := by
  have hA : 0 ≤ (a + d) / 2 := by positivity
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h1 := Real.mul_self_sqrt hA
  have h2 := Real.mul_self_sqrt hd.le
  have hd0 : d ≠ 0 := hd.ne'
  field_simp
  have : (Real.sqrt ((a + d) / 2) * (2 * Real.sqrt d)) * (Real.sqrt ((a + d) / 2) * (2 * Real.sqrt d))
      = 4 * (Real.sqrt ((a + d) / 2) * Real.sqrt ((a + d) / 2)) * (Real.sqrt d * Real.sqrt d) := by ring
  nlinarith [this, h1, h2]

/-- Final step: if the inside and outside energies add to `1` and `In ≤ K · Out`, then
`Out ≥ 1/(1+K)`. -/
theorem outside_final {In Out K : ℝ} (hK : 0 ≤ K) (hsum : In + Out = 1) (hIn : In ≤ K * Out) :
    1 / (1 + K) ≤ Out := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The constant for `d = 1/(4L)`: `e^{2L(a+d)} √(2(a+d)/d) = e^{1/2} √(8La+2) e^{2La}`. -/
theorem K_quarter {L a : ℝ} (hL : 0 < L) :
    Real.exp (2 * L * (a + 1 / (4 * L))) * Real.sqrt (2 * (a + 1 / (4 * L)) / (1 / (4 * L)))
      = Real.exp (1 / 2) * Real.sqrt (8 * L * a + 2) * Real.exp (2 * L * a) := by
  have h1 : 2 * L * (a + 1 / (4 * L)) = 2 * L * a + 1 / 2 := by field_simp; ring
  have h2 : 2 * (a + 1 / (4 * L)) / (1 / (4 * L)) = 8 * L * a + 2 := by field_simp; ring
  rw [h1, h2, Real.exp_add]; ring

/-- Lemma `lem:outside` from its named analytic input, for `‖φ‖ = 1`: if the energy `In` inside
`(-a, a)` and the energy `Out` outside add to `1`, and the averaged slit-plane bound
`In ≤ e^{2L(a+d)} √(2(a+d)/d) · Out` holds, then `Out ≥ 1/(1 + e^{2L(a+d)} √(2(a+d)/d))`. -/
theorem outside_energy {In Out L a d : ℝ} (hsum : In + Out = 1)
    (havg : In ≤ Real.exp (2 * L * (a + d)) * Real.sqrt (2 * (a + d) / d) * Out) :
    1 / (1 + Real.exp (2 * L * (a + d)) * Real.sqrt (2 * (a + d) / d)) ≤ Out :=
  outside_final (by positivity) hsum havg

/-- The form used later, with `L d = 1/4`. -/
theorem outside_energy_quarter {In Out L a : ℝ} (hL : 0 < L) (hsum : In + Out = 1)
    (havg : In ≤ Real.exp (2 * L * (a + 1 / (4 * L)))
        * Real.sqrt (2 * (a + 1 / (4 * L)) / (1 / (4 * L))) * Out) :
    1 / (1 + Real.exp (1 / 2) * Real.sqrt (8 * L * a + 2) * Real.exp (2 * L * a)) ≤ Out := by
  have h := outside_energy hsum havg
  rwa [K_quarter hL] at h

end WeilBounds
