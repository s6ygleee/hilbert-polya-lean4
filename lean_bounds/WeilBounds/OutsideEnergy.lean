/-
Lemma `lem:outside` (outside energy of band-limited functions).

The analytic inputs are hypotheses: the Poisson bound for `log |G|` of an `H²` function, Jensen's
inequality on the two parts of the Poisson measure, the integration in `x` with Cauchy-Schwarz, and
the Plancherel identity at height `a`. The real-variable steps between them are proved here:
the harmonic measure bound, the weighted arithmetic-geometric mean step, the height-`a` lower bound
and the final inequality.
-/
import Mathlib

namespace WeilBounds

open Real

/-- The harmonic measure of `(-a, a)` seen from height `a` is at most `(2/π) arctan 1 = 1/2`. -/
theorem harmonic_measure_half : (2 / π) * Real.arctan 1 = 1 / 2 := by
  rw [Real.arctan_one]; field_simp; ring

/-- The weighted arithmetic-geometric mean step: if `ω_O ≥ 1/2` and `ω_O + ω_I = 1`, then
`A^{ω_O} B^{ω_I} ≤ A^{1/2} (A + 2 ω_I B)^{1/2}` for `A, B ≥ 0`. -/
theorem amgm_step {A B ωO ωI : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hωI : 0 ≤ ωI)
    (hωO : 1 / 2 ≤ ωO) (hsum : ωO + ωI = 1) :
    A ^ ωO * B ^ ωI ≤ A ^ (1 / 2 : ℝ) * (A + 2 * ωI * B) ^ (1 / 2 : ℝ) := by
  rcases hA.eq_or_lt with h0 | hApos
  · subst h0
    rw [Real.zero_rpow (by linarith)]
    simp only [zero_mul]
    positivity
  set α := ωO - 1 / 2 with hαdef
  have hα : 0 ≤ α := by linarith
  have hαω : 2 * α + 2 * ωI = 1 := by linarith
  have hsplit : A ^ ωO = A ^ (1 / 2 : ℝ) * A ^ α := by
    rw [← Real.rpow_add hApos]; congr 1; linarith
  have hgm : A ^ (2 * α) * B ^ (2 * ωI) ≤ 2 * α * A + 2 * ωI * B :=
    Real.geom_mean_le_arith_mean2_weighted (by linarith) (by linarith) hA hB hαω
  have hle : 2 * α * A + 2 * ωI * B ≤ A + 2 * ωI * B := by nlinarith
  have hroot : A ^ α * B ^ ωI = (A ^ (2 * α) * B ^ (2 * ωI)) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB]
    congr 2 <;> ring
  have hmono : (A ^ (2 * α) * B ^ (2 * ωI)) ^ (1 / 2 : ℝ) ≤ (A + 2 * ωI * B) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (le_trans hgm hle) (by norm_num)
  calc A ^ ωO * B ^ ωI = A ^ (1 / 2 : ℝ) * (A ^ α * B ^ ωI) := by rw [hsplit]; ring
    _ ≤ A ^ (1 / 2 : ℝ) * (A + 2 * ωI * B) ^ (1 / 2 : ℝ) := by
        rw [hroot]; exact mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hA _)

/-- At height `a`: `∫ |φ(x+ia)|² ≥ e^{-2La}` and `|G|² = e^{-2La} |φ|²` give `∫ |G|² ≥ e^{-4La}`. -/
theorem height_lower {Iφ IG L a : ℝ} (hφ : Real.exp (-2 * (L * a)) ≤ Iφ)
    (hG : IG = Real.exp (-2 * (L * a)) * Iφ) : Real.exp (-4 * (L * a)) ≤ IG := by
  have h : Real.exp (-4 * (L * a)) = Real.exp (-2 * (L * a)) * Real.exp (-2 * (L * a)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h, hG]
  exact mul_le_mul_of_nonneg_left hφ (Real.exp_pos _).le

/-- Final step of Lemma `lem:outside`: from `e^{-4c} ≤ I ≤ (2ε²)^{1/2} (2ε²+2)^{1/2}` and
`0 ≤ ε ≤ 1` we get `ε² ≥ e^{-8c}/8` (here `c = L a`). -/
theorem outside_energy_final {ε I c : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hI : I ≤ Real.sqrt (2 * ε ^ 2) * Real.sqrt (2 * ε ^ 2 + 2))
    (hlow : Real.exp (-4 * c) ≤ I) :
    Real.exp (-8 * c) / 8 ≤ ε ^ 2 := by
  have hs : Real.sqrt (2 * ε ^ 2) = Real.sqrt 2 * ε := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hε]
  have h2 : Real.sqrt (2 * ε ^ 2 + 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)] <;> nlinarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hX : I ≤ 2 * Real.sqrt 2 * ε := by
    calc I ≤ Real.sqrt (2 * ε ^ 2) * Real.sqrt (2 * ε ^ 2 + 2) := hI
      _ = (Real.sqrt 2 * ε) * Real.sqrt (2 * ε ^ 2 + 2) := by rw [hs]
      _ ≤ (Real.sqrt 2 * ε) * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs0 hε)
      _ = 2 * Real.sqrt 2 * ε := by ring
  have hexp : Real.exp (-8 * c) = Real.exp (-4 * c) * Real.exp (-4 * c) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 ≤ Real.exp (-4 * c) := (Real.exp_pos _).le
  have hsq : Real.exp (-4 * c) * Real.exp (-4 * c) ≤ (2 * Real.sqrt 2 * ε) * (2 * Real.sqrt 2 * ε) :=
    mul_self_le_mul_self hpos (le_trans hlow hX)
  have h8 : (2 * Real.sqrt 2 * ε) * (2 * Real.sqrt 2 * ε) = 8 * ε ^ 2 := by
    have : (2 * Real.sqrt 2 * ε) * (2 * Real.sqrt 2 * ε) = 4 * (Real.sqrt 2 ^ 2) * ε ^ 2 := by ring
    rw [this, hsq2]; ring
  rw [hexp]
  linarith [hsq, h8]

/-- Lemma `lem:outside` from its named analytic inputs, for `‖φ‖ = 1` and `c = L a`:
the outside energy `ε²` satisfies `ε² ≥ e^{-8La}/8`. -/
theorem outside_energy {ε Iφ IG L a : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hCS : IG ≤ Real.sqrt (2 * ε ^ 2) * Real.sqrt (2 * ε ^ 2 + 2))
    (hφ : Real.exp (-2 * (L * a)) ≤ Iφ) (hG : IG = Real.exp (-2 * (L * a)) * Iφ) :
    Real.exp (-8 * (L * a)) / 8 ≤ ε ^ 2 :=
  outside_energy_final hε hε1 hCS (height_lower hφ hG)

end WeilBounds
