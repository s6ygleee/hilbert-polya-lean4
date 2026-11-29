import WindowWeil.Hecke
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Analytic Dirichlet series for the HNF coefficient

The finite HNF count is the coefficient function sigma 1.  This file
connects that coefficient identity to the product of the two zeta functions
in the half-plane where both Dirichlet series converge absolutely.
-/

open scoped LSeries.notation

namespace WindowWeil.Hecke

private theorem id_lseries_summable {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (↗(ArithmeticFunction.id : ArithmeticFunction ℂ)) s := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := 2) hs
  refine ⟨1, ?_⟩
  intro n hn
  change ‖(n : ℂ)‖ ≤ 1 * (n : ℝ) ^ (2 - 1)
  norm_cast
  norm_num [Int.subNatNat, Real.rpow_one]

private theorem id_lseries_eq_shifted_zeta {s : ℂ} (hs : 2 < s.re) :
    LSeries (↗(ArithmeticFunction.id : ArithmeticFunction ℂ)) s =
      riemannZeta (s - 1) := by
  have hs' : 1 < (s - 1).re := by simp; linarith
  have hs_ne : s - 1 ≠ 0 := by
    intro h
    have hre : (s - 1).re = 0 := congrArg Complex.re h
    linarith
  have hzero : (↗(ArithmeticFunction.id : ArithmeticFunction ℂ)) 0 = 0 := by simp
  rw [LSeries_def₀ hzero, zeta_eq_tsum_one_div_nat_cpow hs']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hs0 : s ≠ 0 := by
      intro h
      have hre : s.re = 0 := by simp [h]
      linarith
    simp [hzero, hs_ne, hs0]
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    change (n : ℂ) / (n : ℂ) ^ s = 1 / (n : ℂ) ^ (s - 1)
    have hpow : (n : ℂ) ^ s = (n : ℂ) ^ (s - 1) * (n : ℂ) := by
      calc
        (n : ℂ) ^ s = (n : ℂ) ^ ((s - 1) + 1) := by congr 1; ring
        _ = (n : ℂ) ^ (s - 1) * (n : ℂ) ^ (1 : ℂ) :=
          Complex.cpow_add _ _ hnC
        _ = (n : ℂ) ^ (s - 1) * (n : ℂ) := by rw [Complex.cpow_one]
    rw [hpow]
    have hpow_ne : (n : ℂ) ^ (s - 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
    field_simp [hnC, hpow_ne]

theorem lseries_sigma_one_eq_riemannZeta_mul_shift {s : ℂ} (hs : 2 < s.re) :
    LSeries (↗(ArithmeticFunction.sigma 1 : ArithmeticFunction ℂ)) s =
      riemannZeta s * riemannZeta (s - 1) := by
  have hz : LSeriesSummable (↗(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) s := by
    exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr (by linarith)
  have hid := id_lseries_summable hs
  have hζseries :
      LSeries (↗((ArithmeticFunction.zeta : ArithmeticFunction ℕ) :
        ArithmeticFunction ℂ)) s = riemannZeta s := by
    have hcast :
        LSeries (↗((ArithmeticFunction.zeta : ArithmeticFunction ℕ) :
          ArithmeticFunction ℂ)) s =
        LSeries (↗(ArithmeticFunction.zeta : ArithmeticFunction ℂ)) s := by
      apply LSeries_congr
      intro n hn
      simp [ArithmeticFunction.zeta_apply_ne hn]
    rw [hcast]
    exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by linarith)
  rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma,
    ArithmeticFunction.pow_one_eq_id, ArithmeticFunction.natCoe_mul,
    ArithmeticFunction.LSeries_mul' hz hid, hζseries,
    id_lseries_eq_shifted_zeta hs]

private theorem hnf_count_cast_eq_sigma_one (n : ℕ) :
    (hnfMatrixCount n : ℂ) = ArithmeticFunction.sigma 1 n := by
  rw [hnfMatrixCount_eq_divisorSum, ArithmeticFunction.sigma_one_apply]

theorem lseries_hnfMatrixCount_eq_riemannZeta_mul_shift {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n : ℕ => (hnfMatrixCount n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 1) := by
  calc
    LSeries (fun n : ℕ => (hnfMatrixCount n : ℂ)) s =
        LSeries (↗(ArithmeticFunction.sigma 1 : ArithmeticFunction ℂ)) s := by
          apply LSeries_congr
          intro n hn
          exact hnf_count_cast_eq_sigma_one n
    _ = riemannZeta s * riemannZeta (s - 1) :=
      lseries_sigma_one_eq_riemannZeta_mul_shift hs

end WindowWeil.Hecke
