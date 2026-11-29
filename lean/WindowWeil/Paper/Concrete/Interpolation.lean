import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Concrete link: finite Fourier interpolation (`lem:finiteinterp`)

The linear-algebra step of `lem:finiteinterp`: for distinct real `γ₁, …, γ_N` there is a spacing `h > 0` such
that the matrix `M_{jk} = e^{i γ_j x_k}` with `x_k = k h` is nonsingular, so every target vector is attained by a
combination of translates. External input for the rest of the lemma: a bump function `φ ∈ C_c^∞` whose Fourier
transform does not vanish at the finitely many `γ_j`, and the translation rule `(φ(· - x))^(γ) = e^{iγx} φ̂(γ)`.
-/

namespace WindowWeil.Paper.Concrete

open Complex Matrix

/-- With `h > 0` and `|a - b| h < π`, the points `e^{iah}` and `e^{ibh}` are distinct when `a ≠ b`. -/
theorem exp_ne_of_small (a b h : ℝ) (hh : 0 < h) (hab : a ≠ b) (hlt : |a - b| * h < Real.pi) :
    Complex.exp (I * a * h) ≠ Complex.exp (I * b * h) := by
  intro he
  rw [Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨k, hk⟩ := he
  have him := congrArg Complex.im hk
  simp at him
  have hk2 : (a - b) * h = 2 * Real.pi * k := by linarith
  by_cases hk0 : k = 0
  · subst hk0
    simp at hk2
    rcases hk2 with h1 | h1
    · exact hab (by linarith)
    · linarith
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      exact_mod_cast this
    have h2 : 2 * Real.pi ≤ |a - b| * h := by
      have : |(a - b) * h| = |a - b| * h := by rw [abs_mul, abs_of_pos hh]
      rw [← this, hk2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]

/-- `lem:finiteinterp`, linear-algebra step: for distinct `γ`, some spacing `h > 0` makes the matrix
`(e^{i γ_j k h})_{j,k}` nonsingular. -/
theorem exists_spacing_det_ne_zero {N : ℕ} (γ : Fin N → ℝ) (hγ : Function.Injective γ) :
    ∃ h : ℝ, 0 < h ∧ (Matrix.of fun j k : Fin N => Complex.exp (I * γ j * (k * h))).det ≠ 0 := by
  set D : ℝ := ∑ j, ∑ l, |γ j - γ l| + 1 with hD
  have hDpos : 0 < D := by
    have : 0 ≤ ∑ j, ∑ l, |γ j - γ l| := Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
    linarith
  refine ⟨Real.pi / D, by positivity, ?_⟩
  set h := Real.pi / D
  set v : Fin N → ℂ := fun j => Complex.exp (I * γ j * h)
  have hM : (Matrix.of fun j k : Fin N => Complex.exp (I * γ j * (k * h))) = vandermonde v := by
    ext j k
    simp only [of_apply, vandermonde_apply, v]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hM, det_vandermonde_ne_zero_iff]
  intro j l hjl
  by_contra hne
  have hne' : γ j ≠ γ l := fun h' => hne (hγ h')
  apply exp_ne_of_small (γ j) (γ l) h (by positivity) hne' _ hjl
  -- |γ j - γ l| * h < π
  have hle : |γ j - γ l| ≤ ∑ j, ∑ l, |γ j - γ l| := by
    have h1 : |γ j - γ l| ≤ ∑ l', |γ j - γ l'| :=
      Finset.single_le_sum (f := fun l' => |γ j - γ l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 : ∑ l', |γ j - γ l'| ≤ ∑ j', ∑ l', |γ j' - γ l'| :=
      Finset.single_le_sum (f := fun j' => ∑ l', |γ j' - γ l'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ j)
    exact h1.trans h2
  have hlt : |γ j - γ l| < D := by linarith
  calc |γ j - γ l| * h = |γ j - γ l| * Real.pi / D := by ring
    _ < D * Real.pi / D := by
        apply div_lt_div_of_pos_right _ hDpos
        exact mul_lt_mul_of_pos_right hlt Real.pi_pos
    _ = Real.pi := by field_simp

/-- `lem:finiteinterp`: every target vector is attained, `M c = z`. -/
theorem finite_interpolation {N : ℕ} (γ : Fin N → ℝ) (hγ : Function.Injective γ) (z : Fin N → ℂ) :
    ∃ h : ℝ, 0 < h ∧ ∃ c : Fin N → ℂ,
      (Matrix.of fun j k : Fin N => Complex.exp (I * γ j * (k * h))) *ᵥ c = z := by
  obtain ⟨h, hh, hdet⟩ := exists_spacing_det_ne_zero γ hγ
  set M := Matrix.of fun j k : Fin N => Complex.exp (I * γ j * (k * h))
  refine ⟨h, hh, M⁻¹ *ᵥ z, ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), one_mulVec]

end WindowWeil.Paper.Concrete
