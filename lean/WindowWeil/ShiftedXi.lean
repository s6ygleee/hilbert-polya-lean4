import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Completed zeta products centered at one

This file formalizes the functional-equation symmetry of the product
`xi(s) * xi(s - 1)`.  It does not formalize its zero set or any Weil-form
criterion.
-/

namespace WindowWeil.ShiftedXi

/-- The completed Riemann xi function, with the removable values at 0 and 1
filled in by their standard value `1/2`. Away from the two poles this is
`s (s - 1) / 2` times Mathlib's completed zeta function. -/
noncomputable def completedXi (s : ℂ) : ℂ :=
  if s = 0 then (1 / 2 : ℂ) else if s = 1 then (1 / 2 : ℂ)
  else (s * (s - 1) / 2) * completedRiemannZeta s

theorem completedXi_eq_formula {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    completedXi s = (s * (s - 1) / 2) * completedRiemannZeta s := by
  simp [completedXi, h0, h1]

/-- The pointwise pole-filled definition agrees everywhere with the entire
completed xi expression built from Mathlib's entire completed zeta `Λ₀`.
This is the removable-point and analytic-continuation bridge needed for the
paper's standard normalization `xi(s) = s(s-1)Λ(s)/2`. -/
theorem completedXi_eq_entireFormula (s : ℂ) :
    completedXi s = (s * (s - 1) / 2) * completedRiemannZeta₀ s + 1 / 2 := by
  by_cases h0 : s = 0
  · subst s
    simp [completedXi]
  · by_cases h1 : s = 1
    · subst s
      simp [completedXi]
    · have hden : 1 - s ≠ 0 := by
        intro h
        apply h1
        linear_combination -h
      rw [completedXi_eq_formula h0 h1, completedRiemannZeta_eq]
      field_simp [h0, hden]
      ring

/-- The completed xi function used here is entire: its pointwise definition
is equal to a polynomial multiple of Mathlib's entire `completedRiemannZeta₀`
plus the removable-value constant. -/
theorem differentiable_completedXi : Differentiable ℂ completedXi := by
  have hrepr : completedXi =
      (fun s : ℂ => (s * (s - 1) / 2) * completedRiemannZeta₀ s + 1 / 2) := by
    funext s
    exact completedXi_eq_entireFormula s
  rw [hrepr]
  have hpoly : Differentiable ℂ (fun s : ℂ => s * (s - 1) / 2) := by
    fun_prop
  have hconst : Differentiable ℂ (fun _ : ℂ => (1 / 2 : ℂ)) :=
    differentiable_const _
  exact (hpoly.mul differentiable_completedZeta₀).add hconst

/-- In the open critical strip, zeros of the entire completed xi function
are exactly zeros of the meromorphic Riemann zeta function. The strip
hypotheses keep the polynomial factors and the Gamma factor nonzero. -/
theorem completedXi_zero_iff_riemannZeta_zero_of_pos
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    completedXi s = 0 ↔ riemannZeta s = 0 := by
  have hs_ne_zero : s ≠ 0 := by
    intro hs
    subst s
    simp at hs0
  have hs_ne_one : s ≠ 1 := hs1
  have hfactor : (s * (s - 1) / 2 : ℂ) ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero hs_ne_zero (sub_ne_zero.mpr hs_ne_one)
    · norm_num
  have hgamma : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  constructor
  · intro hxi
    have hproduct : (s * (s - 1) / 2) * completedRiemannZeta s = 0 :=
      completedXi_eq_formula hs_ne_zero hs_ne_one ▸ hxi
    have hlambda : completedRiemannZeta s = 0 :=
      (mul_eq_zero.mp hproduct).resolve_left hfactor
    rw [riemannZeta_def_of_ne_zero hs_ne_zero, hlambda]
    simp
  · intro hzeta
    have hzeta' : completedRiemannZeta s / Complex.Gammaℝ s = 0 := by
      simpa only [riemannZeta_def_of_ne_zero hs_ne_zero] using hzeta
    have hproduct : completedRiemannZeta s * (Complex.Gammaℝ s)⁻¹ = 0 := by
      simpa only [div_eq_mul_inv] using hzeta'
    have hlambda : completedRiemannZeta s = 0 :=
      (mul_eq_zero.mp hproduct).resolve_right (inv_ne_zero hgamma)
    have hproduct' : (s * (s - 1) / 2) * completedRiemannZeta s = 0 := by
      rw [hlambda]
      simp
    exact (completedXi_eq_formula hs_ne_zero hs_ne_one).trans hproduct'

/-- Strip-specialized name for the zero correspondence; the proof only needs
positive real part and exclusion of the pole point s=1. -/
theorem completedXi_zero_iff_riemannZeta_zero_of_criticalStrip
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    completedXi s = 0 ↔ riemannZeta s = 0 := by
  apply completedXi_zero_iff_riemannZeta_zero_of_pos hs0
  intro h
  subst s
  norm_num at hs1

/-- The xi-form of RH, stated as a hypothesis about the zero set of the
completed entire function. Its equivalence to the conventional formulation
using nontrivial zeros of `riemannZeta` is a separate zero-correspondence fact. -/
def XiZerosOnCriticalLine : Prop :=
  forall s : ℂ, completedXi s = 0 -> s.re = 1 / 2

/-- The completed xi function has no zeros in the closed right half-plane.
At s=1 this follows from the removable value; elsewhere use the zero
correspondence and the standard nonvanishing theorem for zeta. -/
theorem completedXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    completedXi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s
    norm_num [completedXi]
  · have hspos : 0 < s.re := lt_of_lt_of_le zero_lt_one hs
    have hiff := completedXi_zero_iff_riemannZeta_zero_of_pos hspos hs1
    intro hxi
    exact (riemannZeta_ne_zero_of_one_le_re hs) (hiff.mp hxi)

/-- Functional equation of the completed xi function. -/
theorem completedXi_one_sub (s : ℂ) :
    completedXi (1 - s) = completedXi s := by
  by_cases hs0 : s = 0
  · subst s
    simp [completedXi]
  · by_cases hs1 : s = 1
    · subst s
      simp [completedXi]
    · have hleft0 : 1 - s ≠ 0 := by
        intro h
        have hs : s = 1 := by calc
          s = 1 - (1 - s) := by ring
          _ = 1 := by rw [h]; ring
        exact hs1 hs
      have hleft1 : 1 - s ≠ 1 := by
        intro h
        have hs : s = 0 := by calc
          s = 1 - (1 - s) := by ring
          _ = 0 := by rw [h]; ring
        exact hs0 hs
      simp [completedXi, hleft0, hleft1, hs0, hs1]
      rw [completedRiemannZeta_one_sub]
      ring

/-- In its conventional zeta-zero formulation, RH is equivalent to the
assertion that every zero of the entire completed xi function lies on the
critical line. The proof uses Mathlib's zero-free right half-plane and its
classification of zeta zeros in the closed left half-plane. -/
theorem XiZerosOnCriticalLine_iff_RiemannHypothesis :
    XiZerosOnCriticalLine ↔ RiemannHypothesis := by
  constructor
  · intro hXi
    change (forall s : ℂ, completedXi s = 0 -> s.re = 1 / 2) at hXi
    intro s hzeta hnottrivial hs1
    by_cases hright : 1 ≤ s.re
    · exact False.elim ((riemannZeta_ne_zero_of_one_le_re hright) hzeta)
    by_cases hleft : s.re ≤ 0
    · have htrivial :=
        (riemannZeta_eq_zero_iff_of_re_nonpos hleft).mp hzeta
      exact False.elim (hnottrivial htrivial)
    have hspos : 0 < s.re := lt_of_not_ge hleft
    have hslt : s.re < 1 := lt_of_not_ge hright
    exact hXi s
      ((completedXi_zero_iff_riemannZeta_zero_of_criticalStrip hspos hslt).mpr hzeta)
  · intro hRH
    change forall s : ℂ, completedXi s = 0 -> s.re = 1 / 2
    intro s hxi
    by_cases hright : 1 ≤ s.re
    · exact False.elim (completedXi_ne_zero_of_one_le_re hright hxi)
    by_cases hleft : s.re ≤ 0
    · have hreflect : completedXi (1 - s) = 0 := by
        rw [completedXi_one_sub]
        exact hxi
      have hreflect_re : 1 ≤ (1 - s).re := by
        have hre : (1 - s).re = 1 - s.re := by simp
        rw [hre]
        linarith
      exact False.elim (completedXi_ne_zero_of_one_le_re hreflect_re hreflect)
    have hspos : 0 < s.re := lt_of_not_ge hleft
    have hslt : s.re < 1 := lt_of_not_ge hright
    have hzeta :=
      (completedXi_zero_iff_riemannZeta_zero_of_criticalStrip hspos hslt).mp hxi
    have hnottrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have hre : s.re = ((-2 : ℂ) * (n + 1 : ℂ)).re :=
        congrArg Complex.re hn
      have hnonpos : ((-2 : ℂ) * (n + 1 : ℂ)).re ≤ 0 := by
        norm_num [Complex.mul_re]
        positivity
      rw [hre] at hspos
      exact (not_lt_of_ge hnonpos) hspos
    have hs_ne_one : s ≠ 1 := by
      intro hs
      subst s
      norm_num at hslt
    exact hRH s hzeta hnottrivial hs_ne_one

/-- The shifted completed product whose symmetry center is `Re(s)=1`. -/
noncomputable def shiftedXiProduct (s : ℂ) : ℂ :=
  completedXi s * completedXi (s - 1)

/-- The product `xi(s) xi(s-1)` is invariant under `s ↦ 2-s`. -/
theorem shiftedXiProduct_two_sub (s : ℂ) :
    shiftedXiProduct (2 - s) = shiftedXiProduct s := by
  have hfirst : completedXi (2 - s) = completedXi (s - 1) := by
    calc
      completedXi (2 - s) = completedXi (1 - (s - 1)) := by congr 1; ring
      _ = completedXi (s - 1) := completedXi_one_sub (s - 1)
  have hsecond : completedXi ((2 - s) - 1) = completedXi s := by
    calc
      completedXi ((2 - s) - 1) = completedXi (1 - s) := by congr 1; ring
      _ = completedXi s := completedXi_one_sub s
  rw [shiftedXiProduct, shiftedXiProduct, hfirst, hsecond]
  ring

/-- Under the xi zero-location hypothesis, zeros of the shifted product lie
on the two lines `Re(s)=1/2` and `Re(s)=3/2`. -/
theorem shiftedXiProduct_zero_real_part
    (hXi : XiZerosOnCriticalLine) {s : ℂ}
    (hzero : shiftedXiProduct s = 0) :
    s.re = 1 / 2 \/ s.re = 3 / 2 := by
  change completedXi s * completedXi (s - 1) = 0 at hzero
  rcases mul_eq_zero.mp hzero with hleft | hright
  · exact Or.inl (hXi s hleft)
  · right
    have hline := hXi (s - 1) hright
    simp only [Complex.sub_re] at hline
    norm_num at hline
    linarith

/-- Every shifted-product zero under the xi-form RH hypothesis is exactly
one half-unit from the symmetry center `Re(s)=1`. -/
theorem shiftedXiProduct_zero_distance
    (hXi : XiZerosOnCriticalLine) {s : ℂ}
    (hzero : shiftedXiProduct s = 0) :
    |s.re - 1| = 1 / 2 := by
  rcases shiftedXiProduct_zero_real_part hXi hzero with hleft | hright
  · rw [hleft]
    norm_num
  · rw [hright]
    norm_num

end WindowWeil.ShiftedXi
