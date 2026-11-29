import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Concrete link: the rank-one pole structure (`prop:E`)

For the Galerkin matrix `Q` of the window form at any size, the arithmetic part is `R = Q + p pᵀ` in the odd
channel and `R = Q - v vᵀ` in the even channel. This file proves, for real symmetric matrices of any size:

* odd: `R ⪰ Q`, and if `R ≻ 0` then `Q ⪰ 0 ↔ pᵀ R⁻¹ p ≤ 1`;
* even: if `Q ⪰ 0`, then `R` is nonnegative on the hyperplane `v^⊥` (so it has at most one negative
  eigenvalue), `xᵀ R x ≥ -|v|² |x|²`, and `vᵀ R v = vᵀ Q v - |v|⁴`;
* the matrix determinant lemma in the form used, `det (R + v vᵀ) = det R · (1 + vᵀ R⁻¹ v)`.

No external input is used. The last equivalence of the even item, which needs the inertia of `R`, is not
formalized here.
-/

namespace WindowWeil.Paper.Concrete

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The quadratic form `xᵀ M x`. -/
def qf (M : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

/-- A nonnegative quadratic polynomial in `t` has nonpositive discriminant. -/
theorem disc_le (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2) : b ^ 2 ≤ a * c := by
  rcases hc.lt_or_eq with hc | hc
  · have h1 := h (-b / c)
    have e : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = a - b ^ 2 / c := by
      field_simp
      ring
    rw [e] at h1
    have h2 : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hc] at h2
    linarith
  · subst hc
    by_contra hb
    have hb0 : b ≠ 0 := by
      intro h0
      apply hb
      simp [h0]
    have h1 := h (-(a + 1) / (2 * b))
    have e : a + 2 * b * (-(a + 1) / (2 * b)) + 0 * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
      field_simp
      ring
    linarith

/-- Symmetry of the bilinear form of a symmetric matrix. -/
theorem bilin_symm (M : Matrix n n ℝ) (hM : Mᵀ = M) (x y : n → ℝ) :
    y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

/-- Expansion of the quadratic form along a line. -/
theorem qf_add_smul (M : Matrix n n ℝ) (hM : Mᵀ = M) (x y : n → ℝ) (t : ℝ) :
    qf M (x + t • y) = qf M x + 2 * (x ⬝ᵥ (M *ᵥ y)) * t + qf M y * t ^ 2 := by
  unfold qf
  have hs := bilin_symm M hM x y
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [hs]
  ring

/-- Cauchy--Schwarz for a positive semidefinite symmetric matrix. -/
theorem qf_cauchy_schwarz (M : Matrix n n ℝ) (hM : Mᵀ = M) (hpsd : ∀ z, 0 ≤ qf M z) (x y : n → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ qf M x * qf M y := by
  apply disc_le _ _ _ (hpsd x) (hpsd y)
  intro t
  rw [← qf_add_smul M hM x y t]
  exact hpsd _

/-- The quadratic form of the rank-one matrix `p pᵀ`. -/
theorem qf_vecMulVec (p x : n → ℝ) : qf (vecMulVec p p) x = (p ⬝ᵥ x) ^ 2 := by
  unfold qf
  simp only [mulVec, vecMulVec, dotProduct, of_apply]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Odd channel, first statement: `R = Q + p pᵀ ⪰ Q`. -/
theorem odd_R_ge_Q (Q : Matrix n n ℝ) (p x : n → ℝ) :
    qf Q x ≤ qf (Q + vecMulVec p p) x := by
  have : qf (Q + vecMulVec p p) x = qf Q x + qf (vecMulVec p p) x := by
    unfold qf; rw [add_mulVec, dotProduct_add]
  rw [this, qf_vecMulVec]
  nlinarith [sq_nonneg (p ⬝ᵥ x)]

/-- Odd channel, second statement: if `R = Q + p pᵀ` is positive definite, then
`Q ⪰ 0 ↔ pᵀ R⁻¹ p ≤ 1`. -/
theorem odd_psd_iff (Q : Matrix n n ℝ) (p : n → ℝ) (hR : (Q + vecMulVec p p).PosDef) :
    (∀ x, 0 ≤ qf Q x) ↔ p ⬝ᵥ ((Q + vecMulVec p p)⁻¹ *ᵥ p) ≤ 1 := by
  set R := Q + vecMulVec p p with hRdef
  have hRsymm : Rᵀ = R := hR.1.eq
  have hunit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRw : R *ᵥ (R⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv R hunit, one_mulVec]
  have hQ : ∀ x, qf Q x = qf R x - (p ⬝ᵥ x) ^ 2 := by
    intro x
    have : qf R x = qf Q x + qf (vecMulVec p p) x := by
      unfold qf; rw [hRdef, add_mulVec, dotProduct_add]
    rw [this, qf_vecMulVec]; ring
  have hRpsd : ∀ z, 0 ≤ qf R z := fun z => by
    simpa [qf] using hR.posSemidef.dotProduct_mulVec_nonneg z
  set w := R⁻¹ *ᵥ p
  have hRww : qf R w = p ⬝ᵥ w := by
    unfold qf; rw [hRw, dotProduct_comm]
  have hpx : ∀ x, p ⬝ᵥ x = x ⬝ᵥ (R *ᵥ w) := by
    intro x; rw [hRw, dotProduct_comm]
  constructor
  · intro hQpsd
    have h := hQpsd w
    rw [hQ w, hRww] at h
    have ha : 0 ≤ p ⬝ᵥ w := hRww ▸ hRpsd w
    nlinarith
  · intro ha x
    rw [hQ x, hpx x]
    have hcs := qf_cauchy_schwarz R hRsymm hRpsd x w
    rw [hRww] at hcs
    have hx := hRpsd x
    nlinarith

/-- Even channel: if `Q ⪰ 0` and `R = Q - v vᵀ`, then `R` is nonnegative on `v^⊥` (so it has at most one
negative eigenvalue), `xᵀ R x ≥ -|v|²|x|²`, and `vᵀ R v = vᵀ Q v - |v|⁴`. -/
theorem even_structure (Q : Matrix n n ℝ) (v : n → ℝ) (hQ : ∀ x, 0 ≤ qf Q x) :
    (∀ x, v ⬝ᵥ x = 0 → 0 ≤ qf (Q - vecMulVec v v) x) ∧
    (∀ x, -((v ⬝ᵥ v) * (x ⬝ᵥ x)) ≤ qf (Q - vecMulVec v v) x) ∧
    qf (Q - vecMulVec v v) v = qf Q v - (v ⬝ᵥ v) ^ 2 := by
  have hR : ∀ x, qf (Q - vecMulVec v v) x = qf Q x - (v ⬝ᵥ x) ^ 2 := by
    intro x
    have : qf (Q - vecMulVec v v) x = qf Q x - qf (vecMulVec v v) x := by
      unfold qf; rw [sub_mulVec, dotProduct_sub]
    rw [this, qf_vecMulVec]
  have hI : (1 : Matrix n n ℝ)ᵀ = 1 := transpose_one
  have hIpsd : ∀ z, 0 ≤ qf (1 : Matrix n n ℝ) z := by
    intro z; unfold qf; rw [one_mulVec]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
  refine ⟨fun x hx => ?_, fun x => ?_, ?_⟩
  · rw [hR x, hx]; simpa using hQ x
  · rw [hR x]
    have hcs := qf_cauchy_schwarz 1 hI hIpsd v x
    simp only [qf, one_mulVec] at hcs
    nlinarith [hQ x]
  · rw [hR v]

/-- The matrix determinant lemma in the form used: `det (R + v vᵀ) = det R · (1 + vᵀ R⁻¹ v)`. -/
theorem det_add_rank_one (R : Matrix n n ℝ) (hR : IsUnit R.det) (v : n → ℝ) :
    (R + vecMulVec v v).det = R.det * (1 + v ⬝ᵥ (R⁻¹ *ᵥ v)) := by
  have h := det_add_replicateCol_mul_replicateRow (ι := Unit) hR v v
  have hv : replicateCol Unit v * replicateRow Unit v = vecMulVec v v := by
    ext i j
    rw [Matrix.mul_apply]
    simp [vecMulVec]
  rw [hv] at h
  rw [h]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end WindowWeil.Paper.Concrete
