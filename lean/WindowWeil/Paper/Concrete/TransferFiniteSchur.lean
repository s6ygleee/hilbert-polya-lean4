import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Finite-dimensional positive short with an explicit inverse certificate

For a symmetric positive-definite finite matrix C, this file completes the
square in an arbitrary finite-dimensional eliminated block. The inverse is
provided as a two-sided matrix inverse certificate; its uniqueness is proved
below. No analytic or numerical inputs are used.
-/

namespace WindowWeil.Paper.Concrete

/-- The quadratic form `yᵀ C y` on column vectors. -/
def finiteMatrixQuadraticForm {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  dotProduct y (Matrix.mulVec C y)

/-- The full block form, with arbitrary old-variable value `q x`, coupling
vector `b x`, and finite complement matrix `C`. -/
def finiteComplementForm {P : Type*} {n : ℕ}
    (q : P → ℝ) (b : P → Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (x : P) (y : Fin n → ℝ) : ℝ :=
  q x + 2 * dotProduct (b x) y + finiteMatrixQuadraticForm C y

/-- The Schur short `q - bᵀ C⁻¹ b`, with the inverse passed explicitly. -/
def finiteSchurShortForm {P : Type*} {n : ℕ}
    (q : P → ℝ) (b : P → Fin n → ℝ)
    (Cinv : Matrix (Fin n) (Fin n) ℝ) (x : P) : ℝ :=
  q x - dotProduct (b x) (Matrix.mulVec Cinv (b x))

/-- A concrete, two-sided inverse certificate for a finite matrix. -/
structure FiniteMatrixInverseCertificate {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) where
  inv : Matrix (Fin n) (Fin n) ℝ
  mul_inv : C * inv = 1
  inv_mul : inv * C = 1

/-- Two-sided matrix inverses are unique. -/
theorem finiteMatrix_inverse_unique {n : ℕ}
    {C D E : Matrix (Fin n) (Fin n) ℝ}
    (hDC : D * C = 1) (hCE : C * E = 1) : D = E := by
  calc
    D = D * 1 := by simp
    _ = D * (C * E) := by rw [hCE]
    _ = (D * C) * E := by rw [← mul_assoc]
    _ = 1 * E := by rw [hDC]
    _ = E := by simp

/-- The inverse of a symmetric matrix is symmetric, using only the right
inverse identity. -/
theorem finiteMatrix_inverse_transpose {n : ℕ}
    {C D : Matrix (Fin n) (Fin n) ℝ}
    (hCsymm : C.transpose = C) (hCD : C * D = 1) :
    D.transpose = D := by
  have htranspose : D.transpose * C = 1 := by
    have h := congrArg Matrix.transpose hCD
    simpa [Matrix.transpose_mul, hCsymm] using h
  calc
    D.transpose = D.transpose * (C * D) := by rw [hCD]; simp
    _ = (D.transpose * C) * D := by rw [← mul_assoc]
    _ = 1 * D := by rw [htranspose]
    _ = D := by simp

/-- Bilinear expansion of `yᵀ C y` for a finite matrix. -/
theorem finiteMatrixQuadraticForm_add {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (y z : Fin n → ℝ) :
    finiteMatrixQuadraticForm C (y + z) =
      finiteMatrixQuadraticForm C y +
        dotProduct y (Matrix.mulVec C z) +
        dotProduct z (Matrix.mulVec C y) +
        finiteMatrixQuadraticForm C z := by
  simp only [finiteMatrixQuadraticForm, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add]
  ring

/-- Exact square completion for a symmetric finite complement and its
certified inverse. The minimizing shift is `C⁻¹ b`. -/
theorem finiteComplement_square_completion {P : Type*} {n : ℕ}
    (q : P → ℝ) (b : P → Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hCsymm : C.transpose = C)
    (hCinv : FiniteMatrixInverseCertificate C)
    (x : P) (y : Fin n → ℝ) :
    finiteComplementForm q b C x y =
      finiteSchurShortForm q b hCinv.inv x +
        finiteMatrixQuadraticForm C
          (y + Matrix.mulVec hCinv.inv (b x)) := by
  let z := Matrix.mulVec hCinv.inv (b x)
  have hCDb : Matrix.mulVec C z = b x := by
    dsimp [z]
    calc
      Matrix.mulVec C (Matrix.mulVec hCinv.inv (b x)) =
          Matrix.mulVec (C * hCinv.inv) (b x) :=
        Matrix.mulVec_mulVec (b x) C hCinv.inv
      _ = Matrix.mulVec 1 (b x) := by rw [hCinv.mul_inv]
      _ = b x := by simp
  have hcrossLeft :
      dotProduct y (Matrix.mulVec C z) =
        dotProduct (b x) y := by
    rw [hCDb]
    exact dotProduct_comm y (b x)
  have hcrossRight :
      dotProduct z (Matrix.mulVec C y) =
        dotProduct (b x) y := by
    calc
      dotProduct z (Matrix.mulVec C y) =
          dotProduct y (Matrix.mulVec C z) := by
        simpa [hCsymm] using
          (Matrix.dotProduct_transpose_mulVec C z y)
      _ = dotProduct (b x) y := hcrossLeft
  have hconstant :
      finiteMatrixQuadraticForm C z =
        dotProduct (b x) (Matrix.mulVec hCinv.inv (b x)) := by
    change dotProduct z (Matrix.mulVec C z) = _
    rw [hCDb]
    exact dotProduct_comm z (b x)
  unfold finiteComplementForm finiteSchurShortForm
  rw [finiteMatrixQuadraticForm_add C y z, hcrossLeft,
    hcrossRight, hconstant]
  ring

/-- A positive-definite matrix quadratic is nonnegative on every vector. -/
theorem finiteMatrixQuadraticForm_nonneg_of_posDef {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hCpos : ∀ v, v ≠ 0 → 0 < finiteMatrixQuadraticForm C v) :
    ∀ v, 0 ≤ finiteMatrixQuadraticForm C v := by
  intro v
  by_cases hv : v = 0
  · subst v
    change 0 ≤ dotProduct (0 : Fin n → ℝ) (Matrix.mulVec C 0)
    rw [Matrix.mulVec_zero]
    simp
  · exact (hCpos v hv).le

/-- The Schur short is the attained minimum over the finite complement. -/
theorem finiteComplement_attains_short {P : Type*} {n : ℕ}
    (q : P → ℝ) (b : P → Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hCsymm : C.transpose = C)
    (hCpos : ∀ v, v ≠ 0 → 0 < finiteMatrixQuadraticForm C v)
    (hCinv : FiniteMatrixInverseCertificate C) (x : P) :
    ∃ y₀ : Fin n → ℝ,
      finiteComplementForm q b C x y₀ =
        finiteSchurShortForm q b hCinv.inv x ∧
      ∀ y, finiteSchurShortForm q b hCinv.inv x ≤
        finiteComplementForm q b C x y := by
  let z := Matrix.mulVec hCinv.inv (b x)
  let y₀ := -z
  have hshift : y₀ + Matrix.mulVec hCinv.inv (b x) = 0 := by
    dsimp [y₀, z]
    exact neg_add_cancel _
  have hquad : ∀ v, 0 ≤ finiteMatrixQuadraticForm C v :=
    finiteMatrixQuadraticForm_nonneg_of_posDef C hCpos
  refine ⟨y₀, ?_, ?_⟩
  · rw [finiteComplement_square_completion q b C hCsymm hCinv x y₀]
    rw [hshift]
    simp [finiteMatrixQuadraticForm]
  · intro y
    rw [finiteComplement_square_completion q b C hCsymm hCinv x y]
    exact le_add_of_nonneg_right
      (hquad (y + Matrix.mulVec hCinv.inv (b x)))

/-- Nonnegativity of a full finite block implies nonnegativity of its Schur
short. This implication needs symmetry and an inverse certificate, but not
positive definiteness of the complement. -/
theorem finiteSchur_short_nonneg_of_full_nonneg {P : Type*} {n : ℕ}
    (q : P → ℝ) (b : P → Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hCsymm : C.transpose = C)
    (hCinv : FiniteMatrixInverseCertificate C)
    (hfull : ∀ x y, 0 ≤ finiteComplementForm q b C x y) :
    ∀ x, 0 ≤ finiteSchurShortForm q b hCinv.inv x := by
  intro x
  let z := Matrix.mulVec hCinv.inv (b x)
  let y₀ := -z
  have hshift : y₀ + Matrix.mulVec hCinv.inv (b x) = 0 := by
    dsimp [y₀, z]
    exact neg_add_cancel _
  calc
    0 ≤ finiteComplementForm q b C x y₀ := hfull x y₀
    _ = finiteSchurShortForm q b hCinv.inv x := by
      rw [finiteComplement_square_completion q b C hCsymm hCinv x y₀]
      rw [hshift]
      simp [finiteMatrixQuadraticForm]
end WindowWeil.Paper.Concrete
