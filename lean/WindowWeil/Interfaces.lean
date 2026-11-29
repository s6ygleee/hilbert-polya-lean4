import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.SpecialFunctions.Exp
import WindowWeil.Resonance

/-!
# Exact interfaces used by the integrated manuscript

This file turns the manuscript's two principal *definitions* into typed Lean
objects.  Constructing an inhabitant is intentionally separate: the records
make every datum and every proof obligation explicit.
-/

namespace WindowWeil.Interfaces

open Set
open scoped LinearPMap
open scoped ComplexConjugate

/-- An eigenvalue of a self-adjoint (possibly unbounded) linear partial map is real.
The proof uses the adjoint identity on an eigenvector in the operator domain. -/
theorem selfAdjoint_eigenvalue_im_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : A.domain) (μ : ℂ)
    (hv : (v : H) ≠ 0) (heig : A v = μ • (v : H)) : μ.im = 0 := by
  have hdense : Dense (A.domain : Set H) := hA.dense_domain
  have hformal := A.adjoint_isFormalAdjoint hdense
  rw [A.isSelfAdjoint_def.mp hA] at hformal
  have hinner := hformal v v
  rw [heig] at hinner
  simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at hinner
  have hnorm : (‖(v : H)‖ : ℂ) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  have hconj : conj μ = μ := mul_right_cancel₀ hnorm hinner
  exact Complex.conj_eq_iff_im.mp hconj

/-- A shape-resonance spectral parameter in the critical strip is non-real,
so it cannot be an ordinary point eigenvalue of a self-adjoint operator.
This does not rule out a generalized eigenvector in a rigged dual space. -/
theorem no_selfAdjoint_eigenvector_at_shape_resonance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (v : A.domain)
    (beta gamma : Real) (hbeta : beta < 1) (hgamma : 0 < gamma)
    (hv : (v : H) ≠ 0)
    (heig : A v =
      (((((beta : ℂ) - (gamma : ℂ) * Complex.I) / 2) *
        (1 - ((beta : ℂ) - (gamma : ℂ) * Complex.I) / 2)) • (v : H)) ) :
    False := by
  have him := selfAdjoint_eigenvalue_im_zero A hA v _ hv heig
  have hnonreal :=
    WindowWeil.Resonance.spectral_parameter_im_neg beta gamma hbeta hgamma
  exact (ne_of_lt hnonreal) him

/-- Data of an exact torus--Weil dictionary at one fixed scale. -/
structure ExactDictionary
    (HT HW : Type*)
    [NormedAddCommGroup HT] [InnerProductSpace ℂ HT] [CompleteSpace HT]
    [NormedAddCommGroup HW] [InnerProductSpace ℂ HW] [CompleteSpace HW] where
  torusCore : Submodule ℂ HT
  weilCore : Submodule ℂ HW
  torusCore_dense : Dense (torusCore : Set HT)
  weilCore_dense : Dense (weilCore : Set HW)
  U : HT →ₗᵢ[ℂ] HW
  core_image : U '' (torusCore : Set HT) = (weilCore : Set HW)
  torusForm : HT → HT → ℂ
  weilForm : HW → HW → ℂ
  pullback : ∀ u ∈ torusCore, ∀ v ∈ torusCore,
    torusForm u v = weilForm (U u) (U v)

/-- A typed Hilbert--Polya candidate.  The determinant and trace fields are
part of the data, not consequences of self-adjointness. -/
structure HilbertPolyaCandidate
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (xi : ℂ → ℂ) (isNontrivialZero : ℂ → Prop)
    (zeroMultiplicity : ℂ → ℕ) where
  operator : H →ₗ.[ℂ] H
  selfAdjoint : IsSelfAdjoint operator
  Index : Type*
  eigenvector : Index → operator.domain
  eigenvalue : Index → ℂ
  eigenvector_ne : ∀ i, (eigenvector i : H) ≠ 0
  eigen_equation : ∀ i,
    operator (eigenvector i) = eigenvalue i • (eigenvector i : H)
  zero : Index → ℂ
  zeroMultiplicity_pos_iff : ∀ z,
    isNontrivialZero z ↔ 0 < zeroMultiplicity z
  zeroFiberEquiv : ∀ z,
    {i : Index // zero i = z} ≃ Fin (zeroMultiplicity z)
  zero_parameterization : ∀ i,
    zero i = (1 / 2 : ℂ) + Complex.I * eigenvalue i
  detReg : ℂ → ℂ
  C : ℂ
  a : ℂ
  b : ℂ
  determinant_identity : ∀ z,
    xi ((1 / 2 : ℂ) + Complex.I * z) =
      C * Complex.exp (a * z ^ 2 + b * z) * detReg z
  primePowerTrace : Prop
  primePowerTrace_proof : primePowerTrace

/-- The exact logical conclusion of the manuscript's conditional spectral
route, now stated directly from a typed candidate. -/
theorem HilbertPolyaCandidate.critical_line
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {xi : ℂ → ℂ} {isNontrivialZero : ℂ → Prop}
    {zeroMultiplicity : ℂ → ℕ}
    (candidate : HilbertPolyaCandidate H xi isNontrivialZero zeroMultiplicity) :
    ∀ z, isNontrivialZero z → z.re = (1 / 2 : ℝ) := by
  intro z hz
  have hpos := (candidate.zeroMultiplicity_pos_iff z).mp hz
  let i : {j : candidate.Index // candidate.zero j = z} :=
    (candidate.zeroFiberEquiv z).symm ⟨0, hpos⟩
  have hzi : z = candidate.zero i.1 := i.2.symm
  rw [hzi, candidate.zero_parameterization]
  have him : (candidate.eigenvalue i.1).im = 0 :=
    selfAdjoint_eigenvalue_im_zero candidate.operator candidate.selfAdjoint
      (candidate.eigenvector i.1) (candidate.eigenvalue i.1)
      (candidate.eigenvector_ne i.1) (candidate.eigen_equation i.1)
  simp [Complex.add_re, Complex.mul_re, him]

end WindowWeil.Interfaces
