import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Closure

/-!
# the Galerkin criterion (`lem:galerkin`)

The manuscript's argument, for a family of windows indexed by `k`:

1. The Galerkin matrix `Q_{k,N} = (B_k(e_i, e_j))_{i,j<N}` is positive semidefinite exactly when the quadratic form
   `q_k(x) = B_k(x, x)` is nonnegative on the span of `e_0, …, e_{N-1}` (bilinear expansion; proved here).
2. If `q_k` is continuous and every core vector is a limit of finite sine combinations, nonnegativity on all spans
   passes to the core (closure argument; proved here).
3. With RH ⇒ `q_k ≥ 0` (explicit formula) and `q_k ≥ 0` for all `k` ⇒ RH (odd Weil criterion), the three conditions
   are equivalent.

External inputs, as hypotheses: continuity of `q_k` on `H¹` (from the bound on the multiplier) and density of the
sine partial sums in `H¹` (Fourier series), RH ⇒ positivity (explicit formula with the cited RH), and the odd Weil
criterion `(W)` with zero extension of test functions.
-/

namespace WindowWeil.Paper.Concrete.Window

open Matrix

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Bilinear expansion: `q(Σ cᵢ eᵢ) = Σᵢ Σⱼ cᵢ cⱼ B(eᵢ, eⱼ)`. -/
theorem quad_sum (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {N : ℕ} (e : Fin N → E) (c : Fin N → ℝ) :
    B (∑ i, c i • e i) (∑ j, c j • e j) = ∑ i, ∑ j, c i * c j * B (e i) (e j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Step 1: the Galerkin matrix is positive semidefinite iff the form is nonnegative on the span. -/
theorem galerkin_psd_iff (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {N : ℕ} (e : Fin N → E) :
    (∀ c : Fin N → ℝ, 0 ≤ c ⬝ᵥ ((Matrix.of fun i j => B (e i) (e j)) *ᵥ c)) ↔
      ∀ c : Fin N → ℝ, 0 ≤ B (∑ i, c i • e i) (∑ j, c j • e j) := by
  have h : ∀ c : Fin N → ℝ, c ⬝ᵥ ((Matrix.of fun i j => B (e i) (e j)) *ᵥ c) =
      B (∑ i, c i • e i) (∑ j, c j • e j) := by
    intro c
    rw [quad_sum]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  simp only [h]

variable [TopologicalSpace E]

/-- Step 2: nonnegativity passes to limits of finite sine combinations when the form is continuous. -/
theorem nonneg_of_closure (q : E → ℝ) (hq : Continuous q) (S : Set E) (hS : ∀ x ∈ S, 0 ≤ q x)
    (f : E) (hf : f ∈ closure S) : 0 ≤ q f := by
  have hclosed : IsClosed {x | 0 ≤ q x} := isClosed_le continuous_const hq
  exact closure_minimal (fun x hx => hS x hx) hclosed hf

/-- `lem:galerkin`. For windows `k`, sine vectors `e k n`, bilinear forms `B k` with continuous quadratic forms,
core vectors in the closure of the finite sine combinations, RH ⇒ positivity on the core, and the odd Weil
criterion (positivity on all cores ⇒ RH): RH holds iff every Galerkin matrix is positive semidefinite, iff every
window form is nonnegative on its core. -/
theorem galerkin_criterion {ι : Type*} (Ek : ι → Type*) [∀ k, AddCommGroup (Ek k)] [∀ k, Module ℝ (Ek k)]
    [∀ k, TopologicalSpace (Ek k)]
    (B : ∀ k, Ek k →ₗ[ℝ] Ek k →ₗ[ℝ] ℝ) (hcont : ∀ k, Continuous fun x : Ek k => B k x x)
    (e : ∀ k, ℕ → Ek k) (core : ∀ k, Set (Ek k))
    (hdense : ∀ k, ∀ f ∈ core k,
      f ∈ closure {x | ∃ N : ℕ, ∃ c : Fin N → ℝ, x = ∑ i, c i • e k i})
    (RH : Prop) (hpos : RH → ∀ k, ∀ f ∈ core k, 0 ≤ B k f f)
    (hW : (∀ k, ∀ f ∈ core k, 0 ≤ B k f f) → RH)
    (hsine_core : ∀ k N (c : Fin N → ℝ), ∑ i, c i • e k i ∈ core k) :
    (RH ↔ ∀ k N, ∀ c : Fin N → ℝ,
        0 ≤ c ⬝ᵥ ((Matrix.of fun i j : Fin N => B k (e k i) (e k j)) *ᵥ c)) ∧
    (RH ↔ ∀ k, ∀ f ∈ core k, 0 ≤ B k f f) := by
  have hGal : (∀ k N, ∀ c : Fin N → ℝ,
        0 ≤ c ⬝ᵥ ((Matrix.of fun i j : Fin N => B k (e k i) (e k j)) *ᵥ c)) ↔
      ∀ k, ∀ f ∈ core k, 0 ≤ B k f f := by
    constructor
    · intro hQ k f hf
      apply nonneg_of_closure (fun x => B k x x) (hcont k) _ _ f (hdense k f hf)
      rintro x ⟨N, c, rfl⟩
      exact (galerkin_psd_iff (B k) (fun i : Fin N => e k i)).mp (hQ k N) c
    · intro hF k N
      rw [galerkin_psd_iff (B k) (fun i : Fin N => e k i)]
      intro c
      exact hF k _ (hsine_core k N c)
  have hForm : RH ↔ ∀ k, ∀ f ∈ core k, 0 ≤ B k f f := ⟨hpos, hW⟩
  exact ⟨hForm.trans hGal.symm, hForm⟩

end WindowWeil.Paper.Concrete.Window
