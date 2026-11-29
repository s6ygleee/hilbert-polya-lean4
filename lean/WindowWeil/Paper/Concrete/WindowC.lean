import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Theorem C (`thm:C`), RH iff (EH)

The manuscript's proof: by Lemma `lem:fc` the complement of the effective head is coercive, so `q_{a_k} ≥ 0` iff the
Feshbach form `S_k ⪰ 0`; the explicit formula with RH and the odd Weil criterion (W), the part of `lem:galerkin`
used here, give RH iff `q_{a_k} ≥ 0` for all `k ≥ 2`; the windows `2 ≤ k ≤ 9` are
certified. Hence RH iff `S_k ⪰ 0` for all `k ≥ 10`.

Proved here: the Schur equivalence `q ≥ 0 ↔ S ⪰ 0` for a coercive complement, and the assembly. External inputs: the functional calculus of the complement block (`R = C^{1/2}`
invertible, `T* = C^{-1/2} B*`), the closed-form core property (nonnegativity on a core equals nonnegativity on
the form domain), and the certificates for `2 ≤ k ≤ 8` (Liu) and `k = 9` (Theorem B).
-/

namespace WindowWeil.Paper.Concrete.Window

variable {P Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- The Schur equivalence: for `q(x, y) = qA x + 2 qB x y + qC y` with `qC y = ‖R y‖²`, `qB x y = ⟨R y, T* x⟩` and
`R` surjective, `q ≥ 0` everywhere iff the Feshbach form `S x = qA x - ‖T* x‖²` is nonnegative. -/
theorem schur_nonneg_iff (qA : P → ℝ) (qB : P → Q → ℝ) (qC : Q → ℝ) (R : Q → Q) (Tstar : P → Q)
    (hCR : ∀ y, qC y = ‖R y‖ ^ 2) (hBT : ∀ x y, qB x y = inner ℝ (R y) (Tstar x))
    (hsurj : ∀ w, ∃ y, R y = w) :
    (∀ x y, 0 ≤ qA x + 2 * qB x y + qC y) ↔ ∀ x, 0 ≤ qA x - ‖Tstar x‖ ^ 2 := by
  have hid : ∀ x y, qA x + 2 * qB x y + qC y = (qA x - ‖Tstar x‖ ^ 2) + ‖R y + Tstar x‖ ^ 2 := by
    intro x y
    rw [hCR y, hBT x y, norm_add_sq_real]
    ring
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := hsurj (-Tstar x)
    have := h x y
    rw [hid x y, hy, neg_add_cancel, norm_zero] at this
    simpa using this
  · intro h x y
    rw [hid x y]
    exact add_nonneg (h x) (sq_nonneg _)

/-- `thm:C`. Windows are indexed by `k ≥ 2`. For each window: the Galerkin data of `lem:galerkin`, the closed-form
core property, and the Schur data of the coercive complement. With the certificates for `2 ≤ k ≤ 9`:
RH holds iff the Feshbach form `S_k` is nonnegative for every `k ≥ 10`, which is (EH). -/
theorem theoremC
    (E : ℕ → Type*) [∀ k, AddCommGroup (E k)] [∀ k, Module ℝ (E k)]
    (B : ∀ k, E k →ₗ[ℝ] E k →ₗ[ℝ] ℝ) (core : ∀ k, Set (E k))
    (RH : Prop)
    (hpos : RH → ∀ k, 2 ≤ k → ∀ f ∈ core k, 0 ≤ B k f f)
    (hW : (∀ k, 2 ≤ k → ∀ f ∈ core k, 0 ≤ B k f f) → RH)
    -- Schur data of each window on its form domain `P k × Q k`
    (Pk : ℕ → Type*) (Qk : ℕ → Type*) [∀ k, NormedAddCommGroup (Qk k)] [∀ k, InnerProductSpace ℝ (Qk k)]
    (qA : ∀ k, Pk k → ℝ) (qB : ∀ k, Pk k → Qk k → ℝ) (qC : ∀ k, Qk k → ℝ)
    (R : ∀ k, Qk k → Qk k) (Tstar : ∀ k, Pk k → Qk k)
    (hCR : ∀ k y, qC k y = ‖R k y‖ ^ 2) (hBT : ∀ k x y, qB k x y = inner ℝ (R k y) (Tstar k x))
    (hsurj : ∀ k w, ∃ y, R k y = w)
    -- closed-form core property: nonnegativity on the core equals nonnegativity on the form domain
    (hcore : ∀ k, (∀ f ∈ core k, 0 ≤ B k f f) ↔ ∀ x y, 0 ≤ qA k x + 2 * qB k x y + qC k y)
    -- certificates
    (hcert : ∀ k, 2 ≤ k → k ≤ 9 → ∀ x, 0 ≤ qA k x - ‖Tstar k x‖ ^ 2) :
    RH ↔ ∀ k, 10 ≤ k → ∀ x, 0 ≤ qA k x - ‖Tstar k x‖ ^ 2 := by
  -- positivity on the core of every window k ≥ 2 is equivalent to S_k ⪰ 0
  have hS : ∀ k, (∀ f ∈ core k, 0 ≤ B k f f) ↔ ∀ x, 0 ≤ qA k x - ‖Tstar k x‖ ^ 2 := fun k =>
    (hcore k).trans (schur_nonneg_iff (qA k) (qB k) (qC k) (R k) (Tstar k) (hCR k) (hBT k) (hsurj k))
  constructor
  · intro hRH k hk
    exact (hS k).mp (hpos hRH k (by omega))
  · intro hEH
    apply hW
    intro k hk
    rw [hS k]
    by_cases h9 : k ≤ 9
    · exact hcert k hk h9
    · exact hEH k (by omega)

end WindowWeil.Paper.Concrete.Window
