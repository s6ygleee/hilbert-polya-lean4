import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# D4 rotation holonomy kernel

This file proves the exact fourth-power invariance of normalized complex phase
under the square-torus rotation units.  It does not identify Gaussian ideals
with the paper's prime-orbit dynamics or prove the Hecke-sector assertions.
-/

namespace WindowWeil.RotationHolonomy

/-- The four orientation-preserving point-group rotations of the square torus. -/
def d4Rotations : Set ℂ := {1, -1, Complex.I, -Complex.I}

/-- Algebraic and metric conditions needed for the normalized phase action. -/
def IsD4Rotation (u : ℂ) : Prop := u ^ 4 = 1 ∧ ‖u‖ = 1

/-- Each square-torus rotation unit has fourth power one and unit modulus. -/
theorem d4Rotation_isD4Rotation {u : ℂ} (hu : u ∈ d4Rotations) :
    IsD4Rotation u := by
  have hcases : u = 1 ∨ u = -1 ∨ u = Complex.I ∨ u = -Complex.I := by
    simpa [d4Rotations, eq_comm] using hu
  rcases hcases with h | h | h | h
  · subst u
    norm_num [IsD4Rotation]
  · subst u
    norm_num [IsD4Rotation]
  · subst u
    norm_num [IsD4Rotation, Complex.I_sq]
  · subst u
    norm_num [IsD4Rotation, Complex.I_sq, neg_pow]

/-- The normalized phase is equivariant under a unit-modulus rotation. -/
noncomputable def normalizedPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

theorem normalizedPhase_mul {u z : ℂ} (hu : ‖u‖ = 1) :
    normalizedPhase (u * z) = u * normalizedPhase z := by
  have hnorm : ‖u * z‖ = ‖z‖ := by
    rw [norm_mul, hu]
    simp
  unfold normalizedPhase
  rw [hnorm, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The fourth-power phase, representing the function exp(4 i arg z), is unchanged by
the square torus point-group rotations.  The identity is branch-free: it is
stated in terms of normalized complex phase, not a choice of argument. -/
theorem fourthPhase_rotation_invariant {u z : ℂ}
    (hu : IsD4Rotation u) :
    normalizedPhase (u * z) ^ 4 = normalizedPhase z ^ 4 := by
  rw [normalizedPhase_mul hu.2, mul_pow, hu.1]
  simp

end WindowWeil.RotationHolonomy
