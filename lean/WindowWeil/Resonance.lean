import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resonance-parameter sign convention

This file formalizes the algebraic core of Propositions `prop:shape` and
`prop:gamow`.  It does not formalize Eisenstein series, meromorphic
continuation, or the assertion that completed-zeta zeros are scattering
poles.  Those analytic inputs remain explicit paper obligations.
-/

namespace WindowWeil.Resonance

noncomputable section

/-- Outgoing resonance parameter in the lower half-plane for a zero with
real part `beta` and positive ordinate `gamma`. -/
def outgoingR (beta gamma : Real) : Complex :=
  ((gamma / 2 : Real) : Complex) -
    (((1 - beta) / 2 : Real) : Complex) * Complex.I

@[simp] theorem outgoingR_re (beta gamma : Real) :
    (outgoingR beta gamma).re = gamma / 2 := by
  simp [outgoingR]

@[simp] theorem outgoingR_im (beta gamma : Real) :
    (outgoingR beta gamma).im = -(1 - beta) / 2 := by
  simp [outgoingR]
  ring

/-- The paper's corrected convention:
`conj(rho)/2 = 1/2 - i r`, with `Im r <= 0` when `beta <= 1`. -/
theorem lower_pole_identity (beta gamma : Real) :
    (((beta : Complex) - (gamma : Complex) * Complex.I) / 2) =
      (1 / 2 : Complex) - Complex.I * outgoingR beta gamma := by
  apply Complex.ext <;> simp [outgoingR] <;> ring

/-- The usual quadratic spectral parameter is invariant under the corrected
choice of sign. -/
theorem spectral_parameter_identity (beta gamma : Real) :
    let s : Complex :=
      ((beta : Complex) - (gamma : Complex) * Complex.I) / 2
    s * (1 - s) = (1 / 4 : Complex) + (outgoingR beta gamma) ^ 2 := by
  dsimp only
  rw [lower_pole_identity]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The complex spectral parameter has a strictly negative imaginary part
whenever `0 < beta < 1` and `gamma > 0`. -/
theorem spectral_parameter_im (beta gamma : Real) :
    (((((beta : Complex) - (gamma : Complex) * Complex.I) / 2) *
        (1 - ((beta : Complex) - (gamma : Complex) * Complex.I) / 2)).im) =
      -(gamma * (1 - beta)) / 2 := by
  let s : Complex :=
    ((beta : Complex) - (gamma : Complex) * Complex.I) / 2
  rw [spectral_parameter_identity beta gamma]
  simp [outgoingR, pow_two]
  ring_nf

/-- A zero parameter with `0 < beta < 1` and positive ordinate produces a
non-real spectral parameter.  In particular it cannot be an ordinary
eigenvalue of a self-adjoint operator on a complex Hilbert space. -/
theorem spectral_parameter_im_neg (beta gamma : Real)
    (hbeta1 : beta < 1) (hgamma : 0 < gamma) :
    (((((beta : Complex) - (gamma : Complex) * Complex.I) / 2) *
        (1 - ((beta : Complex) - (gamma : Complex) * Complex.I) / 2)).im) < 0 := by
  rw [spectral_parameter_im]
  have hwidth : 0 < 1 - beta := by linarith
  have hprod : 0 < gamma * (1 - beta) := mul_pos hgamma hwidth
  linarith

/-- The associated spectral parameter is not real in the critical strip away
from the boundary. -/
theorem spectral_parameter_ne_real (beta gamma : Real)
    (hbeta1 : beta < 1) (hgamma : 0 < gamma) :
    ∀ x : Real,
      ((((beta : Complex) - (gamma : Complex) * Complex.I) / 2) *
        (1 - ((beta : Complex) - (gamma : Complex) * Complex.I) / 2)) ≠ x := by
  intro x hx
  have him := congrArg Complex.im hx
  rw [spectral_parameter_im beta gamma] at him
  simp only [Complex.ofReal_im] at him
  have hneg := spectral_parameter_im_neg beta gamma hbeta1 hgamma
  rw [spectral_parameter_im beta gamma] at hneg
  linarith


/-- Constant resonance half-width `1/4` is algebraically equivalent to the
critical-line value `beta = 1/2`. -/
theorem quarter_width_iff (beta gamma : Real) :
    -(outgoingR beta gamma).im = (1 / 4 : Real) ↔ beta = 1 / 2 := by
  rw [outgoingR_im]
  constructor <;> intro h <;> linarith

/-- Uniform quarter-width on an explicitly selected family of zero parameters
is equivalent to every selected zero parameter lying on the critical line.

This is the global algebraic implication used by `prop:shape`.  It does not
identify the selected family with all poles of the modular scattering matrix;
that analytic pole/zero correspondence is a separate hypothesis of the paper.
-/
theorem uniform_width_iff_all_critical_on {ι : Type*}
    (selected : ι → Prop) (beta gamma : ι → Real) :
    (∀ i, selected i → -(outgoingR (beta i) (gamma i)).im = (1 / 4 : Real)) ↔
      (∀ i, selected i → beta i = 1 / 2) := by
  constructor
  · intro h i hi
    exact (quarter_width_iff (beta i) (gamma i)).mp (h i hi)
  · intro h i hi
    exact (quarter_width_iff (beta i) (gamma i)).mpr (h i hi)

end

end WindowWeil.Resonance
