import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Arithmetic density kernels

This module isolates the elementary implication used in Proposition
`prop:scalefree`.  It does not prove the Gaussian-ideal counting asymptotic;
that analytic number-theory input remains explicit.
-/

namespace WindowWeil.Arithmetic

/-- Optional relation--Haar completion at the mean-density level.  This is a
predicate on a relation ensemble, not an axiom of the base torus-node model.
It records the joint consequence of relation-source stationarity and
count equals volume: translation invariance of the weighted relation density. -/
def RelationHaarCompletion (beta : Real) : Prop :=
  forall r t : Real,
    Real.exp ((1 - beta) * (r + t)) = Real.exp ((1 - beta) * r)

/-- The exponential mean-density profile is invariant under every translation
exactly at the exponent `beta = 1`. -/
theorem scale_free_exp_iff (beta : Real) :
    (forall r t : Real,
      Real.exp ((1 - beta) * (r + t)) = Real.exp ((1 - beta) * r)) ↔
      beta = 1 := by
  constructor
  · intro h
    have h01 := h 0 1
    apply Real.exp_injective at h01
    norm_num at h01
    linarith
  · intro h
    subst beta
    simp


/-- The optional relation--Haar completion selects the declared exponent.
The hypothesis is deliberately explicit: this theorem does not derive the
completion from the base model. -/
theorem relationHaarCompletion_iff (beta : Real) :
    Iff (RelationHaarCompletion beta) (beta = 1) :=
  scale_free_exp_iff beta

/-- An exponential density profile is translation invariant exactly when its
exponent vanishes. This is the reusable algebraic kernel for the similarity
and all-index ensembles. -/
theorem exp_translation_invariant_iff_exponent_zero (c : Real) :
    (forall r t : Real,
      Real.exp (c * (r + t)) = Real.exp (c * r)) <-> c = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    have hEq : Real.exp (c * 1) = Real.exp (c * 0) := by simpa using h01
    have hmul : c * 1 = c * 0 := Real.exp_injective hEq
    linarith
  · intro hc
    subst c
    intro r t
    simp

/-- For the all-index ensemble, whose density exponent is `2 - beta`,
translation invariance selects `beta = 2`. This is an algebraic statement
about the displayed profile; deriving that profile from the sublattice
counting asymptotic is a separate analytic obligation. -/
theorem all_index_scale_free_exp_iff (beta : Real) :
    (forall r t : Real,
      Real.exp ((2 - beta) * (r + t)) = Real.exp ((2 - beta) * r)) <->
      beta = 2 := by
  exact (exp_translation_invariant_iff_exponent_zero (2 - beta)).trans
    (by constructor <;> intro h <;> linarith)
end WindowWeil.Arithmetic
