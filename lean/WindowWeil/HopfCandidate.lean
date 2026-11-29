import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-!
# Algebraic core of the Torus--Node--Hopf candidate audit

This file deliberately formalizes only statements that do not presuppose a
Hilbert--Polya realization.  In particular, it does not insert the Riemann
zeros into an operator and it does not postulate an all-prime Hecke action.

The three closed facts are:

* the determinant-two source misses the prime-three displacement already at
  one step;
* the repetitions of a prime displacement have length `m * log p`;
* in the standard Hopf chart the connection coefficient
  `cos theta / 2` has curvature coefficient `-sin theta / 2`.
-/

namespace WindowWeil.HopfCandidate

/-- The positive log-area displacement of the declared determinant-two
source. -/
noncomputable def determinantTwoLength : ℝ := Real.log 2

/-- The displacement required by the Hecke correspondence of prime index
`p`. -/
noncomputable def primeHeckeLength (p : ℕ) : ℝ := Real.log p

/-- Determinant two alone cannot supply all prime displacements: it already
misses the prime `3`. -/
theorem determinantTwo_misses_prime_three :
    determinantTwoLength ≠ primeHeckeLength 3 := by
  apply ne_of_lt
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Repeating the prime-`p` Hecke displacement `m` times gives the
prime-power length `m * log p`. -/
theorem primePower_orbit_length (p m : ℕ) :
    Real.log ((p : ℝ) ^ m) = m * Real.log (p : ℝ) := by
  exact Real.log_pow (p : ℝ) m

/-- In Hopf coordinates
`alpha = (d psi + cos(theta) d phi) / 2`, this is the coefficient of
`d phi`. -/
noncomputable def hopfConnectionPhi (theta : ℝ) : ℝ := Real.cos theta / 2

/-- The local curvature coefficient of the standard Hopf connection is
`-sin(theta) / 2`.  This is the coordinate identity behind
`d alpha = -(sin theta / 2) d theta wedge d phi`. -/
theorem hopfConnectionPhi_hasDerivAt (theta : ℝ) :
    HasDerivAt hopfConnectionPhi (-Real.sin theta / 2) theta := by
  change HasDerivAt (fun x : ℝ => Real.cos x / 2) (-Real.sin theta / 2) theta
  exact (Real.hasDerivAt_cos theta).div_const 2

end WindowWeil.HopfCandidate
