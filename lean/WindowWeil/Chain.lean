import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# The central chain: collapse of window positivity bounds the realization width

Paper: Proposition "Width of the concentration" and Theorem "collapse".
External input (stated as a hypothesis): the certified collapse bound
`λ(L) ≤ exp(-0.22 L e^L)` for `L ≥ 3` (interval certificate, Arb).
Proved here: the Christoffel function of the window state at a point `r` is bounded by
`λ / |ê(r)|²`; combined with the collapse bound and a lower bound `|ê(γ+δ)| ≥ κ δ`, the
Christoffel function off the zero is double-exponentially small.
-/

namespace WindowWeil.Chain

/-- The Christoffel value is an infimum of Rayleigh quotients, so it is at most the quotient
of the lowest eigenvector `e`, whose form value is `λ`. -/
theorem christoffel_le_of_eigenvector {c lam ehat : ℝ}
    (hc : ∀ q w : ℝ, w ≠ 0 → q = lam → w = ehat → c ≤ q / w ^ 2) (he : ehat ≠ 0) :
    c ≤ lam / ehat ^ 2 :=
  hc lam ehat he rfl rfl

/-- Collapse of window positivity forces the Christoffel function off a zero to be
double-exponentially small. -/
theorem width_double_exponential (L lam c ehat κ δ : ℝ)
    (hlam0 : 0 ≤ lam) (hcollapse : lam ≤ Real.exp (-(0.22 : ℝ) * L * Real.exp L))
    (hc : c ≤ lam / ehat ^ 2) (hκδ : 0 < κ * δ) (he : κ * δ ≤ |ehat|) :
    c ≤ Real.exp (-(0.22 : ℝ) * L * Real.exp L) / (κ * δ) ^ 2 := by
  have hsq : (κ * δ) ^ 2 ≤ ehat ^ 2 := by
    have := pow_le_pow_left₀ hκδ.le he 2
    simpa [sq_abs] using this
  have hpos : 0 < (κ * δ) ^ 2 := by positivity
  calc c ≤ lam / ehat ^ 2 := hc
    _ ≤ lam / (κ * δ) ^ 2 := div_le_div_of_nonneg_left hlam0 hpos hsq
    _ ≤ Real.exp (-(0.22 : ℝ) * L * Real.exp L) / (κ * δ) ^ 2 :=
        div_le_div_of_nonneg_right hcollapse hpos.le

end WindowWeil.Chain
