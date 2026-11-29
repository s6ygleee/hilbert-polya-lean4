import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-!
# Concrete link: the zero set on the critical line is null (`prop:absorbL2nogo`)

The key step of `prop:absorbL2nogo`: the zero set of `ξ ↦ ζ(1/2 - iξ)` has Lebesgue measure zero. It is
proved here for mathlib's `riemannZeta`: `ζ` is analytic on `{1}ᶜ`, not identically zero, so its zeros are
isolated; a discrete subset of `ℂ` is countable, and its preimage under the injective map `ξ ↦ 1/2 - iξ` is a
countable, hence null, subset of `ℝ`. External input for the rest of the proposition: a maximal multiplication
operator on `L²` has dense range exactly when its multiplier vanishes only on a null set.
-/

namespace WindowWeil.Paper.Concrete

open Complex Filter Topology

/-- `ζ` is analytic on `{1}ᶜ`. -/
theorem zeta_analyticOnNhd : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

/-- The zeros of `ζ` away from `1` are isolated. -/
theorem zeta_zeros_isolated {x : ℂ} (hx : x ≠ 1) : ∀ᶠ z in 𝓝[≠] x, riemannZeta z ≠ 0 := by
  rcases (zeta_analyticOnNhd x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
    have hEq := zeta_analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx h
    have h2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    exact h2 (hEq (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)))
  · exact h

/-- The nontrivial-and-trivial zero set of `ζ` (away from the pole) is countable. -/
theorem zeta_zeros_countable : {z : ℂ | z ≠ 1 ∧ riemannZeta z = 0}.Countable := by
  set S := {z : ℂ | z ≠ 1 ∧ riemannZeta z = 0}
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [inf_principal_eq_bot]
    filter_upwards [zeta_zeros_isolated hx.1] with z hz hzS
    exact hz hzS.2
  exact (HereditarilyLindelofSpace.isLindelof S).countable hdisc

/-- `prop:absorbL2nogo`, key step: `{ξ : ℝ | ζ(1/2 - iξ) = 0}` is Lebesgue-null. -/
theorem critical_line_zero_set_null :
    MeasureTheory.volume {ξ : ℝ | riemannZeta (1 / 2 - I * ξ) = 0} = 0 := by
  apply Set.Countable.measure_zero
  have hsub : {ξ : ℝ | riemannZeta (1 / 2 - I * ξ) = 0} ⊆
      (fun ξ : ℝ => (1 / 2 : ℂ) - I * ξ) ⁻¹' {z : ℂ | z ≠ 1 ∧ riemannZeta z = 0} := by
    intro ξ hξ
    refine ⟨?_, hξ⟩
    intro h
    have := congrArg Complex.re h
    simp at this
  have hinj : Function.Injective (fun ξ : ℝ => (1 / 2 : ℂ) - I * ξ) := by
    intro a b h
    have := congrArg Complex.im h
    simpa using this
  exact (zeta_zeros_countable.preimage hinj).mono hsub

end WindowWeil.Paper.Concrete
