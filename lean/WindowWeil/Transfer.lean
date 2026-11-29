import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Ring

/-!
# Logical kernels for the torus--Weil transfer

These lemmas formalize only the order-theoretic core of the transfer arguments.
They do not construct the paper's operator dictionary, prove closability, or
establish Mosco convergence. Those analytic obligations remain explicit in
the paper--Lean correspondence ledger.
-/

namespace WindowWeil.Transfer

/-- If a torus form is exactly a pulled-back Weil form plus a nonnegative
residual, positivity of the Weil form implies positivity of the torus form. -/
theorem residual_nonnegative {T W : Type*}
    (qT : T -> Real) (qW : W -> Real) (phi : T -> W) (residual : T -> Real)
    (hdecomp : forall u, qT u = qW (phi u) + residual u)
    (hweil : forall w, 0 <= qW w)
    (hresidual : forall u, 0 <= residual u) :
    forall u, 0 <= qT u := by
  intro u
  rw [hdecomp u]
  exact add_nonneg (hweil (phi u)) (hresidual u)

/-- The exact scalar correction to the manuscript's residual-size sentence.
At one vector, a coercive lower bound for `qT`, an upper bound for the pulled
back `qW`, and the exact decomposition force the residual to cover their
difference.  This proves a `(c - eps) * normSq` debit, not double-exponential
growth of a residual norm. -/
theorem residual_lower_bound_of_coercive_decomposition {T W : Type*}
    (qT : T → ℝ) (qW : W → ℝ) (phi : T → W)
    (residual normSq : T → ℝ) (c eps : ℝ) (u : T)
    (hT : c * normSq u ≤ qT u)
    (hW : qW (phi u) ≤ eps * normSq u)
    (hdecomp : qT u = qW (phi u) + residual u) :
    (c - eps) * normSq u ≤ residual u := by
  calc
    (c - eps) * normSq u = c * normSq u - eps * normSq u := by ring
    _ ≤ qT u - qW (phi u) := sub_le_sub hT hW
    _ = residual u := by rw [hdecomp]; ring

/-- Abstract minimizer form of the positive-short argument. The analytic
content in an application is the construction of the minimizer and the
identification of the short with its value. -/
theorem positive_short {P Q : Type*}
    (full : P -> Q -> Real) (short : P -> Real) (minimizer : P -> Q)
    (hidentify : forall x, short x = full x (minimizer x))
    (hfull : forall x y, 0 <= full x y) :
    forall x, 0 <= short x := by
  intro x
  rw [hidentify x]
  exact hfull x (minimizer x)

/-- Positivity on a cofinal family transfers to a global form once every
vector is assigned a scale at which the two forms agree. -/
theorem cofinal_nonnegative {U I : Type*}
    (q : I -> U -> Real) (qGlobal : U -> Real) (scale : U -> I)
    (hagree : forall u, qGlobal u = q (scale u) u)
    (hpositive : forall i u, 0 <= q i u) :
    forall u, 0 <= qGlobal u := by
  intro u
  rw [hagree u]
  exact hpositive (scale u) u


/-- A function with compact topological support fits in some member of
every cofinal family of symmetric windows. -/
theorem compact_support_fits_cofinal_window {f : ℝ → ℝ}
    (hcompact : IsCompact (closure (Function.support f)))
    (L : ℕ → ℝ) (hcofinal : ∀ R : ℝ, ∃ j, R < L j) :
    ∃ j, closure (Function.support f) ⊆ Set.Ioo (-(L j)) (L j) := by
  obtain ⟨R, hR, hball⟩ := hcompact.isBounded.subset_ball_lt 0 0
  obtain ⟨j, hL⟩ := hcofinal R
  refine ⟨j, ?_⟩
  intro x hx
  have hxball : x ∈ Metric.ball (0 : ℝ) R := hball hx
  have hxabs : |x| < R := by
    simpa [Real.dist_eq] using hxball
  have hxL : |x| < L j := lt_trans hxabs hL
  rcases abs_lt.mp hxL with ⟨hleft, hright⟩
  exact ⟨hleft, hright⟩

/-- The compact-core transfer kernel with the support-to-scale assignment
derived from compactness and cofinality.  The exact restriction identity and
window positivity are explicit analytic hypotheses. -/
theorem compact_core_nonnegative_from_restrictions
    {f : ℝ → ℝ} (L : ℕ → ℝ)
    (qWindow : ℕ → (ℝ → ℝ) → ℝ) (qGlobal : (ℝ → ℝ) → ℝ)
    (hcofinal : ∀ R : ℝ, ∃ j, R < L j)
    (hagree : ∀ j g, closure (Function.support g) ⊆ Set.Ioo (-(L j)) (L j) →
      qGlobal g = qWindow j g)
    (hpositive : ∀ j g, closure (Function.support g) ⊆ Set.Ioo (-(L j)) (L j) →
      0 ≤ qWindow j g)
    (hcompact : IsCompact (closure (Function.support f))) :
    0 ≤ qGlobal f := by
  obtain ⟨j, hfits⟩ := compact_support_fits_cofinal_window hcompact L hcofinal
  rw [hagree j f hfits]
  exact hpositive j f hfits

/-- A window-domain test consists of a member of the chosen core whose
topological support is compact and lies strictly inside the window. -/
def WindowCoreTest (Core : (ℝ → ℝ) → Prop) (R : ℝ) :=
  {f : ℝ → ℝ // Core f ∧ IsCompact (closure (Function.support f)) ∧
    closure (Function.support f) ⊆ Set.Ioo (-R) R}

/-- Exact compact-core equivalence for a cofinal family of window forms.
The window test type records compact support and strict containment, while
the restriction identity is an explicit hypothesis. No uniform gap, Mosco
limit, or positivity assumption is hidden in the theorem. -/
theorem cofinal_windows_nonnegative_iff
    (Core : (ℝ → ℝ) → Prop) (L : ℕ → ℝ)
    (qWindow : ∀ j, WindowCoreTest Core (L j) → ℝ)
    (qGlobal : (ℝ → ℝ) → ℝ)
    (hcofinal : ∀ R : ℝ, ∃ j, R < L j)
    (hagree : ∀ j (g : WindowCoreTest Core (L j)),
      qGlobal g.1 = qWindow j g) :
    (∀ j g, 0 ≤ qWindow j g) ↔
    (∀ f, Core f → IsCompact (closure (Function.support f)) →
      0 ≤ qGlobal f) := by
  constructor
  · intro hpositive f hcore hcompact
    obtain ⟨j, hfits⟩ :=
      compact_support_fits_cofinal_window hcompact L hcofinal
    let g : WindowCoreTest Core (L j) := ⟨f, hcore, hcompact, hfits⟩
    change 0 ≤ qGlobal g.1
    rw [hagree j g]
    exact hpositive j g
  · intro hglobal j g
    have hvalue := hglobal g.1 g.2.1 g.2.2.1
    rw [hagree j g] at hvalue
    exact hvalue

end WindowWeil.Transfer
