import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Conditional spectral kernels

These lemmas formalize only the final logical implications in the paper's
conditional spectral route.  They do not construct a self-adjoint torus
Hamiltonian, a determinant identity, or an exact torus--Weil dictionary.
-/

namespace WindowWeil.Spectral

/-- If every object declared to be a nontrivial zero is completely enumerated
by real spectral parameters, then every such zero lies on the critical line. -/
theorem critical_line_of_complete_real_spectrum {I : Type*}
    (zero : I -> Complex) (energy : I -> Real)
    (isZero : Complex -> Prop)
    (hparam : forall i,
      zero i = (1 / 2 : Complex) + (energy i : Complex) * Complex.I)
    (hcomplete : forall z, isZero z -> exists i, z = zero i) :
    forall z, isZero z -> z.re = (1 / 2 : Real) := by
  intro z hz
  rcases hcomplete z hz with ⟨i, rfl⟩
  rw [hparam i]
  norm_num

/-- Exact transfer of spectral bottoms carries any upper bound on the target
bottom back to the microscopic family. -/
theorem no_uniform_gap_of_exact_transfer {I : Type*}
    (bottomT bottomW bound : I -> Real)
    (hexact : forall i, bottomT i = bottomW i)
    (hbound : forall i, bottomW i <= bound i) :
    forall i, bottomT i <= bound i := by
  intro i
  rw [hexact i]
  exact hbound i

/-- If a microscopic spectral bottom is bounded below by the same constant
`c`, exact equality with a target spectral bottom bounded above by `epsilon`
forces `c ≤ epsilon` at every index. This is the elementary implication used
in the no-gap argument; no operator realization is assumed here. -/
theorem coercive_lower_le_target_upper_of_exact_bottoms {I : Type*}
    (bottomT bottomW epsilon : I → ℝ) (c : ℝ)
    (hexact : ∀ i, bottomT i = bottomW i)
    (hcoercive : ∀ i, c ≤ bottomT i)
    (htarget : ∀ i, bottomW i ≤ epsilon i) :
    ∀ i, c ≤ epsilon i := by
  intro i
  calc
    c ≤ bottomT i := hcoercive i
    _ = bottomW i := hexact i
    _ ≤ epsilon i := htarget i

/-- An explicit threshold for the double-exponential upper bound. Positivity
of `c` and `alpha` is enough: if `max 0 (-log c / alpha) < L`, then
`exp (-alpha * L * exp L) < c`. -/
theorem exp_neg_alpha_mul_mul_exp_lt_of_threshold
    {c alpha L : ℝ} (hc : 0 < c) (halpha : 0 < alpha)
    (hL : max 0 (-Real.log c / alpha) < L) :
    Real.exp (-alpha * L * Real.exp L) < c := by
  have hLpos : 0 < L := lt_of_le_of_lt (le_max_left _ _) hL
  have hthreshold : -Real.log c / alpha < L :=
    lt_of_le_of_lt (le_max_right _ _) hL
  have hbase : -Real.log c < alpha * L := by
    simpa [mul_comm] using (div_lt_iff₀ halpha).mp hthreshold
  have hexp : 1 ≤ Real.exp L := Real.one_le_exp hLpos.le
  have halphaL : 0 ≤ alpha * L := mul_nonneg halpha.le hLpos.le
  have hscale : alpha * L ≤ alpha * L * Real.exp L := by
    simpa using mul_le_mul_of_nonneg_left hexp halphaL
  have hexponent : -alpha * L * Real.exp L < Real.log c := by
    have hproduct : -Real.log c < alpha * L * Real.exp L := hbase.trans_le hscale
    linarith
  calc
    Real.exp (-alpha * L * Real.exp L) < Real.exp (Real.log c) :=
      Real.exp_lt_exp.mpr hexponent
    _ = c := Real.exp_log hc

/-- Quantified eventual form of `exp (-alpha * L * exp L) < c`, with the
explicit threshold from `exp_neg_alpha_mul_mul_exp_lt_of_threshold`. -/
theorem exp_neg_alpha_mul_mul_exp_eventually_lt
    (c alpha : ℝ) (hc : 0 < c) (halpha : 0 < alpha) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ < L →
      Real.exp (-alpha * L * Real.exp L) < c := by
  refine ⟨max 0 (-Real.log c / alpha), ?_⟩
  intro L hL
  exact exp_neg_alpha_mul_mul_exp_lt_of_threshold hc halpha hL

/-- Combining exact transfer, a fixed coercive bound, and the target's
double-exponential upper bound gives an immediate contradiction beyond the
explicit threshold. -/
theorem no_exact_coercive_transfer_past_exp_threshold {I : Type*}
    (bottomT bottomW L : I → ℝ) (c alpha : ℝ)
    (hc : 0 < c) (halpha : 0 < alpha)
    (hexact : ∀ i, bottomT i = bottomW i)
    (hcoercive : ∀ i, c ≤ bottomT i)
    (htarget : ∀ i, bottomW i ≤ Real.exp (-alpha * L i * Real.exp (L i)))
    (i : I) (hL : max 0 (-Real.log c / alpha) < L i) : False := by
  have hnecessary : c ≤ Real.exp (-alpha * L i * Real.exp (L i)) :=
    coercive_lower_le_target_upper_of_exact_bottoms
      bottomT bottomW (fun j => Real.exp (-alpha * L j * Real.exp (L j)))
      c hexact hcoercive htarget i
  have hstrict : Real.exp (-alpha * L i * Real.exp (L i)) < c :=
    exp_neg_alpha_mul_mul_exp_lt_of_threshold hc halpha hL
  exact (not_lt_of_ge hnecessary) hstrict

/-- The condition `b > 4` has no uniform positive quantitative content when
`b` itself is allowed to vary: for every requested positive scale `delta`,
there is a `b > 4` for which the coefficient `2 * (b - 4)` is positive but
smaller than `delta`. -/
theorem higgs_coefficient_arbitrarily_small
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ b : ℝ, 4 < b ∧ 0 < 2 * (b - 4) ∧ 2 * (b - 4) < delta := by
  refine ⟨4 + delta / 4, ?_, ?_, ?_⟩ <;> linarith

/-- For each *fixed* `b > 4`, the coefficient `2 * (b - 4)` is positive and
therefore eventually exceeds the double-exponential target upper bound. -/
theorem fixed_higgs_coefficient_eventually_exceeds_exp
    {b alpha : ℝ} (hb : 4 < b) (halpha : 0 < alpha) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ < L →
      Real.exp (-alpha * L * Real.exp L) < 2 * (b - 4) := by
  apply exp_neg_alpha_mul_mul_exp_eventually_lt (2 * (b - 4)) alpha
  · linarith
  · exact halpha

/-- Consequently there is no single positive constant bounded above by
`2 * (b - 4)` for every real `b > 4`. -/
theorem no_uniform_positive_higgs_coefficient :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 4 < b → c ≤ 2 * (b - 4) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨b, hb, -, hsmall⟩ := higgs_coefficient_arbitrarily_small hc
  exact (not_lt_of_ge (hbound b hb)) hsmall

/-- Scalar constant used by the effective Feshbach lower bound in the paper.
This lemma verifies the two inequalities needed after the operator-valued
resolvent estimate; it does not formalize unbounded block operators. -/
theorem effectiveFeshbach_epsilon_bounds (c s t : Real)
    (hc : 0 < c) (hs : 0 < s) :
    let M := 1 + 2 * t ^ 2 / c
    let eps := min (c / 2) (s / (2 * M))
    And (0 < eps) (And (eps <= c / 2) (eps * M <= s / 2)) := by
  dsimp
  have hc2 : 0 < c / 2 := by linarith
  have hratio : 0 <= 2 * t ^ 2 / c := by positivity
  have hM : 0 < 1 + 2 * t ^ 2 / c := by linarith
  have hden : 0 < 2 * (1 + 2 * t ^ 2 / c) := by positivity
  have hsM : 0 < s / (2 * (1 + 2 * t ^ 2 / c)) := by positivity
  refine And.intro (lt_min hc2 hsM) (And.intro (min_le_left _ _) ?_)
  have hle :
      min (c / 2) (s / (2 * (1 + 2 * t ^ 2 / c))) <=
        s / (2 * (1 + 2 * t ^ 2 / c)) :=
    min_le_right _ _
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hM)
  calc
    min (c / 2) (s / (2 * (1 + 2 * t ^ 2 / c))) *
          (1 + 2 * t ^ 2 / c)
        <= (s / (2 * (1 + 2 * t ^ 2 / c))) *
          (1 + 2 * t ^ 2 / c) := hmul
    _ = s / 2 := by field_simp

end WindowWeil.Spectral
