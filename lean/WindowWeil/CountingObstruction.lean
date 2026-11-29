import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Polynomial spectral growth versus the Riemann--von Mangoldt scale

This file proves the elementary asymptotic incompatibility used by the
manuscript's counting obstruction.  It does not prove the operator-specific
Weyl lower bounds; those remain explicit hypotheses at the application site.
-/

namespace WindowWeil.CountingObstruction

/-- A counting function with a fifth-power lower bound cannot also have a
bounded normalization at the Riemann--von Mangoldt scale `E log E`.

The exponent five is a sufficient weakened scale for the paper's claimed
exponents once the node count is positive and `E >= 1`; reducing those stated
exponents to this hypothesis is not part of this declaration. The theorem is
conditional on the fifth-power lower bound and does not identify a concrete
Hamiltonian or prove its Weyl estimate. -/
theorem fifthPower_lower_bound_incompatible_with_riemann_scale
    (N : ℝ → ℝ) (c B E₀ E₁ : ℝ)
    (hc : 0 < c) (hB : 0 ≤ B)
    (hcount : ∀ E, E₀ ≤ E → c * E ^ 5 ≤ N E)
    (hscaled : ∀ E, E₁ ≤ E → 1 < E →
      N E / (E * Real.log E) ≤ B) :
    False := by
  let E : ℝ := max 0 (max E₀ E₁) + B / c + 3
  have hM0 : 0 ≤ max 0 (max E₀ E₁) := le_max_left _ _
  have hME₀ : E₀ ≤ max 0 (max E₀ E₁) := by
    exact le_trans (le_max_left E₀ E₁) (le_max_right 0 (max E₀ E₁))
  have hME₁ : E₁ ≤ max 0 (max E₀ E₁) := by
    exact le_trans (le_max_right E₀ E₁) (le_max_right 0 (max E₀ E₁))
  have hBdiv : 0 ≤ B / c := div_nonneg hB hc.le
  have hE₀ : E₀ ≤ E := by
    dsimp [E]
    linarith
  have hE₁ : E₁ ≤ E := by
    dsimp [E]
    linarith
  have hEgt : B / c + 2 < E := by
    dsimp [E]
    linarith
  have hEtwo : 2 < E := lt_of_le_of_lt (by linarith) hEgt
  have hEpos : 0 < E := by linarith
  have hlogpos : 0 < Real.log E := Real.log_pos (by linarith)
  have hden : 0 < E * Real.log E := mul_pos hEpos hlogpos
  have hlogle : Real.log E ≤ E := Real.log_le_self (le_of_lt hEpos)
  have hquotient := hscaled E hE₁ (by linarith)
  have hscaled' : N E ≤ B * (E * Real.log E) :=
    (div_le_iff₀ hden).mp hquotient
  have hElog : E * Real.log E ≤ E ^ 2 := by
    calc
      E * Real.log E ≤ E * E := mul_le_mul_of_nonneg_left hlogle hEpos.le
      _ = E ^ 2 := by ring
  have hupper : N E ≤ B * E ^ 2 := by
    exact le_trans hscaled' (mul_le_mul_of_nonneg_left hElog hB)
  have hlower : c * E ^ 5 ≤ N E := hcount E hE₀
  have hBlt : B < c * E := by
    have hdiv : B / c < E := lt_of_lt_of_le (by linarith) (le_of_lt hEgt)
    have hmul := (div_lt_iff₀ hc).mp hdiv
    nlinarith [hmul]
  have hE2 : 1 ≤ E ^ 2 := by
    have hprod : 0 ≤ (E - 1) * (E + 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have hpow : E ^ 3 ≤ E ^ 5 := by
    calc
      E ^ 3 = E ^ 3 * 1 := by ring
      _ ≤ E ^ 3 * E ^ 2 :=
        mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = E ^ 5 := by ring
  have hpow' : c * E ^ 3 ≤ c * E ^ 5 :=
    mul_le_mul_of_nonneg_left hpow hc.le
  have hBpow : B * E ^ 2 < c * E ^ 3 := by
    calc
      B * E ^ 2 < (c * E) * E ^ 2 :=
        mul_lt_mul_of_pos_right hBlt (by positivity)
      _ = c * E ^ 3 := by ring
  linarith

/-- Convergence to a finite real limit forces eventual boundedness above. -/
theorem tendsto_eventually_le_abs_limit_add_one
    {f : ℝ → ℝ} {a : ℝ}
    (hlim : Filter.Tendsto f Filter.atTop (nhds a)) :
    ∀ᶠ x : ℝ in Filter.atTop, f x ≤ |a| + 1 := by
  have hball : ∀ᶠ x : ℝ in Filter.atTop, f x ∈ Metric.ball a 1 :=
    hlim (Metric.ball_mem_nhds a (by norm_num))
  filter_upwards [hball] with x hx
  have hdist : dist (f x) a < 1 := Metric.mem_ball.mp hx
  have hdiff : |f x - a| < 1 := by
    simpa [Real.dist_eq] using hdist
  have hlt : f x < |a| + 1 := by
    calc
      f x ≤ |f x| := le_abs_self _
      _ = |(f x - a) + a| := by congr 1; ring
      _ ≤ |f x - a| + |a| := abs_add_le _ _
      _ < 1 + |a| := by linarith
      _ = |a| + 1 := by ring
  exact hlt.le

/-- The fifth-power counting obstruction follows from a finite limit of the
normalized counting function. In particular, an Riemann--von Mangoldt limit
is incompatible with such a spectral lower bound. -/
theorem fifthPower_lower_bound_incompatible_with_finite_normalized_limit
    (N : ℝ → ℝ) (c E₀ a : ℝ)
    (hc : 0 < c)
    (hcount : ∀ E, E₀ ≤ E → c * E ^ 5 ≤ N E)
    (hlimit : Filter.Tendsto
      (fun E : ℝ => N E / (E * Real.log E)) Filter.atTop (nhds a)) :
    False := by
  have hbound : ∀ᶠ E : ℝ in Filter.atTop,
      N E / (E * Real.log E) ≤ |a| + 1 :=
    tendsto_eventually_le_abs_limit_add_one hlimit
  obtain ⟨E₁, hE₁⟩ := Filter.eventually_atTop.mp hbound
  exact fifthPower_lower_bound_incompatible_with_riemann_scale
    N c (|a| + 1) E₀ E₁ hc (by positivity) hcount
    (by
      intro E hthreshold hgreater
      exact hE₁ E hthreshold)

/-- For bases at least one, increasing the real exponent can only increase
the real power. This bridges a general Weyl exponent to the fifth-power
threshold used in the rate obstruction. -/
theorem fifth_le_rpow_of_ge_five {E α : ℝ}
    (hE : 1 ≤ E) (hα : 5 ≤ α) :
    E ^ 5 ≤ Real.rpow E α := by
  rw [← Real.rpow_natCast E 5]
  exact Real.rpow_le_rpow_of_exponent_le hE hα

/-- The oscillator exponent in the manuscript is above the fifth-power
threshold for every positive number of nodes. -/
theorem oscillatorExponent_ge_five (n : ℕ) (hn : 0 < n) :
    5 ≤ 11 * (n : ℝ) / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))
  nlinarith

/-- The rotor exponent in the manuscript is above the fifth-power
threshold for every positive number of nodes. -/
theorem rotorExponent_ge_five (n : ℕ) (hn : 0 < n) :
    5 ≤ 6 * (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))
  nlinarith

/-- A Weyl lower bound with any real exponent at least five is incompatible
with a finite limit at the normalized `E log E` scale. The threshold is raised
to `max E₀ 1` so real-power monotonicity is applied only for bases at least
one. -/
theorem rpow_lower_bound_incompatible_with_finite_normalized_limit
    (N : ℝ → ℝ) (c E₀ α a : ℝ)
    (hc : 0 < c) (hα : 5 ≤ α)
    (hcount : ∀ E, E₀ ≤ E → 1 ≤ E →
      c * Real.rpow E α ≤ N E)
    (hlimit : Filter.Tendsto
      (fun E : ℝ => N E / (E * Real.log E)) Filter.atTop (nhds a)) :
    False := by
  apply fifthPower_lower_bound_incompatible_with_finite_normalized_limit
    N c (max E₀ 1) a hc
  · intro E hthreshold
    have hE₀ : E₀ ≤ E := le_trans (le_max_left E₀ 1) hthreshold
    have hE : 1 ≤ E := le_trans (le_max_right E₀ 1) hthreshold
    have hpow := fifth_le_rpow_of_ge_five hE hα
    exact le_trans (mul_le_mul_of_nonneg_left hpow hc.le) (hcount E hE₀ hE)
  · exact hlimit

/-- Specialized form of the counting obstruction for the oscillator exponent
claimed for `H_wg` in the manuscript. The Weyl lower bound and normalized
zero-count limit remain explicit hypotheses. -/
theorem oscillator_counting_growth_conflicts_with_finite_normalized_limit
    (N : ℝ → ℝ) (c E₀ a : ℝ) (n : ℕ) (hn : 0 < n)
    (hc : 0 < c)
    (hcount : ∀ E, E₀ ≤ E → 1 ≤ E →
      c * Real.rpow E (11 * (n : ℝ) / 2) ≤ N E)
    (hlimit : Filter.Tendsto
      (fun E : ℝ => N E / (E * Real.log E)) Filter.atTop (nhds a)) :
    False :=
  rpow_lower_bound_incompatible_with_finite_normalized_limit
    N c E₀ (11 * (n : ℝ) / 2) a hc
    (oscillatorExponent_ge_five n hn) hcount hlimit

/-- Specialized form of the counting obstruction for the rotor exponent
claimed for `H_wr` in the manuscript. The Weyl lower bound and normalized
zero-count limit remain explicit hypotheses. -/
theorem rotor_counting_growth_conflicts_with_finite_normalized_limit
    (N : ℝ → ℝ) (c E₀ a : ℝ) (n : ℕ) (hn : 0 < n)
    (hc : 0 < c)
    (hcount : ∀ E, E₀ ≤ E → 1 ≤ E →
      c * Real.rpow E (6 * (n : ℝ)) ≤ N E)
    (hlimit : Filter.Tendsto
      (fun E : ℝ => N E / (E * Real.log E)) Filter.atTop (nhds a)) :
    False :=
  rpow_lower_bound_incompatible_with_finite_normalized_limit
    N c E₀ (6 * (n : ℝ)) a hc
    (rotorExponent_ge_five n hn) hcount hlimit

/-- A positive affine change of energy preserves a fifth-power lower bound,
up to changing its positive constant and the cutoff. -/
theorem affine_rescaling_preserves_fifth_power_lower_bound
    (N : ℝ → ℝ) (c E₀ α a b : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hα : 5 ≤ α)
    (hcount : ∀ x, E₀ ≤ x → 1 ≤ x →
      c * Real.rpow x α ≤ N x)
    (E : ℝ) (hE : 1 ≤ E) (hb : 2 * |b| ≤ E)
    (hcut : 2 * a * max E₀ 1 ≤ E) :
    c / (2 * a) ^ 5 * E ^ 5 ≤ N ((E - b) / a) := by
  let x : ℝ := (E - b) / a
  have hhalf : |b| ≤ E / 2 := by linarith
  have hshift : E / 2 ≤ E - b := by
    have hbUpper : b ≤ |b| := le_abs_self b
    linarith
  have hratio : E / (2 * a) ≤ x := by
    dsimp [x]
    calc
      E / (2 * a) = (E / 2) / a := by
        field_simp [ne_of_gt ha]
      _ ≤ (E - b) / a :=
        (div_le_div_iff₀ ha ha).2 (mul_le_mul_of_nonneg_right hshift ha.le)
  have hmax : max E₀ 1 ≤ x := by
    have hden : 0 < 2 * a := by positivity
    have hcut' : max E₀ 1 * (2 * a) ≤ E := by nlinarith [hcut]
    have hratio' : max E₀ 1 ≤ E / (2 * a) := (le_div_iff₀ hden).2 hcut'
    exact le_trans hratio' hratio
  have hx₀ : E₀ ≤ x := le_trans (le_max_left E₀ 1) hmax
  have hx1 : 1 ≤ x := le_trans (le_max_right E₀ 1) hmax
  have hxpow := fifth_le_rpow_of_ge_five hx1 hα
  have hcountx : c * x ^ 5 ≤ N x :=
    le_trans (mul_le_mul_of_nonneg_left hxpow hc.le) (hcount x hx₀ hx1)
  have hpow : (E / (2 * a)) ^ 5 ≤ x ^ 5 :=
    pow_le_pow_left₀ (by positivity) hratio 5
  have hconst : c / (2 * a) ^ 5 * E ^ 5 = c * (E / (2 * a)) ^ 5 := by
    field_simp [ne_of_gt (by positivity : 0 < 2 * a)]
  calc
    c / (2 * a) ^ 5 * E ^ 5 = c * (E / (2 * a)) ^ 5 := hconst
    _ ≤ c * x ^ 5 := mul_le_mul_of_nonneg_left hpow hc.le
    _ ≤ N x := hcountx

/-- Consequently, no positive affine rescaling of a counting function with
power growth at least five can have a finite limit at the `E log E` scale. -/
theorem affine_rescaling_count_conflicts_with_finite_normalized_limit
    (N : ℝ → ℝ) (c E₀ α a b limit : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hα : 5 ≤ α)
    (hcount : ∀ x, E₀ ≤ x → 1 ≤ x →
      c * Real.rpow x α ≤ N x)
    (hlimit : Filter.Tendsto
      (fun E : ℝ => N ((E - b) / a) / (E * Real.log E))
      Filter.atTop (nhds limit)) :
    False := by
  let c' : ℝ := c / (2 * a) ^ 5
  let E' : ℝ := max 1 (max (2 * |b|) (2 * a * max E₀ 1))
  have hc' : 0 < c' := by
    dsimp [c']
    exact div_pos hc (pow_pos (by positivity) _)
  have hcount' : ∀ E, E' ≤ E → c' * E ^ 5 ≤ N ((E - b) / a) := by
    intro E hE'
    have hM : max (2 * |b|) (2 * a * max E₀ 1) ≤ E :=
      le_trans (le_max_right 1 _) hE'
    have hE : 1 ≤ E := le_trans (le_max_left 1 _) hE'
    have hb : 2 * |b| ≤ E := le_trans (le_max_left _ _) hM
    have hcut : 2 * a * max E₀ 1 ≤ E := le_trans (le_max_right _ _) hM
    simpa [c'] using
      affine_rescaling_preserves_fifth_power_lower_bound
        N c E₀ α a b hc ha hα hcount E hE hb hcut
  exact fifthPower_lower_bound_incompatible_with_finite_normalized_limit
    (fun E => N ((E - b) / a)) c' E' limit hc' hcount' hlimit

end WindowWeil.CountingObstruction
