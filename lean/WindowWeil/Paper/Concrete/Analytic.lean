import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Concrete links: the sampling lower bound

Manuscript item `prop:samplinglower` (Effective lower bound on small windows), the deductions of its
two items. The external inputs enter as hypotheses on actual norms in a normed group:

* Wirtinger's inequality on the cells, `‖φ - ψ‖ ≤ (δ/π) ‖φ'‖`, where `ψ` is the step function of the samples;
* Bernstein's inequality for functions of exponential type `L`, `‖φ'‖ ≤ L ‖φ‖`;
* Plancherel, `‖φ‖² = 2π ‖f‖²`;
* the sampling sum: `‖ψ‖² = Σ wⱼ |φ(xⱼ)|² ≤ w_max · q`, where `q = Σ |φ(γ)|²` is the window form under RH;
* for item 2, Slepian's concentration bound `‖φ‖_out ≥ √(1-Λ₀) ‖φ‖`.

Everything else, the passage from these inputs to the lower bound for the window form, is proved here.
This discharges the field `Deductions.prop_samplinglower` of `WindowWeil.Paper.Chain` up to the named
inputs, the gap check (numerical certificate `NUM_gap_check`) and the value of `Λ₀` (computed numerically).
-/

namespace WindowWeil.Paper.Concrete

open Real

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The step-function comparison: with Wirtinger and Bernstein, the step function `ψ` of the samples
has norm at least `(1 - δL/π)` times the norm of `φ`. -/
theorem step_norm_lower (φ ψ : E) (dφ δ L : ℝ) (hδ : 0 ≤ δ)
    (hW : ‖φ - ψ‖ ≤ δ / π * dφ) (hB : dφ ≤ L * ‖φ‖) :
    (1 - δ * L / π) * ‖φ‖ ≤ ‖ψ‖ := by
  have hπ : 0 < π := Real.pi_pos
  have htri : ‖φ‖ ≤ ‖ψ‖ + ‖φ - ψ‖ := norm_le_norm_add_norm_sub' φ ψ
  have hdiv : 0 ≤ δ / π := div_nonneg hδ hπ.le
  have h2 : ‖φ - ψ‖ ≤ δ / π * (L * ‖φ‖) := hW.trans (mul_le_mul_of_nonneg_left hB hdiv)
  have h3 : δ / π * (L * ‖φ‖) = δ * L / π * ‖φ‖ := by ring
  rw [h3] at h2
  nlinarith [norm_nonneg φ, norm_nonneg ψ]

/-- Item 1 of `prop:samplinglower`: from the step-function comparison, the sampling sum and Plancherel,
the window form satisfies `q ≥ (2π/δ)(1 - δL/π)² ‖f‖²` when `δL < π`. -/
theorem sampling_lower_bound (nφ nψ nf q δ L : ℝ) (hδ : 0 < δ) (hδL : δ * L < π)
    (hnφ : 0 ≤ nφ) (hstep : (1 - δ * L / π) * nφ ≤ nψ)
    (hsum : nψ ^ 2 ≤ δ * q) (hPlancherel : nφ ^ 2 = 2 * π * nf ^ 2) :
    2 * π / δ * (1 - δ * L / π) ^ 2 * nf ^ 2 ≤ q := by
  have hπ : 0 < π := Real.pi_pos
  have hc : 0 ≤ 1 - δ * L / π := by
    have : δ * L / π < 1 := (div_lt_one hπ).mpr hδL
    linarith
  have h1 : ((1 - δ * L / π) * nφ) ^ 2 ≤ nψ ^ 2 := by
    have h0 : 0 ≤ (1 - δ * L / π) * nφ := mul_nonneg hc hnφ
    exact pow_le_pow_left₀ h0 hstep 2
  have h2 : (1 - δ * L / π) ^ 2 * (2 * π * nf ^ 2) ≤ δ * q := by
    have : ((1 - δ * L / π) * nφ) ^ 2 = (1 - δ * L / π) ^ 2 * nφ ^ 2 := by ring
    rw [this, hPlancherel] at h1
    exact h1.trans hsum
  have key : 2 * π / δ * (1 - δ * L / π) ^ 2 * nf ^ 2 =
      ((1 - δ * L / π) ^ 2 * (2 * π * nf ^ 2)) / δ := by
    field_simp
  rw [key, div_le_iff₀ hδ]
  linarith

/-- Item 2 of `prop:samplinglower`, the step with the central gap treated as a hole: with Slepian's
bound `‖φ‖_out ≥ √(1-Λ₀) ‖φ‖` and the cell comparison outside the hole, the step function has norm at
least `(√(1-Λ₀) - δ'L/π) ‖φ‖`. -/
theorem hole_step_norm_lower (φout ψ : E) (nφ dφ δ L Λ₀ : ℝ) (hδ : 0 ≤ δ)
    (hW : ‖φout - ψ‖ ≤ δ / π * dφ) (hB : dφ ≤ L * nφ)
    (hSlepian : Real.sqrt (1 - Λ₀) * nφ ≤ ‖φout‖) :
    (Real.sqrt (1 - Λ₀) - δ * L / π) * nφ ≤ ‖ψ‖ := by
  have hπ : 0 < π := Real.pi_pos
  have htri : ‖φout‖ ≤ ‖ψ‖ + ‖φout - ψ‖ := norm_le_norm_add_norm_sub' φout ψ
  have hdiv : 0 ≤ δ / π := div_nonneg hδ hπ.le
  have h2 : ‖φout - ψ‖ ≤ δ / π * (L * nφ) := hW.trans (mul_le_mul_of_nonneg_left hB hdiv)
  have h3 : δ / π * (L * nφ) = δ * L / π * nφ := by ring
  rw [h3] at h2
  have : (Real.sqrt (1 - Λ₀) - δ * L / π) * nφ = Real.sqrt (1 - Λ₀) * nφ - δ * L / π * nφ := by ring
  rw [this]
  linarith

/-!
## `prop:scalefree`: scale-free relations select the Hagedorn point

Input (Appendix B, Input B.4, and the divisor-sum asymptotic): the main term of the number of relations of
index at most `X` is `c · X^k` (`k = 1`, `c = π/4` for the similarity relations; `k = 2`, `c = π²/12` for the
all-index relations). The manuscript substitutes `X = e^{Δρ}`, differentiates in `Δρ` and weights by
`N^{-β} = e^{-βΔρ}`. Those steps are proved here.
-/

/-- The main term of the count, as a function of the clock shift `Δρ`. -/
noncomputable def countMain (c k : ℝ) (ρ : ℝ) : ℝ := c * Real.exp (k * ρ)

/-- Differentiating the main term in `Δρ` gives the density `c k e^{kΔρ}`. -/
theorem countMain_hasDerivAt (c k ρ : ℝ) :
    HasDerivAt (countMain c k) (c * k * Real.exp (k * ρ)) ρ := by
  have h : HasDerivAt (fun y => k * y) k ρ := by
    simpa using (hasDerivAt_id ρ).const_mul k
  have h2 : HasDerivAt (fun y => c * Real.exp (k * y)) (c * (Real.exp (k * ρ) * k)) ρ :=
    (h.exp).const_mul c
  unfold countMain
  convert h2 using 1
  ring

/-- The weighted density: the density times the weight `e^{-βΔρ}` is `c k e^{(k-β)Δρ}`. -/
theorem weighted_density (c k β ρ : ℝ) :
    c * k * Real.exp (k * ρ) * Real.exp (-β * ρ) = c * k * Real.exp ((k - β) * ρ) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Translation invariance of the weighted density in `Δρ` holds exactly at `β = k`
(for a nonzero density). With `k = 1` this is the Hagedorn point `β = 1`, with `k = 2` the pole of
`ζ(β-1)`. -/
theorem weighted_density_shift_invariant_iff (c k β : ℝ) (hck : c * k ≠ 0) :
    (∀ r t : ℝ, c * k * Real.exp ((k - β) * (r + t)) = c * k * Real.exp ((k - β) * r)) ↔ β = k := by
  constructor
  · intro h
    have h01 := h 0 1
    have h01' : Real.exp ((k - β) * (0 + 1)) = Real.exp ((k - β) * 0) := mul_left_cancel₀ hck h01
    have := Real.exp_injective h01'
    have : k - β = 0 := by linarith
    linarith
  · intro hβ r t
    subst hβ
    simp

/-- `prop:scalefree`, similarity relations: the density is `(π/4) e^{(1-β)Δρ}` and it is translation
invariant exactly when `β = 1`. -/
theorem scalefree_similarity (β : ℝ) :
    (∀ ρ, π / 4 * 1 * Real.exp (1 * ρ) * Real.exp (-β * ρ) = π / 4 * 1 * Real.exp ((1 - β) * ρ)) ∧
    ((∀ r t : ℝ, π / 4 * 1 * Real.exp ((1 - β) * (r + t)) = π / 4 * 1 * Real.exp ((1 - β) * r)) ↔ β = 1) := by
  refine ⟨fun ρ => weighted_density (π / 4) 1 β ρ, ?_⟩
  exact weighted_density_shift_invariant_iff (π / 4) 1 β (by positivity)

/-- `prop:scalefree`, all-index relations: the main term `(π²/12)X²` gives the density
`(π²/6) e^{(2-β)Δρ}`, translation invariant exactly when `β = 2`. -/
theorem scalefree_all_index (β : ℝ) :
    (∀ ρ, π ^ 2 / 12 * 2 * Real.exp (2 * ρ) * Real.exp (-β * ρ) = π ^ 2 / 12 * 2 * Real.exp ((2 - β) * ρ)) ∧
    ((∀ r t : ℝ, π ^ 2 / 12 * 2 * Real.exp ((2 - β) * (r + t)) = π ^ 2 / 12 * 2 * Real.exp ((2 - β) * r)) ↔ β = 2) := by
  refine ⟨fun ρ => weighted_density (π ^ 2 / 12) 2 β ρ, ?_⟩
  exact weighted_density_shift_invariant_iff (π ^ 2 / 12) 2 β (by positivity)

/-!
## `thm:effectiveFeshbach`: effective Feshbach lower bound

The block operator `𝒜 = [[A, B], [B*, C]]` on `PH ⊕ QH` has quadratic form
`q(x, y) = ⟨Ax, x⟩ + 2 Re⟨By, x⟩ + ⟨Cy, y⟩`. The manuscript's hypotheses are `C ⪰ c`, `‖T‖ ≤ t` for
`T = B C^{-1/2}`, and `S = A - B C⁻¹ B* ⪰ s`. The functional calculus of `C` (external input) supplies
`R = C^{1/2}` with `⟨Cy, y⟩ = ‖Ry‖²` and `T* = C^{-1/2} B*` with `Re⟨By, x⟩ = ⟨Ry, T*x⟩`; then
`⟨Sx, x⟩ = ⟨Ax, x⟩ - ‖T*x‖²`. The statement is over real inner product spaces, which covers complex Hilbert
spaces through the real part of the inner product.
-/

variable {P Q : Type*} [NormedAddCommGroup P] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- `thm:effectiveFeshbach`: `q(x, y) ≥ ε (‖x‖² + ‖y‖²)` with `ε = min (c/2) (s / (2 (1 + 2t²/c)))`. -/
theorem effective_feshbach (qA : P → ℝ) (qB : P → Q → ℝ) (qC : Q → ℝ) (R : Q → Q) (Tstar : P → Q)
    (c s t : ℝ) (hc : 0 < c) (hs : 0 < s)
    (hCR : ∀ y, qC y = ‖R y‖ ^ 2) (hCc : ∀ y, c * ‖y‖ ^ 2 ≤ ‖R y‖ ^ 2)
    (hBT : ∀ x y, qB x y = inner ℝ (R y) (Tstar x)) (hT : ∀ x, ‖Tstar x‖ ≤ t * ‖x‖)
    (hS : ∀ x, s * ‖x‖ ^ 2 ≤ qA x - ‖Tstar x‖ ^ 2) (x : P) (y : Q) :
    min (c / 2) (s / (2 * (1 + 2 * t ^ 2 / c))) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ qA x + 2 * qB x y + qC y := by
  set ε := min (c / 2) (s / (2 * (1 + 2 * t ^ 2 / c))) with hεdef
  set u := R y
  set v := Tstar x
  set a := ‖x‖
  set W := ‖u + v‖
  have hk : 0 < 1 + 2 * t ^ 2 / c := by positivity
  have hε0 : 0 ≤ ε := le_min (by positivity) (by positivity)
  have hε1 : ε ≤ c / 2 := min_le_left _ _
  have hε2 : ε ≤ s / (2 * (1 + 2 * t ^ 2 / c)) := min_le_right _ _
  -- the form is ⟨Sx,x⟩ + ‖u + v‖²
  have hq : qA x + 2 * qB x y + qC y = (qA x - ‖v‖ ^ 2) + W ^ 2 := by
    rw [hCR y, hBT x y]
    have := norm_add_sq_real u v
    simp only [W, u, v] at this ⊢
    rw [this]; ring
  -- ‖u‖ ≤ W + t a and ‖u‖² ≤ 2W² + 2t²a²
  have hu : ‖u‖ ≤ W + t * a := by
    have h1 : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
      have := norm_sub_le (u + v) v
      simpa using this
    have h2 : ‖v‖ ≤ t * a := hT x
    linarith
  have hW0 : 0 ≤ W := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hu2 : ‖u‖ ^ 2 ≤ 2 * W ^ 2 + 2 * (t ^ 2 * a ^ 2) := by
    have h0 : 0 ≤ ‖u‖ := norm_nonneg _
    have : ‖u‖ ^ 2 ≤ (W + t * a) ^ 2 := pow_le_pow_left₀ h0 hu 2
    nlinarith [sq_nonneg (W - t * a)]
  -- ‖y‖² ≤ ‖u‖² / c
  have hy : ‖y‖ ^ 2 ≤ ‖u‖ ^ 2 / c := by
    rw [le_div_iff₀ hc]; linarith [hCc y]
  -- ε (1 + 2t²/c) ≤ s/2
  have hεk : ε * (1 + 2 * t ^ 2 / c) ≤ s / 2 := by
    have := mul_le_mul_of_nonneg_right hε2 hk.le
    have e : s / (2 * (1 + 2 * t ^ 2 / c)) * (1 + 2 * t ^ 2 / c) = s / 2 := by
      field_simp
    linarith
  -- assemble
  have hεy : ε * ‖y‖ ^ 2 ≤ ε * ((2 * W ^ 2 + 2 * (t ^ 2 * a ^ 2)) / c) := by
    apply mul_le_mul_of_nonneg_left _ hε0
    exact hy.trans (div_le_div_of_nonneg_right hu2 hc.le)
  have hsplit : ε * ((2 * W ^ 2 + 2 * (t ^ 2 * a ^ 2)) / c) =
      (2 * ε / c) * W ^ 2 + ε * (2 * t ^ 2 / c) * a ^ 2 := by
    field_simp
  have hWpart : (2 * ε / c) * W ^ 2 ≤ W ^ 2 := by
    have : 2 * ε / c ≤ 1 := by rw [div_le_one hc]; linarith
    exact mul_le_of_le_one_left (sq_nonneg W) this
  have hapart : ε * a ^ 2 + ε * (2 * t ^ 2 / c) * a ^ 2 ≤ s / 2 * a ^ 2 := by
    have : ε * a ^ 2 + ε * (2 * t ^ 2 / c) * a ^ 2 = ε * (1 + 2 * t ^ 2 / c) * a ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hεk (sq_nonneg a)
  have hSx : s * a ^ 2 ≤ qA x - ‖v‖ ^ 2 := hS x
  rw [hq]
  nlinarith [sq_nonneg a, hεy, hsplit, hWpart, hapart, hSx]

/-!
## `prop:width`: width of the concentration

`c_L(r) = inf_g W[g] / |ĝ(r)|²` over window test functions with `ĝ(r) ≠ 0`. The first bound takes
`g = e_L`. The second uses the external input that, under RH, `W[g] = Σ_ρ m_ρ |ĝ(γ_ρ)|²`, a sum of
nonnegative terms that contains the two terms of `±γ`; for a real test function `|ĝ(-γ)| = |ĝ(γ)|`.
The third statement of the proposition is an order-of-magnitude reading (`≲`) and is not formalized.
-/

section Width
variable {G Z : Type*}

/-- `c_L(r)`, the Christoffel-type function of the window form. -/
noncomputable def christoffel (W : G → ℝ) (ev : G → ℂ) : ℝ :=
  ⨅ g : {g : G // ev g ≠ 0}, W g / ‖ev g‖ ^ 2

/-- First bound of `prop:width`: `c_L(r) ≤ W[e] / |ê(r)|²`, for a nonnegative form. -/
theorem christoffel_le (W : G → ℝ) (ev : G → ℂ) (hW : ∀ g, 0 ≤ W g) (e : G) (he : ev e ≠ 0) :
    christoffel W ev ≤ W e / ‖ev e‖ ^ 2 := by
  unfold christoffel
  have hbdd : BddBelow (Set.range fun g : {g : G // ev g ≠ 0} => W g / ‖ev g‖ ^ 2) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact div_nonneg (hW g) (sq_nonneg _)⟩
  exact ciInf_le hbdd ⟨e, he⟩

/-- Second bound of `prop:width`: under the zero-sum representation of the form, the two terms of
`±γ` give `2 m_γ |ê(γ)|² ≤ W[e]`, hence `|ê(γ)|² ≤ λ / (2 m_γ)` when `W[e] = λ`. -/
theorem eigvec_zero_value_le (W : G → ℝ) (m : Z → ℝ) (val : Z → G → ℂ)
    (hm : ∀ z, 0 ≤ m z) (hsum : ∀ g, Summable fun z => m z * ‖val z g‖ ^ 2)
    (hRH : ∀ g, W g = ∑' z, m z * ‖val z g‖ ^ 2)
    (e : G) (lam : ℝ) (hlam : W e = lam) (zp zm : Z) (hne : zp ≠ zm)
    (hmult : m zm = m zp) (hsym : ‖val zm e‖ = ‖val zp e‖) (hpos : 0 < m zp) :
    ‖val zp e‖ ^ 2 ≤ lam / (2 * m zp) := by
  classical
  have hnn : ∀ z, 0 ≤ m z * ‖val z e‖ ^ 2 := fun z => mul_nonneg (hm z) (sq_nonneg _)
  have hpair : ∑ z ∈ ({zp, zm} : Finset Z), m z * ‖val z e‖ ^ 2 ≤ ∑' z, m z * ‖val z e‖ ^ 2 :=
    (hsum e).sum_le_tsum _ (fun z _ => hnn z)
  rw [Finset.sum_pair hne, hmult, hsym, ← hRH e, hlam] at hpair
  rw [le_div_iff₀ (by positivity)]
  linarith

end Width

end WindowWeil.Paper.Concrete
