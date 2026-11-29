import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Concrete links: the jump covariance (`prop:jumpOS`) and the duality line (`prop:relativeunique`)

`prop:jumpOS`. For the positive ordinates `γ_z` of the critical-line zeros with multiplicities `m_z`, the
covariance is `C(τ) = Σ_z m_z e^{-γ_z τ}`. External input: the zero-counting bound `N(T) = O(T log T)`,
which gives `Σ_z m_z e^{-γ_z a} < ∞` for every `a > 0`. Proved here: the Gram identity
`Σ_{i,j} c̄_i c_j C(t_i + t_j) = Σ_z m_z |Σ_j c_j e^{-γ_z t_j}|²`, hence reflection positivity. The density
of the exponential vectors, the spectral form of the generator and the uniqueness of the minimal
reconstruction are not formalized here.

`prop:relativeunique`. The clock statement `ℓ = log` is `WindowWeil.JumpHamiltonian.continuous_clock_eq_log`;
proved here: the lengths `L_p = log p` and the fixed line `Re β = 1/2` of the torus duality `β ↦ 1 - β̄`.
-/

namespace WindowWeil.Paper.Concrete

open Complex

section Jump
variable {Z : Type*}

/-- The jump covariance `C(τ) = Σ_z m_z e^{-γ_z τ}`, as a complex number. -/
noncomputable def jumpCov (m g : Z → ℝ) (τ : ℝ) : ℂ :=
  ∑' z, ((m z * Real.exp (-(g z * τ)) : ℝ) : ℂ)

/-- The Gram identity of `prop:jumpOS`. -/
theorem jump_gram (m g : Z → ℝ) {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) (c : Fin n → ℂ)
    (hsum : ∀ a : ℝ, 0 < a → Summable fun z => m z * Real.exp (-(g z * a))) :
    ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * jumpCov m g (t i + t j) =
      ∑' z, ((m z : ℝ) : ℂ) * (‖∑ j, c j * ((Real.exp (-(g z * t j)) : ℝ) : ℂ)‖ ^ 2 : ℝ) := by
  -- summability of each complex term
  have hs : ∀ i j, Summable fun z => ((m z * Real.exp (-(g z * (t i + t j))) : ℝ) : ℂ) := by
    intro i j
    exact Complex.summable_ofReal.mpr (hsum _ (add_pos (ht i) (ht j)))
  -- expand the squared norm
  have hnorm : ∀ z, (((‖∑ j, c j * ((Real.exp (-(g z * t j)) : ℝ) : ℂ)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j *
        ((Real.exp (-(g z * t i)) * Real.exp (-(g z * t j)) : ℝ) : ℂ) := by
    intro z
    set w := ∑ j, c j * ((Real.exp (-(g z * t j)) : ℝ) : ℂ)
    have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
      rw [Complex.mul_conj']; push_cast; ring
    rw [h1]
    simp only [w, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    push_cast; ring
  -- rewrite the left side as a tsum
  have hL : ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * jumpCov m g (t i + t j) =
      ∑' z, ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * ((m z * Real.exp (-(g z * (t i + t j))) : ℝ) : ℂ) := by
    unfold jumpCov
    rw [Summable.tsum_finsetSum (fun i _ => ?_)]
    · apply Finset.sum_congr rfl; intro i _
      rw [Summable.tsum_finsetSum (fun j _ => (hs i j).mul_left _)]
      apply Finset.sum_congr rfl; intro j _
      rw [tsum_mul_left]
    · exact summable_sum (fun j _ => (hs i j).mul_left _)
  rw [hL]
  apply tsum_congr; intro z
  rw [hnorm z, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have e : Real.exp (-(g z * (t i + t j))) = Real.exp (-(g z * t i)) * Real.exp (-(g z * t j)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]; push_cast; ring

/-- Reflection positivity of `prop:jumpOS`: the Gram form is a nonnegative real number. -/
theorem jump_reflection_positive (m g : Z → ℝ) (hm : ∀ z, 0 ≤ m z) {n : ℕ} (t : Fin n → ℝ)
    (ht : ∀ i, 0 < t i) (c : Fin n → ℂ)
    (hsum : ∀ a : ℝ, 0 < a → Summable fun z => m z * Real.exp (-(g z * a))) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, (starRingEnd ℂ) (c i) * c j * jumpCov m g (t i + t j) = r := by
  refine ⟨∑' z, m z * ‖∑ j, c j * ((Real.exp (-(g z * t j)) : ℝ) : ℂ)‖ ^ 2,
    tsum_nonneg (fun z => mul_nonneg (hm z) (sq_nonneg _)), ?_⟩
  rw [jump_gram m g t ht c hsum, Complex.ofReal_tsum]
  apply tsum_congr; intro z; push_cast; ring

end Jump

/-- `prop:relativeunique`: with the clock `ℓ = log`, a primitive relation of index `p` has length `log p`. -/
theorem relation_length (ℓ : ℝ → ℝ) (hℓ : ∀ x, 0 < x → ℓ x = Real.log x) (p : ℕ) (hp : 0 < p) :
    ℓ p = Real.log p := hℓ p (by exact_mod_cast hp)

/-- `prop:relativeunique`: the fixed points of the torus duality `β ↦ 1 - β̄` are the line `Re β = 1/2`. -/
theorem duality_fixed_line (β : ℂ) : 1 - (starRingEnd ℂ) β = β ↔ β.re = 1 / 2 := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h]
    norm_num

end WindowWeil.Paper.Concrete
