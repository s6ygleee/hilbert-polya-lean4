import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Successive coefficient extraction for a discrete Laplace series

This file proves the coefficient-extraction step with Mathlib's Tannery theorem. The
application-specific proof that the rescaled tails satisfy Tannery's hypotheses is kept
explicit and separate.
-/

namespace WindowWeil.Paper.Concrete

open Filter

/-- The discrete Laplace series, represented by a tsum. Application theorems must provide
convergence hypotheses. -/
noncomputable def discreteLaplaceSeries (gamma : Nat -> Real) (coeff : Nat -> Complex)
    (t : Real) : Complex :=
  tsum fun n => coeff n * (Real.exp (-(gamma n * t)) : Complex)

/-- Conditional coefficient extraction: if the Laplace series vanishes for every positive
time and its k-rescaled values converge to coefficient k, then that coefficient is zero.
This lemma does not establish convergence of the series or prove the rescaled-limit hypothesis. -/
theorem laplaceCoefficient_zero_of_scaledLimit
    (gamma : Nat -> Real) (coeff : Nat -> Complex) (k : Nat)
    (zero_at : forall t : Real, 0 < t -> discreteLaplaceSeries gamma coeff t = 0)
    (scaledLimit : Tendsto
      (fun q : Nat =>
        (Real.exp (gamma k * ((q : Real) + 1)) : Complex) *
          discreteLaplaceSeries gamma coeff ((q : Real) + 1))
      atTop (nhds (coeff k))) :
    coeff k = 0 := by
  have hscaled_zero :
      (fun q : Nat =>
        (Real.exp (gamma k * ((q : Real) + 1)) : Complex) *
          discreteLaplaceSeries gamma coeff ((q : Real) + 1)) =
      fun _ => 0 := by
    funext q
    rw [zero_at ((q : Real) + 1) (by positivity)]
    simp
  rw [hscaled_zero] at scaledLimit
  exact tendsto_nhds_unique scaledLimit tendsto_const_nhds

/-- Tannery tail-extraction lemma. If each rescaled summand tends to zero except at k,
where it tends to c, and a summable sequence dominates all summands, then vanishing of
every rescaled sum forces c = 0. This is the exact coefficient-extraction step used in
successive uniqueness proofs for discrete Laplace series. -/
theorem laplaceTailCoefficient_zero_of_tannery
    (k : Nat) (c : Complex) (f : Nat -> Nat -> Complex) (bound : Nat -> Real)
    (bound_summable : Summable bound)
    (dominated : forall q n, norm (f q n) <= bound n)
    (pointwise_limit : forall n : Nat,
      Tendsto (fun q : Nat => f q n) atTop (nhds (if n = k then c else 0)))
    (sum_zero : forall q : Nat, (tsum fun n => f q n) = 0) :
    c = 0 := by
  have hlimit :
      Tendsto (fun q : Nat => tsum fun n => f q n) atTop
        (nhds (tsum fun n => if n = k then c else 0)) :=
    tendsto_tsum_of_dominated_convergence bound_summable pointwise_limit
      (Filter.Eventually.of_forall (fun q n => dominated q n))
  have hsingle : (tsum fun n : Nat => if n = k then c else 0) = c := by
    simp
  rw [hsingle] at hlimit
  have hzero_fun : (fun q : Nat => tsum fun n => f q n) = fun _ => (0 : Complex) := by
    funext q
    exact sum_zero q
  rw [hzero_fun] at hlimit
  exact tendsto_nhds_unique hlimit tendsto_const_nhds

end WindowWeil.Paper.Concrete
namespace WindowWeil.Paper.Concrete

open Filter

/-- Inductive Tannery kernel: at stage k, the previous coefficients vanish, the
rescaled summands have a common summable majorant, and their pointwise limit isolates
the kth coefficient. No transform-specific estimate is hidden in this theorem. -/
theorem laplaceCoefficients_zero_of_tanneryKernel
    (coeff : Nat -> Complex)
    (family : Nat -> Nat -> Nat -> Complex)
    (bound : Nat -> Nat -> Real)
    (bound_summable : forall k, Summable (bound k))
    (dominated : forall k q n, norm (family k q n) <= bound k n)
    (pointwise_limit : forall k n,
      Tendsto (fun q : Nat => family k q n) atTop
        (nhds (if n = k then coeff k else 0)))
    (sum_zero : forall k q, (forall j, j < k -> coeff j = 0) ->
      (tsum fun n => family k q n) = 0) :
    forall n, coeff n = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      apply laplaceTailCoefficient_zero_of_tannery k (coeff k)
        (family k) (bound k) (bound_summable k)
      · intro q n
        exact dominated k q n
      · intro n
        exact pointwise_limit k n
      · intro q
        exact sum_zero k q (fun j hj => ih j hj)

/-- Weighted density kernel for the discrete Laplace transform. This packages the
successive-extraction argument for coefficients m_n * conj(h_n). The family hypotheses
are precisely the Tannery inputs that an application must establish from its Laplace
kernel, exponent gaps, and summability estimates. -/
theorem weightedLaplaceDensityKernel_of_tannery
    (weight : Nat -> Real) (h : Nat -> Complex)
    (family : Nat -> Nat -> Nat -> Complex)
    (bound : Nat -> Nat -> Real)
    (weight_pos : forall n, 0 < weight n)
    (bound_summable : forall k, Summable (bound k))
    (dominated : forall k q n, norm (family k q n) <= bound k n)
    (pointwise_limit : forall k n,
      Tendsto (fun q : Nat => family k q n) atTop
        (nhds (if n = k then (weight k : Complex) * star (h k) else 0)))
    (sum_zero : forall k q,
      (forall j, j < k -> (weight j : Complex) * star (h j) = 0) ->
      (tsum fun n => family k q n) = 0) :
    forall n, h n = 0 := by
  let coeff : Nat -> Complex := fun n => (weight n : Complex) * star (h n)
  have hcoeff : forall n, coeff n = 0 := by
    apply laplaceCoefficients_zero_of_tanneryKernel coeff family bound
      bound_summable dominated
    · intro k n
      simpa [coeff] using pointwise_limit k n
    · intro k q hprevious
      apply sum_zero k q
      intro j hj
      exact hprevious j hj
  intro n
  have hweight : (weight n : Complex) ≠ 0 := by
    exact_mod_cast (ne_of_gt (weight_pos n))
  have hstar : star (h n) = 0 := (mul_eq_zero.mp (hcoeff n)).resolve_left hweight
  simpa using hstar

end WindowWeil.Paper.Concrete
namespace WindowWeil.Paper.Concrete

open Filter

/-- The rescaled tail at integer time q + 1, with all terms before k removed. -/
noncomputable def laplaceRescaledTerm (gamma : Nat -> Real) (coeff : Nat -> Complex)
    (k q n : Nat) : Complex :=
  if k <= n then
    coeff n * (Real.exp (-((gamma n - gamma k) * ((q : Real) + 1))) : Complex)
  else 0

/-- The common Tannery majorant for the kth rescaled tail. -/
noncomputable def laplaceRescaledBound (gamma : Nat -> Real) (coeff : Nat -> Complex)
    (k n : Nat) : Real :=
  Real.exp (gamma k) * (norm (coeff n) * Real.exp (-(gamma n)))

private theorem laplaceRescaledTerm_norm_le
    (gamma : Nat -> Real) (coeff : Nat -> Complex) (k q n : Nat)
    (hgamma : StrictMono gamma) :
    norm (laplaceRescaledTerm gamma coeff k q n) <=
      laplaceRescaledBound gamma coeff k n := by
  by_cases hkn : k <= n
  · rw [laplaceRescaledTerm, if_pos hkn]
    have hgap : 0 <= gamma n - gamma k := by
      rcases lt_or_eq_of_le hkn with hlt | heq
      · exact sub_nonneg.mpr ((hgamma hlt).le)
      · subst n
        simp
    have hqnonneg : (0 : Real) <= (q : Real) := Nat.cast_nonneg q
    have htime : 1 <= (q : Real) + 1 := by linarith
    have hexp_le :
        Real.exp (-((gamma n - gamma k) * ((q : Real) + 1))) <=
          Real.exp (-(gamma n - gamma k)) := by
      apply Real.exp_le_exp.mpr
      have hdeltaq : 0 <= (gamma n - gamma k) * (q : Real) := mul_nonneg hgap hqnonneg
      nlinarith [hdeltaq]
    have hfactor :
        Real.exp (-(gamma n - gamma k)) =
          Real.exp (gamma k) * Real.exp (-(gamma n)) := by
      calc
        Real.exp (-(gamma n - gamma k)) = Real.exp (gamma k + -(gamma n)) := by
          congr 1 <;> ring
        _ = Real.exp (gamma k) * Real.exp (-(gamma n)) := Real.exp_add _ _
    have hreal_nonneg :
        0 <= Real.exp (-((gamma n - gamma k) * ((q : Real) + 1))) :=
      (Real.exp_pos _).le
    have hnorm :
        norm (coeff n * (Real.exp (-((gamma n - gamma k) * ((q : Real) + 1))) : Complex)) =
          norm (coeff n) * Real.exp (-((gamma n - gamma k) * ((q : Real) + 1))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hreal_nonneg]
    rw [hnorm]
    calc
      norm (coeff n) * Real.exp (-((gamma n - gamma k) * ((q : Real) + 1))) <=
          norm (coeff n) * Real.exp (-(gamma n - gamma k)) :=
        mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = Real.exp (gamma k) * (norm (coeff n) * Real.exp (-(gamma n))) := by
        rw [hfactor]
        ring
  · rw [laplaceRescaledTerm, if_neg hkn]
    simp only [norm_zero]
    change 0 <= Real.exp (gamma k) * (norm (coeff n) * Real.exp (-(gamma n)))
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

private theorem laplaceRescaledTerm_tendsto
    (gamma : Nat -> Real) (coeff : Nat -> Complex) (k n : Nat)
    (hgamma : StrictMono gamma) :
    Tendsto (fun q : Nat => laplaceRescaledTerm gamma coeff k q n) atTop
      (nhds (if n = k then coeff k else 0)) := by
  by_cases hnk : n < k
  · simp [laplaceRescaledTerm, Nat.not_le_of_lt hnk, Nat.ne_of_lt hnk]
  · rcases lt_or_eq_of_le (Nat.le_of_not_gt hnk) with hkn | heq
    · have hgap : 0 < gamma n - gamma k := sub_pos.mpr (hgamma hkn)
      have htime : Tendsto (fun q : Nat => (q : Real) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have hneg : gamma k - gamma n < 0 := by linarith
      have hargBase : Tendsto
          (fun q : Nat => (gamma k - gamma n) * ((q : Real) + 1)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hneg htime
      have harg : Tendsto
          (fun q : Nat => -((gamma n - gamma k) * ((q : Real) + 1))) atTop atBot := by
        convert hargBase using 1
        funext q
        ring
      have hexp : Tendsto
          (fun q : Nat => Real.exp (-((gamma n - gamma k) * ((q : Real) + 1))))
          atTop (nhds 0) := Real.tendsto_exp_atBot.comp harg
      have hcomplex : Tendsto
          (fun q : Nat =>
            (Real.exp (-((gamma n - gamma k) * ((q : Real) + 1))) : Complex))
          atTop (nhds 0) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hexp
      have hmul := hcomplex.const_mul (coeff n)
      have hne : n ≠ k := Nat.ne_of_gt hkn
      simpa [laplaceRescaledTerm, Nat.le_of_lt hkn, hne, mul_comm] using hmul
    · subst n
      simp [laplaceRescaledTerm]

private theorem tsum_laplaceRescaledTerm_eq_scaled
    (gamma : Nat -> Real) (coeff : Nat -> Complex) (k q : Nat)
    (previous_zero : forall n, n < k -> coeff n = 0) :
    (tsum fun n => laplaceRescaledTerm gamma coeff k q n) =
      (Real.exp (gamma k * ((q : Real) + 1)) : Complex) *
        discreteLaplaceSeries gamma coeff ((q : Real) + 1) := by
  let t : Real := (q : Real) + 1
  have hterm (n : Nat) :
      laplaceRescaledTerm gamma coeff k q n =
        (Real.exp (gamma k * t) : Complex) *
          (coeff n * (Real.exp (-(gamma n * t)) : Complex)) := by
    by_cases hkn : k <= n
    · rw [laplaceRescaledTerm, if_pos hkn]
      have hfactor :
          Real.exp (-((gamma n - gamma k) * t)) =
            Real.exp (gamma k * t) * Real.exp (-(gamma n * t)) := by
        calc
          Real.exp (-((gamma n - gamma k) * t)) =
              Real.exp (gamma k * t + -(gamma n * t)) := by
            congr 1 <;> ring
          _ = Real.exp (gamma k * t) * Real.exp (-(gamma n * t)) :=
            Real.exp_add _ _
      have hfactorC :
          (Real.exp (-((gamma n - gamma k) * t)) : Complex) =
            (Real.exp (gamma k * t) : Complex) *
              (Real.exp (-(gamma n * t)) : Complex) :=
        by exact_mod_cast hfactor
      rw [hfactorC]
      ring
    · rw [laplaceRescaledTerm, if_neg hkn]
      rw [previous_zero n (Nat.lt_of_not_ge hkn)]
      simp
  calc
    (tsum fun n => laplaceRescaledTerm gamma coeff k q n) =
        tsum (fun n =>
          (Real.exp (gamma k * t) : Complex) *
            (coeff n * (Real.exp (-(gamma n * t)) : Complex))) :=
      tsum_congr hterm
    _ = (Real.exp (gamma k * t) : Complex) *
        (tsum fun n => coeff n * (Real.exp (-(gamma n * t)) : Complex)) :=
      tsum_mul_left
    _ = (Real.exp (gamma k * ((q : Real) + 1)) : Complex) *
        discreteLaplaceSeries gamma coeff ((q : Real) + 1) := by
      simp [discreteLaplaceSeries, t]

/-- Successive Laplace coefficient extraction. Strict increase of the exponents supplies
the pointwise limits; a single summable exponential moment supplies every rescaled
majorant. The only remaining transform-specific input is the zero-sum identity under the
induction hypothesis. -/
theorem laplaceCoefficients_zero_of_rescaledTail
    (gamma : Nat -> Real) (coeff : Nat -> Complex)
    (hgamma : StrictMono gamma)
    (moment : Summable (fun n => norm (coeff n) * Real.exp (-(gamma n))))
    (rescaled_zero : forall k q,
      (forall j, j < k -> coeff j = 0) ->
      (tsum fun n => laplaceRescaledTerm gamma coeff k q n) = 0) :
    forall n, coeff n = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      have hbound : Summable (laplaceRescaledBound gamma coeff k) := by
        change Summable (fun n => Real.exp (gamma k) *
          (norm (coeff n) * Real.exp (-(gamma n))))
        exact moment.mul_left (Real.exp (gamma k))
      have hdominated : forall q n,
          norm (laplaceRescaledTerm gamma coeff k q n) <=
            laplaceRescaledBound gamma coeff k n := by
        intro q n
        exact laplaceRescaledTerm_norm_le gamma coeff k q n hgamma
      have hpointwise : forall n,
          Tendsto (fun q : Nat => laplaceRescaledTerm gamma coeff k q n) atTop
            (nhds (if n = k then coeff k else 0)) := by
        intro n
        exact laplaceRescaledTerm_tendsto gamma coeff k n hgamma
      have hsumzero : forall q : Nat,
          (tsum fun n => laplaceRescaledTerm gamma coeff k q n) = 0 := by
        intro q
        exact rescaled_zero k q (fun j hj => ih j hj)
      exact laplaceTailCoefficient_zero_of_tannery k (coeff k)
        (fun q n => laplaceRescaledTerm gamma coeff k q n)
        (laplaceRescaledBound gamma coeff k) hbound hdominated hpointwise hsumzero

end WindowWeil.Paper.Concrete
namespace WindowWeil.Paper.Concrete

/-- Conditional discrete Laplace uniqueness. A strictly increasing exponent sequence, one
summable majorant at exponent scale 1, and vanishing of the transform on positive times
imply coefficientwise vanishing. The summability and transform hypotheses are explicit;
no weighted-ell2 density conclusion is asserted here. -/
theorem laplaceCoefficients_zero_of_zeroTransform
    (gamma : Nat -> Real) (coeff : Nat -> Complex)
    (hgamma : StrictMono gamma)
    (moment : Summable (fun n => norm (coeff n) * Real.exp (-(gamma n))))
    (zero_at : forall t : Real, 0 < t -> discreteLaplaceSeries gamma coeff t = 0) :
    forall n, coeff n = 0 := by
  apply laplaceCoefficients_zero_of_rescaledTail gamma coeff hgamma moment
  intro k q previous_zero
  rw [tsum_laplaceRescaledTerm_eq_scaled gamma coeff k q previous_zero]
  rw [zero_at ((q : Real) + 1) (by positivity)]
  simp

end WindowWeil.Paper.Concrete
