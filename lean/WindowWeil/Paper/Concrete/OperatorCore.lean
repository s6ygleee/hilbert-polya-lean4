import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

/-!
Concrete parts of the translation-invariant Weil-core statement.

The L² translation continuity below uses Mathlib's continuous domain-action on
Lp spaces.  The bounded-support parity obstruction is included as a separate
elementary core statement.
-/

namespace WindowWeil.Paper.Concrete

open Filter

open MeasureTheory
open scoped ENNReal

local instance hpCoreL2_one_le : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance hpCoreL2_finite : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- Translation in the log-area coordinate, with the convention of the paper. -/
def hpCoreTranslate (t : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := fun x => f (x - t)

/-- The complex-valued smooth compactly supported core `C_c^∞(ℝ; ℂ)`. -/
def hpCoreSmoothCompact (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ HasCompactSupport f

/-- Translation preserves both smoothness and compact support of the Weil core. -/
theorem hpCore_smoothCompact_translate (t : ℝ) {f : ℝ → ℂ}
    (hf : hpCoreSmoothCompact f) :
    hpCoreSmoothCompact (hpCoreTranslate t f) := by
  rcases hf with ⟨hsmooth, hcompact⟩
  constructor
  · change ContDiff ℝ (↑(⊤ : ℕ∞)) (f ∘ fun x : ℝ => x - t)
    exact hsmooth.comp (contDiff_id.sub contDiff_const)
  · change HasCompactSupport (f ∘ Homeomorph.addRight (-t))
    exact hcompact.comp_homeomorph (Homeomorph.addRight (-t))
/-- Evenness on the real line. -/
def hpCoreEven (f : ℝ → ℂ) : Prop := ∀ x, f (-x) = f x

/-- An explicit bounded-support condition: the function vanishes outside
some symmetric compact interval. -/
def hpCoreTailCompact (f : ℝ → ℂ) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < |x| → f x = 0

/-- Translation preserves the bounded-support condition used for the core. -/
theorem hpCore_tailCompact_translate (t : ℝ) (f : ℝ → ℂ)
    (hf : hpCoreTailCompact f) : hpCoreTailCompact (hpCoreTranslate t f) := by
  rcases hf with ⟨R, hR, htail⟩
  refine ⟨R + |t|, add_nonneg hR (abs_nonneg t), ?_⟩
  intro x hx
  change f (x - t) = 0
  apply htail
  have htriangle : |x| ≤ |x - t| + |t| := by
    have hupper : x ≤ |x - t| + |t| := by
      calc
        x = (x - t) + t := by ring
        _ ≤ |x - t| + |t| := add_le_add (le_abs_self _) (le_abs_self _)
    have hnegx : -x ≤ |x - t| + |t| := by
      calc
        -x = -((x - t) + t) := by congr 1 <;> ring
        _ = -(x - t) + -t := by ring
        _ ≤ |x - t| + |t| := add_le_add (neg_le_abs _) (neg_le_abs _)
    have hlower : -(|x - t| + |t|) ≤ x := by linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  linarith

/-- The translation maps satisfy the additive group law. -/
theorem hpCore_translate_add (s t : ℝ) (f : ℝ → ℂ) :
    hpCoreTranslate s (hpCoreTranslate t f) = hpCoreTranslate (s + t) f := by
  funext x
  change f ((x - s) - t) = f (x - (s + t))
  congr 1
  ring

/-- A nonzero translation cannot preserve evenness of a nonzero compactly
supported function.  This is the parity-obstruction clause of lem:HPcore;
it does not assert strong continuity on the full L² space. -/
theorem hpCore_even_translation_obstruction (f : ℝ → ℂ) (t : ℝ)
    (ht : t ≠ 0) (hcompact : hpCoreTailCompact f)
    (heven : hpCoreEven f)
    (htranslatedEven : hpCoreEven (hpCoreTranslate t f)) : f = 0 := by
  rcases hcompact with ⟨R, hR, htail⟩
  funext x
  have hperiod : ∀ y, f (y + 2 * t) = f y := by
    intro y
    have hshift : f (-y - 2 * t) = f y := by
      have h := htranslatedEven (y + t)
      change f (-(y + t) - t) = f ((y + t) - t) at h
      have hleft : -(y + t) - t = -y - 2 * t := by ring
      have hright : (y + t) - t = y := by ring
      rw [hleft, hright] at h
      exact h
    calc
      f (y + 2 * t) = f (-(y + 2 * t)) := (heven (y + 2 * t)).symm
      _ = f (-y - 2 * t) := by congr 1 <;> ring
      _ = f y := hshift
  have hstep : 0 < |2 * t| := abs_pos.mpr (mul_ne_zero (by norm_num) ht)
  have hperiodStep : ∀ y, f (y + |2 * t|) = f y := by
    intro y
    by_cases hnonneg : 0 ≤ 2 * t
    · simpa [abs_of_nonneg hnonneg] using hperiod y
    · have hneg : 2 * t < 0 := lt_of_not_ge hnonneg
      have hback : f (y - 2 * t) = f y := by
        have h := hperiod (y - 2 * t)
        have harg : (y - 2 * t) + 2 * t = y := by ring
        rw [harg] at h
        exact h.symm
      simpa [abs_of_neg hneg, sub_eq_add_neg] using hback
  have hiter : ∀ n : ℕ, f (x + (n : ℝ) * |2 * t|) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have h := hperiodStep (x + (n : ℝ) * |2 * t|)
        have harg : x + ((Nat.succ n : ℕ) : ℝ) * |2 * t| =
            (x + (n : ℝ) * |2 * t|) + |2 * t| := by
          push_cast
          ring
        rw [harg]
        exact h.trans ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - x) / |2 * t|)
  have hnreal : (R - x) / |2 * t| < (n : ℝ) := by exact_mod_cast hn
  have hmul : R - x < (n : ℝ) * |2 * t| := (div_lt_iff₀ hstep).mp hnreal
  have hfar : R < x + (n : ℝ) * |2 * t| := by linarith
  have hpos : 0 < x + (n : ℝ) * |2 * t| := lt_of_le_of_lt hR hfar
  have hfarAbs : R < abs (x + (n : ℝ) * |2 * t|) := by
    rw [abs_of_pos hpos]
    exact hfar
  have hzero : f (x + (n : ℝ) * |2 * t|) = 0 :=
    htail _ hfarAbs
  calc
    f x = f (x + (n : ℝ) * |2 * t|) := (hiter n).symm
    _ = 0 := hzero

/-- For every nonzero translation, a centered smooth bump gives an explicit
compactly supported even test function whose translate is not even. -/
theorem hpCore_even_translation_witness (t : ℝ) (ht : t ≠ 0) :
    ∃ f : ℝ → ℂ, hpCoreSmoothCompact f ∧ hpCoreEven f ∧
      ¬ hpCoreEven (hpCoreTranslate t f) := by
  have htAbs : 0 < |t| := abs_pos.mpr ht
  let b : ContDiffBump (0 : ℝ) :=
    ⟨|t| / 4, |t| / 2, div_pos htAbs (by norm_num), by linarith⟩
  let f : ℝ → ℂ := fun x => (b x : ℂ)
  have hf : hpCoreSmoothCompact f := by
    constructor
    · change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => (b x : ℂ))
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.contDiff.comp b.contDiff
    · have hsupport :
          Function.support (fun x : ℝ => (b x : ℂ)) = Function.support (b : ℝ → ℝ) := by
        ext x
        simp [Function.mem_support]
      have htsupport :
          tsupport (fun x : ℝ => (b x : ℂ)) = tsupport (b : ℝ → ℝ) := by
        change closure (Function.support (fun x : ℝ => (b x : ℂ))) =
          closure (Function.support (b : ℝ → ℝ))
        exact congrArg closure hsupport
      change IsCompact (tsupport (fun x : ℝ => (b x : ℂ)))
      rw [htsupport]
      exact b.hasCompactSupport
  have heven : hpCoreEven f := by
    intro x
    change (b (-x) : ℂ) = (b x : ℂ)
    exact congrArg (fun r : ℝ => (r : ℂ)) (by simpa using b.sub x)
  have hcenter : b 0 = 1 := by
    apply b.one_of_mem_closedBall
    change dist (0 : ℝ) 0 ≤ b.rIn
    simpa using b.rIn_pos.le
  have hrad : b.rOut ≤ dist (-2 * t) (0 : ℝ) := by
    change |t| / 2 ≤ dist (-2 * t) (0 : ℝ)
    rw [Real.dist_eq, sub_zero, show (-2 : ℝ) * t = -(2 * t) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hvanish : b (-2 * t) = 0 := b.zero_of_le_dist hrad
  have hnotEven : ¬ hpCoreEven (hpCoreTranslate t f) := by
    intro he
    have h := he t
    change (b (-t - t) : ℂ) = (b (t - t) : ℂ) at h
    rw [show -t - t = -2 * t by ring, sub_self, hvanish, hcenter] at h
    norm_num at h
  exact ⟨f, hf, heven, hnotEven⟩
/-- Compact support on the real line supplies the explicit bounded-tail
predicate used by the periodicity argument. -/
theorem hpCore_tailCompact_of_hasCompactSupport {f : ℝ → ℂ}
    (hcompact : HasCompactSupport f) : hpCoreTailCompact f := by
  have hbounded : BddAbove (abs '' tsupport f) :=
    (hcompact.image continuous_abs).bddAbove
  rcases hbounded with ⟨R, hR⟩
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  by_contra hfx
  have hsupport : x ∈ Function.support f := Function.mem_support.mpr hfx
  have htsupport : x ∈ tsupport f := subset_closure hsupport
  have himage : abs x ∈ abs '' tsupport f := ⟨x, htsupport, rfl⟩
  have hbound : abs x ≤ max R 0 := (hR himage).trans (le_max_left _ _)
  exact not_lt_of_ge hbound hx

/-- Exact parity obstruction on the manuscript core: a compactly supported
even function whose nonzero translate is also even must vanish. -/
theorem hpCore_even_smoothCompact_translation_obstruction
    (f : ℝ → ℂ) (t : ℝ) (hf : hpCoreSmoothCompact f) (ht : t ≠ 0)
    (heven : hpCoreEven f)
    (htranslatedEven : hpCoreEven (hpCoreTranslate t f)) : f = 0 := by
  exact hpCore_even_translation_obstruction f t ht
    (hpCore_tailCompact_of_hasCompactSupport hf.2) heven htranslatedEven
/-- The standard Lebesgue Hilbert space L²(ℝ, dρ), represented as Mathlib's Lp
space with exponent 2. In the log-area coordinate of the paper, dρ is
Lebesgue volume in the ρ coordinate. -/
local instance hpCoreVolumeVAddInvariantMeasure :
    VAddInvariantMeasure ℝ ℝ (volume : Measure ℝ) :=
  ⟨fun c s hs => measure_preimage_add _ _ _⟩

noncomputable abbrev hpCoreL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The translation action on hpCoreL2.  By the DomAddAct convention this is
the Lp class represented by x ↦ f(x - t). -/
noncomputable def hpCoreL2Translate (t : ℝ) (f : hpCoreL2) : hpCoreL2 :=
  DomAddAct.mk (-t) +ᵥ f

/-- Lebesgue translations preserve the Lp norm in the concrete core model. -/
theorem hpCore_l2_translate_norm (t : ℝ) (f : hpCoreL2) :
    ‖hpCoreL2Translate t f‖ = ‖f‖ := by
  simp [hpCoreL2Translate]

/-- Translation is isometric on Lp for every additive-invariant measure.
This applies to any Haar measure on the clock line, with its chosen normalization. -/
theorem hpCore_l2_any_invariant_measure_norm
    (μ : Measure ℝ) [VAddInvariantMeasure ℝ ℝ μ] (t : ℝ) (f : Lp ℂ 2 μ) :
    ‖DomAddAct.mk t +ᵥ f‖ = ‖f‖ := by
  simp

/-- Mathlib's continuous domain-action theorem gives strong continuity of
translations on the entire L² space, not just on the smooth compact core. -/
theorem hpCore_l2_translate_continuous (f : hpCoreL2) :
    Continuous (fun t : ℝ => hpCoreL2Translate t f) := by
  have haction :
      Continuous (fun z : DomAddAct ℝ × hpCoreL2 => z.1 +ᵥ z.2) :=
    continuous_vadd
  have hparameter : Continuous (fun t : ℝ => (DomAddAct.mk (-t), f)) := by
    have hfirst : Continuous (fun t : ℝ => DomAddAct.mk (-t)) :=
      DomAddAct.continuous_mk.comp continuous_neg
    exact hfirst.prodMk continuous_const
  change Continuous (fun t : ℝ => DomAddAct.mk (-t) +ᵥ f)
  exact haction.comp hparameter

/-- The norm form of strong continuity at the identity:
‖f(· - t) - f‖₂ tends to zero as t tends to zero. -/
theorem hpCore_l2_translate_norm_tendsto_zero (f : hpCoreL2) :
    Tendsto (fun t : ℝ => ‖hpCoreL2Translate t f - f‖)
      (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
  have hdiff : Continuous (fun t : ℝ => hpCoreL2Translate t f - f) :=
    (hpCore_l2_translate_continuous f).sub continuous_const
  have hnorm : Continuous (fun t : ℝ => ‖hpCoreL2Translate t f - f‖) :=
    continuous_norm.comp hdiff
  have hzero : (fun t : ℝ => ‖hpCoreL2Translate t f - f‖) 0 = 0 := by
    simp [hpCoreL2Translate]
  have hnorm0 : ContinuousAt (fun t : ℝ => ‖hpCoreL2Translate t f - f‖) 0 :=
    hnorm.continuousAt
  simpa only [hzero] using hnorm0.tendsto

/-- The L² domain action agrees almost everywhere with the concrete
translation convention used by hpCoreTranslate. -/
theorem hpCore_l2_translate_ae_representative (t : ℝ) (f : hpCoreL2) :
    (hpCoreL2Translate t f : ℝ → ℂ) =ᵐ[volume] (fun x => f (x - t)) := by
  simpa [hpCoreL2Translate, sub_eq_add_neg, add_comm] using
    (DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-t)) f)

/-- The difference of a unitary translation and the identity has the
universal L² operator bound two. -/
theorem hpCore_l2_translate_difference_le_two (t : ℝ) (f : hpCoreL2) :
    ‖hpCoreL2Translate t f - f‖ ≤ 2 * ‖f‖ := by
  calc
    ‖hpCoreL2Translate t f - f‖ ≤ ‖hpCoreL2Translate t f‖ + ‖f‖ :=
      norm_sub_le _ _
    _ = 2 * ‖f‖ := by rw [hpCore_l2_translate_norm]; ring
/-- Formal bundle for lem:HPcore: the smooth compact core is translation
invariant, translations are strongly continuous on L²(dρ), and every nonzero
translation has an explicit even-core witness that it does not preserve parity. -/
theorem lem_HPcore :
    (∀ t (f : ℝ → ℂ), hpCoreSmoothCompact f →
      hpCoreSmoothCompact (hpCoreTranslate t f)) ∧
    (∀ f : hpCoreL2, Continuous (fun t : ℝ => hpCoreL2Translate t f)) ∧
    (∀ t, t ≠ 0 → ∃ f : ℝ → ℂ, hpCoreSmoothCompact f ∧ hpCoreEven f ∧
      ¬ hpCoreEven (hpCoreTranslate t f)) := by
  refine ⟨?_, ?_, hpCore_even_translation_witness⟩
  · intro t f hf
    exact hpCore_smoothCompact_translate t hf
  · intro f
    exact hpCore_l2_translate_continuous f
end WindowWeil.Paper.Concrete
