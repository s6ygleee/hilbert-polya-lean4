import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Positivity of a form short over the actual domain fiber

The caller supplies the actual form domain and full quadratic form. This
file proves the order implication for the lower envelope over each admissible
complement fiber. It does not prove that a particular operator has this form
domain, that the form is closed, or that the lower envelope is attained or
equals an inverse Schur formula.
-/

namespace WindowWeil.Paper.Concrete

/-- The short of a real form over the admissible complement fiber above x. -/
noncomputable def formFiberShort {P Q : Type*}
    (formDomain : P -> Q -> Prop) (fullForm : P -> Q -> Real) (x : P) : Real :=
  sInf ((fun y : Q => fullForm x y) '' {y : Q | formDomain x y})

/-- If the full form is nonnegative on its declared domain, then its
form-domain short is nonnegative on every nonempty complement fiber.

Only full-form nonnegativity and nonemptiness of the fiber are used. Closedness
and complement coercivity are not needed for this order implication; they
belong to the separate identification/attainment theorem connecting this
infimum to an operator Schur complement. The theorem makes no claim that a
specific manuscript operator satisfies the hypotheses. -/
theorem formFiberShort_nonneg_of_full_nonneg {P Q : Type*}
    (formDomain : P -> Q -> Prop) (fullForm : P -> Q -> Real)
    (hfull : forall x y, formDomain x y -> 0 <= fullForm x y)
    (hfiber : forall x, exists y, formDomain x y)
    (x : P) :
    0 <= formFiberShort formDomain fullForm x := by
  unfold formFiberShort
  let values : Set Real :=
    (fun y : Q => fullForm x y) '' {y : Q | formDomain x y}
  change 0 <= sInf values
  have hne : values.Nonempty := by
    let y := Classical.choose (hfiber x)
    have hy : formDomain x y := Classical.choose_spec (hfiber x)
    exact Exists.intro (fullForm x y)
      (Exists.intro y (And.intro hy (Eq.refl _)))
  have hbound : forall z, z ∈ values -> 0 <= z := by
    intro z hz
    have himage : exists y : Q,
        And (y ∈ {y : Q | formDomain x y}) (fullForm x y = z) :=
      (Set.mem_image (fun y : Q => fullForm x y)
        {y : Q | formDomain x y} z).mp hz
    let y := Classical.choose himage
    have hparts := Classical.choose_spec himage
    have hy : formDomain x y := hparts.1
    have heq : fullForm x y = z := hparts.2
    calc
      0 <= fullForm x y := hfull x y hy
      _ = z := heq
  exact le_csInf hne hbound

end WindowWeil.Paper.Concrete
