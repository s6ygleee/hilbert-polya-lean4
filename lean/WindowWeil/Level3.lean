import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Prod

/-!
# The level-three Hecke sign

`GL₂(𝔽₃)` acts on the four points of `ℙ¹(𝔽₃)`, the four cusps of `Γ(3)`. The permutation
is even exactly when the determinant is a square in `𝔽₃`, i.e. equals `1`. For a matrix of
determinant `p` this gives the sign `χ₋₃(p)`.
Points `0, 1, 2` are `(x : 1)` and point `3` is `∞ = (1 : 0)`.
In `𝔽₃` every nonzero element is its own inverse, which is used for division.
-/

namespace WindowWeil.Level3

/-- Index of `x ∈ 𝔽₃` as a point of `ℙ¹(𝔽₃)`. -/
def pt (x : ZMod 3) : Fin 4 :=
  Fin.mk x.val (lt_trans x.val_lt (by decide))

/-- Action of `[[a, b], [c, d]]` on `ℙ¹(𝔽₃)`. -/
def act (a b c d : ZMod 3) (i : Fin 4) : Fin 4 :=
  if i.val < 3 then
    let x : ZMod 3 := (i.val : ZMod 3)
    if c * x + d = 0 then 3 else pt ((a * x + b) * (c * x + d))
  else
    if c = 0 then 3 else pt (a * c)

/-- Number of inversions of a map `Fin 4 → Fin 4`. -/
def inversions (f : Fin 4 → Fin 4) : ℕ :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun q => q.1 < q.2 ∧ f q.2 < f q.1)).card

/-- Every invertible matrix permutes the four cusps, and the permutation is even exactly
when the determinant equals `1`. -/
theorem level3_sign :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
      Function.Injective (act a b c d) ∧
        (inversions (act a b c d) % 2 = 0 ↔ a * d - b * c = 1) := by
  decide

/-- The quadratic character modulo three, with the usual zero value on multiples of three. -/
def chi3 (p : Nat) : Int :=
  if p % 3 = 1 then 1 else if p % 3 = 2 then -1 else 0

/-- Sign of a permutation of the four cusps, computed from inversion parity. -/
def permutationSign (f : Fin 4 → Fin 4) : Int :=
  if inversions f % 2 = 0 then 1 else -1

/-- Every prime other than three has residue one or two modulo three. -/
theorem prime_mod_three_one_or_two (p : Nat) (hp : Nat.Prime p) (hp3 : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hnotdiv : ¬ 3 ∣ p := by
    intro hdiv
    rcases (Nat.dvd_prime hp).mp hdiv with hOne | hEq
    · norm_num at hOne
    · exact hp3 hEq.symm
  have hmod0 : p % 3 ≠ 0 := by
    intro hzero
    exact hnotdiv (Nat.dvd_iff_mod_eq_zero.mpr hzero)
  have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  omega

/-- For a prime determinant, the projective action over F_3 has sign chi_3(p). -/
theorem matrixSign_eq_chi3 (p : Nat) (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (a b c d : ZMod 3) (hdet : a * d - b * c = (p : ZMod 3)) :
    permutationSign (act a b c d) = chi3 p := by
  rcases prime_mod_three_one_or_two p hp hp3 with hOne | hTwo
  · have hpCast : (p : ZMod 3) = 1 := by
      exact (ZMod.natCast_eq_natCast_iff' p 1 3).2 (by simpa using hOne)
    have hdetOne : a * d - b * c = 1 := by rw [hdet, hpCast]
    have hdetNe : a * d - b * c ≠ 0 := by rw [hdetOne]; norm_num
    have hsign := level3_sign a b c d hdetNe
    have heven : inversions (act a b c d) % 2 = 0 := hsign.2.mpr hdetOne
    simp [permutationSign, chi3, heven, hOne]
  · have hpCast : (p : ZMod 3) = 2 := by
      exact (ZMod.natCast_eq_natCast_iff' p 2 3).2 (by simpa using hTwo)
    have hdetTwo : a * d - b * c = 2 := by rw [hdet, hpCast]
    have hdetNe : a * d - b * c ≠ 0 := by rw [hdetTwo]; decide
    have hsign := level3_sign a b c d hdetNe
    have hnotEven : ¬ (inversions (act a b c d) % 2 = 0) := by
      intro heven
      have hdetEq := hsign.2.mp heven
      rw [hdetTwo] at hdetEq
      exact (by decide : (2 : ZMod 3) ≠ 1) hdetEq
    have hlt : inversions (act a b c d) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hodd : inversions (act a b c d) % 2 = 1 := by omega
    simp [permutationSign, chi3, hodd, hTwo]

/-- Integer matrices of prime determinant reduce to the same level-three sign formula. -/
theorem integerMatrixSign_eq_chi3 (p : Nat) (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (a b c d : Int) (hdet : a * d - b * c = (p : Int)) :
    permutationSign (act (a : ZMod 3) (b : ZMod 3) (c : ZMod 3) (d : ZMod 3)) =
      chi3 p := by
  apply matrixSign_eq_chi3 p hp hp3
  simpa using congrArg (fun z : Int => (z : ZMod 3)) hdet

/-- The projective line over F_3 in its canonical affine-chart presentation:
three affine points and one point at infinity. -/
abbrev ProjectiveLine3 := Option (ZMod 3)

/-- The four finite indices are the affine points 0, 1, 2 and infinity. -/
def finToProjective (i : Fin 4) : ProjectiveLine3 :=
  if i.val = 3 then none else some (i.val : ZMod 3)

/-- Coordinate of a projective point in the four-point enumeration. -/
def projectiveToFin : ProjectiveLine3 → Fin 4
  | none => 3
  | some x => pt x

/-- Exact equivalence between the four-point indexing and the affine chart of P^1(F_3). -/
def finProjectiveEquiv : Fin 4 ≃ ProjectiveLine3 where
  toFun := finToProjective
  invFun := projectiveToFin
  left_inv := by decide
  right_inv := by decide

/-- Projective action with multiplication by the denominator; in F_3 this
agrees with division because each nonzero denominator is self-inverse. -/
def projectiveAct (a b c d : ZMod 3) : ProjectiveLine3 → ProjectiveLine3
  | none => if c = 0 then none else some (a * c)
  | some x =>
      if c * x + d = 0 then none else some ((a * x + b) * (c * x + d))

/-- Fractional-linear action in affine and infinity coordinates. -/
def projectiveMobius (a b c d : ZMod 3) : ProjectiveLine3 → ProjectiveLine3
  | none => if c = 0 then none else some (a * c⁻¹)
  | some x =>
      if c * x + d = 0 then none else some ((a * x + b) * (c * x + d)⁻¹)

/-- In F_3 every nonzero element is its own inverse. -/
theorem zmod3_inv_self (x : ZMod 3) (hx : x ≠ 0) : x⁻¹ = x := by
  have hxlt : x.val < 3 := x.val_lt
  have hxval : x.val ≠ 0 := by
    intro hval
    exact hx ((ZMod.val_eq_zero x).mp hval)
  have hvals : x.val = 1 ∨ x.val = 2 := by omega
  rcases hvals with hOne | hTwo
  · have hxEq : x = 1 := by
      calc
        x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
        _ = 1 := by simp [hOne]
    simp [hxEq]
  · have hxEq : x = 2 := by
      calc
        x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
        _ = 2 := by simp [hTwo]
    have hsq : x * x = 1 := by rw [hxEq]; decide
    exact ZMod.inv_eq_of_mul_eq_one 3 x x hsq

/-- The action formula used on Fin 4 is exactly the fractional-linear action
in the canonical projective chart. -/
theorem projectiveAct_eq_projectiveMobius (a b c d : ZMod 3) :
    projectiveAct a b c d = projectiveMobius a b c d := by
  funext z
  cases z with
  | none =>
      by_cases hc : c = 0
      · simp [projectiveAct, projectiveMobius, hc]
      · simp [projectiveAct, projectiveMobius, hc, zmod3_inv_self c hc]
  | some x =>
      by_cases hden : c * x + d = 0
      · simp [projectiveAct, projectiveMobius, hden]
      · simp [projectiveAct, projectiveMobius, hden, zmod3_inv_self (c * x + d) hden]

/-- Conjugacy of the four-index action with the projective Möbius action. -/
@[simp] theorem finToProjective_pt (x : ZMod 3) :
    finToProjective (pt x) = some x := by
  have hxne : x.val ≠ 3 := Nat.ne_of_lt x.val_lt
  simp [finToProjective, pt, hxne]

/-- Finite-chart output: the exceptional index denotes infinity; all other
outputs preserve their affine coordinate. -/
@[simp] theorem finToProjective_branch (P : Prop) [Decidable P] (x : ZMod 3) :
    finToProjective (if P then 3 else pt x) = if P then none else some x := by
  by_cases hP : P
  · simp [hP, finToProjective]
  · simp [hP, finToProjective_pt]

@[simp] theorem finToProjective_zero :
    finToProjective (0 : Fin 4) = some 0 := by decide

@[simp] theorem finToProjective_one :
    finToProjective (1 : Fin 4) = some 1 := by decide

@[simp] theorem finToProjective_two :
    finToProjective (2 : Fin 4) = some 2 := by decide

@[simp] theorem finToProjective_three :
    finToProjective (3 : Fin 4) = none := by decide

/-- The explicit finite action is conjugate to the affine-chart projective action. -/
theorem act_matches_projective (a b c d : ZMod 3) (i : Fin 4) :
    finToProjective (act a b c d i) = projectiveAct a b c d (finToProjective i) := by
  fin_cases i <;> simp [act, projectiveAct]

end WindowWeil.Level3
