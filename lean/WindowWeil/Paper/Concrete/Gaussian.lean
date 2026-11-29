import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import WindowWeil.Level3

/-!
# Concrete Gaussian and level-three links

The algebraic mirror map is realized as the Gaussian-integer conjugation
automorphism, and the finite character balance modulo three is proved exactly.
The local split, inert, and ramified factorizations of rational primes are
formalized. Global ideal counting and prime-orbit formulas remain separate
obligations.
-/

open scoped BigOperators

namespace WindowWeil.Paper.Concrete

/-- Complex conjugation restricted to Gaussian integers is an involutive ring
automorphism. -/
def gaussianConjugation : GaussianInt ≃+* GaussianInt where
  toFun := star
  invFun := star
  left_inv := by
    intro z
    simp
  right_inv := by
    intro z
    simp
  map_mul' := by
    intro z w
    simp
  map_add' := by
    intro z w
    simp

/-- Under the standard embedding, the automorphism is ordinary complex
conjugation. -/
@[simp] theorem gaussianConjugation_toComplex (z : GaussianInt) :
    GaussianInt.toComplex (gaussianConjugation z) =
      star (GaussianInt.toComplex z) := by
  simp [gaussianConjugation]

/-- Conjugation preserves the Euclidean norm of a Gaussian integer. -/
theorem gaussianConjugation_preserves_complex_norm (z : GaussianInt) :
    Complex.normSq (GaussianInt.toComplex (gaussianConjugation z)) =
      Complex.normSq (GaussianInt.toComplex z) := by
  simp [gaussianConjugation_toComplex]

/-- The standard integer-coordinate vector of a Gaussian integer; auxiliary
finite-dimensional data for `prop:orbits`. -/
def gaussianCoordinates (z : GaussianInt) : Fin 2 → ℤ := ![z.re, z.im]

/-- Matrix of multiplication by `z = a + b i` in the basis `(1,i)`;
auxiliary finite-dimensional data for `prop:orbits`. -/
def gaussianMultiplicationMatrix (z : GaussianInt) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![z.re, -z.im; z.im, z.re]

/-- Multiplication of Gaussian integers is represented exactly by the integer
matrix in the `(1,i)` coordinate basis (`prop:orbits`). -/
theorem gaussian_multiplication_matrix_apply (z w : GaussianInt) :
    gaussianCoordinates (z * w) =
      Matrix.mulVec (gaussianMultiplicationMatrix z) (gaussianCoordinates w) := by
  funext i
  fin_cases i
  · simp [gaussianCoordinates, gaussianMultiplicationMatrix, Matrix.mulVec,
      Zsqrtd.re_mul]
  · simp [gaussianCoordinates, gaussianMultiplicationMatrix, Matrix.mulVec,
      Zsqrtd.im_mul]
    ring

/-- The determinant of multiplication by a Gaussian integer is its Gaussian
norm, the finite-index bridge needed by `prop:orbits`. -/
theorem gaussian_multiplication_matrix_det (z : GaussianInt) :
    (gaussianMultiplicationMatrix z).det = z.norm := by
  simp [gaussianMultiplicationMatrix, Matrix.det_fin_two, Zsqrtd.norm]

private noncomputable def gaussianCoordinatesLinearEquiv :
    GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun := gaussianCoordinates
  invFun v := ⟨v 0, v 1⟩
  left_inv z := by cases z; rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' z w := by
    funext i
    fin_cases i <;> simp [gaussianCoordinates]
  map_smul' n z := by
    funext i
    fin_cases i <;> simp [gaussianCoordinates]

private noncomputable def gaussianCoordinateBasis :
    Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun gaussianCoordinatesLinearEquiv

section PrincipalIdealNorm

local instance : Module.Free ℤ GaussianInt :=
  Module.Free.of_basis gaussianCoordinateBasis

local instance : Module.Finite ℤ GaussianInt :=
  Module.Finite.of_basis gaussianCoordinateBasis

local instance : Infinite GaussianInt :=
  Infinite.of_injective (fun n : ℤ => (n : GaussianInt)) (by
    intro a b h
    exact Int.cast_injective h)

/-- The algebraic determinant norm on `ℤ[i]` is the coordinate norm `a²+b²`.
The proof computes the matrix of multiplication in the basis `(1,i)`. -/
theorem gaussian_algebra_norm_eq_norm (z : GaussianInt) :
    Algebra.norm ℤ z = z.norm := by
  rw [Algebra.norm_apply, ← LinearMap.det_toMatrix gaussianCoordinateBasis]
  have hmat :
      LinearMap.toMatrix gaussianCoordinateBasis gaussianCoordinateBasis
          (Algebra.lmul ℤ GaussianInt z) = gaussianMultiplicationMatrix z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, gaussianCoordinateBasis,
        gaussianCoordinatesLinearEquiv, gaussianCoordinates, gaussianMultiplicationMatrix,
        Algebra.lmul, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [hmat, gaussian_multiplication_matrix_det]

/-- The cardinality of the quotient by a principal Gaussian ideal is the
absolute Gaussian norm. This is the finite-index version of the multiplication
determinant identity. -/
theorem gaussian_principal_ideal_index (z : GaussianInt) :
    Nat.card (GaussianInt ⧸ Ideal.span ({z} : Set GaussianInt)) = z.norm.natAbs := by
  rw [← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_singleton,
    gaussian_algebra_norm_eq_norm]

/-- Every Gaussian ideal has a generator whose coordinate norm is the exact
cardinality of its quotient. This packages principality with the preceding
index calculation. -/
theorem gaussian_ideal_has_norm_generator (I : Ideal GaussianInt) :
    ∃ z : GaussianInt,
      Ideal.span ({z} : Set GaussianInt) = I ∧
        Ideal.absNorm I = z.norm.natAbs := by
  let hI : I.IsPrincipal := IsPrincipalIdealRing.principal I
  let z := hI.generator
  have hgen : Ideal.span ({z} : Set GaussianInt) = I := by
    exact @Ideal.span_singleton_generator GaussianInt _ I hI
  refine ⟨z, hgen, ?_⟩
  rw [← hgen, Ideal.absNorm_span_singleton, gaussian_algebra_norm_eq_norm]

end PrincipalIdealNorm

/-- The induced mirror action on ideals, defined by pullback under the
conjugation automorphism. -/
def gaussianConjugateIdeal (I : Ideal GaussianInt) : Ideal GaussianInt :=
  I.comap gaussianConjugation.toRingHom

/-- The ideal mirror is an involution. -/
theorem gaussianConjugateIdeal_involutive (I : Ideal GaussianInt) :
    gaussianConjugateIdeal (gaussianConjugateIdeal I) = I := by
  ext z
  simp [gaussianConjugateIdeal, gaussianConjugation]

/-- The mirror fixes every principal ideal generated by a rational integer. -/
theorem gaussianConjugateIdeal_span_natCast (n : ℕ) :
    gaussianConjugateIdeal (Ideal.span ({(n : GaussianInt)} : Set GaussianInt)) =
      Ideal.span ({(n : GaussianInt)} : Set GaussianInt) := by
  ext z
  change (star z ∈ Ideal.span ({(n : GaussianInt)} : Set GaussianInt)) ↔
    z ∈ Ideal.span ({(n : GaussianInt)} : Set GaussianInt)
  rw [Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨star w, by simpa [mul_comm] using congrArg star hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨star w, by simpa [mul_comm] using congrArg star hw⟩

/-- Conjugation sends every principal Gaussian ideal to the ideal generated
by the conjugate element. -/
theorem gaussianConjugateIdeal_span (z : GaussianInt) :
    gaussianConjugateIdeal (Ideal.span ({z} : Set GaussianInt)) =
      Ideal.span ({gaussianConjugation z} : Set GaussianInt) := by
  ext w
  change gaussianConjugation w ∈ Ideal.span ({z} : Set GaussianInt) ↔
    w ∈ Ideal.span ({gaussianConjugation z} : Set GaussianInt)
  rw [Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨gaussianConjugation v, ?_⟩
    simpa [gaussianConjugation, mul_comm] using
      congrArg gaussianConjugation hv
  · rintro ⟨v, hv⟩
    refine ⟨gaussianConjugation v, ?_⟩
    simpa [gaussianConjugation, mul_comm] using
      congrArg gaussianConjugation hv

section GaussianMirrorNorm

local instance : Module.Free ℤ GaussianInt :=
  Module.Free.of_basis gaussianCoordinateBasis

local instance : Module.Finite ℤ GaussianInt :=
  Module.Finite.of_basis gaussianCoordinateBasis

/-- Conjugation preserves the absolute norm of every Gaussian ideal, not only
the prime ideals in the local splitting cases. -/
theorem gaussianConjugateIdeal_absNorm (I : Ideal GaussianInt) :
    Ideal.absNorm (gaussianConjugateIdeal I) = Ideal.absNorm I := by
  obtain ⟨z, hgen, _⟩ := gaussian_ideal_has_norm_generator I
  rw [← hgen, gaussianConjugateIdeal_span, Ideal.absNorm_span_singleton,
    Ideal.absNorm_span_singleton, gaussian_algebra_norm_eq_norm,
    gaussian_algebra_norm_eq_norm]
  simp [gaussianConjugation, Zsqrtd.norm_conj]

end GaussianMirrorNorm

/-- A principal Gaussian ideal is fixed by conjugation exactly when its
generator is associate to its conjugate. -/
theorem gaussianConjugateIdeal_span_fixed_iff_associated (z : GaussianInt) :
    gaussianConjugateIdeal (Ideal.span ({z} : Set GaussianInt)) =
      Ideal.span ({z} : Set GaussianInt) ↔
        Associated (gaussianConjugation z) z := by
  rw [gaussianConjugateIdeal_span]
  exact Ideal.span_singleton_eq_span_singleton

/-- Every conjugation-fixed Gaussian ideal admits a generator associated to
its conjugate, and this condition conversely characterizes fixed ideals. -/
theorem gaussianConjugateIdeal_fixed_iff_generator_associated (I : Ideal GaussianInt) :
    gaussianConjugateIdeal I = I ↔
      ∃ z : GaussianInt,
        Ideal.span ({z} : Set GaussianInt) = I ∧
          Associated (gaussianConjugation z) z := by
  constructor
  · intro hfix
    obtain ⟨z, hgen, _⟩ := gaussian_ideal_has_norm_generator I
    refine ⟨z, hgen, ?_⟩
    apply (gaussianConjugateIdeal_span_fixed_iff_associated z).mp
    rw [hgen]
    exact hfix
  · rintro ⟨z, hgen, hassoc⟩
    rw [← hgen]
    exact (gaussianConjugateIdeal_span_fixed_iff_associated z).mpr hassoc

section GaussianPrimeIdealOverRational

local instance : Module.Free ℤ GaussianInt :=
  Module.Free.of_basis gaussianCoordinateBasis

local instance : Module.Finite ℤ GaussianInt :=
  Module.Finite.of_basis gaussianCoordinateBasis

/-- A nonzero prime Gaussian ideal lies over a rational prime, and its ideal
norm is a positive power of that rational prime. This reduces prime-ideal
exhaustion to the three local splitting cases. -/
theorem gaussian_prime_ideal_over_rational_prime (P : Ideal GaussianInt)
    [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ (p : GaussianInt) ∈ P ∧
      Ideal.absNorm P = p ^ e := by
  letI : P.IsMaximal := Ideal.IsPrime.isMaximal (inferInstance : P.IsPrime) hP
  obtain ⟨p, e, he, hmem, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  exact ⟨p, e, hp, he, hmem, hnorm⟩

end GaussianPrimeIdealOverRational

/-- The inert-prime case of the Gaussian splitting law: a rational prime stays
prime in `ℤ[i]` exactly in residue class three modulo four. -/
theorem gaussian_rational_prime_iff_mod_four_three (p : ℕ) [Fact p.Prime] :
    Prime (p : GaussianInt) ↔ p % 4 = 3 :=
  GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p

/-- A rational prime congruent to one modulo four is reducible in the
Gaussian integers. -/
theorem gaussian_rational_prime_not_prime_of_mod_four_one (p : ℕ)
    [Fact p.Prime] (hp : p % 4 = 1) : ¬ Prime (p : GaussianInt) := by
  intro hprime
  have hthree := (gaussian_rational_prime_iff_mod_four_three p).mp hprime
  omega

/-- A Gaussian integer and its conjugate multiply to the sum of the squares
of their coordinates. -/
theorem gaussian_pair_mul_conjugate (a b : ℤ) :
    (⟨a, b⟩ : GaussianInt) * gaussianConjugation ⟨a, b⟩ =
      (a ^ 2 + b ^ 2 : GaussianInt) := by
  change (⟨a, b⟩ : Zsqrtd (-1)) * star ⟨a, b⟩ =
    (a ^ 2 + b ^ 2 : Zsqrtd (-1))
  rw [Zsqrtd.mul_star]
  ring

/-- Every rational prime `p ≡ 1 (mod 4)` admits the explicit conjugate-factor
decomposition `p = (a + b i)(a - b i)` in `ℤ[i]`. This proves the existence
of a split factorization, but not the classification or distinctness of the
corresponding prime ideals. -/
theorem gaussian_split_factorization_of_prime_mod_four_one (p : ℕ)
    [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧
      (p : GaussianInt) =
        (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) *
          gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩ := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  refine ⟨a, b, hab, ?_⟩
  rw [gaussian_pair_mul_conjugate]
  exact_mod_cast hab.symm

/-- A Gaussian integer with rational-prime absolute norm is irreducible. The proof
uses multiplicativity of the Gaussian norm and the unit criterion `norm = 1`. -/
theorem gaussian_irreducible_of_prime_norm (z : GaussianInt)
    (hp : Nat.Prime z.norm.natAbs) : Irreducible z := by
  constructor
  · intro hu
    exact hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu)
  · intro a b hab
    have hfac : z.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
      calc
        z.norm.natAbs = (a * b).norm.natAbs := by rw [hab]
        _ = a.norm.natAbs * b.norm.natAbs := by
          simp [Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs
        ⟨b.norm.natAbs, hfac⟩ with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · have hb : b.norm.natAbs = 1 := by
        have hm : z.norm.natAbs * 1 = z.norm.natAbs * b.norm.natAbs := by
          simpa [ha] using hfac
        exact Nat.mul_left_cancel hp.pos hm.symm
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)

/-- A Gaussian integer with rational-prime absolute norm is prime. -/
theorem gaussian_prime_of_prime_norm (z : GaussianInt)
    (hp : Nat.Prime z.norm.natAbs) : Prime z :=
  (gaussian_irreducible_of_prime_norm z hp).prime

/-- For a rational prime `p = 1 (mod 4)`, the explicit conjugate factors
obtained from the sum-of-two-squares theorem are prime elements of `Z[i]`.
This is an element-level splitting statement; distinctness of the associated
prime ideals is not asserted here. -/
theorem gaussian_split_factor_primes_of_prime_mod_four_one (p : ℕ)
    [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧
      Prime (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) ∧
      Prime (gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩) := by
  obtain ⟨a, b, hab, _⟩ :=
    gaussian_split_factorization_of_prime_mod_four_one p hp
  have hnorm :
      (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm.natAbs = p := by
    rw [GaussianInt.natAbs_norm_eq]
    simpa [pow_two] using hab
  refine ⟨a, b, hab, ?_, ?_⟩
  · exact gaussian_prime_of_prime_norm _ (by simpa [hnorm] using (Fact.out : Nat.Prime p))
  · apply gaussian_prime_of_prime_norm
    have hnorm' :
        (gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩).norm.natAbs = p := by
      change (star (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)).norm.natAbs = p
      rw [Zsqrtd.norm_conj]
      exact hnorm
    rw [hnorm']
    exact Fact.out

/-- The prime `2` has an explicit Gaussian conjugate factorization. -/
theorem gaussian_two_conjugate_factorization :
    (2 : GaussianInt) = (⟨1, 1⟩ : GaussianInt) *
      gaussianConjugation (⟨1, 1⟩ : GaussianInt) := by
  rw [gaussian_pair_mul_conjugate]
  norm_num

/-- The Gaussian factor `1 + i` above `2` is a prime element, certified by
its norm. The factorization theorem above does not yet identify the conjugate
prime ideals or prove their ideal-theoretic ramification multiplicity. -/
theorem gaussian_two_factor_is_prime : Prime (⟨1, 1⟩ : GaussianInt) := by
  apply gaussian_prime_of_prime_norm
  simpa [GaussianInt.natAbs_norm_eq] using Nat.prime_two

/-- At `2`, the conjugate factors `1+i` and `1-i` are associates: the
conjugate equals `-i` times `1+i`, and `-i` is a unit. Thus the element
factorization above is a repeated prime factor up to a unit. -/
theorem gaussian_two_conjugate_factors_associated :
    ∃ u : GaussianInt, IsUnit u ∧
      gaussianConjugation (⟨1, 1⟩ : GaussianInt) =
        u * (⟨1, 1⟩ : GaussianInt) := by
  refine ⟨⟨0, -1⟩, ?_, ?_⟩
  · apply Zsqrtd.norm_eq_one_iff.mp
    norm_num [GaussianInt.natAbs_norm_eq]
  · change (⟨1, -1⟩ : Zsqrtd (-1)) =
      (⟨0, -1⟩ : Zsqrtd (-1)) * (⟨1, 1⟩ : Zsqrtd (-1))
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
/-- The two prime factors above `2` generate the same principal prime ideal:
they differ by the unit `-i`. -/
theorem gaussian_two_factors_associated :
    Associated (⟨1, 1⟩ : GaussianInt)
      (gaussianConjugation (⟨1, 1⟩ : GaussianInt)) := by
  rcases gaussian_two_conjugate_factors_associated with ⟨u, hu, hconj⟩
  rcases hu with ⟨u', hu'⟩
  refine ⟨u', ?_⟩
  calc
    (⟨1, 1⟩ : GaussianInt) * (u' : GaussianInt) =
        (u' : GaussianInt) * (⟨1, 1⟩ : GaussianInt) := mul_comm _ _
    _ = gaussianConjugation (⟨1, 1⟩ : GaussianInt) := by
      rw [hu']
      exact hconj.symm

/-- Ideal-theoretic ramification at `2`: the principal ideal `(2)` is the
square of the prime ideal generated by `1+i`. -/
theorem gaussian_two_prime_ideal_factorization :
    Ideal.span ({(2 : GaussianInt)} : Set GaussianInt) =
      Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt) *
        Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt) := by
  rw [gaussian_two_conjugate_factorization,
    ← Ideal.span_singleton_mul_span_singleton]
  rw [Ideal.span_singleton_eq_span_singleton.mpr gaussian_two_factors_associated.symm]

/-- The ideal generated by `1+i` in the factorization of `(2)` is prime. -/
theorem gaussian_two_prime_ideal_isPrime :
    (Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt)).IsPrime := by
  apply (Ideal.span_singleton_prime (by
    intro h
    have hRe := congrArg Zsqrtd.re h
    norm_num at hRe)).2
  exact gaussian_two_factor_is_prime
/-- For `p = 1 (mod 4)`, the rational prime ideal factors as the product
of the two conjugate prime ideals. Distinctness of these ideals is a separate
claim; their distinctness is proved separately below. -/
theorem gaussian_split_prime_ideal_factorization (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧
      (Ideal.span ({(⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} : Set GaussianInt)).IsPrime ∧
      (Ideal.span ({(gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} :
        Set GaussianInt)).IsPrime ∧
      Ideal.span ({(p : GaussianInt)} : Set GaussianInt) =
        Ideal.span ({(⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} : Set GaussianInt) *
          Ideal.span ({(gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} :
            Set GaussianInt) := by
  obtain ⟨a, b, hab, hleft, hright⟩ :=
    gaussian_split_factor_primes_of_prime_mod_four_one p hp
  have hleft0 : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) ≠ 0 := hleft.ne_zero
  have hright0 : gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 := hright.ne_zero
  have hfactor : (p : GaussianInt) =
      (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) *
        gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩ := by
    rw [gaussian_pair_mul_conjugate]
    exact_mod_cast hab.symm
  refine ⟨a, b, hab, ?_, ?_, ?_⟩
  · exact (Ideal.span_singleton_prime hleft0).2 hleft
  · exact (Ideal.span_singleton_prime hright0).2 hright
  · rw [hfactor, ← Ideal.span_singleton_mul_span_singleton]

private theorem gaussian_unit_coordinate_cases (c d : ℤ)
    (hunit : IsUnit (⟨c, d⟩ : GaussianInt)) :
    (c = 1 ∧ d = 0) ∨ (c = -1 ∧ d = 0) ∨
      (c = 0 ∧ d = 1) ∨ (c = 0 ∧ d = -1) := by
  have hnorm : (⟨c, d⟩ : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) _).2 hunit
  have hn : c ^ 2 + d ^ 2 = 1 := by
    simpa [Zsqrtd.norm, pow_two] using hnorm
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    constructor
    · nlinarith [hn, sq_nonneg (c + 1)]
    · nlinarith [hn, sq_nonneg (c - 1)]
  have hd : -1 ≤ d ∧ d ≤ 1 := by
    constructor
    · nlinarith [hn, sq_nonneg (d + 1)]
    · nlinarith [hn, sq_nonneg (d - 1)]
  rcases hc with ⟨hcl, hcu⟩
  rcases hd with ⟨hdl, hdu⟩
  interval_cases c
  all_goals interval_cases d
  all_goals norm_num at hn
  all_goals norm_num

private theorem gaussian_prime_not_square (p n : ℕ) (hp : p.Prime)
    (h : n ^ 2 = p) : False := by
  have hdvd : n ∣ p := by
    rw [← h]
    exact ⟨n, by simp [pow_two]⟩
  rcases hp.eq_one_or_self_of_dvd n hdvd with hn1 | hnp
  · have hp1 : p = 1 := by simpa [hn1] using h.symm
    exact hp.ne_one hp1
  · subst n
    nlinarith [hp.two_le]

private theorem gaussian_split_ideals_distinct_of_sum_squares
    (p : ℕ) [Fact p.Prime] (hpmod : p % 4 = 1) (a b : ℕ)
    (hab : a ^ 2 + b ^ 2 = p) :
    Ideal.span ({(⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} : Set GaussianInt) ≠
      Ideal.span ({(gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} :
        Set GaussianInt) := by
  intro hideal
  let z : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  rcases (Ideal.span_singleton_eq_span_singleton.mp hideal) with ⟨u, hmul⟩
  let c : ℤ := (u : GaussianInt).re
  let d : ℤ := (u : GaussianInt).im
  have hre : (a : ℤ) = (a : ℤ) * c - (b : ℤ) * d := by
    have h := congrArg Zsqrtd.re hmul
    rw [sub_eq_add_neg]
    simpa [z, c, d, gaussianConjugation, Zsqrtd.re_mul] using h.symm
  have him : -(b : ℤ) = (a : ℤ) * d + (b : ℤ) * c := by
    have h := congrArg Zsqrtd.im hmul
    simpa [z, c, d, gaussianConjugation, Zsqrtd.im_mul] using h.symm
  have hp : p.Prime := Fact.out
  have hcoord : (u : GaussianInt) = (⟨c, d⟩ : GaussianInt) := by
    ext <;> rfl
  have hunit : IsUnit (⟨c, d⟩ : GaussianInt) := by
    rw [← hcoord]
    exact u.isUnit
  rcases gaussian_unit_coordinate_cases c d hunit with
      ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
  ·
    rw [hc, hd] at him
    have hb0 : b = 0 := by
      exact_mod_cast (by nlinarith [him] : (b : ℤ) = 0)
    have hasq : a ^ 2 = p := by simpa [hb0] using hab
    exact gaussian_prime_not_square p a hp hasq
  ·
    rw [hc, hd] at hre
    have ha0 : a = 0 := by
      exact_mod_cast (by nlinarith [hre] : (a : ℤ) = 0)
    have hbsq : b ^ 2 = p := by simpa [ha0] using hab
    exact gaussian_prime_not_square p b hp hbsq
  ·
    rw [hc, hd] at hre
    have ha0 : a = 0 := by
      exact_mod_cast (by nlinarith [hre] : (a : ℤ) = 0)
    have hb0 : b = 0 := by
      exact_mod_cast (by nlinarith [hre] : (b : ℤ) = 0)
    rw [ha0, hb0] at hab
    have hp0 : p = 0 := by simpa using hab.symm
    exact hp.ne_zero hp0
  ·
    rw [hc, hd] at hre
    have hab' : a = b := by
      norm_num at hre
      exact_mod_cast hre
    have hpEq : p = 2 * a ^ 2 := by rw [← hab'] at hab; nlinarith [hab]
    have hpmod2 : p % 2 = 1 := by omega
    have hpmod2' : p % 2 = 0 := by simp [hpEq]
    omega

/-- The two Gaussian prime ideals above a rational prime `p = 1 mod 4`
are distinct. The proof rules out all four Gaussian units as an associate
between the explicit conjugate sum-of-two-squares factors. -/
theorem gaussian_split_prime_ideals_are_distinct (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧
      Ideal.span ({(⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} : Set GaussianInt) ≠
        Ideal.span ({(gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} :
          Set GaussianInt) := by
  obtain ⟨a, b, hab, _⟩ :=
    gaussian_split_factorization_of_prime_mod_four_one p hp
  exact ⟨a, b, hab,
    gaussian_split_ideals_distinct_of_sum_squares p hp a b hab⟩

/-- For `p = 1 mod 4`, conjugation exchanges the two distinct prime ideals
in the split factorization of `(p)`. -/
theorem gaussian_split_prime_ideal_mirror_pair (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 1) :
    ∃ P Q : Ideal GaussianInt, P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
      P * Q = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ∧
      gaussianConjugateIdeal P = Q ∧ gaussianConjugateIdeal Q = P := by
  obtain ⟨a, b, hab, hPprime, hQprime, hfactor⟩ :=
    gaussian_split_prime_ideal_factorization p hp
  let P : Ideal GaussianInt :=
    Ideal.span ({(⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} : Set GaussianInt)
  let Q : Ideal GaussianInt :=
    Ideal.span ({(gaussianConjugation ⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)} :
      Set GaussianInt)
  have hdistinct : P ≠ Q :=
    gaussian_split_ideals_distinct_of_sum_squares p hp a b hab
  have hmirror : gaussianConjugateIdeal P = Q := by
    simpa [P, Q] using
      gaussianConjugateIdeal_span (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)
  have hmirror' : gaussianConjugateIdeal Q = P := by
    rw [← hmirror, gaussianConjugateIdeal_involutive]
  exact ⟨P, Q, by simpa [P] using hPprime, by simpa [Q] using hQprime,
    hdistinct, by simpa [P, Q] using hfactor.symm, hmirror, hmirror'⟩

/-- The ramified prime ideal above `2` is fixed by Gaussian conjugation. -/
theorem gaussian_two_prime_ideal_mirror_fixed :
    gaussianConjugateIdeal
        (Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt)) =
      Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt) := by
  rw [gaussianConjugateIdeal_span]
  exact Ideal.span_singleton_eq_span_singleton.mpr
    gaussian_two_factors_associated.symm

/-- A rational prime congruent to `3 mod 4` generates a prime ideal in `Z[i]`.
This is the inert case of the local Gaussian prime decomposition. -/
theorem gaussian_inert_prime_ideal_of_mod_four_three (p : ℕ)
    [Fact p.Prime] (hp : p % 4 = 3) :
    (Ideal.span ({(p : GaussianInt)} : Set GaussianInt)).IsPrime := by
  apply (Ideal.span_singleton_prime (by
    intro h
    exact (Fact.out : Nat.Prime p).ne_zero (by exact_mod_cast h))).2
  exact (gaussian_rational_prime_iff_mod_four_three p).2 hp

/-- Complete local prime-ideal decomposition in `ℤ[i]`: the prime 2 is
ramified with a conjugation-fixed prime ideal; primes 1 mod 4 split into two
distinct conjugate prime ideals; primes 3 mod 4 remain prime and fixed by
conjugation. -/
theorem gaussian_rational_prime_ideal_classification (p : ℕ)
    [Fact p.Prime] :
    (p = 2 ∧ ∃ P : Ideal GaussianInt,
      P.IsPrime ∧ P * P = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ∧
        gaussianConjugateIdeal P = P) ∨
    (p % 4 = 1 ∧ ∃ P Q : Ideal GaussianInt,
      P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
        P * Q = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ∧
        gaussianConjugateIdeal P = Q ∧ gaussianConjugateIdeal Q = P) ∨
    (p % 4 = 3 ∧
      (Ideal.span ({(p : GaussianInt)} : Set GaussianInt)).IsPrime ∧
      gaussianConjugateIdeal
        (Ideal.span ({(p : GaussianInt)} : Set GaussianInt)) =
          Ideal.span ({(p : GaussianInt)} : Set GaussianInt)) := by
  rcases (Fact.out : Nat.Prime p).eq_two_or_odd with hp2 | hpOdd
  · subst p
    let P : Ideal GaussianInt :=
      Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt)
    refine Or.inl ⟨rfl, P, ?_, ?_, ?_⟩
    · simpa [P] using gaussian_two_prime_ideal_isPrime
    · simpa [P] using gaussian_two_prime_ideal_factorization.symm
    · simpa [P] using gaussian_two_prime_ideal_mirror_fixed
  · have hfour : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hfour with hp1 | hp3
    · exact Or.inr (Or.inl ⟨hp1, gaussian_split_prime_ideal_mirror_pair p hp1⟩)
    · have hprime := gaussian_inert_prime_ideal_of_mod_four_three p hp3
      have hfixed :
          gaussianConjugateIdeal
              (Ideal.span ({(p : GaussianInt)} : Set GaussianInt)) =
            Ideal.span ({(p : GaussianInt)} : Set GaussianInt) := by
        simpa using gaussianConjugateIdeal_span_natCast p
      exact Or.inr (Or.inr ⟨hp3, hprime, hfixed⟩)

/-- A nonzero element generates a nonzero ideal. -/
private theorem gaussian_span_singleton_ne_bot {z : GaussianInt} (hz : z ≠ 0) :
    Ideal.span ({z} : Set GaussianInt) ≠ ⊥ := by
  intro hbot
  have hmem : z ∈ Ideal.span ({z} : Set GaussianInt) := Ideal.subset_span (by simp)
  rw [hbot] at hmem
  exact hz (by simpa using hmem)

/-- Every prime ideal containing an inert rational prime is the corresponding
principal ideal. -/
theorem gaussian_prime_ideal_eq_inert_prime (p : ℕ) [Fact p.Prime]
    (hp3 : p % 4 = 3) (P : Ideal GaussianInt) [P.IsPrime]
    (hpP : (p : GaussianInt) ∈ P) :
    P = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) := by
  let I : Ideal GaussianInt := Ideal.span ({(p : GaussianInt)} : Set GaussianInt)
  have hIprime : I.IsPrime := by
    simpa [I] using gaussian_inert_prime_ideal_of_mod_four_three p hp3
  have hp0 : (p : GaussianInt) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hI0 : I ≠ ⊥ := by
    intro hbot
    have hmem : (p : GaussianInt) ∈ I := Ideal.subset_span (by simp)
    rw [hbot] at hmem
    exact hp0 (by simpa using hmem)
  have hImax : I.IsMaximal := Ideal.IsPrime.isMaximal hIprime hI0
  have hIP : I ≤ P := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    exact hpP
  exact (hImax.eq_of_le (Ideal.IsPrime.ne_top (inferInstance : P.IsPrime)) hIP).symm

/-- A prime ideal over a split rational prime is one of the two local prime
factors. This is the ideal-theoretic exhaustion step missing from the local
factorization theorem alone. -/
theorem gaussian_prime_ideal_eq_split_factor_or (p : ℕ) [Fact p.Prime]
    (hp1 : p % 4 = 1) (J : Ideal GaussianInt) [J.IsPrime]
    (hpJ : (p : GaussianInt) ∈ J) :
    ∃ I K : Ideal GaussianInt, I.IsPrime ∧ K.IsPrime ∧ I ≠ K ∧
      I * K = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ∧
        gaussianConjugateIdeal I = K ∧ gaussianConjugateIdeal K = I ∧
          (J = I ∨ J = K) := by
  obtain ⟨I, K, hI, hK, hIK, hfac, hmirror, hmirror'⟩ :=
    gaussian_split_prime_ideal_mirror_pair p hp1
  have hp0 : (p : GaussianInt) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hspan0 : Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ≠ ⊥ :=
    gaussian_span_singleton_ne_bot hp0
  have hI0 : I ≠ ⊥ := by
    intro h
    apply hspan0
    simpa [h] using hfac.symm
  have hK0 : K ≠ ⊥ := by
    intro h
    apply hspan0
    simpa [h] using hfac.symm
  have hImax : I.IsMaximal := Ideal.IsPrime.isMaximal hI hI0
  have hKmax : K.IsMaximal := Ideal.IsPrime.isMaximal hK hK0
  have hspan_le : Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ≤ J := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    exact hpJ
  have hprod_le : I * K ≤ J := by rw [hfac]; exact hspan_le
  have hJprime : J.IsPrime := inferInstance
  rcases hJprime.mul_le.mp hprod_le with hIle | hKle
  · have hEq : I = J := hImax.eq_of_le hJprime.ne_top hIle
    exact ⟨I, K, hI, hK, hIK, hfac, hmirror, hmirror', Or.inl hEq.symm⟩
  · have hEq : K = J := hKmax.eq_of_le hJprime.ne_top hKle
    exact ⟨I, K, hI, hK, hIK, hfac, hmirror, hmirror', Or.inr hEq.symm⟩

/-- A prime ideal containing 2 is the unique ramified Gaussian prime ideal
generated by `1+i`. -/
theorem gaussian_prime_ideal_eq_ramified_two (J : Ideal GaussianInt)
    [J.IsPrime] (h2J : (2 : GaussianInt) ∈ J) :
    J = Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt) := by
  let Q : Ideal GaussianInt :=
    Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt)
  have hq0 : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by
    intro h
    have hRe := congrArg Zsqrtd.re h
    norm_num at hRe
  have hQ0 : Q ≠ ⊥ := by
    simpa [Q] using gaussian_span_singleton_ne_bot hq0
  have hQprime : Q.IsPrime := by simpa [Q] using gaussian_two_prime_ideal_isPrime
  have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQprime hQ0
  have hspan_le : Ideal.span ({(2 : GaussianInt)} : Set GaussianInt) ≤ J := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    exact h2J
  have hprod_le : Q * Q ≤ J := by
    rw [← gaussian_two_prime_ideal_factorization]
    exact hspan_le
  have hJprime : J.IsPrime := inferInstance
  have hQle : Q ≤ J := (hJprime.mul_le.mp hprod_le).elim id id
  have hEq : Q = J := hQmax.eq_of_le hJprime.ne_top hQle
  simpa [Q] using hEq.symm

/-- Exhaustive classification of nonzero prime ideals of `Z[i]` by the
underlying rational prime: one ramified ideal above 2, two conjugate ideals
above each p = 1 mod 4, and the single inert ideal for p = 3 mod 4. -/
theorem gaussian_nonzero_prime_ideal_classification (P : Ideal GaussianInt)
    [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧
      ((p = 2 ∧
          P = Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt)) ∨
        (p % 4 = 1 ∧ ∃ I K : Ideal GaussianInt,
          I.IsPrime ∧ K.IsPrime ∧ I ≠ K ∧
            I * K = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ∧
            gaussianConjugateIdeal I = K ∧ gaussianConjugateIdeal K = I ∧
              (P = I ∨ P = K)) ∨
        (p % 4 = 3 ∧
          P = Ideal.span ({(p : GaussianInt)} : Set GaussianInt))) := by
  obtain ⟨p, _, hp, _, hmem, _⟩ := gaussian_prime_ideal_over_rational_prime P hP
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_⟩
  rcases hp.eq_two_or_odd with hp2 | hpOdd
  · subst p
    exact Or.inl ⟨rfl, gaussian_prime_ideal_eq_ramified_two P (by simpa using hmem)⟩
  · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with hp1 | hp3
    · obtain ⟨I, K, hI, hK, hIK, hfac, hmirror, hmirror', hclass⟩ :=
        gaussian_prime_ideal_eq_split_factor_or p hp1 P hmem
      exact Or.inr (Or.inl ⟨hp1, I, K, hI, hK, hIK, hfac, hmirror, hmirror', hclass⟩)
    · exact Or.inr (Or.inr ⟨hp3, gaussian_prime_ideal_eq_inert_prime p hp3 P hmem⟩)

/-- Exact mirror-orbit behavior for every nonzero prime ideal of `Z[i]`.
The ramified ideal above 2 and the inert ideal above p = 3 mod 4 are fixed;
above p = 1 mod 4, the other split prime ideal is distinct and conjugation
exchanges the two factors. -/
theorem gaussian_nonzero_prime_ideal_mirror_orbit (P : Ideal GaussianInt)
    [P.IsPrime] (hP : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧
      ((p = 2 ∧
          P = Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt) ∧
          gaussianConjugateIdeal P = P) ∨
        (p % 4 = 1 ∧ ∃ Q : Ideal GaussianInt,
          Q.IsPrime ∧ Q ≠ P ∧
            P * Q = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ∧
            gaussianConjugateIdeal P = Q ∧ gaussianConjugateIdeal Q = P) ∨
        (p % 4 = 3 ∧
          P = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) ∧
          gaussianConjugateIdeal P = P)) := by
  obtain ⟨p, hp, hcases⟩ := gaussian_nonzero_prime_ideal_classification P hP
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, ?_⟩
  rcases hcases with hramified | hrest
  · rcases hramified with ⟨rfl, hPspan⟩
    left
    refine ⟨rfl, hPspan, ?_⟩
    simpa [hPspan] using gaussian_two_prime_ideal_mirror_fixed
  · rcases hrest with hsplit | hinert
    · rcases hsplit with ⟨hp1, I, K, hI, hK, hIK, hfactor, hmirror, hmirror', hclass⟩
      rcases hclass with hPI | hPK
      · right
        left
        refine ⟨hp1, K, hK, ?_, ?_, ?_, ?_⟩
        · intro hKP
          exact hIK (hPI.symm.trans hKP.symm)
        · simpa [hPI] using hfactor
        · simpa [hPI] using hmirror
        · simpa [hPI] using hmirror'
      · right
        left
        refine ⟨hp1, I, hI, ?_, ?_, ?_, ?_⟩
        · intro hIP
          exact hIK (hIP.trans hPK)
        · calc
            P * I = K * I := congrArg (fun J : Ideal GaussianInt => J * I) hPK
            _ = I * K := mul_comm _ _
            _ = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) := hfactor
        · simpa [hPK] using hmirror'
        · simpa [hPK] using hmirror
    · rcases hinert with ⟨hp3, hPspan⟩
      right
      right
      refine ⟨hp3, hPspan, ?_⟩
      simpa [hPspan] using gaussianConjugateIdeal_span_natCast p

/-- A nonzero prime ideal is fixed by Gaussian conjugation exactly in the
ramified case above 2 or the inert case above a rational prime congruent to
3 modulo 4. In particular, the split case has no fixed prime ideal. -/
theorem gaussian_prime_ideal_conjugation_fixed_iff (P : Ideal GaussianInt)
    [P.IsPrime] (hP : P ≠ ⊥) :
    gaussianConjugateIdeal P = P ↔
      ∃ p : ℕ, p.Prime ∧
        ((p = 2 ∧
            P = Ideal.span ({(⟨1, 1⟩ : GaussianInt)} : Set GaussianInt)) ∨
          (p % 4 = 3 ∧
            P = Ideal.span ({(p : GaussianInt)} : Set GaussianInt))) := by
  constructor
  · intro hfix
    obtain ⟨p, hp, hcases⟩ := gaussian_nonzero_prime_ideal_mirror_orbit P hP
    refine ⟨p, hp, ?_⟩
    rcases hcases with hramified | hrest
    · rcases hramified with ⟨hp2, hspan, _⟩
      exact Or.inl ⟨hp2, hspan⟩
    · rcases hrest with hsplit | hinert
      · rcases hsplit with ⟨_, Q, _, hQP, _, hmirror, _⟩
        exact False.elim (hQP (hmirror.symm.trans hfix))
      · rcases hinert with ⟨hp3, hspan, _⟩
        exact Or.inr ⟨hp3, hspan⟩
  · rintro ⟨p, _, hcases⟩
    rcases hcases with hramified | hinert
    · rcases hramified with ⟨hp2, hspan⟩
      subst p
      rw [hspan]
      exact gaussian_two_prime_ideal_mirror_fixed
    · rcases hinert with ⟨_, hspan⟩
      rw [hspan]
      exact gaussianConjugateIdeal_span_natCast p
/-- The quadratic character associated with the Gaussian splitting law. -/
def gaussianChi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Multiplicativity of the quadratic character modulo four. -/
theorem gaussianChi4_mul (m n : ℕ) :
    gaussianChi4 (m * n) = gaussianChi4 m * gaussianChi4 n := by
  have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  have hn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm <;>
    rcases hn with hn | hn | hn | hn <;>
    norm_num [gaussianChi4, Nat.mul_mod, hm, hn]

/-- The character of a prime power is the corresponding power of the
character value at the prime. -/
theorem gaussianChi4_prime_pow (p k : ℕ) :
    gaussianChi4 (p ^ k) = gaussianChi4 p ^ k := by
  induction k with
  | zero => simp [gaussianChi4]
  | succ k ih =>
      calc
        gaussianChi4 (p ^ (k + 1)) = gaussianChi4 (p ^ k * p) := by rw [pow_succ]
        _ = gaussianChi4 (p ^ k) * gaussianChi4 p := gaussianChi4_mul _ _
        _ = gaussianChi4 p ^ k * gaussianChi4 p := by rw [ih]
        _ = gaussianChi4 p ^ (k + 1) := by rw [pow_succ]

/-- Local divisor-sum factor for the Gaussian character at a rational prime.
For split primes each prime-power term is 1; for inert primes it is the
alternating geometric factor; at the ramified prime the zero-base geometric
sum is retained. -/
theorem gaussianChi4_prime_power_local_sum (p e : ℕ) (hp : p.Prime) :
    (∑ j ∈ Finset.range (e + 1), gaussianChi4 (p ^ j)) =
      if p = 2 then
        ∑ j ∈ Finset.range (e + 1), (0 : ℤ) ^ j
      else if p % 4 = 1 then (e + 1 : ℤ)
      else if p % 4 = 3 then
        ∑ j ∈ Finset.range (e + 1), (-1 : ℤ) ^ j
      else 0 := by
  have hsum (c : ℤ) (hc : gaussianChi4 p = c) :
      (∑ j ∈ Finset.range (e + 1), gaussianChi4 (p ^ j)) =
        ∑ j ∈ Finset.range (e + 1), c ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [gaussianChi4_prime_pow, hc]
  by_cases hp2 : p = 2
  · subst p
    have hc : gaussianChi4 2 = 0 := by norm_num [gaussianChi4]
    simpa [gaussianChi4] using hsum 0 hc
  · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd with htwo | hodd
      · exact False.elim (hp2 htwo)
      · omega
    rcases hmod with hsplit | hinert
    · have hc : gaussianChi4 p = 1 := by simp [gaussianChi4, hsplit]
      simpa [hp2, hsplit] using hsum 1 hc
    · have hc : gaussianChi4 p = -1 := by simp [gaussianChi4, hinert]
      simpa [hp2, hinert] using hsum (-1) hc
/-- The quadratic character modulo three is multiplicative. -/
theorem chi3_multiplicative (m n : ℕ) :
    WindowWeil.Level3.chi3 (m * n) =
      WindowWeil.Level3.chi3 m * WindowWeil.Level3.chi3 n := by
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn <;>
    simp [WindowWeil.Level3.chi3, Nat.mul_mod, hm, hn]

/-- Exact cancellation of the nontrivial character over the two units modulo
three. -/
theorem chi3_sum_units_mod_three :
    ∑ r ∈ (Finset.range 3).filter (fun r => r % 3 ≠ 0),
      WindowWeil.Level3.chi3 r = 0 := by
  decide

/-- The same local cancellation including the zero residue, whose character
value is zero. -/
theorem chi3_sum_all_residues_mod_three :
    ∑ r ∈ Finset.range 3, WindowWeil.Level3.chi3 r = 0 := by
  decide

/-- The projective sign theorem already proved by finite enumeration, exposed
under the concrete-link namespace for the paper correspondence. -/
theorem level3_sign_concrete :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
      Function.Injective (WindowWeil.Level3.act a b c d) ∧
        (WindowWeil.Level3.inversions (WindowWeil.Level3.act a b c d) % 2 = 0 ↔
          a * d - b * c = 1) :=
  WindowWeil.Level3.level3_sign

end WindowWeil.Paper.Concrete
